module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.MinorWellPosedness
public import Papers.arxiv_2609_19641.SMFEBoxMinimizer

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full SMFE Fixed-Point Operator `f = h_4 ∘ h_3 ∘ h_2 ∘ h_1` and Short-Horizon Contraction

Formalization of Appendix A (Steps 2–4) $O(T)$ policy-sensitivity bounds, closed convex nonempty
structure of `contPolicyBox prm`, full fixed-point operator `smfeFixedPointMap` (`f = h_4 ∘ h_3 ∘
h_2 ∘ h_1`), Lipschitz contraction estimate `dist_smfeFixedPointMap_le`, and unconditional
short-horizon contraction existence (`exists_isShortWellPosedHorizon`) for *Epidemic Control using
Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) in Lean with standard
axioms.

## Main declarations

- `zero_mem_contPolicyBox`, `nonempty_contPolicyBox`, `isClosed_contPolicyBox`,
  `convex_contPolicyBox`: closed convex nonempty structure of `contPolicyBox prm`.
- `chiLipThetaConst`, `abs_budgetAdjoint_equil_sub_le`: Appendix A Step 2 ($O(T)$) budget-adjoint
  sensitivity bound for `h_2`.
- `phiInputLipConst`, `psiInputLipConst`, `phiLipThetaConst`, `psiLipThetaConst`,
  `dist_smfePhiMap_le`, `dist_smfePsiMap_le`: Appendix A Step 3 ($O(T)$) coupled principal-adjoint
  sensitivity bounds for `h_3`.
- `smfeFixedPointMap`, `smfeFixedPointMap_mem_contPolicyBox`,
  `smfeFixedPointMap_eq_hamiltonianBoxContPolicy`, `smfeContractFactor`, `IsShortWellPosedHorizon`,
  `dist_smfeFixedPointMap_le`, `exists_isShortWellPosedHorizon`: full FBODE fixed-point operator
  `f = h_4 ∘ h_3 ∘ h_2 ∘ h_1`, `O(T)` contraction factor, and short-horizon existence.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results`, Theorem `thm:well_posedness`: `smfeFixedPointMap`,
    `IsShortWellPosedHorizon`, `exists_isShortWellPosedHorizon` (continued to Banach fixed-point
    existence/uniqueness and interior margin analysis in `SMFEWellPosednessEq`).
  - Appendix A (`Proof of Theorem thm:well_posedness`), Steps 2–4: `chiLipThetaConst`,
    `phiLipThetaConst`, `psiLipThetaConst`, `smfeContractFactor`, `dist_smfeFixedPointMap_le`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_19641

/-! ### 1. Closed Convex Nonempty Policy Box -/

section PolicyBox

/-- The zero continuous policy belongs to `contPolicyBox prm`. -/
theorem zero_mem_contPolicyBox (prm : ModelParams) :
    (0 : ContPolicy prm.T) ∈ contPolicyBox prm := by
  rw [contPolicyBox_def]; intro t
  simp only [ContinuousMap.zero_apply, PiLp.zero_apply, left_mem_Icc, zero_le_one, prm.hV.le,
    and_self]

/-- Nonemptiness of `contPolicyBox prm`. -/
theorem nonempty_contPolicyBox (prm : ModelParams) : (contPolicyBox prm).Nonempty :=
  ⟨0, zero_mem_contPolicyBox prm⟩

/-- Closedness of `contPolicyBox prm` inside the Banach space `ContPolicy prm.T`. -/
theorem isClosed_contPolicyBox (prm : ModelParams) : IsClosed (contPolicyBox prm) := by
  rw [contPolicyBox_def]
  have hc (t : Icc (0 : ℝ) prm.T) (i : Fin 4) {b : ℝ} :
      IsClosed {θ : ContPolicy prm.T | θ t i ∈ Icc 0 b} :=
    isClosed_Icc.preimage ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_eval_const t))
  rw [show {θ : ContPolicy prm.T | ∀ t : Icc (0 : ℝ) prm.T,
        θ t 0 ∈ Icc 0 1 ∧ θ t 1 ∈ Icc 0 1 ∧ θ t 2 ∈ Icc 0 1 ∧ θ t 3 ∈ Icc 0 prm.V} =
      ⋂ t : Icc (0 : ℝ) prm.T, {θ : ContPolicy prm.T |
        θ t 0 ∈ Icc 0 1 ∧ θ t 1 ∈ Icc 0 1 ∧ θ t 2 ∈ Icc 0 1 ∧ θ t 3 ∈ Icc 0 prm.V} by
    ext θ; simp]
  exact isClosed_iInter fun t => (hc t 0).inter ((hc t 1).inter ((hc t 2).inter (hc t 3)))

/-- Convexity of `contPolicyBox prm`. -/
theorem convex_contPolicyBox (prm : ModelParams) : Convex ℝ (contPolicyBox prm) := by
  rw [contPolicyBox_def]; intro θ₁ h₁ θ₂ h₂ a b ha hb hab t
  exact ⟨convex_Icc 0 1 (h₁ t).1 (h₂ t).1 ha hb hab,
    convex_Icc 0 1 (h₁ t).2.1 (h₂ t).2.1 ha hb hab,
    convex_Icc 0 1 (h₁ t).2.2.1 (h₂ t).2.2.1 ha hb hab,
    convex_Icc 0 prm.V (h₁ t).2.2.2 (h₂ t).2.2.2 ha hb hab⟩

end PolicyBox

/-! ### 2. Auxiliary Trajectory Bounds and Coordinate Helpers -/

section AuxiliaryHelpers

private lemma abs_coord_le_norm' (x : StateDist) (e : HealthState) : |x e| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x e

private lemma abs_sub_coord_le_norm' (x y : StateDist) (e : HealthState) :
    |x e - y e| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) e

private lemma abs_sub_le_two_norm' (x : StateDist) (e₁ e₂ : HealthState) :
    |x e₁ - x e₂| ≤ 2 * ‖x‖ :=
  (abs_sub (x e₁) (x e₂)).trans (by linarith [abs_coord_le_norm' x e₁, abs_coord_le_norm' x e₂])

private lemma abs_sub_diff_le_two_norm' (x y : StateDist) (e₁ e₂ : HealthState) :
    |(x e₁ - x e₂) - (y e₁ - y e₂)| ≤ 2 * ‖x - y‖ := by
  rw [show (x e₁ - x e₂) - (y e₁ - y e₂) = (x - y) e₁ - (x - y) e₂ by simp; ring]
  exact abs_sub_le_two_norm' (x - y) e₁ e₂

private lemma norm_stateDist_le_sum_abs' (w : StateDist) : ‖w‖ ≤ |w .S| + |w .I| + |w .R| := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, EuclideanSpace.real_norm_sq_eq, sum_healthState]
  have hS : w .S ^ 2 = |w .S| ^ 2 := (sq_abs _).symm
  have hI : w .I ^ 2 = |w .I| ^ 2 := (sq_abs _).symm
  have hR : w .R ^ 2 = |w .R| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (w .S), abs_nonneg (w .I), abs_nonneg (w .R)]

private lemma abs_simplex_coord' {p : StateDist} (hp : p ∈ simplexSet) (e : HealthState) :
    |p e| ≤ 1 := by have he := simplexSet_mem_Icc hp e; rw [abs_of_nonneg he.1]; exact he.2

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add_sub_add_le (a b c d : ℝ) : |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]

private lemma abs_mul_sub_le_d {a₁ a₂ b₁ b₂ Ma Mb da db d : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hb₂ : |b₂| ≤ Mb) (hda : |a₁ - a₂| ≤ da * d) (hdb : |b₁ - b₂| ≤ db * d) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Mb * da + Ma * db) * d := by
  have hMa := (abs_nonneg a₁).trans ha₁
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₂ + a₁ * (b₁ - b₂) by ring]
  have h1 : |(a₁ - a₂) * b₂| ≤ Mb * da * d := by
    rw [abs_mul]; exact ((mul_le_mul_of_nonneg_right hda (abs_nonneg b₂)).trans
      (mul_le_mul_of_nonneg_left hb₂ ((abs_nonneg _).trans hda))).trans_eq (by ring)
  have h2 : |a₁ * (b₁ - b₂)| ≤ Ma * db * d := by
    rw [abs_mul]; exact (mul_le_mul ha₁ hdb (abs_nonneg _) hMa).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_mul3_sub_le_d {a₁ a₂ b₁ b₂ c₁ c₂ Ma Mb Mc da db dc d : ℝ}
    (ha₁ : |a₁| ≤ Ma) (hb₁ : |b₁| ≤ Mb) (hb₂ : |b₂| ≤ Mb) (hc₂ : |c₂| ≤ Mc)
    (hda : |a₁ - a₂| ≤ da * d) (hdb : |b₁ - b₂| ≤ db * d) (hdc : |c₁ - c₂| ≤ dc * d) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤ (Mb * Mc * da + Ma * Mc * db + Ma * Mb * dc) * d := by
  have hab : |a₁ * b₁| ≤ Ma * Mb := by
    rw [abs_mul]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) ((abs_nonneg a₁).trans ha₁)
  linarith [abs_mul_sub_le_d hab hc₂ (abs_mul_sub_le_d ha₁ hb₂ hda hdb) hdc]

private lemma abs_sq_sub_le_d {a₁ a₂ M da d : ℝ} (ha₁ : |a₁| ≤ M) (ha₂ : |a₂| ≤ M)
    (hda : |a₁ - a₂| ≤ da * d) : |a₁ ^ 2 - a₂ ^ 2| ≤ 2 * M * da * d := by
  have hM := (abs_nonneg a₁).trans ha₁
  have hsum : |a₁ + a₂| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
  rw [show a₁ ^ 2 - a₂ ^ 2 = (a₁ + a₂) * (a₁ - a₂) by ring, abs_mul]
  exact (mul_le_mul hsum hda (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma contPolicy_coord_sub_le' {T : ℝ} (hT : 0 ≤ T) (θ₁ θ₂ : ContPolicy T)
    {s : ℝ} (hs : s ∈ Icc 0 T) (i : Fin 4) :
    |IccExtend hT (fun r => θ₁ r i) s - IccExtend hT (fun r => θ₂ r i) s| ≤ dist θ₁ θ₂ := by
  rw [IccExtend_of_mem hT _ hs, IccExtend_of_mem hT _ hs]
  have hn : |θ₁ ⟨s, hs⟩ i - θ₂ ⟨s, hs⟩ i| ≤ ‖θ₁ ⟨s, hs⟩ - θ₂ ⟨s, hs⟩‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (θ₁ ⟨s, hs⟩ - θ₂ ⟨s, hs⟩) i
  exact hn.trans (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)

/-- Continuity of `minorEquilP prm θ` on `[0, T]`. -/
theorem continuousOn_minorEquilP (prm : ModelParams) (θ : PrincipalPolicy) :
    ContinuousOn (minorEquilP prm θ) (Icc 0 prm.T) :=
  ((minorEquilPMap prm θ).continuous.Icc_extend' (h := prm.hT.le)).continuousOn

/-- Continuity of `minorEquilU prm θ` on `[0, T]`. -/
theorem continuousOn_minorEquilU (prm : ModelParams) (θ : PrincipalPolicy) :
    ContinuousOn (minorEquilU prm θ) (Icc 0 prm.T) :=
  continuousOn_minorHjbSol prm θ (minorEquilZ prm θ)

/-- Uniform value bound `minorEquilU prm θ t e ∈ [0, barU prm]` along admissible policies. -/
theorem minorEquilU_mem_barU {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) {t : ℝ} (ht : t ∈ Icc 0 prm.T) (e : HealthState) :
    minorEquilU prm θ t e ∈ Icc 0 (barU prm) := by rw [barU_def]; exact minorEquilU_mem_Icc hθ ht e

/-- Adjoint-input bundle for `(minorEquilP prm θ, minorEquilU prm θ)`. -/
theorem isAdjointInput_minorEquil {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) :
    IsAdjointInput prm θ (minorEquilP prm θ) (minorEquilU prm θ) :=
  IsAdjointInput.of_admissible_continuousOn hθ
    (continuousOn_minorEquilP prm θ) (continuousOn_minorEquilU prm θ)

/-- Uniform bound `|budgetAdjoint prm θ (minorEquilP prm θ)| ≤ barChi prm`. -/
theorem abs_budgetAdjoint_minorEquil_le {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) : |budgetAdjoint prm θ (minorEquilP prm θ)| ≤ barChi prm :=
  abs_budgetAdjoint_le hθ (fun _ hs => minorEquilP_mem_simplex prm θ hs)
    (intervalIntegrable_budgetDrift hθ
      ((continuousOn_minorEquilP prm θ).aestronglyMeasurable measurableSet_Icc)
      (fun _ hs => minorEquilP_mem_simplex prm θ hs))

/-- Uniform bound `‖smfePhi ... t‖ ≤ barPhi prm` along minor equilibrium trajectories. -/
theorem norm_smfePhi_minorEquil_le {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (hAdj : IsShortAdjointHorizon prm)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    ‖smfePhi prm θ (minorEquilP prm θ) (minorEquilU prm θ)
        (budgetAdjoint prm θ (minorEquilP prm θ)) t‖ ≤ barPhi prm :=
  norm_smfePhi_le (isAdjointInput_minorEquil hθ) hAdj (abs_budgetAdjoint_minorEquil_le hθ) ht

/-- Uniform bound `‖smfePsi ... t‖ ≤ barPsi prm` along minor equilibrium trajectories. -/
theorem norm_smfePsi_minorEquil_le {prm : ModelParams} {θ : PrincipalPolicy}
    (hθ : IsAdmissiblePolicy prm θ) (hAdj : IsShortAdjointHorizon prm)
    {t : ℝ} (ht : t ∈ Icc 0 prm.T) :
    ‖smfePsi prm θ (minorEquilP prm θ) (minorEquilU prm θ)
        (budgetAdjoint prm θ (minorEquilP prm θ)) t‖ ≤ barPsi prm :=
  norm_smfePsi_le (isAdjointInput_minorEquil hθ) hAdj (abs_budgetAdjoint_minorEquil_le hθ) ht

end AuxiliaryHelpers

/-! ### 3. Appendix A Step 2 (`h_2`) and Step 3 (`h_3`) `O(T)` Sensitivity Bounds -/

section SensitivitySteps2And3

/-- Explicit `O(T)` policy-sensitivity Lipschitz constant for `h_2` (`budgetAdjoint`). -/
noncomputable def chiLipThetaConst (prm : ModelParams) : ℝ :=
  2 * prm.Kb * prm.T * ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * minorLipPConst prm +
    (prm.mS + prm.mI + prm.mR + prm.mv))

/-- Definitional expansion of `chiLipThetaConst`. -/
theorem chiLipThetaConst_def (prm : ModelParams) : chiLipThetaConst prm =
    2 * prm.Kb * prm.T * ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * minorLipPConst prm +
      (prm.mS + prm.mI + prm.mR + prm.mv)) := rfl

/-- Nonnegativity of `chiLipThetaConst` under `IsShortMinorHorizon prm`. -/
theorem chiLipThetaConst_nonneg {prm : ModelParams} (hMinor : IsShortMinorHorizon prm) :
    0 ≤ chiLipThetaConst prm := by
  rw [chiLipThetaConst_def]; have := prm.hKb.le; have := prm.hT.le; have := prm.hmS.le
  have := prm.hmI.le; have := prm.hmR.le; have := prm.hmv.le; have := prm.hV.le
  have := minorLipPConst_nonneg hMinor; positivity

/-- **Appendix A Step 2 (`h_2`) `O(T)` sensitivity estimate** for `budgetAdjoint` along
equilibrium trajectories `minorEquilP`. -/
theorem abs_budgetAdjoint_equil_sub_le {prm : ModelParams} (hMinor : IsShortMinorHorizon prm)
    {θ₁ θ₂ : ContPolicy prm.T} (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    let pPol₁ := θ₁.toPrincipalPolicy prm.hT.le; let pPol₂ := θ₂.toPrincipalPolicy prm.hT.le
    |budgetAdjoint prm pPol₁ (minorEquilP prm pPol₁) -
        budgetAdjoint prm pPol₂ (minorEquilP prm pPol₂)| ≤ chiLipThetaConst prm * dist θ₁ θ₂ := by
  intro pPol₁ pPol₂
  have ha₁ := ContPolicy.isAdmissiblePolicy hθ₁; have ha₂ := ContPolicy.isAdmissiblePolicy hθ₂
  have hp_map := dist_minorEquilPMap_le hMinor hθ₁ hθ₂
  have hdp : ∀ s ∈ Icc 0 prm.T,
      ‖minorEquilP prm pPol₁ s - minorEquilP prm pPol₂ s‖ ≤ minorLipPConst prm * dist θ₁ θ₂ :=
    fun s hs => by
      rw [minorEquilP_eqOn_minorEquilPMap prm pPol₁ hs,
        minorEquilP_eqOn_minorEquilPMap prm pPol₂ hs, ← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist _).trans hp_map
  have hdθ : ∀ s ∈ Icc 0 prm.T, |pPol₁.lS s - pPol₂.lS s| ≤ dist θ₁ θ₂ ∧
      |pPol₁.lI s - pPol₂.lI s| ≤ dist θ₁ θ₂ ∧ |pPol₁.lR s - pPol₂.lR s| ≤ dist θ₁ θ₂ ∧
      |pPol₁.v s - pPol₂.v s| ≤ dist θ₁ θ₂ := fun s hs =>
    ⟨contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs 0, contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs 1,
      contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs 2, contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs 3⟩
  exact (abs_budgetAdjoint_sub_le ha₁ ha₂ (continuousOn_minorEquilP prm pPol₁)
    (continuousOn_minorEquilP prm pPol₂) (fun _ hs => minorEquilP_mem_simplex prm pPol₁ hs)
    (fun _ hs => minorEquilP_mem_simplex prm pPol₂ hs) hdp hdθ).trans_eq
    (by rw [chiLipThetaConst_def]; ring)

/-- Explicit `O(1)` input-perturbation Lipschitz constant for `phiAdjointDrift` in `θ`. -/
noncomputable def phiInputLipConst (prm : ModelParams) : ℝ :=
  let P := minorLipPConst prm; let U := minorLipUConst prm; let X := chiLipThetaConst prm
  (2 * prm.beta * barPhi prm *
      (2 + prm.beta * barU prm + (1 + prm.beta * barU prm) * P + prm.beta * U) +
    2 * barPhi prm + prm.mS * (barChi prm + X) + prm.mv * (barChi prm + prm.V * X)) +
  (2 * prm.Kp * P +
    2 * barPhi prm * (prm.beta * (2 + P) + prm.beta ^ 2 * (2 * barU prm * (1 + P) + 2 * U)) +
    barPsi prm * (prm.beta * (2 * barU prm + 2 * U) +
      (prm.beta ^ 2 / 2) * (barU prm ^ 2 * (2 + P) + 4 * barU prm * U)) +
    prm.mI * (barChi prm + X)) + prm.mR * (barChi prm + X)

/-- Definitional expansion of `phiInputLipConst`. -/
theorem phiInputLipConst_def (prm : ModelParams) : phiInputLipConst prm =
    (2 * prm.beta * barPhi prm * (2 + prm.beta * barU prm +
          (1 + prm.beta * barU prm) * minorLipPConst prm + prm.beta * minorLipUConst prm) +
      2 * barPhi prm + prm.mS * (barChi prm + chiLipThetaConst prm) +
      prm.mv * (barChi prm + prm.V * chiLipThetaConst prm)) +
    (2 * prm.Kp * minorLipPConst prm + 2 * barPhi prm * (prm.beta * (2 + minorLipPConst prm) +
        prm.beta ^ 2 * (2 * barU prm * (1 + minorLipPConst prm) + 2 * minorLipUConst prm)) +
      barPsi prm * (prm.beta * (2 * barU prm + 2 * minorLipUConst prm) +
        (prm.beta ^ 2 / 2) * (barU prm ^ 2 * (2 + minorLipPConst prm) +
          4 * barU prm * minorLipUConst prm)) + prm.mI * (barChi prm + chiLipThetaConst prm)) +
    prm.mR * (barChi prm + chiLipThetaConst prm) := rfl

/-- Nonnegativity of `phiInputLipConst` under `IsShortMinorHorizon prm`. -/
theorem phiInputLipConst_nonneg {prm : ModelParams} (hMinor : IsShortMinorHorizon prm) :
    0 ≤ phiInputLipConst prm := by
  rw [phiInputLipConst_def]; have := prm.hbeta.le; have := barPhi_nonneg prm
  have := (barU_pos prm).le; have := barPsi_nonneg prm; have := (barChi_pos prm).le
  have := prm.hKp.le; have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le
  have := prm.hmv.le; have := prm.hV.le; have := minorLipPConst_nonneg hMinor
  have := minorLipUConst_nonneg hMinor; have := chiLipThetaConst_nonneg hMinor; positivity

/-- Explicit `O(T)` input-perturbation Lipschitz constant for `psiAdjointDrift` in `θ`. -/
noncomputable def psiInputLipConst (prm : ModelParams) : ℝ :=
  let P := minorLipPConst prm; let U := minorLipUConst prm
  4 * barPhi prm * (prm.beta ^ 2 / 2) * (2 + 3 * P) + 2 * barPsi prm *
    (prm.beta * (2 + P) + (prm.beta ^ 2 / 2) * (barU prm * (2 + 2 * P) + 2 * U) + 1)

/-- Definitional expansion of `psiInputLipConst`. -/
theorem psiInputLipConst_def (prm : ModelParams) : psiInputLipConst prm =
    4 * barPhi prm * (prm.beta ^ 2 / 2) * (2 + 3 * minorLipPConst prm) +
      2 * barPsi prm * (prm.beta * (2 + minorLipPConst prm) +
        (prm.beta ^ 2 / 2) * (barU prm * (2 + 2 * minorLipPConst prm) +
          2 * minorLipUConst prm) + 1) := rfl

/-- Nonnegativity of `psiInputLipConst` under `IsShortMinorHorizon prm`. -/
theorem psiInputLipConst_nonneg {prm : ModelParams} (hMinor : IsShortMinorHorizon prm) :
    0 ≤ psiInputLipConst prm := by
  rw [psiInputLipConst_def]; have := prm.hbeta.le; have := barPhi_nonneg prm
  have := (barU_pos prm).le; have := barPsi_nonneg prm; have := minorLipPConst_nonneg hMinor
  have := minorLipUConst_nonneg hMinor; positivity

/-- Explicit `O(T)` policy-sensitivity Lipschitz constant for `φ` (`h_3`). -/
noncomputable def phiLipThetaConst (prm : ModelParams) : ℝ :=
  2 * prm.T * Real.exp (prm.T * phiLipBound prm) * (phiInputLipConst prm +
    prm.T * phiPsiCouplingBound prm * Real.exp (prm.T * psiLipBound prm) * psiInputLipConst prm)

/-- Definitional expansion of `phiLipThetaConst`. -/
theorem phiLipThetaConst_def (prm : ModelParams) : phiLipThetaConst prm =
    2 * prm.T * Real.exp (prm.T * phiLipBound prm) * (phiInputLipConst prm +
      prm.T * phiPsiCouplingBound prm * Real.exp (prm.T * psiLipBound prm) *
        psiInputLipConst prm) := rfl

/-- Nonnegativity of `phiLipThetaConst` under `IsShortMinorHorizon prm`. -/
theorem phiLipThetaConst_nonneg {prm : ModelParams} (hMinor : IsShortMinorHorizon prm) :
    0 ≤ phiLipThetaConst prm := by
  rw [phiLipThetaConst_def]; have := prm.hT.le; have := phiPsiCouplingBound_nonneg prm
  have := phiInputLipConst_nonneg hMinor; have := psiInputLipConst_nonneg hMinor; positivity

/-- Explicit `O(T)` (`O(T^2)`) policy-sensitivity Lipschitz constant for `ψ` (`h_3`). -/
noncomputable def psiLipThetaConst (prm : ModelParams) : ℝ :=
  prm.T * Real.exp (prm.T * psiLipBound prm) *
    (psiPhiCouplingBound prm * phiLipThetaConst prm + psiInputLipConst prm)

/-- Definitional expansion of `psiLipThetaConst`. -/
theorem psiLipThetaConst_def (prm : ModelParams) : psiLipThetaConst prm =
    prm.T * Real.exp (prm.T * psiLipBound prm) *
      (psiPhiCouplingBound prm * phiLipThetaConst prm + psiInputLipConst prm) := rfl

/-- Nonnegativity of `psiLipThetaConst` under `IsShortMinorHorizon prm`. -/
theorem psiLipThetaConst_nonneg {prm : ModelParams} (hMinor : IsShortMinorHorizon prm) :
    0 ≤ psiLipThetaConst prm := by
  rw [psiLipThetaConst_def]; have := prm.hT.le; have := psiPhiCouplingBound_nonneg prm
  have := phiLipThetaConst_nonneg hMinor; have := psiInputLipConst_nonneg hMinor; positivity

private lemma norm_phiAdjointDrift_sub_psi_le {prm : ModelParams} {p u φ ψ₁ ψ₂ : StateDist}
    {χ lS lI lR v : ℝ} (hp : p ∈ simplexSet) (hu : ∀ e, u e ∈ Icc 0 (barU prm))
    (hlS : lS ∈ Icc 0 1) (hlI : lI ∈ Icc 0 1) :
    ‖phiAdjointDrift prm p u φ ψ₁ χ lS lI lR v - phiAdjointDrift prm p u φ ψ₂ χ lS lI lR v‖ ≤
      phiPsiCouplingBound prm * ‖ψ₁ - ψ₂‖ := by
  have hpI := abs_simplex_coord' hp .I
  have hu_d : |u .S - u .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu .S).1, (hu .I).2], by linarith [(hu .S).2, (hu .I).1]⟩
  have hlSI : |lS * lI| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hlS.1, abs_of_nonneg hlI.1]
    exact (mul_le_mul hlS.2 hlI.2 hlI.1 zero_le_one).trans_eq (mul_one _)
  have hlI2p : |lI ^ 2 * p .I| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hlI.1]
    exact (mul_le_mul (by nlinarith [hlI.1, hlI.2]) hpI (abs_nonneg _) zero_le_one).trans_eq
      (mul_one _)
  have hS : (phiAdjointDrift prm p u φ ψ₁ χ lS lI lR v -
      phiAdjointDrift prm p u φ ψ₂ χ lS lI lR v) .S = 0 := by
    simp only [PiLp.sub_apply, phiAdjointDrift_apply_S]; ring
  have hR : (phiAdjointDrift prm p u φ ψ₁ χ lS lI lR v -
      phiAdjointDrift prm p u φ ψ₂ χ lS lI lR v) .R = 0 := by
    simp only [PiLp.sub_apply, phiAdjointDrift_apply_R]; ring
  have hI : |(phiAdjointDrift prm p u φ ψ₁ χ lS lI lR v -
      phiAdjointDrift prm p u φ ψ₂ χ lS lI lR v) .I| ≤ phiPsiCouplingBound prm * ‖ψ₁ - ψ₂‖ := by
    let c := prm.beta * (lS * lI) * (u .S - u .I) +
      (prm.beta ^ 2 / 2) * (lI ^ 2 * p .I) * (u .S - u .I) ^ 2
    rw [show (phiAdjointDrift prm p u φ ψ₁ χ lS lI lR v -
          phiAdjointDrift prm p u φ ψ₂ χ lS lI lR v) .I = -(c * (ψ₁ - ψ₂) .S) by
        simp only [PiLp.sub_apply, phiAdjointDrift_apply_I, c]; ring,
      abs_neg, abs_mul, phiPsiCouplingBound_def]
    have h2 : 0 ≤ prm.beta ^ 2 / 2 := div_nonneg (sq_nonneg prm.beta) zero_le_two
    have hc : |c| ≤ prm.beta * barU prm + (prm.beta ^ 2 / 2) * barU prm ^ 2 := by
      dsimp only [c]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul (prm.beta * _), abs_mul prm.beta, abs_mul ((prm.beta ^ 2 / 2) * _),
        abs_mul (prm.beta ^ 2 / 2), abs_of_pos prm.hbeta, abs_of_nonneg h2, abs_pow]
      have hsq := pow_le_pow_left₀ (abs_nonneg (u .S - u .I)) hu_d 2
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hlSI prm.hbeta.le) hu_d (abs_nonneg _)
          (mul_nonneg prm.hbeta.le zero_le_one),
        mul_le_mul (mul_le_mul_of_nonneg_left hlI2p h2) hsq (sq_nonneg _)
          (mul_nonneg h2 zero_le_one)]
    exact mul_le_mul hc (abs_coord_le_norm' (ψ₁ - ψ₂) .S) (abs_nonneg _)
      (by rw [← phiPsiCouplingBound_def]; exact phiPsiCouplingBound_nonneg prm)
  exact (norm_stateDist_le_sum_abs' _).trans (by rw [hS, hR, abs_zero]; linarith)

private lemma norm_psiAdjointDrift_sub_phi_le {prm : ModelParams} {p u φ₁ φ₂ ψ : StateDist}
    {lS lI v : ℝ} (hp : p ∈ simplexSet) (hlI : lI ∈ Icc 0 1) :
    ‖psiAdjointDrift prm p u φ₁ ψ lS lI v -
        psiAdjointDrift prm p u φ₂ ψ lS lI v‖ ≤ psiPhiCouplingBound prm * ‖φ₁ - φ₂‖ := by
  have hpI := abs_simplex_coord' hp .I; have hpS := abs_simplex_coord' hp .S
  have hlI2 : |lI ^ 2| ≤ 1 := by rw [abs_pow, abs_of_nonneg hlI.1]; nlinarith [hlI.1, hlI.2]
  have hpI2 : |p .I ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [hpI, abs_nonneg (p .I)]
  have hprod : |lI ^ 2 * p .I ^ 2 * p .S| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul ((mul_le_mul hlI2 hpI2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hpS
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : 0 ≤ prm.beta ^ 2 / 2 := div_nonneg (sq_nonneg prm.beta) zero_le_two
  have hc : |(prm.beta ^ 2 / 2) * (lI ^ 2 * p .I ^ 2 * p .S) *
      ((φ₁ - φ₂) .S - (φ₁ - φ₂) .I)| ≤ prm.beta ^ 2 * ‖φ₁ - φ₂‖ := by
    rw [abs_mul, abs_mul (prm.beta ^ 2 / 2), abs_of_nonneg h2]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hprod h2)
      (abs_sub_le_two_norm' (φ₁ - φ₂) .S .I) (abs_nonneg _) (by positivity)]
  have hS : (psiAdjointDrift prm p u φ₁ ψ lS lI v -
      psiAdjointDrift prm p u φ₂ ψ lS lI v) .S =
      (prm.beta ^ 2 / 2) * (lI ^ 2 * p .I ^ 2 * p .S) * ((φ₁ - φ₂) .S - (φ₁ - φ₂) .I) := by
    simp only [PiLp.sub_apply, psiAdjointDrift_apply_S]; ring
  have hI : (psiAdjointDrift prm p u φ₁ ψ lS lI v -
      psiAdjointDrift prm p u φ₂ ψ lS lI v) .I = -((prm.beta ^ 2 / 2) *
      (lI ^ 2 * p .I ^ 2 * p .S) * ((φ₁ - φ₂) .S - (φ₁ - φ₂) .I)) := by
    simp only [PiLp.sub_apply, psiAdjointDrift_apply_I]; ring
  have hR : (psiAdjointDrift prm p u φ₁ ψ lS lI v -
      psiAdjointDrift prm p u φ₂ ψ lS lI v) .R = 0 := by
    simp only [PiLp.sub_apply, psiAdjointDrift_apply_R]; ring
  refine (norm_stateDist_le_sum_abs' _).trans ?_
  rw [hS, hI, abs_neg, hR, abs_zero, psiPhiCouplingBound_def]; linarith

private lemma norm_phiAdjointDrift_input_sub_le {prm : ModelParams}
    {p₁ p₂ u₁ u₂ φ ψ : StateDist} {χ₁ χ₂ lS₁ lS₂ lI₁ lI₂ lR₁ lR₂ v₁ v₂ d : ℝ}
    (hd : 0 ≤ d) (hp₁ : p₁ ∈ simplexSet) (hp₂ : p₂ ∈ simplexSet)
    (hu₁ : ∀ e, u₁ e ∈ Icc 0 (barU prm)) (hu₂ : ∀ e, u₂ e ∈ Icc 0 (barU prm))
    (hφ : ‖φ‖ ≤ barPhi prm) (hψ : ‖ψ‖ ≤ barPsi prm) (hχ₂ : |χ₂| ≤ barChi prm)
    (hlS₁ : lS₁ ∈ Icc 0 1) (hlI₁ : lI₁ ∈ Icc 0 1) (hlI₂ : lI₂ ∈ Icc 0 1)
    (hlR₁ : lR₁ ∈ Icc 0 1) (hv₁ : v₁ ∈ Icc 0 prm.V)
    (hdp : ‖p₁ - p₂‖ ≤ minorLipPConst prm * d) (hdu : ‖u₁ - u₂‖ ≤ minorLipUConst prm * d)
    (hdχ : |χ₁ - χ₂| ≤ chiLipThetaConst prm * d) (hdlS : |lS₁ - lS₂| ≤ d)
    (hdlI : |lI₁ - lI₂| ≤ d) (hdlR : |lR₁ - lR₂| ≤ d) (hdv : |v₁ - v₂| ≤ d) :
    ‖phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
        phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂‖ ≤ phiInputLipConst prm * d := by
  set P := minorLipPConst prm; set U := minorLipUConst prm; set X := chiLipThetaConst prm
  have hp1S := abs_simplex_coord' hp₁ .S; have hp1I := abs_simplex_coord' hp₁ .I
  have hp2S := abs_simplex_coord' hp₂ .S; have hp2I := abs_simplex_coord' hp₂ .I
  have hlS1a : |lS₁| ≤ 1 := by rw [abs_of_nonneg hlS₁.1]; exact hlS₁.2
  have hlI1a : |lI₁| ≤ 1 := by rw [abs_of_nonneg hlI₁.1]; exact hlI₁.2
  have hlI2a : |lI₂| ≤ 1 := by rw [abs_of_nonneg hlI₂.1]; exact hlI₂.2
  have h1l (l : ℝ) (hl : l ∈ Icc 0 1) : |1 - l| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have hv1a : |v₁| ≤ prm.V := by rw [abs_of_nonneg hv₁.1]; exact hv₁.2
  have hu_d (u : StateDist) (hu : ∀ e, u e ∈ Icc 0 (barU prm)) : |u .S - u .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu .S).1, (hu .I).2], by linarith [(hu .S).2, (hu .I).1]⟩
  have hu1_d := hu_d u₁ hu₁; have hu2_d := hu_d u₂ hu₂
  have dpS := (abs_sub_coord_le_norm' p₁ p₂ .S).trans hdp
  have dpI := (abs_sub_coord_le_norm' p₁ p₂ .I).trans hdp
  have du : |(u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)| ≤ 2 * U * d :=
    (abs_sub_diff_le_two_norm' u₁ u₂ .S .I).trans (by linarith)
  have hdlS' : |lS₁ - lS₂| ≤ 1 * d := by simpa using hdlS
  have hdlI' : |lI₁ - lI₂| ≤ 1 * d := by simpa using hdlI
  have hdv' : |v₁ - v₂| ≤ 1 * d := by simpa using hdv
  have hφSI : |φ .S - φ .I| ≤ 2 * barPhi prm := (abs_sub_le_two_norm' φ .S .I).trans (by linarith)
  have hφSR : |φ .S - φ .R| ≤ 2 * barPhi prm := (abs_sub_le_two_norm' φ .S .R).trans (by linarith)
  have hψS : |ψ .S| ≤ barPsi prm := (abs_coord_le_norm' ψ .S).trans hψ
  have hb0 := prm.hbeta.le; have hb2 := div_nonneg hb0 zero_le_two
  have hb22 := div_nonneg (sq_nonneg prm.beta) zero_le_two
  have haS1 : |minorAlphaHatS prm.beta lS₁ lI₁ (p₁ .I) (u₁ .S) (u₁ .I)| ≤
      1 + prm.beta * barU prm / 2 := by
    rw [minorAlphaHatS_def]; refine (abs_add_le _ _).trans ?_
    rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_mul, abs_mul, abs_mul lI₁,
      abs_of_nonneg hb0]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hlI1a hp1I (abs_nonneg _)
      zero_le_one) hb0) hu1_d (abs_nonneg _) (mul_nonneg hb0 (mul_nonneg zero_le_one zero_le_one))]
  have haS_d : |minorAlphaHatS prm.beta lS₁ lI₁ (p₁ .I) (u₁ .S) (u₁ .I) -
      minorAlphaHatS prm.beta lS₂ lI₂ (p₂ .I) (u₂ .S) (u₂ .I)| ≤
      (1 + prm.beta * barU prm / 2 * (1 + P) + prm.beta * U) * d := by
    have hm := abs_mul3_sub_le_d hlI1a hp1I hp2I hu2_d hdlI' dpI du
    rw [minorAlphaHatS_def, minorAlphaHatS_def, show (lS₁ + prm.beta * (lI₁ * p₁ .I) *
        (u₁ .S - u₁ .I) / 2) - (lS₂ + prm.beta * (lI₂ * p₂ .I) * (u₂ .S - u₂ .I) / 2) =
      (lS₁ - lS₂) + (prm.beta / 2) * (lI₁ * p₁ .I * (u₁ .S - u₁ .I) -
        lI₂ * p₂ .I * (u₂ .S - u₂ .I)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hb2]; linarith [mul_le_mul_of_nonneg_left hm hb2]
  have hc_chi (l₁ l₂ : ℝ) (hl₁ : l₁ ∈ Icc 0 1) (hdl : |l₁ - l₂| ≤ d) :
      |(1 - l₁) * χ₁ - (1 - l₂) * χ₂| ≤ (barChi prm + X) * d := by
    have hdl' : |(1 - l₁) - (1 - l₂)| ≤ 1 * d := by
      rw [show (1 - l₁) - (1 - l₂) = -(l₁ - l₂) by ring, abs_neg, one_mul]; exact hdl
    linarith [abs_mul_sub_le_d (h1l l₁ hl₁) hχ₂ hdl' hdχ]
  have hv_chi : |v₁ * χ₁ - v₂ * χ₂| ≤ (barChi prm + prm.V * X) * d := by
    linarith [abs_mul_sub_le_d hv1a hχ₂ hdv' hdχ (b₁ := χ₁)]
  have hS_bnd : |(phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
      phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂) .S| ≤
      (2 * prm.beta * barPhi prm *
          (2 + prm.beta * barU prm + (1 + prm.beta * barU prm) * P + prm.beta * U) +
        2 * barPhi prm + prm.mS * (barChi prm + X) + prm.mv * (barChi prm + prm.V * X)) * d := by
    set a₁ := minorAlphaHatS prm.beta lS₁ lI₁ (p₁ .I) (u₁ .S) (u₁ .I)
    set a₂ := minorAlphaHatS prm.beta lS₂ lI₂ (p₂ .I) (u₂ .S) (u₂ .I)
    have h1' : |a₁ * lI₁ * p₁ .I - a₂ * lI₂ * p₂ .I| ≤
        (2 + prm.beta * barU prm + (1 + prm.beta * barU prm) * P + prm.beta * U) * d := by
      linarith [abs_mul3_sub_le_d haS1 hlI1a hlI2a hp2I haS_d hdlI' dpI]
    have hT1 : |prm.beta * (a₁ * lI₁ * p₁ .I - a₂ * lI₂ * p₂ .I) * (φ .S - φ .I)| ≤
        2 * prm.beta * barPhi prm *
          (2 + prm.beta * barU prm + (1 + prm.beta * barU prm) * P + prm.beta * U) * d := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1' hb0) hφSI (abs_nonneg _)
        (mul_nonneg hb0 ((abs_nonneg _).trans h1'))).trans_eq (by ring)
    have hT2 : |(v₁ - v₂) * (φ .S - φ .R)| ≤ 2 * barPhi prm * d := by
      rw [abs_mul]; exact (mul_le_mul hdv hφSR (abs_nonneg _) hd).trans_eq (by ring)
    rw [show (phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
          phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂) .S =
        prm.beta * (a₁ * lI₁ * p₁ .I - a₂ * lI₂ * p₂ .I) * (φ .S - φ .I) +
        (v₁ - v₂) * (φ .S - φ .R) +
        prm.mS * ((1 - lS₁) * χ₁ - (1 - lS₂) * χ₂) + prm.mv * (v₁ * χ₁ - v₂ * χ₂) by
      simp only [PiLp.sub_apply, phiAdjointDrift_apply_S, a₁, a₂]; ring]
    have htri := abs_add4_le (prm.beta * (a₁ * lI₁ * p₁ .I - a₂ * lI₂ * p₂ .I) * (φ .S - φ .I))
      ((v₁ - v₂) * (φ .S - φ .R)) (prm.mS * ((1 - lS₁) * χ₁ - (1 - lS₂) * χ₂))
      (prm.mv * (v₁ * χ₁ - v₂ * χ₂))
    rw [abs_mul prm.mS, abs_mul prm.mv, abs_of_pos prm.hmS, abs_of_pos prm.hmv] at htri
    linarith [mul_le_mul_of_nonneg_left (hc_chi lS₁ lS₂ hlS₁ hdlS) prm.hmS.le,
      mul_le_mul_of_nonneg_left hv_chi prm.hmv.le]
  have hI_bnd : |(phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
      phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂) .I| ≤
      (2 * prm.Kp * P + 2 * barPhi prm *
          (prm.beta * (2 + P) + prm.beta ^ 2 * (2 * barU prm * (1 + P) + 2 * U)) +
        barPsi prm * (prm.beta * (2 * barU prm + 2 * U) +
          (prm.beta ^ 2 / 2) * (barU prm ^ 2 * (2 + P) + 4 * barU prm * U)) +
        prm.mI * (barChi prm + X)) * d := by
    have hlI_sq := abs_sq_sub_le_d hlI1a hlI2a hdlI'
    have hlI2_a : |lI₁ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [hlI1a, abs_nonneg lI₁]
    have hlI2p_a : |lI₁ ^ 2 * p₁ .I * p₁ .S| ≤ 1 := by
      rw [abs_mul, abs_mul]; exact (mul_le_mul ((mul_le_mul hlI2_a hp1I (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)) hp1S (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h_lSp : |lS₁ * lI₁ * p₁ .S - lS₂ * lI₂ * p₂ .S| ≤ (2 + P) * d := by
      linarith [abs_mul3_sub_le_d hlS1a hlI1a hlI2a hp2S hdlS' hdlI' dpS]
    have h_lI2pS : |lI₁ ^ 2 * p₁ .I * p₁ .S - lI₂ ^ 2 * p₂ .I * p₂ .S| ≤ (2 + 2 * P) * d := by
      linarith [abs_mul3_sub_le_d hlI2_a hp1I hp2I hp2S hlI_sq dpI dpS]
    have h_lI2pSu : |lI₁ ^ 2 * p₁ .I * p₁ .S * (u₁ .S - u₁ .I) -
        lI₂ ^ 2 * p₂ .I * p₂ .S * (u₂ .S - u₂ .I)| ≤ (2 * barU prm * (1 + P) + 2 * U) * d := by
      linarith [abs_mul_sub_le_d hlI2p_a hu2_d (b₁ := u₁ .S - u₁ .I)
        (a₂ := lI₂ ^ 2 * p₂ .I * p₂ .S) h_lI2pS du]
    have h_lSu : |lS₁ * lI₁ * (u₁ .S - u₁ .I) - lS₂ * lI₂ * (u₂ .S - u₂ .I)| ≤
        (2 * barU prm + 2 * U) * d := by
      linarith [abs_mul3_sub_le_d hlS1a hlI1a hlI2a hu2_d hdlS' hdlI' du]
    have h_lI2p_a : |lI₁ ^ 2 * p₁ .I| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hlI2_a hp1I (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h_lI2p : |lI₁ ^ 2 * p₁ .I - lI₂ ^ 2 * p₂ .I| ≤ (2 + P) * d := by
      linarith [abs_mul_sub_le_d hlI2_a hp2I (b₁ := p₁ .I) (a₂ := lI₂ ^ 2) hlI_sq dpI]
    have hu2_sq : |(u₂ .S - u₂ .I) ^ 2| ≤ barU prm ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu2_d 2
    have h_lI2pu2 : |lI₁ ^ 2 * p₁ .I * (u₁ .S - u₁ .I) ^ 2 - lI₂ ^ 2 * p₂ .I *
        (u₂ .S - u₂ .I) ^ 2| ≤ (barU prm ^ 2 * (2 + P) + 4 * barU prm * U) * d := by
      linarith [abs_mul_sub_le_d h_lI2p_a hu2_sq (b₁ := (u₁ .S - u₁ .I) ^ 2)
        (a₂ := lI₂ ^ 2 * p₂ .I) h_lI2p (abs_sq_sub_le_d hu1_d hu2_d du)]
    rw [show (phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
          phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂) .I =
        -2 * prm.Kp * (p₁ .I - p₂ .I) +
        (prm.beta * (lS₁ * lI₁ * p₁ .S - lS₂ * lI₂ * p₂ .S) +
          prm.beta ^ 2 * (lI₁ ^ 2 * p₁ .I * p₁ .S * (u₁ .S - u₁ .I) -
            lI₂ ^ 2 * p₂ .I * p₂ .S * (u₂ .S - u₂ .I))) * (φ .S - φ .I) -
        (prm.beta * (lS₁ * lI₁ * (u₁ .S - u₁ .I) - lS₂ * lI₂ * (u₂ .S - u₂ .I)) +
          (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I * (u₁ .S - u₁ .I) ^ 2 -
            lI₂ ^ 2 * p₂ .I * (u₂ .S - u₂ .I) ^ 2)) * ψ .S +
        prm.mI * ((1 - lI₁) * χ₁ - (1 - lI₂) * χ₂) by
      simp only [PiLp.sub_apply, phiAdjointDrift_apply_I]; ring]
    have htri := abs_add_sub_add_le (-2 * prm.Kp * (p₁ .I - p₂ .I))
      ((prm.beta * (lS₁ * lI₁ * p₁ .S - lS₂ * lI₂ * p₂ .S) +
        prm.beta ^ 2 * (lI₁ ^ 2 * p₁ .I * p₁ .S * (u₁ .S - u₁ .I) -
          lI₂ ^ 2 * p₂ .I * p₂ .S * (u₂ .S - u₂ .I))) * (φ .S - φ .I))
      ((prm.beta * (lS₁ * lI₁ * (u₁ .S - u₁ .I) - lS₂ * lI₂ * (u₂ .S - u₂ .I)) +
        (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I * (u₁ .S - u₁ .I) ^ 2 -
          lI₂ ^ 2 * p₂ .I * (u₂ .S - u₂ .I) ^ 2)) * ψ .S)
      (prm.mI * ((1 - lI₁) * χ₁ - (1 - lI₂) * χ₂))
    have hT1 : |-2 * prm.Kp * (p₁ .I - p₂ .I)| ≤ 2 * prm.Kp * P * d := by
      rw [show -2 * prm.Kp * (p₁ .I - p₂ .I) = -(2 * prm.Kp * (p₁ .I - p₂ .I)) by ring,
        abs_neg, abs_mul, abs_of_pos (mul_pos zero_lt_two prm.hKp)]
      exact (mul_le_mul_of_nonneg_left dpI (mul_pos zero_lt_two prm.hKp).le).trans_eq (by ring)
    have hT2 : |(prm.beta * (lS₁ * lI₁ * p₁ .S - lS₂ * lI₂ * p₂ .S) +
          prm.beta ^ 2 * (lI₁ ^ 2 * p₁ .I * p₁ .S * (u₁ .S - u₁ .I) -
            lI₂ ^ 2 * p₂ .I * p₂ .S * (u₂ .S - u₂ .I))) * (φ .S - φ .I)| ≤
        2 * barPhi prm * (prm.beta * (2 + P) +
          prm.beta ^ 2 * (2 * barU prm * (1 + P) + 2 * U)) * d := by
      have hA : |prm.beta * (lS₁ * lI₁ * p₁ .S - lS₂ * lI₂ * p₂ .S) +
          prm.beta ^ 2 * (lI₁ ^ 2 * p₁ .I * p₁ .S * (u₁ .S - u₁ .I) -
            lI₂ ^ 2 * p₂ .I * p₂ .S * (u₂ .S - u₂ .I))| ≤
          (prm.beta * (2 + P) + prm.beta ^ 2 * (2 * barU prm * (1 + P) + 2 * U)) * d := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg (sq_nonneg prm.beta)]
        linarith [mul_le_mul_of_nonneg_left h_lSp hb0,
          mul_le_mul_of_nonneg_left h_lI2pSu (sq_nonneg prm.beta)]
      rw [abs_mul]
      exact (mul_le_mul hA hφSI (abs_nonneg _) ((abs_nonneg _).trans hA)).trans_eq (by ring)
    have hT3 : |(prm.beta * (lS₁ * lI₁ * (u₁ .S - u₁ .I) - lS₂ * lI₂ * (u₂ .S - u₂ .I)) +
          (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I * (u₁ .S - u₁ .I) ^ 2 -
            lI₂ ^ 2 * p₂ .I * (u₂ .S - u₂ .I) ^ 2)) * ψ .S| ≤
        barPsi prm * (prm.beta * (2 * barU prm + 2 * U) +
          (prm.beta ^ 2 / 2) * (barU prm ^ 2 * (2 + P) + 4 * barU prm * U)) * d := by
      have hA : |prm.beta * (lS₁ * lI₁ * (u₁ .S - u₁ .I) - lS₂ * lI₂ * (u₂ .S - u₂ .I)) +
          (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I * (u₁ .S - u₁ .I) ^ 2 -
            lI₂ ^ 2 * p₂ .I * (u₂ .S - u₂ .I) ^ 2)| ≤
          (prm.beta * (2 * barU prm + 2 * U) +
            (prm.beta ^ 2 / 2) * (barU prm ^ 2 * (2 + P) + 4 * barU prm * U)) * d := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb22]
        linarith [mul_le_mul_of_nonneg_left h_lSu hb0, mul_le_mul_of_nonneg_left h_lI2pu2 hb22]
      rw [abs_mul]
      exact (mul_le_mul hA hψS (abs_nonneg _) ((abs_nonneg _).trans hA)).trans_eq (by ring)
    have hT4 : |prm.mI * ((1 - lI₁) * χ₁ - (1 - lI₂) * χ₂)| ≤ prm.mI * (barChi prm + X) * d := by
      rw [abs_mul, abs_of_pos prm.hmI]
      exact (mul_le_mul_of_nonneg_left (hc_chi lI₁ lI₂ hlI₁ hdlI) prm.hmI.le).trans_eq (by ring)
    linarith
  have hR_bnd : |(phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
      phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂) .R| ≤ prm.mR * (barChi prm + X) * d := by
    rw [show (phiAdjointDrift prm p₁ u₁ φ ψ χ₁ lS₁ lI₁ lR₁ v₁ -
          phiAdjointDrift prm p₂ u₂ φ ψ χ₂ lS₂ lI₂ lR₂ v₂) .R =
        prm.mR * ((1 - lR₁) * χ₁ - (1 - lR₂) * χ₂) by
      simp only [PiLp.sub_apply, phiAdjointDrift_apply_R]; ring, abs_mul, abs_of_pos prm.hmR]
    exact (mul_le_mul_of_nonneg_left (hc_chi lR₁ lR₂ hlR₁ hdlR) prm.hmR.le).trans_eq (by ring)
  refine (norm_stateDist_le_sum_abs' _).trans ?_; rw [phiInputLipConst_def]; linarith

private lemma norm_psiAdjointDrift_input_sub_le {prm : ModelParams}
    {p₁ p₂ u₁ u₂ φ ψ : StateDist} {lS₁ lS₂ lI₁ lI₂ v₁ v₂ d : ℝ}
    (hd : 0 ≤ d) (hp₁ : p₁ ∈ simplexSet) (hp₂ : p₂ ∈ simplexSet)
    (hu₂ : ∀ e, u₂ e ∈ Icc 0 (barU prm)) (hφ : ‖φ‖ ≤ barPhi prm) (hψ : ‖ψ‖ ≤ barPsi prm)
    (hlS₁ : lS₁ ∈ Icc 0 1) (hlI₁ : lI₁ ∈ Icc 0 1) (hlI₂ : lI₂ ∈ Icc 0 1)
    (hdp : ‖p₁ - p₂‖ ≤ minorLipPConst prm * d) (hdu : ‖u₁ - u₂‖ ≤ minorLipUConst prm * d)
    (hdlS : |lS₁ - lS₂| ≤ d) (hdlI : |lI₁ - lI₂| ≤ d) (hdv : |v₁ - v₂| ≤ d) :
    ‖psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ - psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂‖ ≤
      psiInputLipConst prm * d := by
  set P := minorLipPConst prm; set U := minorLipUConst prm
  have hp1I := abs_simplex_coord' hp₁ .I
  have hp2S := abs_simplex_coord' hp₂ .S; have hp2I := abs_simplex_coord' hp₂ .I
  have hlS1a : |lS₁| ≤ 1 := by rw [abs_of_nonneg hlS₁.1]; exact hlS₁.2
  have hlI1a : |lI₁| ≤ 1 := by rw [abs_of_nonneg hlI₁.1]; exact hlI₁.2
  have hlI2a : |lI₂| ≤ 1 := by rw [abs_of_nonneg hlI₂.1]; exact hlI₂.2
  have dpS := (abs_sub_coord_le_norm' p₁ p₂ .S).trans hdp
  have dpI := (abs_sub_coord_le_norm' p₁ p₂ .I).trans hdp
  have du : |(u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)| ≤ 2 * U * d :=
    (abs_sub_diff_le_two_norm' u₁ u₂ .S .I).trans (by linarith)
  have hu2_d : |u₂ .S - u₂ .I| ≤ barU prm :=
    abs_le.mpr ⟨by linarith [(hu₂ .S).1, (hu₂ .I).2], by linarith [(hu₂ .S).2, (hu₂ .I).1]⟩
  have hdlS' : |lS₁ - lS₂| ≤ 1 * d := by simpa using hdlS
  have hdlI' : |lI₁ - lI₂| ≤ 1 * d := by simpa using hdlI
  have hφSI : |φ .S - φ .I| ≤ 2 * barPhi prm := (abs_sub_le_two_norm' φ .S .I).trans (by linarith)
  have hψS : |ψ .S| ≤ barPsi prm := (abs_coord_le_norm' ψ .S).trans hψ
  have hlI2pI2_1 : |lI₁ ^ 2 * p₁ .I ^ 2| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (by nlinarith [hlI1a, abs_nonneg lI₁])
      (by nlinarith [hp1I, abs_nonneg (p₁ .I)]) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hlI2pI2 : |lI₁ ^ 2 * p₁ .I ^ 2 - lI₂ ^ 2 * p₂ .I ^ 2| ≤ (2 + 2 * P) * d := by
    have hlI2_a : |lI₁ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [hlI1a, abs_nonneg lI₁]
    have hpI2_a : |p₂ .I ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [hp2I, abs_nonneg (p₂ .I)]
    linarith [abs_mul_sub_le_d hlI2_a hpI2_a (b₁ := p₁ .I ^ 2) (a₂ := lI₂ ^ 2)
      (abs_sq_sub_le_d hlI1a hlI2a hdlI') (abs_sq_sub_le_d hp1I hp2I dpI)]
  have hb2 := div_nonneg (sq_nonneg prm.beta) zero_le_two
  have hc_phi : |(prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * p₁ .S -
      lI₂ ^ 2 * p₂ .I ^ 2 * p₂ .S) * (φ .S - φ .I)| ≤
      2 * barPhi prm * (prm.beta ^ 2 / 2) * (2 + 3 * P) * d := by
    have hm : |lI₁ ^ 2 * p₁ .I ^ 2 * p₁ .S - lI₂ ^ 2 * p₂ .I ^ 2 * p₂ .S| ≤ (2 + 3 * P) * d := by
      linarith [abs_mul_sub_le_d hlI2pI2_1 hp2S (b₁ := p₁ .S) (a₂ := lI₂ ^ 2 * p₂ .I ^ 2)
        hlI2pI2 dpS]
    rw [abs_mul, abs_mul, abs_of_nonneg hb2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm hb2) hφSI (abs_nonneg _)
      (mul_nonneg hb2 ((abs_nonneg _).trans hm))).trans_eq (by ring)
  have hlin : |(prm.beta * (lS₁ * lI₁ * p₁ .I - lS₂ * lI₂ * p₂ .I) +
      (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * (u₁ .S - u₁ .I) -
        lI₂ ^ 2 * p₂ .I ^ 2 * (u₂ .S - u₂ .I))) * ψ .S| ≤
      barPsi prm * (prm.beta * (2 + P) +
        (prm.beta ^ 2 / 2) * (barU prm * (2 + 2 * P) + 2 * U)) * d := by
    have h1 : |lS₁ * lI₁ * p₁ .I - lS₂ * lI₂ * p₂ .I| ≤ (2 + P) * d := by
      linarith [abs_mul3_sub_le_d hlS1a hlI1a hlI2a hp2I hdlS' hdlI' dpI]
    have h2 : |lI₁ ^ 2 * p₁ .I ^ 2 * (u₁ .S - u₁ .I) -
        lI₂ ^ 2 * p₂ .I ^ 2 * (u₂ .S - u₂ .I)| ≤ (barU prm * (2 + 2 * P) + 2 * U) * d := by
      linarith [abs_mul_sub_le_d hlI2pI2_1 hu2_d (b₁ := u₁ .S - u₁ .I)
        (a₂ := lI₂ ^ 2 * p₂ .I ^ 2) hlI2pI2 du]
    have hA : |prm.beta * (lS₁ * lI₁ * p₁ .I - lS₂ * lI₂ * p₂ .I) +
        (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * (u₁ .S - u₁ .I) -
          lI₂ ^ 2 * p₂ .I ^ 2 * (u₂ .S - u₂ .I))| ≤
        (prm.beta * (2 + P) + (prm.beta ^ 2 / 2) * (barU prm * (2 + 2 * P) + 2 * U)) * d := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul prm.beta, abs_mul (prm.beta ^ 2 / 2), abs_of_pos prm.hbeta, abs_of_nonneg hb2]
      linarith [mul_le_mul_of_nonneg_left h1 prm.hbeta.le, mul_le_mul_of_nonneg_left h2 hb2]
    rw [abs_mul]
    exact (mul_le_mul hA hψS (abs_nonneg _) ((abs_nonneg _).trans hA)).trans_eq (by ring)
  have hv_psi : |(v₁ - v₂) * ψ .S| ≤ barPsi prm * d := by
    rw [abs_mul]; exact (mul_le_mul hdv hψS (abs_nonneg _) hd).trans_eq (by ring)
  have hS : (psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ -
      psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂) .S =
      (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * p₁ .S - lI₂ ^ 2 * p₂ .I ^ 2 * p₂ .S) *
        (φ .S - φ .I) - (prm.beta * (lS₁ * lI₁ * p₁ .I - lS₂ * lI₂ * p₂ .I) +
        (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * (u₁ .S - u₁ .I) -
          lI₂ ^ 2 * p₂ .I ^ 2 * (u₂ .S - u₂ .I))) * ψ .S - (v₁ - v₂) * ψ .S := by
    simp only [PiLp.sub_apply, psiAdjointDrift_apply_S]; ring
  have hI : (psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ -
      psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂) .I =
      -((prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * p₁ .S - lI₂ ^ 2 * p₂ .I ^ 2 * p₂ .S) *
        (φ .S - φ .I)) + (prm.beta * (lS₁ * lI₁ * p₁ .I - lS₂ * lI₂ * p₂ .I) +
        (prm.beta ^ 2 / 2) * (lI₁ ^ 2 * p₁ .I ^ 2 * (u₁ .S - u₁ .I) -
          lI₂ ^ 2 * p₂ .I ^ 2 * (u₂ .S - u₂ .I))) * ψ .S := by
    simp only [PiLp.sub_apply, psiAdjointDrift_apply_I]; ring
  have hR : (psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ -
      psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂) .R = (v₁ - v₂) * ψ .S := by
    simp only [PiLp.sub_apply, psiAdjointDrift_apply_R]; ring
  have hbS : |(psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ -
      psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂) .S| ≤
      2 * barPhi prm * (prm.beta ^ 2 / 2) * (2 + 3 * P) * d +
        barPsi prm * (prm.beta * (2 + P) +
          (prm.beta ^ 2 / 2) * (barU prm * (2 + 2 * P) + 2 * U)) * d + barPsi prm * d := by
    rw [hS]; exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith)
  have hbI : |(psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ -
      psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂) .I| ≤
      2 * barPhi prm * (prm.beta ^ 2 / 2) * (2 + 3 * P) * d +
        barPsi prm * (prm.beta * (2 + P) +
          (prm.beta ^ 2 / 2) * (barU prm * (2 + 2 * P) + 2 * U)) * d := by
    rw [hI]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hbR : |(psiAdjointDrift prm p₁ u₁ φ ψ lS₁ lI₁ v₁ -
      psiAdjointDrift prm p₂ u₂ φ ψ lS₂ lI₂ v₂) .R| ≤ barPsi prm * d := by rw [hR]; exact hv_psi
  refine (norm_stateDist_le_sum_abs' _).trans ?_; rw [psiInputLipConst_def]; linarith

private lemma intervalIntegral_norm_exp_le_of_le {T a b L K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (hL : 0 ≤ L) (hK : 0 ≤ K) {g : ℝ → StateDist}
    (hint : IntegrableOn (fun s => ‖g s‖) (Icc 0 T)) (hpt : ∀ s ∈ Icc a b, ‖g s‖ ≤ K) :
    (∫ s in a..b, ‖g s‖) * Real.exp (∫ _ in a..b, L) ≤ T * K * Real.exp (T * L) := by
  have hi : IntervalIntegrable (fun s => ‖g s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint.mono_set (Icc_subset_Icc ha hb))
  have h1 : (∫ s in a..b, ‖g s‖) ≤ T * K :=
    (intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hpt).trans
      (by rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hK)
  have h2 : Real.exp (∫ _ in a..b, L) ≤ Real.exp (T * L) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (ha.trans (hab.trans hb)) hK)

private lemma sensitivity_smfeAdjoint_bounds {prm : ModelParams}
    (hMinor : IsShortMinorHorizon prm) (hAdj : IsShortAdjointHorizon prm)
    {θ₁ θ₂ : ContPolicy prm.T} (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    let pPol₁ := θ₁.toPrincipalPolicy prm.hT.le; let pPol₂ := θ₂.toPrincipalPolicy prm.hT.le
    let p₁ := minorEquilP prm pPol₁; let p₂ := minorEquilP prm pPol₂
    let u₁ := minorEquilU prm pPol₁; let u₂ := minorEquilU prm pPol₂
    let χ₁ := budgetAdjoint prm pPol₁ p₁; let χ₂ := budgetAdjoint prm pPol₂ p₂
    dist (smfePhiMap prm pPol₁ p₁ u₁ χ₁) (smfePhiMap prm pPol₂ p₂ u₂ χ₂) ≤
        phiLipThetaConst prm * dist θ₁ θ₂ ∧
      dist (smfePsiMap prm pPol₁ p₁ u₁ χ₁) (smfePsiMap prm pPol₂ p₂ u₂ χ₂) ≤
        psiLipThetaConst prm * dist θ₁ θ₂ := by
  intro pPol₁ pPol₂ p₁ p₂ u₁ u₂ χ₁ χ₂
  have ha₁ := ContPolicy.isAdmissiblePolicy hθ₁; have ha₂ := ContPolicy.isAdmissiblePolicy hθ₂
  have hIn₁ := isAdjointInput_minorEquil ha₁; have hIn₂ := isAdjointInput_minorEquil ha₂
  let φ₁ := smfePhi prm pPol₁ p₁ u₁ χ₁; let φ₂ := smfePhi prm pPol₂ p₂ u₂ χ₂
  let ψ₁ := smfePsi prm pPol₁ p₁ u₁ χ₁; let ψ₂ := smfePsi prm pPol₂ p₂ u₂ χ₂
  let φM₁ := smfePhiMap prm pPol₁ p₁ u₁ χ₁; let φM₂ := smfePhiMap prm pPol₂ p₂ u₂ χ₂
  let ψM₁ := smfePsiMap prm pPol₁ p₁ u₁ χ₁; let ψM₂ := smfePsiMap prm pPol₂ p₂ u₂ χ₂
  let d := dist θ₁ θ₂; let Δφ := dist φM₁ φM₂; let Δψ := dist ψM₁ ψM₂
  have hp_lip := dist_minorEquilPMap_le hMinor hθ₁ hθ₂
  have hu_lip := dist_minorEquilUMap_le hMinor hθ₁ hθ₂
  have hχ_lip := abs_budgetAdjoint_equil_sub_le hMinor hθ₁ hθ₂
  have hp_sub : ∀ s ∈ Icc 0 prm.T, ‖p₁ s - p₂ s‖ ≤ minorLipPConst prm * d := fun s hs => by
    change ‖minorEquilP prm pPol₁ s - minorEquilP prm pPol₂ s‖ ≤ _
    rw [minorEquilP_eqOn_minorEquilPMap prm pPol₁ hs, minorEquilP_eqOn_minorEquilPMap prm pPol₂ hs,
      ← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist _).trans hp_lip
  have hu_sub : ∀ s ∈ Icc 0 prm.T, ‖u₁ s - u₂ s‖ ≤ minorLipUConst prm * d := fun s hs => by
    change ‖minorEquilUMap prm pPol₁ ⟨s, hs⟩ - minorEquilUMap prm pPol₂ ⟨s, hs⟩‖ ≤ _
    rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist _).trans hu_lip
  have hΔφ_le : Δφ ≤ prm.T * Real.exp (prm.T * phiLipBound prm) *
      (phiPsiCouplingBound prm * Δψ + phiInputLipConst prm * d) := by
    have hf₁ := isCaratheodoryLipschitzOn_clampedPhiDrift hIn₁ ψM₁ χ₁
    have hf₂ := isCaratheodoryLipschitzOn_clampedPhiDrift hIn₂ ψM₂ χ₂
    have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁
      (continuousOn_smfePhi prm pPol₁ p₁ u₁ χ₁) (continuousOn_smfePhi prm pPol₂ p₂ u₂ χ₂)
      (hf₂.integrableOn_comp (continuousOn_smfePhi prm pPol₂ p₂ u₂ χ₂))
      (fun r hr => by
        rw [smfePhi_terminal hIn₁ χ₁]; exact smfePhi_eq_sub_intervalIntegral hIn₁ χ₁ hr)
      (fun r hr => by
        rw [smfePhi_terminal hIn₂ χ₂]; exact smfePhi_eq_sub_intervalIntegral hIn₂ χ₂ hr)
    let Kφ : ℝ := phiPsiCouplingBound prm * Δψ + phiInputLipConst prm * d
    have hKφ0 : 0 ≤ Kφ := add_nonneg (mul_nonneg (phiPsiCouplingBound_nonneg prm) dist_nonneg)
      (mul_nonneg (phiInputLipConst_nonneg hMinor) dist_nonneg)
    refine (ContinuousMap.dist_le (by have := prm.hT.le; positivity)).mpr fun t => ?_
    have hpt : ∀ s ∈ Icc t.1 prm.T, ‖clampedPhiDrift prm pPol₁ p₁ u₁ (IccExtend prm.hT.le ψM₁)
        χ₁ s (φ₂ s) - clampedPhiDrift prm pPol₂ p₂ u₂ (IccExtend prm.hT.le ψM₂) χ₂ s (φ₂ s)‖ ≤
        Kφ := fun s hs => by
      have hs0 : s ∈ Icc 0 prm.T := ⟨t.2.1.trans hs.1, hs.2⟩
      rw [← smfePsi_def prm pPol₁ p₁ u₁ χ₁, ← smfePsi_def prm pPol₂ p₂ u₂ χ₂,
        clampedPhiDrift_eq_phiAdjointDrift hs0 ha₁ (minorEquilP_mem_simplex prm pPol₁ hs0)
          (minorEquilU_mem_barU ha₁ hs0),
        clampedPhiDrift_eq_phiAdjointDrift hs0 ha₂ (minorEquilP_mem_simplex prm pPol₂ hs0)
          (minorEquilU_mem_barU ha₂ hs0)]
      have hψs : ‖ψ₁ s - ψ₂ s‖ ≤ Δψ := by
        dsimp only [ψ₁, ψ₂, Δψ]; rw [smfePsi_def, smfePsi_def,
          IccExtend_of_mem prm.hT.le _ hs0, IccExtend_of_mem prm.hT.le _ hs0, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      have h1 := (norm_phiAdjointDrift_sub_psi_le (φ := φ₂ s) (ψ₁ := ψ₁ s) (ψ₂ := ψ₂ s)
        (χ := χ₁) (lS := pPol₁.lS s) (lI := pPol₁.lI s) (lR := pPol₁.lR s) (v := pPol₁.v s)
        (minorEquilP_mem_simplex prm pPol₁ hs0) (minorEquilU_mem_barU ha₁ hs0)
        (ha₁.2.2.2.2 s hs0).1 (ha₁.2.2.2.2 s hs0).2.1).trans
        (mul_le_mul_of_nonneg_left hψs (phiPsiCouplingBound_nonneg prm))
      have h2 := norm_phiAdjointDrift_input_sub_le (d := d) dist_nonneg
        (minorEquilP_mem_simplex prm pPol₁ hs0) (minorEquilP_mem_simplex prm pPol₂ hs0)
        (minorEquilU_mem_barU ha₁ hs0) (minorEquilU_mem_barU ha₂ hs0)
        (norm_smfePhi_minorEquil_le ha₂ hAdj hs0) (norm_smfePsi_minorEquil_le ha₂ hAdj hs0)
        (abs_budgetAdjoint_minorEquil_le ha₂) (ha₁.2.2.2.2 s hs0).1
        (ha₁.2.2.2.2 s hs0).2.1 (ha₂.2.2.2.2 s hs0).2.1 (ha₁.2.2.2.2 s hs0).2.2.1
        (ha₁.2.2.2.2 s hs0).2.2.2 (hp_sub s hs0) (hu_sub s hs0) hχ_lip
        (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 0)
        (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 1)
        (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 2)
        (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 3)
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
    have hsub_int : IntegrableOn (fun s => ‖clampedPhiDrift prm pPol₁ p₁ u₁
        (IccExtend prm.hT.le ψM₁) χ₁ s (φ₂ s) - clampedPhiDrift prm pPol₂ p₂ u₂
        (IccExtend prm.hT.le ψM₂) χ₂ s (φ₂ s)‖) (Icc 0 prm.T) :=
      ((hf₁.integrableOn_comp (continuousOn_smfePhi prm pPol₂ p₂ u₂ χ₂)).sub
        (hf₂.integrableOn_comp (continuousOn_smfePhi prm pPol₂ p₂ u₂ χ₂))).norm
    have hb := hbound t.1 t.2
    rw [smfePhi_terminal hIn₁ χ₁, smfePhi_terminal hIn₂ χ₂, sub_self, norm_zero, zero_add] at hb
    rw [dist_eq_norm, ← IccExtend_of_mem prm.hT.le φM₁ t.2,
      ← IccExtend_of_mem prm.hT.le φM₂ t.2, ← smfePhi_def, ← smfePhi_def]
    exact (hb.trans (intervalIntegral_norm_exp_le_of_le t.2.1 t.2.2 le_rfl (phiLipBound_nonneg prm)
      hKφ0 hsub_int hpt)).trans_eq (by ring)
  have hΔψ_le : Δψ ≤ prm.T * Real.exp (prm.T * psiLipBound prm) *
      (psiPhiCouplingBound prm * Δφ + psiInputLipConst prm * d) := by
    have hf₁ := isCaratheodoryLipschitzOn_clampedPsiDrift hIn₁ φM₁
    have hf₂ := isCaratheodoryLipschitzOn_clampedPsiDrift hIn₂ φM₂
    have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁
      (continuousOn_smfePsi prm pPol₁ p₁ u₁ χ₁) (continuousOn_smfePsi prm pPol₂ p₂ u₂ χ₂)
      (hf₂.integrableOn_comp (continuousOn_smfePsi prm pPol₂ p₂ u₂ χ₂))
      (fun r hr => by
        rw [smfePsi_initial hIn₁ hAdj χ₁]; exact smfePsi_eq_add_intervalIntegral hIn₁ hAdj χ₁ hr)
      (fun r hr => by
        rw [smfePsi_initial hIn₂ hAdj χ₂]; exact smfePsi_eq_add_intervalIntegral hIn₂ hAdj χ₂ hr)
    let Kψ : ℝ := psiPhiCouplingBound prm * Δφ + psiInputLipConst prm * d
    have hKψ0 : 0 ≤ Kψ := add_nonneg (mul_nonneg (psiPhiCouplingBound_nonneg prm) dist_nonneg)
      (mul_nonneg (psiInputLipConst_nonneg hMinor) dist_nonneg)
    refine (ContinuousMap.dist_le (by have := prm.hT.le; positivity)).mpr fun t => ?_
    have hpt : ∀ s ∈ Icc 0 t.1, ‖clampedPsiDrift prm pPol₁ p₁ u₁ (IccExtend prm.hT.le φM₁) s
        (ψ₂ s) - clampedPsiDrift prm pPol₂ p₂ u₂ (IccExtend prm.hT.le φM₂) s (ψ₂ s)‖ ≤ Kψ :=
      fun s hs => by
      have hs0 : s ∈ Icc 0 prm.T := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [← smfePhi_def prm pPol₁ p₁ u₁ χ₁, ← smfePhi_def prm pPol₂ p₂ u₂ χ₂,
        clampedPsiDrift_eq_psiAdjointDrift hs0 ha₁ (minorEquilP_mem_simplex prm pPol₁ hs0)
          (minorEquilU_mem_barU ha₁ hs0),
        clampedPsiDrift_eq_psiAdjointDrift hs0 ha₂ (minorEquilP_mem_simplex prm pPol₂ hs0)
          (minorEquilU_mem_barU ha₂ hs0)]
      have hφs : ‖φ₁ s - φ₂ s‖ ≤ Δφ := by
        dsimp only [φ₁, φ₂, Δφ]; rw [smfePhi_def, smfePhi_def,
          IccExtend_of_mem prm.hT.le _ hs0, IccExtend_of_mem prm.hT.le _ hs0, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      have h1 := (norm_psiAdjointDrift_sub_phi_le (u := u₁ s) (φ₁ := φ₁ s) (φ₂ := φ₂ s)
        (ψ := ψ₂ s) (lS := pPol₁.lS s) (lI := pPol₁.lI s) (v := pPol₁.v s)
        (minorEquilP_mem_simplex prm pPol₁ hs0) (ha₁.2.2.2.2 s hs0).2.1).trans
        (mul_le_mul_of_nonneg_left hφs (psiPhiCouplingBound_nonneg prm))
      have h2 := norm_psiAdjointDrift_input_sub_le (d := d) dist_nonneg
        (minorEquilP_mem_simplex prm pPol₁ hs0) (minorEquilP_mem_simplex prm pPol₂ hs0)
        (minorEquilU_mem_barU ha₂ hs0)
        (norm_smfePhi_minorEquil_le ha₂ hAdj hs0) (norm_smfePsi_minorEquil_le ha₂ hAdj hs0)
        (ha₁.2.2.2.2 s hs0).1 (ha₁.2.2.2.2 s hs0).2.1 (ha₂.2.2.2.2 s hs0).2.1
        (hp_sub s hs0) (hu_sub s hs0) (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 0)
        (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 1)
        (contPolicy_coord_sub_le' prm.hT.le θ₁ θ₂ hs0 3)
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
    have hsub_int : IntegrableOn (fun s => ‖clampedPsiDrift prm pPol₁ p₁ u₁
        (IccExtend prm.hT.le φM₁) s (ψ₂ s) - clampedPsiDrift prm pPol₂ p₂ u₂
        (IccExtend prm.hT.le φM₂) s (ψ₂ s)‖) (Icc 0 prm.T) :=
      ((hf₁.integrableOn_comp (continuousOn_smfePsi prm pPol₂ p₂ u₂ χ₂)).sub
        (hf₂.integrableOn_comp (continuousOn_smfePsi prm pPol₂ p₂ u₂ χ₂))).norm
    have hb := hbound t.1 t.2
    rw [smfePsi_initial hIn₁ hAdj χ₁, smfePsi_initial hIn₂ hAdj χ₂, sub_self, norm_zero, zero_add]
      at hb
    rw [dist_eq_norm, ← IccExtend_of_mem prm.hT.le ψM₁ t.2,
      ← IccExtend_of_mem prm.hT.le ψM₂ t.2, ← smfePsi_def, ← smfePsi_def]
    exact (hb.trans (intervalIntegral_norm_exp_le_of_le le_rfl t.2.1 t.2.2 (psiLipBound_nonneg prm)
      hKψ0 hsub_int hpt)).trans_eq (by ring)
  have hcomb : Δφ ≤ adjointContractionFactor prm * Δφ +
      prm.T * Real.exp (prm.T * phiLipBound prm) * (phiInputLipConst prm +
        prm.T * phiPsiCouplingBound prm * Real.exp (prm.T * psiLipBound prm) *
          psiInputLipConst prm) * d := by
    have hcoeff : 0 ≤ prm.T * Real.exp (prm.T * phiLipBound prm) * phiPsiCouplingBound prm := by
      have := prm.hT.le; have := phiPsiCouplingBound_nonneg prm; positivity
    have hsub := mul_le_mul_of_nonneg_left hΔψ_le hcoeff
    have hexp : Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) =
        Real.exp (prm.T * phiLipBound prm) * Real.exp (prm.T * psiLipBound prm) := by
      rw [show prm.T * (phiLipBound prm + psiLipBound prm) =
        prm.T * phiLipBound prm + prm.T * psiLipBound prm by ring, Real.exp_add]
    rw [adjointContractionFactor_def, hexp]; linarith
  have hadj : adjointContractionFactor prm * Δφ ≤ (1 / 2) * Δφ :=
    mul_le_mul_of_nonneg_right ((isShortAdjointHorizon_iff prm).mp hAdj) dist_nonneg
  have hφ_lip : Δφ ≤ phiLipThetaConst prm * d := by rw [phiLipThetaConst_def]; linarith
  have hψ_lip : Δψ ≤ psiLipThetaConst prm * d := by
    have hcoeff : 0 ≤ prm.T * Real.exp (prm.T * psiLipBound prm) :=
      mul_nonneg prm.hT.le (Real.exp_pos _).le
    have htot := hΔψ_le.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hφ_lip (psiPhiCouplingBound_nonneg prm)) le_rfl)
      hcoeff)
    rw [psiLipThetaConst_def]; linarith
  exact ⟨hφ_lip, hψ_lip⟩

/-- **Appendix A Step 3 (`h_3`) `O(T)` sensitivity estimate for `smfePhiMap`**. -/
theorem dist_smfePhiMap_le {prm : ModelParams} (hMinor : IsShortMinorHorizon prm)
    (hAdj : IsShortAdjointHorizon prm) {θ₁ θ₂ : ContPolicy prm.T}
    (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    let pPol₁ := θ₁.toPrincipalPolicy prm.hT.le; let pPol₂ := θ₂.toPrincipalPolicy prm.hT.le
    let p₁ := minorEquilP prm pPol₁; let p₂ := minorEquilP prm pPol₂
    let u₁ := minorEquilU prm pPol₁; let u₂ := minorEquilU prm pPol₂
    dist (smfePhiMap prm pPol₁ p₁ u₁ (budgetAdjoint prm pPol₁ p₁))
        (smfePhiMap prm pPol₂ p₂ u₂ (budgetAdjoint prm pPol₂ p₂)) ≤
      phiLipThetaConst prm * dist θ₁ θ₂ :=
  (sensitivity_smfeAdjoint_bounds hMinor hAdj hθ₁ hθ₂).1

/-- **Appendix A Step 3 (`h_3`) `O(T)` sensitivity estimate for `smfePsiMap`**. -/
theorem dist_smfePsiMap_le {prm : ModelParams} (hMinor : IsShortMinorHorizon prm)
    (hAdj : IsShortAdjointHorizon prm) {θ₁ θ₂ : ContPolicy prm.T}
    (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    let pPol₁ := θ₁.toPrincipalPolicy prm.hT.le; let pPol₂ := θ₂.toPrincipalPolicy prm.hT.le
    let p₁ := minorEquilP prm pPol₁; let p₂ := minorEquilP prm pPol₂
    let u₁ := minorEquilU prm pPol₁; let u₂ := minorEquilU prm pPol₂
    dist (smfePsiMap prm pPol₁ p₁ u₁ (budgetAdjoint prm pPol₁ p₁))
        (smfePsiMap prm pPol₂ p₂ u₂ (budgetAdjoint prm pPol₂ p₂)) ≤
      psiLipThetaConst prm * dist θ₁ θ₂ :=
  (sensitivity_smfeAdjoint_bounds hMinor hAdj hθ₁ hθ₂).2

end SensitivitySteps2And3

/-! ### 4. Full Fixed-Point Operator `f = h_4 ∘ h_3 ∘ h_2 ∘ h_1` and Short-Horizon Contraction -/

section FixedPointOperator

/-- Full SMFE fixed-point operator `f = h_4 ∘ h_3 ∘ h_2 ∘ h_1` on `ContPolicy prm.T`. -/
noncomputable def smfeFixedPointMap (prm : ModelParams) (θ : ContPolicy prm.T) :
    ContPolicy prm.T := by
  classical
  exact if h : IsShortMinorHorizon prm ∧ IsShortConvexHorizon prm ∧ θ ∈ contPolicyBox prm then
    let pPol := θ.toPrincipalPolicy prm.hT.le; let ha := ContPolicy.isAdmissiblePolicy h.2.2
    let p := minorEquilP prm pPol; let u := minorEquilU prm pPol; let χ := budgetAdjoint prm pPol p
    hamiltonianBoxContPolicy h.2.1 (continuousOn_minorEquilP prm pPol)
      (continuousOn_minorEquilU prm pPol) (continuousOn_smfePhi prm pPol p u χ)
      (continuousOn_smfePsi prm pPol p u χ) (fun _ hs => minorEquilP_mem_simplex prm pPol hs)
      (fun _ hs e => minorEquilU_mem_barU ha hs e)
      (fun _ hs => norm_smfePhi_minorEquil_le ha h.2.1.to_isShortAdjointHorizon hs)
      (fun _ hs => norm_smfePsi_minorEquil_le ha h.2.1.to_isShortAdjointHorizon hs)
      (abs_budgetAdjoint_minorEquil_le ha)
  else 0

/-- Definitional expansion of `smfeFixedPointMap`. -/
theorem smfeFixedPointMap_def (prm : ModelParams) (θ : ContPolicy prm.T) :
    smfeFixedPointMap prm θ = by
      classical
      exact if h : IsShortMinorHorizon prm ∧ IsShortConvexHorizon prm ∧ θ ∈ contPolicyBox prm then
        let pPol := θ.toPrincipalPolicy prm.hT.le; let ha := ContPolicy.isAdmissiblePolicy h.2.2
        let p := minorEquilP prm pPol; let u := minorEquilU prm pPol
        let χ := budgetAdjoint prm pPol p
        hamiltonianBoxContPolicy h.2.1 (continuousOn_minorEquilP prm pPol)
          (continuousOn_minorEquilU prm pPol) (continuousOn_smfePhi prm pPol p u χ)
          (continuousOn_smfePsi prm pPol p u χ) (fun _ hs => minorEquilP_mem_simplex prm pPol hs)
          (fun _ hs e => minorEquilU_mem_barU ha hs e)
          (fun _ hs => norm_smfePhi_minorEquil_le ha h.2.1.to_isShortAdjointHorizon hs)
          (fun _ hs => norm_smfePsi_minorEquil_le ha h.2.1.to_isShortAdjointHorizon hs)
          (abs_budgetAdjoint_minorEquil_le ha)
      else 0 := rfl

/-- `smfeFixedPointMap prm` preserves `contPolicyBox prm`. -/
theorem smfeFixedPointMap_mem_contPolicyBox (prm : ModelParams) :
    MapsTo (smfeFixedPointMap prm) (contPolicyBox prm) (contPolicyBox prm) := by
  classical
  intro θ _; rw [smfeFixedPointMap_def]; split_ifs with h
  · exact hamiltonianBoxContPolicy_mem _ _ _ _ _ _ _ _ _ _
  · exact zero_mem_contPolicyBox prm

/-- Identification of `smfeFixedPointMap` with `hamiltonianBoxContPolicy` on `contPolicyBox prm`. -/
theorem smfeFixedPointMap_eq_hamiltonianBoxContPolicy {prm : ModelParams}
    (hMinor : IsShortMinorHorizon prm) (hConv : IsShortConvexHorizon prm)
    {θ : ContPolicy prm.T} (hθ : θ ∈ contPolicyBox prm)
    {hp_cont hu_cont hphi_cont hpsi_cont hp hu hphi hpsi hchi} :
    smfeFixedPointMap prm θ =
      hamiltonianBoxContPolicy (prm := prm) hConv
        (p := minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))
        (u := minorEquilU prm (θ.toPrincipalPolicy prm.hT.le))
        (phi := smfePhi prm (θ.toPrincipalPolicy prm.hT.le)
          (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))
          (minorEquilU prm (θ.toPrincipalPolicy prm.hT.le))
          (budgetAdjoint prm (θ.toPrincipalPolicy prm.hT.le)
            (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))))
        (psi := smfePsi prm (θ.toPrincipalPolicy prm.hT.le)
          (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))
          (minorEquilU prm (θ.toPrincipalPolicy prm.hT.le))
          (budgetAdjoint prm (θ.toPrincipalPolicy prm.hT.le)
            (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le))))
        (chi := budgetAdjoint prm (θ.toPrincipalPolicy prm.hT.le)
          (minorEquilP prm (θ.toPrincipalPolicy prm.hT.le)))
        hp_cont hu_cont hphi_cont hpsi_cont hp hu hphi hpsi hchi := by
  classical
  rw [smfeFixedPointMap_def, dite_eq_left ⟨hMinor, hConv, hθ⟩]

/-- Pointwise evaluation of `smfeFixedPointMap prm θ` at `t : Icc 0 prm.T`. -/
theorem smfeFixedPointMap_apply {prm : ModelParams} (hMinor : IsShortMinorHorizon prm)
    (hConv : IsShortConvexHorizon prm) {θ : ContPolicy prm.T} (hθ : θ ∈ contPolicyBox prm)
    (t : Icc (0 : ℝ) prm.T) :
    let pPol := θ.toPrincipalPolicy prm.hT.le
    let p := minorEquilP prm pPol; let u := minorEquilU prm pPol; let χ := budgetAdjoint prm pPol p
    smfeFixedPointMap prm θ t = hamiltonianBoxPolicyVec prm (p t.1) (u t.1)
      (smfePhi prm pPol p u χ t.1) (smfePsi prm pPol p u χ t.1) χ := by
  classical
  rw [smfeFixedPointMap_def, dite_eq_left ⟨hMinor, hConv, hθ⟩]; rfl

/-- Explicit `O(T)` contraction factor of `smfeFixedPointMap prm` on `contPolicyBox prm`. -/
noncomputable def smfeContractFactor (prm : ModelParams) : ℝ :=
  h4LipConst prm * (minorLipPConst prm + minorLipUConst prm + phiLipThetaConst prm +
    psiLipThetaConst prm + chiLipThetaConst prm)

/-- Definitional expansion of `smfeContractFactor`. -/
theorem smfeContractFactor_def (prm : ModelParams) : smfeContractFactor prm =
    h4LipConst prm * (minorLipPConst prm + minorLipUConst prm + phiLipThetaConst prm +
      psiLipThetaConst prm + chiLipThetaConst prm) := rfl

/-- Nonnegativity of `smfeContractFactor` under `IsShortMinorHorizon prm`. -/
theorem smfeContractFactor_nonneg {prm : ModelParams} (hMinor : IsShortMinorHorizon prm) :
    0 ≤ smfeContractFactor prm := by
  rw [smfeContractFactor_def]
  have := (h4LipConst_pos prm).le; have := minorLipPConst_nonneg hMinor
  have := minorLipUConst_nonneg hMinor; have := phiLipThetaConst_nonneg hMinor
  have := psiLipThetaConst_nonneg hMinor; have := chiLipThetaConst_nonneg hMinor; positivity

/-- Short-horizon condition ensuring minor contraction, Hamiltonian convexity/adjoint contraction,
and strict contraction `smfeContractFactor prm < 1` of the full FBODE operator `smfeFixedPointMap`.
-/
def IsShortWellPosedHorizon (prm : ModelParams) : Prop :=
  IsShortMinorHorizon prm ∧ IsShortConvexHorizon prm ∧ smfeContractFactor prm < 1

/-- Definitional expansion of `IsShortWellPosedHorizon`. -/
theorem isShortWellPosedHorizon_def (prm : ModelParams) : IsShortWellPosedHorizon prm =
    (IsShortMinorHorizon prm ∧ IsShortConvexHorizon prm ∧ smfeContractFactor prm < 1) := rfl

/-- Equivalence characterization of `IsShortWellPosedHorizon`. -/
@[simp, grind =] theorem isShortWellPosedHorizon_iff (prm : ModelParams) :
    IsShortWellPosedHorizon prm ↔
      IsShortMinorHorizon prm ∧ IsShortConvexHorizon prm ∧ smfeContractFactor prm < 1 := Iff.rfl

/-- Extract `IsShortMinorHorizon` from `IsShortWellPosedHorizon`. -/
theorem IsShortWellPosedHorizon.to_isShortMinorHorizon {prm : ModelParams}
    (h : IsShortWellPosedHorizon prm) : IsShortMinorHorizon prm := h.1

/-- Extract `IsShortConvexHorizon` from `IsShortWellPosedHorizon`. -/
theorem IsShortWellPosedHorizon.to_isShortConvexHorizon {prm : ModelParams}
    (h : IsShortWellPosedHorizon prm) : IsShortConvexHorizon prm := h.2.1

/-- **Full fixed-point Lipschitz estimate** for `smfeFixedPointMap` on `contPolicyBox prm`
(`dist (f θ₁) (f θ₂) ≤ smfeContractFactor prm * dist θ₁ θ₂`). -/
theorem dist_smfeFixedPointMap_le {prm : ModelParams} (hMinor : IsShortMinorHorizon prm)
    (hConv : IsShortConvexHorizon prm) {θ₁ θ₂ : ContPolicy prm.T}
    (hθ₁ : θ₁ ∈ contPolicyBox prm) (hθ₂ : θ₂ ∈ contPolicyBox prm) :
    dist (smfeFixedPointMap prm θ₁) (smfeFixedPointMap prm θ₂) ≤
      smfeContractFactor prm * dist θ₁ θ₂ := by
  have ha₁ := ContPolicy.isAdmissiblePolicy hθ₁; have ha₂ := ContPolicy.isAdmissiblePolicy hθ₂
  have hAdj := hConv.to_isShortAdjointHorizon
  let pPol₁ := θ₁.toPrincipalPolicy prm.hT.le; let pPol₂ := θ₂.toPrincipalPolicy prm.hT.le
  let p₁ := minorEquilP prm pPol₁; let p₂ := minorEquilP prm pPol₂
  let u₁ := minorEquilU prm pPol₁; let u₂ := minorEquilU prm pPol₂
  let χ₁ := budgetAdjoint prm pPol₁ p₁; let χ₂ := budgetAdjoint prm pPol₂ p₂
  let φ₁ := smfePhi prm pPol₁ p₁ u₁ χ₁; let φ₂ := smfePhi prm pPol₂ p₂ u₂ χ₂
  let ψ₁ := smfePsi prm pPol₁ p₁ u₁ χ₁; let ψ₂ := smfePsi prm pPol₂ p₂ u₂ χ₂
  have hp_lip := dist_minorEquilPMap_le hMinor hθ₁ hθ₂
  have hu_lip := dist_minorEquilUMap_le hMinor hθ₁ hθ₂
  have hφ_lip := dist_smfePhiMap_le hMinor hAdj hθ₁ hθ₂
  have hψ_lip := dist_smfePsiMap_le hMinor hAdj hθ₁ hθ₂
  have hχ_lip := abs_budgetAdjoint_equil_sub_le hMinor hθ₁ hθ₂
  refine (ContinuousMap.dist_le (mul_nonneg (smfeContractFactor_nonneg hMinor)
    dist_nonneg)).mpr fun t => ?_
  rw [smfeFixedPointMap_apply hMinor hConv hθ₁ t, smfeFixedPointMap_apply hMinor hConv hθ₂ t,
    dist_eq_norm]
  have hstep := norm_hamiltonianBoxPolicyVec_sub_le hConv
    (minorEquilP_mem_simplex prm pPol₁ t.2) (minorEquilP_mem_simplex prm pPol₂ t.2)
    (minorEquilU_mem_barU ha₁ t.2) (minorEquilU_mem_barU ha₂ t.2)
    (norm_smfePhi_minorEquil_le ha₁ hAdj t.2) (norm_smfePhi_minorEquil_le ha₂ hAdj t.2)
    (norm_smfePsi_minorEquil_le ha₁ hAdj t.2) (norm_smfePsi_minorEquil_le ha₂ hAdj t.2)
    (abs_budgetAdjoint_minorEquil_le ha₂) (chi₁ := χ₁)
  have hp_t : ‖p₁ t.1 - p₂ t.1‖ ≤ minorLipPConst prm * dist θ₁ θ₂ := by
    dsimp only [p₁, p₂]; rw [minorEquilP_eqOn_minorEquilPMap prm pPol₁ t.2,
      minorEquilP_eqOn_minorEquilPMap prm pPol₂ t.2, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist _).trans hp_lip
  have hu_t : ‖u₁ t.1 - u₂ t.1‖ ≤ minorLipUConst prm * dist θ₁ θ₂ := by
    dsimp only [u₁, u₂]; change ‖minorEquilUMap prm pPol₁ t - minorEquilUMap prm pPol₂ t‖ ≤ _
    rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist _).trans hu_lip
  have hφ_t : ‖φ₁ t.1 - φ₂ t.1‖ ≤ phiLipThetaConst prm * dist θ₁ θ₂ := by
    dsimp only [φ₁, φ₂]; rw [smfePhi_def, smfePhi_def, IccExtend_of_mem prm.hT.le _ t.2,
      IccExtend_of_mem prm.hT.le _ t.2, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist _).trans hφ_lip
  have hψ_t : ‖ψ₁ t.1 - ψ₂ t.1‖ ≤ psiLipThetaConst prm * dist θ₁ θ₂ := by
    dsimp only [ψ₁, ψ₂]; rw [smfePsi_def, smfePsi_def, IccExtend_of_mem prm.hT.le _ t.2,
      IccExtend_of_mem prm.hT.le _ t.2, ← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist _).trans hψ_lip
  have hsum : ‖p₁ t.1 - p₂ t.1‖ + ‖u₁ t.1 - u₂ t.1‖ + ‖φ₁ t.1 - φ₂ t.1‖ +
      ‖ψ₁ t.1 - ψ₂ t.1‖ + |χ₁ - χ₂| ≤
      (minorLipPConst prm + minorLipUConst prm + phiLipThetaConst prm + psiLipThetaConst prm +
        chiLipThetaConst prm) * dist θ₁ θ₂ := by linarith
  refine hstep.trans ((mul_le_mul_of_nonneg_left hsum (h4LipConst_pos prm).le).trans_eq ?_)
  rw [smfeContractFactor_def]; ring

private lemma exists_minorContractFactor_le_half (prm₀ : ModelParams) :
    ∃ T_min > 0, ∀ {T : ℝ} (hT : 0 < T), T < T_min →
      minorContractFactor { prm₀ with T := T, hT := hT } ≤ 1 / 2 := by
  let L := minorOdeLip prm₀
  let C := 1 + prm₀.beta * prm₀.cI / 2 + 3 * prm₀.beta ^ 2 * prm₀.cI
  let M := 12 * prm₀.beta * C + 1
  have hL := minorOdeLip_nonneg prm₀; have hb0 := prm₀.hbeta.le; have hc0 := prm₀.hcI.le
  have hC : 1 ≤ C := by
    dsimp only [C]; linarith [mul_nonneg hb0 hc0, mul_nonneg (sq_nonneg prm₀.beta) hc0]
  have hM : 1 < M := by dsimp only [M]; nlinarith [prm₀.hbeta]
  refine ⟨min (1 / (L + 1)) (1 / M), lt_min (div_pos one_pos (by linarith))
    (div_pos one_pos (by linarith)), fun {T} hT hT_lt => ?_⟩
  let prm : ModelParams := { prm₀ with T := T, hT := hT }
  have hT_le_L := (lt_min_iff.mp hT_lt).1.le; have hT_le_M := (lt_min_iff.mp hT_lt).2.le
  have hT_le1 : T ≤ 1 := hT_le_M.trans (div_le_self zero_le_one hM.le)
  have hLT : minorOdeLip prm * prm.T ≤ 1 := by
    change L * T ≤ 1
    exact ((mul_le_mul_of_nonneg_right (by linarith) hT.le).trans
      (mul_le_mul_of_nonneg_left hT_le_L (by linarith))).trans_eq (mul_one_div_cancel (by linarith))
  have hE : Real.exp (minorOdeLip prm * prm.T) < 3 :=
    (Real.exp_le_exp.mpr hLT).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hT2 : T ^ 2 ≤ 1 := by nlinarith [hT.le, hT_le1]
  have hinner : 1 + prm.beta * prm.cI * prm.T / 2 +
      prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T) ≤ C := by
    have h1 : prm₀.beta * prm₀.cI * T / 2 ≤ prm₀.beta * prm₀.cI / 2 := by
      nlinarith [mul_nonneg hb0 hc0]
    have h2 : prm₀.beta ^ 2 * prm₀.cI * T ^ 2 * Real.exp (minorOdeLip prm * prm.T) ≤
        3 * prm₀.beta ^ 2 * prm₀.cI := by
      have hbc := mul_nonneg (sq_nonneg prm₀.beta) hc0
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hT2 hbc) hE.le (Real.exp_pos _).le
        (mul_nonneg hbc zero_le_one)]
    dsimp only [prm, C]; linarith
  have hMT : 12 * prm₀.beta * T * C ≤ 1 := by
    have hM0 : 0 < M := by linarith
    have h12 : 0 ≤ 12 * prm₀.beta * C := by positivity
    calc 12 * prm₀.beta * T * C ≤ (12 * prm₀.beta * C) * (1 / M) := by
          rw [mul_assoc (12 * prm₀.beta) T C, mul_comm T C, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hT_le_M h12
      _ ≤ M * (1 / M) := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (by positivity)
      _ = 1 := mul_one_div_cancel hM0.ne'
  rw [minorContractFactor_def]
  have h1m : 0 ≤ 2 * prm₀.beta * T := mul_nonneg (mul_nonneg zero_le_two hb0) hT.le
  have h2m : 0 ≤ 2 * prm₀.beta * T * 3 := mul_nonneg h1m (by norm_num)
  have hin0 : 0 ≤ 1 + prm.beta * prm.cI * prm.T / 2 +
      prm.beta ^ 2 * prm.cI * prm.T ^ 2 * Real.exp (minorOdeLip prm * prm.T) := by
    have := hT.le; positivity
  calc 2 * prm.beta * prm.T * Real.exp (minorOdeLip prm * prm.T) * _
    _ ≤ 2 * prm₀.beta * T * 3 * C := mul_le_mul (mul_le_mul_of_nonneg_left hE.le h1m) hinner
        hin0 h2m
    _ = (12 * prm₀.beta * T * C) / 2 := by ring
    _ ≤ 1 / 2 := by linarith

private abbrev p1Cap (prm : ModelParams) : ModelParams := { prm with T := 1, hT := zero_lt_one }

private lemma horizon_bounds_mono {prm : ModelParams} (hT1 : prm.T ≤ 1) :
    barU prm ≤ barU (p1Cap prm) ∧ barChi prm ≤ barChi (p1Cap prm) ∧
      phiPsiCouplingBound prm ≤ phiPsiCouplingBound (p1Cap prm) ∧
      phiLipBound prm ≤ phiLipBound (p1Cap prm) ∧ psiLipBound prm ≤ psiLipBound (p1Cap prm) ∧
      barPsi prm ≤ barPsi (p1Cap prm) ∧ barPhi prm ≤ barPhi (p1Cap prm) ∧
      h4LipConst prm ≤ h4LipConst (p1Cap prm) := by
  have hT := prm.hT
  have hU : barU prm ≤ barU (p1Cap prm) := by
    rw [barU_def, barU_def]; exact mul_le_mul_of_nonneg_left hT1 prm.hcI.le
  have hm0 : 0 ≤ prm.mS + prm.mI + prm.mR + prm.mv * prm.V := by
    have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le
    have := prm.hmv.le; have := prm.hV.le; positivity
  have hB : barB prm ≤ barB (p1Cap prm) := by
    have hb0 : prm.b0 = (p1Cap prm).b0 := rfl
    rw [barB_def, barB_def, ← hb0]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hT1 hm0)
  have hChi : barChi prm ≤ barChi (p1Cap prm) := by
    rw [barChi_def, barChi_def]
    exact mul_le_mul_of_nonneg_left hB (mul_nonneg zero_le_two prm.hKb.le)
  have hForce : phiForceBound prm ≤ phiForceBound (p1Cap prm) := by
    rw [phiForceBound_def, phiForceBound_def]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hChi hm0)
  have hK : phiPsiCouplingBound prm ≤ phiPsiCouplingBound (p1Cap prm) := by
    rw [phiPsiCouplingBound_def, phiPsiCouplingBound_def]
    have := prm.hbeta.le; have := (barU_pos prm).le; gcongr
  have hL1 : phiLipBound prm ≤ phiLipBound (p1Cap prm) := by
    rw [phiLipBound_def, phiLipBound_def]; gcongr
  have hL2 : psiLipBound prm ≤ psiLipBound (p1Cap prm) := by
    rw [psiLipBound_def, psiLipBound_def]; gcongr
  have hexp1 : Real.exp (prm.T * phiLipBound prm) ≤ Real.exp (1 * phiLipBound (p1Cap prm)) :=
    Real.exp_le_exp.mpr (mul_le_mul hT1 hL1 (phiLipBound_nonneg prm) zero_le_one)
  have hexp12 : Real.exp (prm.T * (phiLipBound prm + psiLipBound prm)) ≤
      Real.exp (1 * (phiLipBound (p1Cap prm) + psiLipBound (p1Cap prm))) :=
    Real.exp_le_exp.mpr (mul_le_mul hT1 (add_le_add hL1 hL2)
      (add_nonneg (phiLipBound_nonneg prm) (psiLipBound_nonneg prm)) zero_le_one)
  have hT21 : prm.T ^ 2 ≤ 1 := by nlinarith [hT.le]
  have hPsi : barPsi prm ≤ barPsi (p1Cap prm) := by
    rw [barPsi_def, barPsi_def]
    have := (phiForceBound_pos prm).le; have := (phiForceBound_pos (p1Cap prm)).le
    have := psiPhiCouplingBound_nonneg (p1Cap prm)
    have hPeq : psiPhiCouplingBound prm = psiPhiCouplingBound (p1Cap prm) := rfl
    rw [hPeq]
    have h1 : 2 * prm.T ^ 2 * phiForceBound prm * psiPhiCouplingBound (p1Cap prm) ≤
        2 * 1 * phiForceBound (p1Cap prm) * psiPhiCouplingBound (p1Cap prm) := by
      have := hT.le; gcongr
    exact (mul_le_mul h1 hexp12 (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hPhi : barPhi prm ≤ barPhi (p1Cap prm) := by
    rw [barPhi_def, barPhi_def]
    have := (phiForceBound_pos prm).le; have := (phiForceBound_pos (p1Cap prm)).le
    have := phiPsiCouplingBound_nonneg prm; have := phiPsiCouplingBound_nonneg (p1Cap prm)
    have := barPsi_nonneg prm; have := barPsi_nonneg (p1Cap prm)
    have hsum : phiForceBound prm + phiPsiCouplingBound prm * barPsi prm ≤
        phiForceBound (p1Cap prm) + phiPsiCouplingBound (p1Cap prm) * barPsi (p1Cap prm) :=
      add_le_add hForce (mul_le_mul hK hPsi (barPsi_nonneg prm)
        (phiPsiCouplingBound_nonneg (p1Cap prm)))
    exact (mul_le_mul ((mul_le_mul hT1 hsum (by positivity) zero_le_one).trans_eq (one_mul _))
      hexp1 (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have h4 : h4LipConst prm ≤ h4LipConst (p1Cap prm) := by
    rw [h4LipConst_def, h4LipConst_def]
    have hbp := prm.hbeta.le; have hbu := (barU_pos prm).le
    have hbu1 := (barU_pos (p1Cap prm)).le; have := barPhi_nonneg (p1Cap prm)
    have := barPsi_nonneg (p1Cap prm)
    have hQ_le : hQ_lipConst prm ≤ hQ_lipConst (p1Cap prm) := by
      rw [hQ_lipConst_def, hQ_lipConst_def]; have := barPsi_nonneg prm; gcongr
    have hN_le : hN_lipConst prm ≤ hN_lipConst (p1Cap prm) := by
      rw [hN_lipConst_def, hN_lipConst_def]
      have := barPhi_nonneg prm; have := barPsi_nonneg prm; gcongr
    rw [show hessianStrongConvexConst prm = hessianStrongConvexConst (p1Cap prm) from rfl]
    have hmS : (p1Cap prm).mS = prm.mS := rfl; have hmI : (p1Cap prm).mI = prm.mI := rfl
    have hmR : (p1Cap prm).mR = prm.mR := rfl; have hmv : (p1Cap prm).mv = prm.mv := rfl
    have hKR : (p1Cap prm).KR = prm.KR := rfl; have hKv : (p1Cap prm).Kv = prm.Kv := rfl
    rw [hmS, hmI, hmR, hmv, hKR, hKv]
    have ha : 2 * hQ_lipConst prm + hN_lipConst prm + (prm.mS + prm.mI) * (barChi prm + 1) ≤
        2 * hQ_lipConst (p1Cap prm) + hN_lipConst (p1Cap prm) +
          (prm.mS + prm.mI) * (barChi (p1Cap prm) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hChi (add_nonneg prm.hmS.le prm.hmI.le)]
    have hb : prm.mR * (barChi prm + 1) ≤ prm.mR * (barChi (p1Cap prm) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) prm.hmR.le
    have hc : 2 * barPhi prm + 2 * barPsi prm + 2 * barU prm + 2 + prm.mv * (barChi prm + 1) ≤
        2 * barPhi (p1Cap prm) + 2 * barPsi (p1Cap prm) + 2 * barU (p1Cap prm) + 2 +
          prm.mv * (barChi (p1Cap prm) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hChi prm.hmv.le]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right ha
      (hessianStrongConvexConst_pos (p1Cap prm)).le) (div_le_div_of_nonneg_right hb prm.hKR.le))
      (div_le_div_of_nonneg_right hc prm.hKv.le)
  exact ⟨hU, hChi, hK, hL1, hL2, hPsi, hPhi, h4⟩

private noncomputable def wellPosedPcap (prm : ModelParams) : ℝ :=
  let E_m := Real.exp (minorOdeLip (p1Cap prm))
  2 * E_m * (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI +
    2 * prm.beta ^ 2 * E_m * (2 + (1 + prm.beta) * prm.cI))

private noncomputable def wellPosedUcap (prm : ModelParams) : ℝ :=
  Real.exp (minorOdeLip (p1Cap prm)) *
    (2 + (1 + prm.beta) * prm.cI + prm.beta * prm.cI * wellPosedPcap prm)

private noncomputable def wellPosedXcap (prm : ModelParams) : ℝ :=
  2 * prm.Kb * ((prm.mS + prm.mI + prm.mR + prm.mv * prm.V) * wellPosedPcap prm +
    (prm.mS + prm.mI + prm.mR + prm.mv))

private noncomputable def wellPosedIφCap (prm : ModelParams) : ℝ :=
  let p1 := p1Cap prm; let P := wellPosedPcap prm
  let U := wellPosedUcap prm; let X := wellPosedXcap prm
  (2 * prm.beta * barPhi p1 * (2 + prm.beta * barU p1 + (1 + prm.beta * barU p1) * P +
      prm.beta * U) + 2 * barPhi p1 + prm.mS * (barChi p1 + X) +
      prm.mv * (barChi p1 + prm.V * X)) +
    (2 * prm.Kp * P + 2 * barPhi p1 * (prm.beta * (2 + P) +
        prm.beta ^ 2 * (2 * barU p1 * (1 + P) + 2 * U)) +
      barPsi p1 * (prm.beta * (2 * barU p1 + 2 * U) +
        (prm.beta ^ 2 / 2) * (barU p1 ^ 2 * (2 + P) + 4 * barU p1 * U)) +
      prm.mI * (barChi p1 + X)) + prm.mR * (barChi p1 + X)

private noncomputable def wellPosedIψCap (prm : ModelParams) : ℝ :=
  let p1 := p1Cap prm; let P := wellPosedPcap prm; let U := wellPosedUcap prm
  4 * barPhi p1 * (prm.beta ^ 2 / 2) * (2 + 3 * P) +
    2 * barPsi p1 * (prm.beta * (2 + P) +
      (prm.beta ^ 2 / 2) * (barU p1 * (2 + 2 * P) + 2 * U) + 1)

private noncomputable def wellPosedPhiCap (prm : ModelParams) : ℝ :=
  let p1 := p1Cap prm
  2 * Real.exp (phiLipBound p1) * (wellPosedIφCap prm +
    phiPsiCouplingBound p1 * Real.exp (psiLipBound p1) * wellPosedIψCap prm)

private noncomputable def wellPosedPsiCap (prm : ModelParams) : ℝ :=
  let p1 := p1Cap prm
  Real.exp (psiLipBound p1) * (psiPhiCouplingBound p1 * wellPosedPhiCap prm + wellPosedIψCap prm)

private noncomputable def wellPosedTotCap (prm : ModelParams) : ℝ :=
  h4LipConst (p1Cap prm) * (wellPosedPcap prm + wellPosedUcap prm + wellPosedPhiCap prm +
    wellPosedPsiCap prm + wellPosedXcap prm) + 1

private lemma wellPosedCaps_nonneg (prm : ModelParams) :
    0 ≤ wellPosedPcap prm ∧ 0 ≤ wellPosedUcap prm ∧ 0 ≤ wellPosedXcap prm ∧
      0 ≤ wellPosedIφCap prm ∧ 0 ≤ wellPosedIψCap prm ∧ 0 ≤ wellPosedPhiCap prm ∧
      0 < wellPosedTotCap prm := by
  have := prm.hbeta.le; have := prm.hcI.le; have := prm.hKb.le; have := prm.hKp.le
  have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le; have := prm.hmv.le; have := prm.hV.le
  have := barPhi_nonneg (p1Cap prm); have := (barU_pos (p1Cap prm)).le
  have := barPsi_nonneg (p1Cap prm); have := (barChi_pos (p1Cap prm)).le
  have := phiPsiCouplingBound_nonneg (p1Cap prm); have := psiPhiCouplingBound_nonneg (p1Cap prm)
  have := (h4LipConst_pos (p1Cap prm)).le
  have hP : 0 ≤ wellPosedPcap prm := by unfold wellPosedPcap; positivity
  have hU : 0 ≤ wellPosedUcap prm := by unfold wellPosedUcap; positivity
  have hX : 0 ≤ wellPosedXcap prm := by unfold wellPosedXcap; positivity
  have hIφ : 0 ≤ wellPosedIφCap prm := by unfold wellPosedIφCap; positivity
  have hIψ : 0 ≤ wellPosedIψCap prm := by unfold wellPosedIψCap; positivity
  have hΦ : 0 ≤ wellPosedPhiCap prm := by unfold wellPosedPhiCap; positivity
  have hΨ : 0 ≤ wellPosedPsiCap prm := by unfold wellPosedPsiCap; positivity
  have hTot : 0 < wellPosedTotCap prm := by unfold wellPosedTotCap; positivity
  exact ⟨hP, hU, hX, hIφ, hIψ, hΦ, hTot⟩

private lemma smfeContractFactor_le_T_totCap {prm : ModelParams} (hT1 : prm.T ≤ 1)
    (hMin : IsShortMinorHorizon prm) (hHalf : minorContractFactor prm ≤ 1 / 2) :
    smfeContractFactor prm ≤ prm.T * (wellPosedTotCap prm - 1) := by
  have hT := prm.hT
  obtain ⟨hU, hChi, hK, hL1, hL2, hPsi, hPhi, h4⟩ := horizon_bounds_mono hT1
  obtain ⟨hP_nn, hU_nn, hX_nn, hIφ_nn, hIψ_nn, hΦ_nn, -⟩ := wellPosedCaps_nonneg prm
  have hEm : Real.exp (minorOdeLip prm * prm.T) ≤ Real.exp (minorOdeLip (p1Cap prm)) := by
    rw [show minorOdeLip prm = minorOdeLip (p1Cap prm) from rfl, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hT1 (minorOdeLip_nonneg (p1Cap prm))).trans_eq (mul_one _)
  have hb0 := prm.hbeta.le; have hc0 := prm.hcI.le
  have hP_T : minorLipPConst prm ≤ prm.T * wellPosedPcap prm := by
    rw [minorLipPConst_def, wellPosedPcap]
    have := (Real.exp_pos (minorOdeLip prm * prm.T)).le
    have := (Real.exp_pos (minorOdeLip (p1Cap prm))).le; have := hT.le
    have hnum : 2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
          2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
            (2 + (1 + prm.beta) * prm.cI * prm.T) ≤
        2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI +
          2 * prm.beta ^ 2 * Real.exp (minorOdeLip (p1Cap prm)) *
            (2 + (1 + prm.beta) * prm.cI) := by
      have ha : prm.beta ^ 2 * prm.cI * prm.T ≤ prm.beta ^ 2 * prm.cI :=
        (mul_le_mul_of_nonneg_left hT1 (mul_nonneg (sq_nonneg prm.beta) hc0)).trans_eq (mul_one _)
      have hb : 2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
            (2 + (1 + prm.beta) * prm.cI * prm.T) ≤
          2 * prm.beta ^ 2 * 1 * Real.exp (minorOdeLip (p1Cap prm)) *
            (2 + (1 + prm.beta) * prm.cI * 1) := by gcongr
      linarith
    have hden : (1 / 2 : ℝ) ≤ 1 - minorContractFactor prm := by linarith
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hEm hT.le) hnum (by positivity) (by positivity)
    exact (div_le_div₀ (by positivity) h1 (by norm_num) hden).trans_eq (by ring)
  have hP_1 : minorLipPConst prm ≤ wellPosedPcap prm :=
    hP_T.trans ((mul_le_mul_of_nonneg_right hT1 hP_nn).trans_eq (one_mul _))
  have hU_T : minorLipUConst prm ≤ prm.T * wellPosedUcap prm := by
    rw [minorLipUConst_def, wellPosedUcap]
    have := minorLipPConst_nonneg hMin; have := hT.le
    calc prm.T * Real.exp (minorOdeLip prm * prm.T) * (2 + (1 + prm.beta) * prm.cI * prm.T +
          prm.beta * prm.cI * prm.T * minorLipPConst prm)
      _ ≤ prm.T * Real.exp (minorOdeLip (p1Cap prm)) * (2 + (1 + prm.beta) * prm.cI * 1 +
            prm.beta * prm.cI * 1 * wellPosedPcap prm) := by gcongr
      _ = prm.T * _ := by ring
  have hU_1 : minorLipUConst prm ≤ wellPosedUcap prm :=
    hU_T.trans ((mul_le_mul_of_nonneg_right hT1 hU_nn).trans_eq (one_mul _))
  have hX_T : chiLipThetaConst prm ≤ prm.T * wellPosedXcap prm := by
    rw [chiLipThetaConst_def, wellPosedXcap]
    have := prm.hKb.le; have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le
    have := prm.hmv.le; have := prm.hV.le; have := hT.le
    calc 2 * prm.Kb * prm.T * _ ≤ 2 * prm.Kb * prm.T * ((prm.mS + prm.mI + prm.mR +
          prm.mv * prm.V) * wellPosedPcap prm + (prm.mS + prm.mI + prm.mR + prm.mv)) := by gcongr
      _ = prm.T * _ := by ring
  have hX_1 : chiLipThetaConst prm ≤ wellPosedXcap prm :=
    hX_T.trans ((mul_le_mul_of_nonneg_right hT1 hX_nn).trans_eq (one_mul _))
  have := (barU_pos prm).le; have := barPhi_nonneg prm; have := barPsi_nonneg prm
  have := (barChi_pos prm).le; have := (barU_pos (p1Cap prm)).le
  have := barPhi_nonneg (p1Cap prm); have := barPsi_nonneg (p1Cap prm)
  have := (barChi_pos (p1Cap prm)).le; have := minorLipPConst_nonneg hMin
  have := minorLipUConst_nonneg hMin; have := chiLipThetaConst_nonneg hMin
  have := prm.hKp.le; have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le
  have := prm.hmv.le; have := prm.hV.le
  have hIφ_le : phiInputLipConst prm ≤ wellPosedIφCap prm := by
    rw [phiInputLipConst_def, wellPosedIφCap]; gcongr
  have hIψ_le : psiInputLipConst prm ≤ wellPosedIψCap prm := by
    rw [psiInputLipConst_def, wellPosedIψCap]; gcongr
  have hexpφ : Real.exp (prm.T * phiLipBound prm) ≤ Real.exp (phiLipBound (p1Cap prm)) := by
    rw [Real.exp_le_exp]
    exact (mul_le_mul hT1 hL1 (phiLipBound_nonneg prm) zero_le_one).trans_eq (one_mul _)
  have hexpψ : Real.exp (prm.T * psiLipBound prm) ≤ Real.exp (psiLipBound (p1Cap prm)) := by
    rw [Real.exp_le_exp]
    exact (mul_le_mul hT1 hL2 (psiLipBound_nonneg prm) zero_le_one).trans_eq (one_mul _)
  have := phiPsiCouplingBound_nonneg prm; have := phiPsiCouplingBound_nonneg (p1Cap prm)
  have := phiInputLipConst_nonneg hMin; have := psiInputLipConst_nonneg hMin
  have := (Real.exp_pos (psiLipBound (p1Cap prm))).le
  have hΦ_T : phiLipThetaConst prm ≤ prm.T * wellPosedPhiCap prm := by
    rw [phiLipThetaConst_def, wellPosedPhiCap]
    have := hT.le; have := (Real.exp_pos (prm.T * phiLipBound prm)).le
    have := (Real.exp_pos (prm.T * psiLipBound prm)).le
    calc 2 * prm.T * Real.exp (prm.T * phiLipBound prm) * _
      _ ≤ 2 * prm.T * Real.exp (phiLipBound (p1Cap prm)) * (wellPosedIφCap prm +
            1 * phiPsiCouplingBound (p1Cap prm) * Real.exp (psiLipBound (p1Cap prm)) *
              wellPosedIψCap prm) := by gcongr
      _ = prm.T * _ := by ring
  have hΦ_1 : phiLipThetaConst prm ≤ wellPosedPhiCap prm :=
    hΦ_T.trans ((mul_le_mul_of_nonneg_right hT1 hΦ_nn).trans_eq (one_mul _))
  have hΨ_T : psiLipThetaConst prm ≤ prm.T * wellPosedPsiCap prm := by
    rw [psiLipThetaConst_def, wellPosedPsiCap]
    have hPeq : psiPhiCouplingBound prm = psiPhiCouplingBound (p1Cap prm) := rfl
    have := phiLipThetaConst_nonneg hMin; have := hT.le
    have := psiPhiCouplingBound_nonneg (p1Cap prm); rw [hPeq]
    have h1 : psiPhiCouplingBound (p1Cap prm) * phiLipThetaConst prm + psiInputLipConst prm ≤
        psiPhiCouplingBound (p1Cap prm) * wellPosedPhiCap prm + wellPosedIψCap prm := by gcongr
    have h2 : prm.T * Real.exp (prm.T * psiLipBound prm) ≤
        prm.T * Real.exp (psiLipBound (p1Cap prm)) := by gcongr
    exact (mul_le_mul h2 h1 (by positivity) (by positivity)).trans_eq (by ring)
  rw [smfeContractFactor_def, wellPosedTotCap]
  have hsum : minorLipPConst prm + minorLipUConst prm + phiLipThetaConst prm +
      psiLipThetaConst prm + chiLipThetaConst prm ≤ prm.T * (wellPosedPcap prm +
      wellPosedUcap prm + wellPosedPhiCap prm + wellPosedPsiCap prm + wellPosedXcap prm) := by
    linarith
  have hsum0 : 0 ≤ minorLipPConst prm + minorLipUConst prm + phiLipThetaConst prm +
      psiLipThetaConst prm + chiLipThetaConst prm := by
    have := phiLipThetaConst_nonneg hMin; have := psiLipThetaConst_nonneg hMin; positivity
  exact (mul_le_mul h4 hsum hsum0 (h4LipConst_pos (p1Cap prm)).le).trans_eq (by ring)

/-- Unconditional existence of a strictly positive horizon threshold `T₀ > 0` ensuring
`IsShortWellPosedHorizon { prm with T := T, hT := hT }` for all `0 < T < T₀`. -/
theorem exists_isShortWellPosedHorizon (prm : ModelParams) :
    ∃ T₀ > 0, ∀ {T : ℝ} (hT : 0 < T), T < T₀ →
      IsShortWellPosedHorizon { prm with T := T, hT := hT } := by
  obtain ⟨T_min, hT_min, h_min⟩ := exists_minorContractFactor_le_half prm
  obtain ⟨T_conv, hT_conv, h_conv⟩ := exists_isShortConvexHorizon prm
  obtain ⟨-, -, -, -, -, -, hC0⟩ := wellPosedCaps_nonneg prm
  refine ⟨min T_min (min T_conv (min 1 (1 / wellPosedTotCap prm))),
    lt_min hT_min (lt_min hT_conv (lt_min zero_lt_one (one_div_pos.mpr hC0))), ?_⟩
  intro T hT hT_lt
  have hT_min' := (lt_min_iff.mp hT_lt).1
  have hT_conv' := (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).1
  have hT1 : T ≤ 1 := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).2).1.le
  have hTC : T * wellPosedTotCap prm < 1 := (lt_div_iff₀ hC0).mp
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hT_lt).2).2).2
  let p' : ModelParams := { prm with T := T, hT := hT }
  have hHalf := h_min hT hT_min'
  have hMinor' : IsShortMinorHorizon p' := by rw [isShortMinorHorizon_def]; linarith
  have hConv' : IsShortConvexHorizon p' := h_conv hT hT_conv'
  have hFac := smfeContractFactor_le_T_totCap (prm := p') hT1 hMinor' hHalf
  have heq : wellPosedTotCap p' = wellPosedTotCap prm := rfl
  rw [heq] at hFac
  have hlt : T * (wellPosedTotCap prm - 1) < T * wellPosedTotCap prm :=
    mul_lt_mul_of_pos_left (sub_one_lt _) hT
  exact ⟨hMinor', hConv', hFac.trans_lt (hlt.trans hTC)⟩

end FixedPointOperator

end Papers.arxiv_2609_19641

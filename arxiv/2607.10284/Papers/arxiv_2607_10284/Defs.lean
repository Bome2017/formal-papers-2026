module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang,
   Tai-Yue Li, "Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular
   Generation", arXiv:2607.10284, https://arxiv.org/abs/2607.10284. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Rank-Refined QPSO in Quantum Molecular Generation

This module defines the mathematical carriers, objective functions, and update operators from
Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang, and Tai-Yue Li, *Rank-Refined Quantum-Behaved Particle
Swarm Optimization for Quantum Molecular Generation* (`arXiv:2607.10284`,
`main.tex`). All definitions and proofs hold unconditionally under
standard Lean axioms.

## Main definitions

* `qmgParamDim`: trainable circuit parameter dimension `D = 8 + 3(N - 2)(N + 3) / 2` (Eq. (1)).
* `validity`, `uniqueness`, `vuFitness`: validity, uniqueness, and product objective `V * U`
  (Eqs. (2)–(3)).
* `ParamBox`, `IsGlobalMaximizer`: bounded parameter domain `Ω = ∏ [ℓ_d, u_d]` and black-box
  maximization problem (Eq. (4)).
* `sobolRescale`: affine rescaling of unit-cube Sobol points to `Ω` (Eq. (6)).
* `localAttractor`, `qpsoStepCoord`, `qpsoStep`: QPSO local attractor and particle update
  (Eqs. (7)–(8)).
* `meanBest`, `rrCorrection`, `rrMeanBest`, `rrWeight`: rank-refined mean-best update and its
  closed-form rank weights (Eq. (9)).
* `RefinementConfig`, `paperRefinementConfig`, `validityIndicator`, `uniquenessIndicator`,
  `guidedAttractor`, `boxClip`: fitness-guided refinement attractor and box clipping
  (Eqs. (10)–(11), Section 3.4).
* `propertyCloseness`, `multiObjectiveFitness`: Gaussian HBA/HBD closeness kernel and scalarized
  multi-objective fitness (Eqs. (12)–(13), Section 4.3).
-/

public section

namespace Papers.arxiv_2607_10284

open scoped BigOperators

/-! ### Section 2: Quantum Molecular Generation Preliminaries (Eqs. 1–4) -/

/-- Number of trainable parameters `D = 8 + 3(N - 2)(N + 3) / 2` for the dynamic QMG circuit with
up to `N` heavy atoms (`main.tex`, Section 2, Eq. (1), lines 58–60). -/
def qmgParamDim (N : ℕ) : ℕ :=
  8 + 3 * (N - 2) * (N + 3) / 2

/-- Definitional equation for `qmgParamDim`. -/
theorem qmgParamDim_eq (N : ℕ) :
    qmgParamDim N = 8 + 3 * (N - 2) * (N + 3) / 2 := by
  unfold qmgParamDim
  rfl

/-- Chemical validity metric `V = N_valid / N_sample` (`main.tex`, Section 2, Eq. (2),
lines 66–70). -/
noncomputable def validity (nSample nValid : ℕ) : ℝ :=
  (nValid : ℝ) / (nSample : ℝ)

/-- Definitional equation for `validity`. -/
theorem validity_eq (nSample nValid : ℕ) :
    validity nSample nValid = (nValid : ℝ) / (nSample : ℝ) := by
  unfold validity
  rfl

/-- Molecular uniqueness metric `U = N_unique / N_valid` (`main.tex`, Section 2, Eq. (2),
lines 66–70). -/
noncomputable def uniqueness (nValid nUnique : ℕ) : ℝ :=
  (nUnique : ℝ) / (nValid : ℝ)

/-- Definitional equation for `uniqueness`. -/
theorem uniqueness_eq (nValid nUnique : ℕ) :
    uniqueness nValid nUnique = (nUnique : ℝ) / (nValid : ℝ) := by
  unfold uniqueness
  rfl

/-- Primary validity–uniqueness product fitness `F(θ) = V(θ) * U(θ)` (`main.tex`, Section 2,
Eq. (3), lines 72–75). -/
def vuFitness (V U : ℝ) : ℝ :=
  V * U

/-- Definitional equation for `vuFitness`. -/
theorem vuFitness_eq (V U : ℝ) : vuFitness V U = V * U := by
  unfold vuFitness
  rfl

/-- Bounded rectangular parameter domain `Ω = ∏_{d=1}^D [ℓ_d, u_d] ⊆ ℝ^D` (`main.tex`,
Sections 2 and 3.2, Eqs. (4) and (6)). -/
@[ext]
structure ParamBox (D : ℕ) where
  /-- Coordinatewise lower bound vector `ℓ ∈ ℝ^D`. -/
  lower : EuclideanSpace ℝ (Fin D)
  /-- Coordinatewise upper bound vector `u ∈ ℝ^D`. -/
  upper : EuclideanSpace ℝ (Fin D)
  /-- Coordinatewise box feasibility `ℓ_d ≤ u_d`. -/
  lower_le : ∀ d : Fin D, lower d ≤ upper d

/-- Membership predicate `x ∈ Ω` for a bounded parameter box `B` (`main.tex`, Eq. (4)). -/
def ParamBox.mem {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ d : Fin D, B.lower d ≤ x d ∧ x d ≤ B.upper d

/-- Characterization of membership in `ParamBox` via closed intervals `Set.Icc`. -/
theorem ParamBox.mem_iff {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D)) :
    B.mem x ↔ ∀ d : Fin D, x d ∈ Set.Icc (B.lower d) (B.upper d) := by
  unfold ParamBox.mem
  rfl

/-- Underlying subset `Ω ⊆ ℝ^D` of a bounded parameter box. -/
def ParamBox.toSet {D : ℕ} (B : ParamBox D) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x | B.mem x}

/-- Membership in `B.toSet` coincides with `B.mem`. -/
@[simp]
theorem ParamBox.mem_toSet {D : ℕ} (B : ParamBox D) {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ B.toSet ↔ B.mem x := by
  unfold ParamBox.toSet
  rfl

/-- The lower-corner point belongs to `B`. -/
theorem ParamBox.lower_mem {D : ℕ} (B : ParamBox D) : B.mem B.lower := by
  rw [ParamBox.mem_iff]
  exact fun d ↦ ⟨le_rfl, B.lower_le d⟩

/-- The upper-corner point belongs to `B`. -/
theorem ParamBox.upper_mem {D : ℕ} (B : ParamBox D) : B.mem B.upper := by
  rw [ParamBox.mem_iff]
  exact fun d ↦ ⟨B.lower_le d, le_rfl⟩

/-- Global maximization optimality condition `θ* ∈ argmax_{θ ∈ Ω} F(θ)` (`main.tex`, Section 2,
Eq. (4), lines 77–82). -/
def IsGlobalMaximizer {D : ℕ} (B : ParamBox D) (F : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : Prop :=
  B.mem θ ∧ ∀ x : EuclideanSpace ℝ (Fin D), B.mem x → F x ≤ F θ

/-- Equivalence characterization of `IsGlobalMaximizer`. -/
theorem isGlobalMaximizer_iff {D : ℕ} (B : ParamBox D) (F : EuclideanSpace ℝ (Fin D) → ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) :
    IsGlobalMaximizer B F θ ↔ B.mem θ ∧ ∀ x, B.mem x → F x ≤ F θ := by
  unfold IsGlobalMaximizer
  rfl

/-- Feasibility of a global maximizer. -/
theorem IsGlobalMaximizer.mem {D : ℕ} {B : ParamBox D} {F : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (h : IsGlobalMaximizer B F θ) : B.mem θ :=
  ((isGlobalMaximizer_iff B F θ).mp h).1

/-- Optimality inequality of a global maximizer. -/
theorem IsGlobalMaximizer.le {D : ℕ} {B : ParamBox D} {F : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : EuclideanSpace ℝ (Fin D)} (h : IsGlobalMaximizer B F θ) {x : EuclideanSpace ℝ (Fin D)}
    (hx : B.mem x) : F x ≤ F θ :=
  ((isGlobalMaximizer_iff B F θ).mp h).2 x hx

/-! ### Section 3.2: Sobol Box Rescaling (Eq. 6) -/

/-- Affine rescaling `x_i^0 = ℓ + s_i ⊙ (u - ℓ)` mapping a unit-cube Sobol point `s ∈ [0, 1]^D`
into the parameter box `B` (`main.tex`, Section 3.2, Eq. (6), lines 111–116). -/
noncomputable def sobolRescale {D : ℕ} (B : ParamBox D) (s : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun d ↦ B.lower d + s d * (B.upper d - B.lower d))

/-- Coordinatewise evaluation of `sobolRescale`. -/
theorem sobolRescale_apply {D : ℕ} (B : ParamBox D) (s : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    sobolRescale B s d = B.lower d + s d * (B.upper d - B.lower d) := by
  unfold sobolRescale
  rfl

/-! ### Section 3.3: QPSO Local Attractor, Particle Update & RR Mean-Best (Eqs. 7–9) -/

/-- Coordinatewise local attractor `a_i^t = φ_i^t ⊙ p_i^t + (1 - φ_i^t) ⊙ g^t` (`main.tex`,
Section 3.3, Eq. (7), lines 124–129). -/
noncomputable def localAttractor {D : ℕ} (φ p g : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun d ↦ φ d * p d + (1 - φ d) * g d)

/-- Coordinatewise evaluation of `localAttractor`. -/
theorem localAttractor_apply {D : ℕ} (φ p g : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    localAttractor φ p g d = φ d * p d + (1 - φ d) * g d := by
  unfold localAttractor
  rfl

/-- Single-coordinate QPSO position update `a + b * (α * |m - x| * ln(1 / r))` (`main.tex`,
Section 3.3, Eq. (8), lines 132–145). -/
noncomputable def qpsoStepCoord (a x m α b r : ℝ) : ℝ :=
  a + b * (α * |m - x| * Real.log (1 / r))

/-- Definitional equation for `qpsoStepCoord`. -/
theorem qpsoStepCoord_eq (a x m α b r : ℝ) :
    qpsoStepCoord a x m α b r = a + b * (α * |m - x| * Real.log (1 / r)) := by
  unfold qpsoStepCoord
  rfl

/-- Vector QPSO particle update `x_i^{t+1} = a_i^t + b_i^t ⊙ α_t |m^t - x_i^t| ⊙ ln(1 / r_i^t)`
(`main.tex`, Section 3.3, Eq. (8), lines 132–145). -/
noncomputable def qpsoStep {D : ℕ} (a x m b r : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun d ↦ qpsoStepCoord (a d) (x d) (m d) α (b d) (r d))

/-- Coordinatewise evaluation of `qpsoStep`. -/
theorem qpsoStep_apply {D : ℕ} (a x m b r : EuclideanSpace ℝ (Fin D)) (α : ℝ) (d : Fin D) :
    qpsoStep a x m b r α d = qpsoStepCoord (a d) (x d) (m d) α (b d) (r d) := by
  unfold qpsoStep
  rfl

/-- Standard QPSO swarm mean-best position `(1 / M) ∑_{i=1}^M p_i^t` (`main.tex`, Section 3.3,
line 148 and first term of Eq. (9)). -/
noncomputable def meanBest {D M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  ((M : ℝ)⁻¹) • ∑ i : Fin M, p i

/-- Definitional equation for `meanBest`. -/
theorem meanBest_eq {D M : ℕ} (p : Fin M → EuclideanSpace ℝ (Fin D)) :
    meanBest p = ((M : ℝ)⁻¹) • ∑ i : Fin M, p i := by
  unfold meanBest
  rfl

/-- Rank-based pairwise contrast sum `∑_{k=1}^{⌊M/2⌋} (p_{(k)} - p_{(M-k+1)}) / k` in Eq. (9)
(`main.tex`, Section 3.3, lines 150–162), indexed with 0-based sorted ranks `Fin M`. -/
noncomputable def rrCorrection {D M : ℕ} (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  ∑ k : Fin (M / 2),
    (((k.val + 1 : ℕ) : ℝ)⁻¹) •
      (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩)

/-- Definitional equation for `rrCorrection`. -/
theorem rrCorrection_eq {D M : ℕ} (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrCorrection pSorted =
      ∑ k : Fin (M / 2),
        (((k.val + 1 : ℕ) : ℝ)⁻¹) •
          (pSorted ⟨k.val, by omega⟩ - pSorted ⟨M - 1 - k.val, by omega⟩) := by
  unfold rrCorrection
  rfl

/-- Rank-refined mean-best position `m_RR^t = meanBest(p) + ρ * rrCorrection(p)` (`main.tex`,
Section 3.3, Eq. (9), lines 150–162). -/
noncomputable def rrMeanBest {D M : ℕ} (ρ : ℝ) (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  meanBest pSorted + ρ • rrCorrection pSorted

/-- Definitional equation for `rrMeanBest`. -/
theorem rrMeanBest_eq {D M : ℕ} (ρ : ℝ) (pSorted : Fin M → EuclideanSpace ℝ (Fin D)) :
    rrMeanBest ρ pSorted = meanBest pSorted + ρ • rrCorrection pSorted := by
  unfold rrMeanBest
  rfl

/-- Closed-form scalar weight assigned to rank `j : Fin M` in `rrMeanBest ρ pSorted`:
`1 / M + ρ / (j + 1)` on the top half, `1 / M - ρ / (M - j)` on the bottom half, and `1 / M`
at the median rank when `M` is odd. -/
noncomputable def rrWeight (M : ℕ) (ρ : ℝ) (j : Fin M) : ℝ :=
  if j.val < M / 2 then
    (M : ℝ)⁻¹ + ρ / ((j.val + 1 : ℕ) : ℝ)
  else if M - M / 2 ≤ j.val then
    (M : ℝ)⁻¹ - ρ / ((M - j.val : ℕ) : ℝ)
  else
    (M : ℝ)⁻¹

/-- Weight formula for a top-half rank `j.val < M / 2`. -/
theorem rrWeight_of_lt_half {M : ℕ} {ρ : ℝ} {j : Fin M} (hj : j.val < M / 2) :
    rrWeight M ρ j = (M : ℝ)⁻¹ + ρ / ((j.val + 1 : ℕ) : ℝ) := by
  simp [rrWeight, hj]

/-- Weight formula for a bottom-half rank `M - M / 2 ≤ j.val`. -/
theorem rrWeight_of_ge_sub_half {M : ℕ} {ρ : ℝ} {j : Fin M} (hj : M - M / 2 ≤ j.val) :
    rrWeight M ρ j = (M : ℝ)⁻¹ - ρ / ((M - j.val : ℕ) : ℝ) := by
  have hnot : ¬ j.val < M / 2 := by omega
  simp [rrWeight, hnot, hj]

/-- Weight formula for the middle rank when `M` is odd (`j.val = M / 2` and `M = 2 * (M / 2) + 1`).
-/
theorem rrWeight_of_middle {M : ℕ} {ρ : ℝ} {j : Fin M} (h1 : ¬ j.val < M / 2)
    (h2 : ¬ M - M / 2 ≤ j.val) :
    rrWeight M ρ j = (M : ℝ)⁻¹ := by
  simp [rrWeight, h1, h2]

/-! ### Section 3.4: Fitness-Guided Refinement & Box Clipping (Eqs. 10–11) -/

/-- Hyperparameter configuration for fitness-guided refinement (`main.tex`, Section 3.4,
Eqs. (10)–(11), lines 168–197). -/
@[ext]
structure RefinementConfig where
  /-- Weight `w_RR > 0` on the rank-refined mean-best vector `m_RR^t`. -/
  wRR : ℝ
  /-- Nonnegative auxiliary weight `w_V ≥ 0` on the validity-oriented elite `x_V^t`. -/
  wV : ℝ
  /-- Nonnegative auxiliary weight `w_U ≥ 0` on the uniqueness-oriented elite `x_U^t`. -/
  wU : ℝ
  /-- Uniqueness acceptance threshold `τ_U` gating `x_V^t`. -/
  τU : ℝ
  /-- Validity acceptance threshold `τ_V` gating `x_U^t`. -/
  τV : ℝ
  /-- Strict positivity of the primary RR weight `w_RR`. -/
  wRR_pos : 0 < wRR
  /-- Nonnegativity of the validity-elite weight `w_V`. -/
  wV_nonneg : 0 ≤ wV
  /-- Nonnegativity of the uniqueness-elite weight `w_U`. -/
  wU_nonneg : 0 ≤ wU

/-- Experimental refinement configuration from Section 3.4 (`main.tex`, line 197):
`w_RR = 0.70`, `w_V = w_U = 0.15`, `τ_U = τ_V = 0.5`. -/
noncomputable def paperRefinementConfig : RefinementConfig where
  wRR := 7 / 10
  wV := 3 / 20
  wU := 3 / 20
  τU := 1 / 2
  τV := 1 / 2
  wRR_pos := by norm_num
  wV_nonneg := by norm_num
  wU_nonneg := by norm_num

/-- Primary RR weight of `paperRefinementConfig`. -/
theorem paperRefinementConfig_wRR : paperRefinementConfig.wRR = 7 / 10 := by
  unfold paperRefinementConfig
  rfl

/-- Validity-elite weight of `paperRefinementConfig`. -/
theorem paperRefinementConfig_wV : paperRefinementConfig.wV = 3 / 20 := by
  unfold paperRefinementConfig
  rfl

/-- Uniqueness-elite weight of `paperRefinementConfig`. -/
theorem paperRefinementConfig_wU : paperRefinementConfig.wU = 3 / 20 := by
  unfold paperRefinementConfig
  rfl

/-- Uniqueness threshold of `paperRefinementConfig`. -/
theorem paperRefinementConfig_τU : paperRefinementConfig.τU = 1 / 2 := by
  unfold paperRefinementConfig
  rfl

/-- Validity threshold of `paperRefinementConfig`. -/
theorem paperRefinementConfig_τV : paperRefinementConfig.τV = 1 / 2 := by
  unfold paperRefinementConfig
  rfl

/-- Validity-elite activation indicator `𝟙[U(x_V^t) ≥ τ_U]` (`main.tex`, Section 3.4,
Eq. (11), left, lines 185–189). -/
noncomputable def validityIndicator (τU uVal : ℝ) : ℝ :=
  if τU ≤ uVal then 1 else 0

/-- Uniqueness-elite activation indicator `𝟙[V(x_U^t) ≥ τ_V]` (`main.tex`, Section 3.4,
Eq. (11), right, lines 191–195). -/
noncomputable def uniquenessIndicator (τV vVal : ℝ) : ℝ :=
  if τV ≤ vVal then 1 else 0

/-- Evaluation of `validityIndicator` when the threshold holds. -/
theorem validityIndicator_of_ge {τU uVal : ℝ} (h : τU ≤ uVal) :
    validityIndicator τU uVal = 1 := by
  simp [validityIndicator, h]

/-- Evaluation of `validityIndicator` when below threshold. -/
theorem validityIndicator_of_lt {τU uVal : ℝ} (h : uVal < τU) :
    validityIndicator τU uVal = 0 := by
  simp [validityIndicator, not_le.mpr h]

/-- Evaluation of `uniquenessIndicator` when the threshold holds. -/
theorem uniquenessIndicator_of_ge {τV vVal : ℝ} (h : τV ≤ vVal) :
    uniquenessIndicator τV vVal = 1 := by
  simp [uniquenessIndicator, h]

/-- Evaluation of `uniquenessIndicator` when below threshold. -/
theorem uniquenessIndicator_of_lt {τV vVal : ℝ} (h : vVal < τV) :
    uniquenessIndicator τV vVal = 0 := by
  simp [uniquenessIndicator, not_le.mpr h]

/-- Nonnegativity of `validityIndicator`. -/
theorem validityIndicator_nonneg (τU uVal : ℝ) : 0 ≤ validityIndicator τU uVal := by
  unfold validityIndicator
  split_ifs <;> norm_num

/-- Nonnegativity of `uniquenessIndicator`. -/
theorem uniquenessIndicator_nonneg (τV vVal : ℝ) : 0 ≤ uniquenessIndicator τV vVal := by
  unfold uniquenessIndicator
  split_ifs <;> norm_num

/-- Upper bound `≤ 1` on `validityIndicator`. -/
theorem validityIndicator_le_one (τU uVal : ℝ) : validityIndicator τU uVal ≤ 1 := by
  unfold validityIndicator
  split_ifs <;> norm_num

/-- Upper bound `≤ 1` on `uniquenessIndicator`. -/
theorem uniquenessIndicator_le_one (τV vVal : ℝ) : uniquenessIndicator τV vVal ≤ 1 := by
  unfold uniquenessIndicator
  split_ifs <;> norm_num

/-- Total active weight denominator `w_RR + 𝕀_V^t w_V + 𝕀_U^t w_U` of Eq. (10). -/
noncomputable def guidedAttractorDenom (cfg : RefinementConfig) (uV vU : ℝ) : ℝ :=
  cfg.wRR + validityIndicator cfg.τU uV * cfg.wV + uniquenessIndicator cfg.τV vU * cfg.wU

/-- Definitional equation for `guidedAttractorDenom`. -/
theorem guidedAttractorDenom_eq (cfg : RefinementConfig) (uV vU : ℝ) :
    guidedAttractorDenom cfg uV vU =
      cfg.wRR + validityIndicator cfg.τU uV * cfg.wV +
        uniquenessIndicator cfg.τV vU * cfg.wU := by
  unfold guidedAttractorDenom
  rfl

/-- The denominator of Eq. (10) is always strictly positive. -/
theorem guidedAttractorDenom_pos (cfg : RefinementConfig) (uV vU : ℝ) :
    0 < guidedAttractorDenom cfg uV vU := by
  rw [guidedAttractorDenom_eq]
  have h1 : 0 ≤ validityIndicator cfg.τU uV * cfg.wV :=
    mul_nonneg (validityIndicator_nonneg _ _) cfg.wV_nonneg
  have h2 : 0 ≤ uniquenessIndicator cfg.τV vU * cfg.wU :=
    mul_nonneg (uniquenessIndicator_nonneg _ _) cfg.wU_nonneg
  linarith [cfg.wRR_pos]

/-- Fitness-guided attractor `m̃^t` combining `m_RR^t` with threshold-gated validity and uniqueness
elites `x_V^t`, `x_U^t` (`main.tex`, Section 3.4, Eq. (10), lines 170–182). -/
noncomputable def guidedAttractor {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) (uV vU : ℝ) : EuclideanSpace ℝ (Fin D) :=
  (guidedAttractorDenom cfg uV vU)⁻¹ •
    (cfg.wRR • mRR +
      (validityIndicator cfg.τU uV * cfg.wV) • xV +
      (uniquenessIndicator cfg.τV vU * cfg.wU) • xU)

/-- Definitional equation for `guidedAttractor`. -/
theorem guidedAttractor_eq {D : ℕ} (cfg : RefinementConfig)
    (mRR xV xU : EuclideanSpace ℝ (Fin D)) (uV vU : ℝ) :
    guidedAttractor cfg mRR xV xU uV vU =
      (guidedAttractorDenom cfg uV vU)⁻¹ •
        (cfg.wRR • mRR +
          (validityIndicator cfg.τU uV * cfg.wV) • xV +
          (uniquenessIndicator cfg.τV vU * cfg.wU) • xU) := by
  unfold guidedAttractor
  rfl

/-- Coordinatewise box-clipping projection onto `B` (`main.tex`, Section 3.4, line 197:
"After each update, all particles are clipped to the valid parameter range"). -/
noncomputable def boxClip {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm
    (fun d ↦ (Set.projIcc (B.lower d) (B.upper d) (B.lower_le d) (x d) : ℝ))

/-- Coordinatewise evaluation of `boxClip`. -/
theorem boxClip_apply {D : ℕ} (B : ParamBox D) (x : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    boxClip B x d = (Set.projIcc (B.lower d) (B.upper d) (B.lower_le d) (x d) : ℝ) := by
  unfold boxClip
  rfl

/-! ### Section 4.3: Multi-Objective Property Closeness & Scalarized Fitness (Eqs. 12–13) -/

/-- Gaussian property-closeness kernel targeting `HBA = 4` and `HBD = 3` (`main.tex`, Section 4.3,
Eq. (13), lines 285–295). -/
noncomputable def propertyCloseness (hHBA hHBD σHBA σHBD : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (((hHBA - 4) / σHBA) ^ 2 + ((hHBD - 3) / σHBD) ^ 2))

/-- Definitional equation for `propertyCloseness`. -/
theorem propertyCloseness_eq (hHBA hHBD σHBA σHBD : ℝ) :
    propertyCloseness hHBA hHBD σHBA σHBD =
      Real.exp (-(1 / 2 : ℝ) * (((hHBA - 4) / σHBA) ^ 2 + ((hHBD - 3) / σHBD) ^ 2)) := by
  unfold propertyCloseness
  rfl

/-- Scalarized multi-objective fitness `F_MO = (V * U) * [(1 - λ) + λ * C_prop]` (`main.tex`,
Section 4.3, Eq. (12), lines 274–282). -/
def multiObjectiveFitness (V U lam cProp : ℝ) : ℝ :=
  vuFitness V U * ((1 - lam) + lam * cProp)

/-- Definitional equation for `multiObjectiveFitness`. -/
theorem multiObjectiveFitness_eq (V U lam cProp : ℝ) :
    multiObjectiveFitness V U lam cProp = vuFitness V U * ((1 - lam) + lam * cProp) := by
  unfold multiObjectiveFitness
  rfl

end Papers.arxiv_2607_10284

end

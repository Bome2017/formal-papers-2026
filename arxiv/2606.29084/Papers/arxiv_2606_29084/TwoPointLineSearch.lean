module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre
   Aminifard, "An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
   Derivative-Free Nonsmooth Optimization Problems", arXiv:2606.29084,
   https://arxiv.org/abs/2606.29084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_29084.DiscreteGradient
public import Papers.arxiv_2606_29084.MatrixDirection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Two-Point Discrete-Gradient Line Search and Finite Termination

Formalization under standard Lean axioms of the two-point discrete-gradient line search
(`DG-TPLiS`), interval-contraction and limit structure, directional secant-subgradient consistency,
and finite inner-loop termination theory from Morteza Kimiaei, Saman Babaie-Kafaki, and Zohre
Aminifard, *"An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
Derivative-Free Nonsmooth Optimization Problems"*, `arXiv:2606.29084v1`.

## Main declarations

- **Auxiliary root sequence, contracted geometric-mean update, and Armijo step set**:
  `dgTplisAuxStep`, `dgTplisAuxStep_zero`, `dgTplisAuxStep_pos`, `dgTplisAuxStep_eq_rpow`,
  `dgTplisAuxStep_self`, `dgTplisGeomMean`, `lt_dgTplisGeomMean`, `dgTplisGeomMean_lt`,
  `armijoStepSet`, `isClosed_armijoStepSet`.
- **Two-point interval recurrence and stopping predicates**:
  `dgTplisLower`, `dgTplisUpper`, `dgTplisTrial`, `dgTplisWidth`, `IsSeriousStepAt`,
  `IsEnrichmentAt`, `DGTPLiSTerminatesAt`, `dgTplisInnerGrad`.
- **Interval contraction, monotone-antitone limit, and infinite upper-endpoint updates**:
  `dgTplisTrial_mem_pair`, `dgTplisTrial_mem_Ioo`, `dgTplis_nested_bounds`, `dgTplisWidth_succ_le`,
  `tendsto_dgTplisWidth_zero`, `dgTplisLower_mem_armijoStepSet`, `exists_dgTplis_limit`,
  `upperUpdateIndices`, `mem_upperUpdateIndices_iff_lt`, `strictAntiOn_dgTplisTrial_sub`,
  `infinite_upperUpdateIndices`, `lt_dgTplisTrial_of_mem_upperUpdateIndices`.
- **Directional consistency, finite termination, and smooth vanishing-step admissibility**:
  `IsDirSeqConsistent`, `IsVanishingDGDirConsistent`, `IsFixedStepDGDirConsistent`,
  `exists_dgTplis_termination`, `dgTplisFirstStep`, `dgTplisFirstStep_spec`,
  `not_dgTplisTerminatesAt_of_lt_dgTplisFirstStep`, `dgTplisOutput`, `dgTplisOutput_spec`,
  `isVanishingDGDirConsistent_of_contDiff`, `exists_dgTplis_termination_of_vanishing_lambda`.
- **Constant inner discretization-step counterexamples**:
  `not_isFixedStepDGDirConsistent_of_isBounded_initialLevelSet`,
  `not_isFixedStepDGDirConsistent_smoothHypotFun`,
  `exists_nonterminating_dgTplis_const_lambda_smoothHypotFun`.

## Source correspondence

Anchored to `MatrixCG.tex` (`arXiv:2606.29084v1`):
- Standing Assumption `(A4)` (`\label{ass:wus_dg_lis}`): `IsDirSeqConsistent`,
  `IsVanishingDGDirConsistent`, `IsFixedStepDGDirConsistent`.
- Section 4.2 (`\label{subsecTPLS}`), Algorithm 1 (`\label{AlgTPLSDG}`): `dgTplisAuxStep`,
  `dgTplisGeomMean`, `armijoStepSet`, `dgTplisLower`, `dgTplisUpper`, `dgTplisTrial`,
  `dgTplisWidth`, `IsSeriousStepAt`, `IsEnrichmentAt`, `DGTPLiSTerminatesAt`, `dgTplisInnerGrad`,
  `dgTplisFirstStep`, `dgTplisOutput`.
- Section 4.2, Lemma 1 (`\label{lem_dgtpls}`): `dgTplisTrial_mem_pair`, `dgTplisTrial_mem_Ioo`,
  `dgTplis_nested_bounds`, `dgTplisWidth_succ_le`, `tendsto_dgTplisWidth_zero`,
  `dgTplisLower_mem_armijoStepSet`, `exists_dgTplis_limit`, `upperUpdateIndices`,
  `mem_upperUpdateIndices_iff_lt`, `strictAntiOn_dgTplisTrial_sub`, `infinite_upperUpdateIndices`,
  `lt_dgTplisTrial_of_mem_upperUpdateIndices`.
- Section 4.2, Theorem 2 (`\label{thm_dgtpls_final_clean}`): `exists_dgTplis_termination`,
  `dgTplisOutput_spec`, `isVanishingDGDirConsistent_of_contDiff`,
  `exists_dgTplis_termination_of_vanishing_lambda`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace Gradient

namespace Papers.arxiv_2606_29084

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Auxiliary Root Sequence and Contracted Geometric-Mean Update -/

/-- Auxiliary serious-step trial sequence `(exp (log t₀ / p)) ^ i`. -/
@[expose] noncomputable def dgTplisAuxStep (t₀ : ℝ) (p i : ℕ) : ℝ :=
  (Real.exp (Real.log t₀ / (p : ℝ))) ^ i
/-- Definitional unfolding of `dgTplisAuxStep`. -/
theorem dgTplisAuxStep_def (t₀ : ℝ) (p i : ℕ) :
    dgTplisAuxStep t₀ p i = (Real.exp (Real.log t₀ / (p : ℝ))) ^ i := rfl
/-- At `i = 0`, `dgTplisAuxStep t₀ p 0 = 1`. -/
@[simp, grind =] theorem dgTplisAuxStep_zero (t₀ : ℝ) (p : ℕ) :
    dgTplisAuxStep t₀ p 0 = 1 := pow_zero _
/-- Every auxiliary step `dgTplisAuxStep t₀ p i` is strictly positive. -/
theorem dgTplisAuxStep_pos (t₀ : ℝ) (p i : ℕ) : 0 < dgTplisAuxStep t₀ p i :=
  pow_pos (Real.exp_pos _) i

/-- Real-power representation `dgTplisAuxStep t₀ p i = t₀ ^ (i / p)` for `0 < t₀`. -/
theorem dgTplisAuxStep_eq_rpow {t₀ : ℝ} (ht₀ : 0 < t₀) (p i : ℕ) :
    dgTplisAuxStep t₀ p i = t₀ ^ ((i : ℝ) / (p : ℝ)) := by
  by_cases hp : p = 0
  · subst hp; simp [dgTplisAuxStep]
  · rw [dgTplisAuxStep, ← Real.exp_nat_mul, Real.rpow_def_of_pos ht₀]; congr 1; ring

/-- Exact root identity `dgTplisAuxStep t₀ p p = t₀` whenever `0 < t₀` and `0 < p`. -/
theorem dgTplisAuxStep_self {t₀ : ℝ} (ht₀ : 0 < t₀) {p : ℕ} (hp : 0 < p) :
    dgTplisAuxStep t₀ p p = t₀ := by
  rw [dgTplisAuxStep_eq_rpow ht₀, div_self (Nat.cast_ne_zero.2 hp.ne'), Real.rpow_one]

/-- Contracted geometric-mean trial update `√((tl + ζ * (tu - tl)) * (tu - ζ * (tu - tl)))`. -/
@[expose] noncomputable def dgTplisGeomMean (ζ tl tu : ℝ) : ℝ :=
  Real.sqrt ((tl + ζ * (tu - tl)) * (tu - ζ * (tu - tl)))
/-- Definitional unfolding of `dgTplisGeomMean`. -/
theorem dgTplisGeomMean_def (ζ tl tu : ℝ) :
    dgTplisGeomMean ζ tl tu = Real.sqrt ((tl + ζ * (tu - tl)) * (tu - ζ * (tu - tl))) := rfl

private lemma dgTplisGeomMean_mem_Ioo {ζ tl tu : ℝ} (htl : 0 ≤ tl) (hlt : tl < tu)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    dgTplisGeomMean ζ tl tu ∈ Set.Ioo (tl + ζ * (tu - tl)) (tu - ζ * (tu - tl)) := by
  set a := tl + ζ * (tu - tl)
  set b := tu - ζ * (tu - tl)
  have ha_pos : 0 < a := add_pos_of_nonneg_of_pos htl (mul_pos hζ.1 (sub_pos.2 hlt))
  have hab : a < b := by
    have hpos : 0 < (1 - 2 * ζ) * (tu - tl) := mul_pos (by linarith [hζ.2]) (sub_pos.2 hlt)
    linarith [show b - a = (1 - 2 * ζ) * (tu - tl) by dsimp [a, b]; ring]
  rw [dgTplisGeomMean_def]
  exact ⟨(Real.lt_sqrt ha_pos.le).2 (by nlinarith),
    (Real.sqrt_lt' (ha_pos.trans hab)).2 (by nlinarith)⟩

/-- Strict lower bound `tl + ζ * (tu - tl) < dgTplisGeomMean ζ tl tu` for `0 ≤ tl < tu` and
`ζ ∈ (0, 1 / 2)`. -/
theorem lt_dgTplisGeomMean {ζ tl tu : ℝ} (htl : 0 ≤ tl) (hlt : tl < tu)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    tl + ζ * (tu - tl) < dgTplisGeomMean ζ tl tu :=
  (dgTplisGeomMean_mem_Ioo htl hlt hζ).1

/-- Strict upper bound `dgTplisGeomMean ζ tl tu < tu - ζ * (tu - tl)` for `0 ≤ tl < tu` and
`ζ ∈ (0, 1 / 2)`. -/
theorem dgTplisGeomMean_lt {ζ tl tu : ℝ} (htl : 0 ≤ tl) (hlt : tl < tu)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    dgTplisGeomMean ζ tl tu < tu - ζ * (tu - tl) :=
  (dgTplisGeomMean_mem_Ioo htl hlt hζ).2

/-- Lower margin bound `ζ * (tu - tl) ≤ dgTplisGeomMean ζ tl tu - tl`. -/
theorem mul_sub_le_dgTplisGeomMean_sub {ζ tl tu : ℝ} (htl : 0 ≤ tl) (hlt : tl < tu)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ζ * (tu - tl) ≤ dgTplisGeomMean ζ tl tu - tl := by
  linarith [lt_dgTplisGeomMean htl hlt hζ]

/-- Upper margin bound `ζ * (tu - tl) ≤ tu - dgTplisGeomMean ζ tl tu`. -/
theorem mul_sub_le_sub_dgTplisGeomMean {ζ tl tu : ℝ} (htl : 0 ≤ tl) (hlt : tl < tu)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ζ * (tu - tl) ≤ tu - dgTplisGeomMean ζ tl tu := by
  linarith [dgTplisGeomMean_lt htl hlt hζ]

/-! ### Armijo Step Set, Two-Point Interval Recurrence, and Stopping Predicates -/

/-- Set of nonnegative step lengths `t ≥ 0` satisfying the sufficient-decrease condition
`f (x + t • d) - f x ≤ μ₁ * t * ⟪v, d⟫_ℝ`. -/
@[expose] def armijoStepSet {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (μ₁ : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ f (x + t • d) - f x ≤ μ₁ * t * ⟪v, d⟫_ℝ}
/-- Definitional unfolding of `armijoStepSet`. -/
theorem armijoStepSet_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (μ₁ : ℝ) :
    armijoStepSet f x v d μ₁ = {t | 0 ≤ t ∧ f (x + t • d) - f x ≤ μ₁ * t * ⟪v, d⟫_ℝ} := rfl
/-- Membership characterization for `armijoStepSet`. -/
@[simp, grind =] theorem mem_armijoStepSet_iff {n : ℕ} {f : Euc n → ℝ} {x v d : Euc n}
    {μ₁ t : ℝ} :
    t ∈ armijoStepSet f x v d μ₁ ↔ 0 ≤ t ∧ f (x + t • d) - f x ≤ μ₁ * t * ⟪v, d⟫_ℝ := Iff.rfl
/-- Zero always belongs to `armijoStepSet f x v d μ₁`. -/
theorem zero_mem_armijoStepSet {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (μ₁ : ℝ) :
    (0 : ℝ) ∈ armijoStepSet f x v d μ₁ := by simp [armijoStepSet]

/-- Closedness of `armijoStepSet f x v d μ₁` when `f` is continuous. -/
theorem isClosed_armijoStepSet {n : ℕ} {f : Euc n → ℝ} (hf : Continuous f)
    (x v d : Euc n) (μ₁ : ℝ) : IsClosed (armijoStepSet f x v d μ₁) := by
  have hL : Continuous fun t : ℝ ↦ f (x + t • d) - f x :=
    (hf.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
  have hR : Continuous fun t : ℝ ↦ μ₁ * t * ⟪v, d⟫_ℝ :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact isClosed_Ici.inter (isClosed_le hL hR)

private noncomputable def dgTplisIter {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, ε, t₀)
  | i + 1 =>
    let s := dgTplisIter f x v d ε μ₁ ζ t₀ i
    let tl1 := if f (x + s.2.2 • d) - f x ≤ μ₁ * s.2.2 * ⟪v, d⟫_ℝ then s.2.2 else s.1
    let tu1 := if f (x + s.2.2 • d) - f x ≤ μ₁ * s.2.2 * ⟪v, d⟫_ℝ then s.2.1 else s.2.2
    (tl1, tu1, dgTplisGeomMean ζ tl1 tu1)

/-- Lower bracketing endpoint sequence `t_i^l` of `DG-TPLiS`. -/
noncomputable def dgTplisLower {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ)
    (i : ℕ) : ℝ :=
  (dgTplisIter f x v d ε μ₁ ζ t₀ i).1

/-- Upper bracketing endpoint sequence `t_i^u` of `DG-TPLiS`. -/
noncomputable def dgTplisUpper {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ)
    (i : ℕ) : ℝ :=
  (dgTplisIter f x v d ε μ₁ ζ t₀ i).2.1

/-- Inner trial step sequence `t_i` of `DG-TPLiS`. -/
noncomputable def dgTplisTrial {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ)
    (i : ℕ) : ℝ :=
  (dgTplisIter f x v d ε μ₁ ζ t₀ i).2.2

/-- Bracketing interval width `Δ_i = t_i^u - t_i^l` of `DG-TPLiS`. -/
@[expose] noncomputable def dgTplisWidth {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ)
    (i : ℕ) : ℝ :=
  dgTplisUpper f x v d ε μ₁ ζ t₀ i - dgTplisLower f x v d ε μ₁ ζ t₀ i

/-- Definitional unfolding of `dgTplisWidth`. -/
theorem dgTplisWidth_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ) (i : ℕ) :
    dgTplisWidth f x v d ε μ₁ ζ t₀ i =
      dgTplisUpper f x v d ε μ₁ ζ t₀ i - dgTplisLower f x v d ε μ₁ ζ t₀ i := rfl
/-- Initial lower endpoint `dgTplisLower f x v d ε μ₁ ζ t₀ 0 = 0`. -/
@[simp, grind =] theorem dgTplisLower_zero {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) : dgTplisLower f x v d ε μ₁ ζ t₀ 0 = 0 := by rfl
/-- Initial upper endpoint `dgTplisUpper f x v d ε μ₁ ζ t₀ 0 = ε`. -/
@[simp, grind =] theorem dgTplisUpper_zero {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) : dgTplisUpper f x v d ε μ₁ ζ t₀ 0 = ε := by rfl
/-- Initial trial step `dgTplisTrial f x v d ε μ₁ ζ t₀ 0 = t₀`. -/
@[simp, grind =] theorem dgTplisTrial_zero {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) : dgTplisTrial f x v d ε μ₁ ζ t₀ 0 = t₀ := by rfl
/-- Initial interval width `dgTplisWidth f x v d ε μ₁ ζ t₀ 0 = ε`. -/
@[simp, grind =] theorem dgTplisWidth_zero {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) : dgTplisWidth f x v d ε μ₁ ζ t₀ 0 = ε := by
  rw [dgTplisWidth_def, dgTplisUpper_zero, dgTplisLower_zero, sub_zero]

/-- Recurrence step for `dgTplisLower`. -/
@[simp] theorem dgTplisLower_succ {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) (i : ℕ) :
    dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1) =
      if f (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) - f x ≤
          μ₁ * dgTplisTrial f x v d ε μ₁ ζ t₀ i * ⟪v, d⟫_ℝ then
        dgTplisTrial f x v d ε μ₁ ζ t₀ i
      else
        dgTplisLower f x v d ε μ₁ ζ t₀ i := by rfl

/-- Recurrence step for `dgTplisUpper`. -/
@[simp] theorem dgTplisUpper_succ {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) (i : ℕ) :
    dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) =
      if f (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) - f x ≤
          μ₁ * dgTplisTrial f x v d ε μ₁ ζ t₀ i * ⟪v, d⟫_ℝ then
        dgTplisUpper f x v d ε μ₁ ζ t₀ i
      else
        dgTplisTrial f x v d ε μ₁ ζ t₀ i := by rfl

/-- Recurrence step for `dgTplisTrial` as the contracted geometric mean of the updated interval. -/
@[simp] theorem dgTplisTrial_succ {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) (i : ℕ) :
    dgTplisTrial f x v d ε μ₁ ζ t₀ (i + 1) =
      dgTplisGeomMean ζ (dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1))
        (dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1)) := by rfl

/-- Serious-step acceptance condition at inner iteration `i`: sufficient decrease at the auxiliary
step `dgTplisAuxStep t₀ p i` together with the lower bound `tLow ≤ dgTplisAuxStep t₀ p i`. -/
@[expose] def IsSeriousStepAt {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ : ℝ)
    (p i : ℕ) : Prop :=
  f (x + dgTplisAuxStep t₀ p i • d) - f x ≤ μ₁ * dgTplisAuxStep t₀ p i * ⟪v, d⟫_ℝ ∧
    tLow ≤ dgTplisAuxStep t₀ p i
/-- Definitional unfolding of `IsSeriousStepAt`. -/
theorem isSeriousStepAt_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ : ℝ)
    (p i : ℕ) :
    IsSeriousStepAt f x v d t₀ tLow μ₁ p i =
      (f (x + dgTplisAuxStep t₀ p i • d) - f x ≤ μ₁ * dgTplisAuxStep t₀ p i * ⟪v, d⟫_ℝ ∧
        tLow ≤ dgTplisAuxStep t₀ p i) := rfl
/-- Logical characterization of `IsSeriousStepAt`. -/
@[simp, grind =] theorem isSeriousStepAt_iff {n : ℕ} {f : Euc n → ℝ} {x v d : Euc n}
    {t₀ tLow μ₁ : ℝ} {p i : ℕ} :
    IsSeriousStepAt f x v d t₀ tLow μ₁ p i ↔
      f (x + dgTplisAuxStep t₀ p i • d) - f x ≤ μ₁ * dgTplisAuxStep t₀ p i * ⟪v, d⟫_ℝ ∧
        tLow ≤ dgTplisAuxStep t₀ p i := Iff.rfl

/-- Subgradient-enrichment condition `μ₂ * ⟪v, d⟫_ℝ ≤ ⟪g i, d⟫_ℝ` at inner iteration `i`. -/
@[expose] def IsEnrichmentAt {n : ℕ} (v d : Euc n) (μ₂ : ℝ) (g : ℕ → Euc n) (i : ℕ) : Prop :=
  μ₂ * ⟪v, d⟫_ℝ ≤ ⟪g i, d⟫_ℝ
/-- Definitional unfolding of `IsEnrichmentAt`. -/
theorem isEnrichmentAt_def {n : ℕ} (v d : Euc n) (μ₂ : ℝ) (g : ℕ → Euc n) (i : ℕ) :
    IsEnrichmentAt v d μ₂ g i = (μ₂ * ⟪v, d⟫_ℝ ≤ ⟪g i, d⟫_ℝ) := rfl
/-- Logical characterization of `IsEnrichmentAt`. -/
@[simp, grind =] theorem isEnrichmentAt_iff {n : ℕ} {v d : Euc n} {μ₂ : ℝ}
    {g : ℕ → Euc n} {i : ℕ} :
    IsEnrichmentAt v d μ₂ g i ↔ μ₂ * ⟪v, d⟫_ℝ ≤ ⟪g i, d⟫_ℝ := Iff.rfl

/-- Combined stopping condition of `DG-TPLiS` at inner iteration `i`: either a serious step or a
discrete-gradient enrichment occurs. -/
@[expose] def DGTPLiSTerminatesAt {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ μ₂ : ℝ)
    (p : ℕ) (g : ℕ → Euc n) (i : ℕ) : Prop :=
  IsSeriousStepAt f x v d t₀ tLow μ₁ p i ∨ IsEnrichmentAt v d μ₂ g i
/-- Definitional unfolding of `DGTPLiSTerminatesAt`. -/
theorem dgTplisTerminatesAt_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ μ₂ : ℝ)
    (p : ℕ) (g : ℕ → Euc n) (i : ℕ) :
    DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i =
      (IsSeriousStepAt f x v d t₀ tLow μ₁ p i ∨ IsEnrichmentAt v d μ₂ g i) := rfl
/-- Logical characterization of `DGTPLiSTerminatesAt`. -/
@[simp, grind =] theorem dgTplisTerminatesAt_iff {n : ℕ} {f : Euc n → ℝ} {x v d : Euc n}
    {t₀ tLow μ₁ μ₂ : ℝ} {p : ℕ} {g : ℕ → Euc n} {i : ℕ} :
    DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i ↔
      IsSeriousStepAt f x v d t₀ tLow μ₁ p i ∨ IsEnrichmentAt v d μ₂ g i := Iff.rfl

/-- Concrete discrete gradient `g_i` evaluated at the trial point
`x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d` during inner iteration `i`. -/
@[expose] noncomputable def dgTplisInnerGrad {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) (dSample e : ℕ → Euc n) (z : ℕ → ℝ → ℝ) (lam ω : ℕ → ℝ) (iMax : ℕ → Fin n)
    (i : ℕ) : Euc n :=
  discreteGradient f (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d)
    (dSample i) (e i) (z i) (lam i) (ω i) (iMax i)
/-- Definitional unfolding of `dgTplisInnerGrad`. -/
theorem dgTplisInnerGrad_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ)
    (dSample e : ℕ → Euc n) (z : ℕ → ℝ → ℝ) (lam ω : ℕ → ℝ) (iMax : ℕ → Fin n) (i : ℕ) :
    dgTplisInnerGrad f x v d ε μ₁ ζ t₀ dSample e z lam ω iMax i =
      discreteGradient f (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d)
        (dSample i) (e i) (z i) (lam i) (ω i) (iMax i) := rfl
/-- Pointwise evaluation formula for `dgTplisInnerGrad`. -/
@[simp, grind =] theorem dgTplisInnerGrad_apply {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) (dSample e : ℕ → Euc n) (z : ℕ → ℝ → ℝ) (lam ω : ℕ → ℝ)
    (iMax : ℕ → Fin n) (i : ℕ) :
    dgTplisInnerGrad f x v d ε μ₁ ζ t₀ dSample e z lam ω iMax i =
      discreteGradient f (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d)
        (dSample i) (e i) (z i) (lam i) (ω i) (iMax i) := rfl

/-- Membership of `dgTplisInnerGrad` in `discreteGradientSetParam` when the sampling direction and
hypercube vertex are admissible. -/
theorem dgTplisInnerGrad_mem_discreteGradientSetParam {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (ε μ₁ ζ t₀ : ℝ) {dSample e : ℕ → Euc n} (zInf : ℝ → ℝ) (lam : ℕ → ℝ) (ω : ℝ)
    {iMax : ℕ → Fin n} {i : ℕ} (hd : dSample i ∈ unitDirections n)
    (hi : IsMaxAbsCoord (dSample i) (iMax i)) (he : e i ∈ hypercubeVertices n) :
    dgTplisInnerGrad f x v d ε μ₁ ζ t₀ dSample e (fun _ ↦ zInf) lam (fun _ ↦ ω) iMax i ∈
      discreteGradientSetParam f zInf ω (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) (lam i) := by
  rw [dgTplisInnerGrad_def, discreteGradientSetParam_def]
  exact subset_closure (subset_convexHull ℝ _ ⟨dSample i, hd, iMax i, hi, e i, he, rfl⟩)

/-! ### Interval Contraction, Limit Point, and Infinite Upper-Endpoint Updates -/

/-- Every trial step `t_i` becomes either the next lower endpoint `t_{i+1}^l` or the next upper
endpoint `t_{i+1}^u`. -/
theorem dgTplisTrial_mem_pair {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ)
    (i : ℕ) :
    dgTplisTrial f x v d ε μ₁ ζ t₀ i = dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1) ∨
      dgTplisTrial f x v d ε μ₁ ζ t₀ i = dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) := by
  rw [dgTplisLower_succ, dgTplisUpper_succ]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma dgTplis_interval_and_trial_bounds {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    {ε : ℝ} (μ₁ : ℝ) {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    ∀ i : ℕ, 0 ≤ dgTplisLower f x v d ε μ₁ ζ t₀ i ∧
      dgTplisLower f x v d ε μ₁ ζ t₀ i < dgTplisTrial f x v d ε μ₁ ζ t₀ i ∧
      dgTplisTrial f x v d ε μ₁ ζ t₀ i < dgTplisUpper f x v d ε μ₁ ζ t₀ i ∧
      dgTplisUpper f x v d ε μ₁ ζ t₀ i ≤ ε
  | 0 => ⟨le_rfl, ht₀.1, ht₀.2, le_rfl⟩
  | i + 1 => by
    obtain ⟨htl0, htl_lt_t, ht_lt_tu, htu_le⟩ :=
      dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ i
    have hnext : 0 ≤ dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1) ∧
        dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1) < dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) ∧
        dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) ≤ ε := by
      rw [dgTplisLower_succ, dgTplisUpper_succ]
      split_ifs
      · exact ⟨(htl0.trans_lt htl_lt_t).le, ht_lt_tu, htu_le⟩
      · exact ⟨htl0, htl_lt_t, (ht_lt_tu.trans_le htu_le).le⟩
    obtain ⟨htl1, hlt1, htu1⟩ := hnext
    have hsub_pos :
        0 < ζ * (dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) -
          dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1)) :=
      mul_pos hζ.1 (sub_pos.2 hlt1)
    have hgm_gt := lt_dgTplisGeomMean htl1 hlt1 hζ
    have hgm_lt := dgTplisGeomMean_lt htl1 hlt1 hζ
    rw [dgTplisTrial_succ]
    exact ⟨htl1, by linarith, by linarith, htu1⟩

/-- Strict interiority of every trial point `dgTplisTrial f x v d ε μ₁ ζ t₀ i` inside
`(dgTplisLower f x v d ε μ₁ ζ t₀ i, dgTplisUpper f x v d ε μ₁ ζ t₀ i)`. -/
theorem dgTplisTrial_mem_Ioo {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ)
    {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) (i : ℕ) :
    dgTplisTrial f x v d ε μ₁ ζ t₀ i ∈
      Set.Ioo (dgTplisLower f x v d ε μ₁ ζ t₀ i) (dgTplisUpper f x v d ε μ₁ ζ t₀ i) := by
  obtain ⟨_, h1, h2, _⟩ := dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ i
  exact ⟨h1, h2⟩

/-- Nested interval bounds `0 ≤ t_i^l ≤ t_{i+1}^l < t_{i+1}^u ≤ t_i^u ≤ ε` for all `i : ℕ`
when `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`. -/
theorem dgTplis_nested_bounds {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ)
    {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) (i : ℕ) :
    0 ≤ dgTplisLower f x v d ε μ₁ ζ t₀ i ∧
      dgTplisLower f x v d ε μ₁ ζ t₀ i ≤ dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1) ∧
      dgTplisLower f x v d ε μ₁ ζ t₀ (i + 1) < dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) ∧
      dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) ≤ dgTplisUpper f x v d ε μ₁ ζ t₀ i ∧
      dgTplisUpper f x v d ε μ₁ ζ t₀ i ≤ ε := by
  obtain ⟨htl0, htl_lt_t, ht_lt_tu, htu_le⟩ :=
    dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ i
  refine ⟨htl0, ?_, ?_, ?_, htu_le⟩
  · rw [dgTplisLower_succ]
    split_ifs
    · exact htl_lt_t.le
    · exact le_rfl
  · obtain ⟨_, h1, h2, _⟩ := dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ (i + 1)
    exact h1.trans h2
  · rw [dgTplisUpper_succ]
    split_ifs
    · exact le_rfl
    · exact ht_lt_tu.le

/-- Monotonicity of `dgTplisLower` when `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`. -/
theorem monotone_dgTplisLower {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ)
    {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    Monotone (dgTplisLower f x v d ε μ₁ ζ t₀) :=
  monotone_nat_of_le_succ fun i ↦ (dgTplis_nested_bounds f x v d μ₁ hζ ht₀ i).2.1

/-- Antitonicity of `dgTplisUpper` when `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`. -/
theorem antitone_dgTplisUpper {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ)
    {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    Antitone (dgTplisUpper f x v d ε μ₁ ζ t₀) :=
  antitone_nat_of_succ_le fun i ↦ (dgTplis_nested_bounds f x v d μ₁ hζ ht₀ i).2.2.2.1

/-- Strict positivity and geometric contraction `0 < Δ_{i+1} ≤ (1 - ζ) * Δ_i` for every `i ≥ 1`
when `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`. -/
theorem dgTplisWidth_succ_le {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ)
    {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε)
    {i : ℕ} (hi : 1 ≤ i) :
    0 < dgTplisWidth f x v d ε μ₁ ζ t₀ (i + 1) ∧
      dgTplisWidth f x v d ε μ₁ ζ t₀ (i + 1) ≤ (1 - ζ) * dgTplisWidth f x v d ε μ₁ ζ t₀ i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_add_of_le' hi
  obtain ⟨htl1, _, hlt_next, _, _⟩ := dgTplis_nested_bounds f x v d μ₁ hζ ht₀ (k + 1)
  refine ⟨sub_pos.2 hlt_next, ?_⟩
  obtain ⟨_, _, hlt1, _, _⟩ := dgTplis_nested_bounds f x v d μ₁ hζ ht₀ k
  have hlo := lt_dgTplisGeomMean htl1 hlt1 hζ
  have hhi := dgTplisGeomMean_lt htl1 hlt1 hζ
  rw [dgTplisWidth_def, dgTplisWidth_def, dgTplisLower_succ, dgTplisUpper_succ, dgTplisTrial_succ]
  split_ifs <;> linarith

private lemma dgTplisWidth_add_one_le_pow {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    {ε : ℝ} (μ₁ : ℝ) {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    ∀ k : ℕ, dgTplisWidth f x v d ε μ₁ ζ t₀ (k + 1) ≤
      (1 - ζ) ^ k * dgTplisWidth f x v d ε μ₁ ζ t₀ 1
  | 0 => by simp
  | k + 1 => by
    have hstep := (dgTplisWidth_succ_le f x v d μ₁ hζ ht₀ (Nat.le_add_left 1 k)).2
    have hih := dgTplisWidth_add_one_le_pow f x v d μ₁ hζ ht₀ k
    have h1ζ_nonneg : 0 ≤ 1 - ζ := by linarith [hζ.2]
    calc dgTplisWidth f x v d ε μ₁ ζ t₀ (k + 2)
        ≤ (1 - ζ) * dgTplisWidth f x v d ε μ₁ ζ t₀ (k + 1) := hstep
      _ ≤ (1 - ζ) * ((1 - ζ) ^ k * dgTplisWidth f x v d ε μ₁ ζ t₀ 1) :=
          mul_le_mul_of_nonneg_left hih h1ζ_nonneg
      _ = (1 - ζ) ^ (k + 1) * dgTplisWidth f x v d ε μ₁ ζ t₀ 1 := by rw [pow_succ']; ring

/-- When `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`, `dgTplisWidth f x v d ε μ₁ ζ t₀ i` converges to `0`.
-/
theorem tendsto_dgTplisWidth_zero {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ)
    {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    Filter.Tendsto (dgTplisWidth f x v d ε μ₁ ζ t₀) Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h1ζ_nonneg : 0 ≤ 1 - ζ := by linarith [hζ.2]
  have h1ζ_lt : 1 - ζ < 1 := by linarith [hζ.1]
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 - ζ) ^ k * dgTplisWidth f x v d ε μ₁ ζ t₀ 1)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1ζ_nonneg h1ζ_lt).mul_const
      (dgTplisWidth f x v d ε μ₁ ζ t₀ 1)
  refine squeeze_zero (fun k ↦ ?_) (dgTplisWidth_add_one_le_pow f x v d μ₁ hζ ht₀) hpow
  exact (sub_pos.2 (dgTplis_nested_bounds f x v d μ₁ hζ ht₀ k).2.2.1).le

/-- Every lower endpoint `dgTplisLower f x v d ε μ₁ ζ t₀ i` belongs to
`armijoStepSet f x v d μ₁`. -/
theorem dgTplisLower_mem_armijoStepSet {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    {ε : ℝ} (μ₁ : ℝ) {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    ∀ i : ℕ, dgTplisLower f x v d ε μ₁ ζ t₀ i ∈ armijoStepSet f x v d μ₁
  | 0 => zero_mem_armijoStepSet f x v d μ₁
  | i + 1 => by
    have hih := dgTplisLower_mem_armijoStepSet f x v d μ₁ hζ ht₀ i
    obtain ⟨htl0, htl_lt_t, _, _⟩ := dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ i
    rw [dgTplisLower_succ]
    split_ifs with hdec
    · exact ⟨(htl0.trans_lt htl_lt_t).le, hdec⟩
    · exact hih

/-- Convergence of the bracketing endpoints and trial sequence to a common limit
`tStar ∈ [0, ε]` belonging to `armijoStepSet f x v d μ₁` for locally Lipschitz `f`,
`ζ ∈ (0, 1 / 2)`, and `t₀ ∈ (0, ε)`. -/
theorem exists_dgTplis_limit {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    (x v d : Euc n) {ε : ℝ} (μ₁ : ℝ) {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) :
    ∃ tStar ∈ Set.Icc (0 : ℝ) ε,
      Antitone (dgTplisUpper f x v d ε μ₁ ζ t₀) ∧
      Monotone (dgTplisLower f x v d ε μ₁ ζ t₀) ∧
      Filter.Tendsto (dgTplisUpper f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar) ∧
      Filter.Tendsto (dgTplisLower f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar) ∧
      Filter.Tendsto (dgTplisTrial f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar) ∧
      tStar ∈ armijoStepSet f x v d μ₁ := by
  have hMono := monotone_dgTplisLower f x v d μ₁ hζ ht₀
  have hAnti := antitone_dgTplisUpper f x v d μ₁ hζ ht₀
  have hBdd : BddAbove (Set.range (dgTplisLower f x v d ε μ₁ ζ t₀)) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨_, h1, h2, h3⟩ := dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ i
    exact ((h1.trans h2).trans_le h3).le
  set tStar : ℝ := ⨆ i, dgTplisLower f x v d ε μ₁ ζ t₀ i
  have htl_lim : Filter.Tendsto (dgTplisLower f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar) :=
    tendsto_atTop_ciSup hMono hBdd
  have htStar_nonneg : 0 ≤ tStar :=
    ge_of_tendsto' htl_lim fun i ↦ (dgTplis_nested_bounds f x v d μ₁ hζ ht₀ i).1
  have htStar_le_ε : tStar ≤ ε :=
    le_of_tendsto' htl_lim fun i ↦ by
      obtain ⟨_, h1, h2, h3⟩ := dgTplis_interval_and_trial_bounds f x v d μ₁ hζ ht₀ i
      exact ((h1.trans h2).trans_le h3).le
  have htu_lim : Filter.Tendsto (dgTplisUpper f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar) := by
    have hsum : Filter.Tendsto
        (fun i ↦ dgTplisLower f x v d ε μ₁ ζ t₀ i + dgTplisWidth f x v d ε μ₁ ζ t₀ i)
        Filter.atTop (nhds (tStar + 0)) :=
      htl_lim.add (tendsto_dgTplisWidth_zero f x v d μ₁ hζ ht₀)
    rw [add_zero] at hsum
    exact hsum.congr fun i ↦ by rw [dgTplisWidth_def, add_sub_cancel]
  have ht_lim : Filter.Tendsto (dgTplisTrial f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htl_lim htu_lim
      (fun i ↦ (dgTplisTrial_mem_Ioo f x v d μ₁ hζ ht₀ i).1.le)
      (fun i ↦ (dgTplisTrial_mem_Ioo f x v d μ₁ hζ ht₀ i).2.le)
  have htStar_mem : tStar ∈ armijoStepSet f x v d μ₁ :=
    (isClosed_armijoStepSet hf.continuous x v d μ₁).mem_of_tendsto htl_lim
      (.of_forall (dgTplisLower_mem_armijoStepSet f x v d μ₁ hζ ht₀))
  exact ⟨tStar, ⟨htStar_nonneg, htStar_le_ε⟩, hAnti, hMono, htu_lim, htl_lim, ht_lim, htStar_mem⟩

/-- Index set `{i | t_{i+1}^u = t_i}` of inner iterations at which the upper bracketing endpoint is
updated to the current trial step. -/
@[expose] def upperUpdateIndices {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ) :
    Set ℕ :=
  {i | dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) = dgTplisTrial f x v d ε μ₁ ζ t₀ i}

/-- Definitional unfolding of `upperUpdateIndices`. -/
theorem upperUpdateIndices_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (ε μ₁ ζ t₀ : ℝ) :
    upperUpdateIndices f x v d ε μ₁ ζ t₀ =
      {i | dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) = dgTplisTrial f x v d ε μ₁ ζ t₀ i} := rfl

/-- Membership characterization for `upperUpdateIndices`. -/
@[simp, grind =] theorem mem_upperUpdateIndices_iff {n : ℕ} {f : Euc n → ℝ} {x v d : Euc n}
    {ε μ₁ ζ t₀ : ℝ} {i : ℕ} :
    i ∈ upperUpdateIndices f x v d ε μ₁ ζ t₀ ↔
      dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) = dgTplisTrial f x v d ε μ₁ ζ t₀ i := Iff.rfl

/-- When `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`, `i ∈ upperUpdateIndices f x v d ε μ₁ ζ t₀` holds if
and only if sufficient decrease fails strictly at `dgTplisTrial f x v d ε μ₁ ζ t₀ i`. -/
theorem mem_upperUpdateIndices_iff_lt {n : ℕ} {f : Euc n → ℝ} {x v d : Euc n}
    {ε μ₁ ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) {i : ℕ} :
    i ∈ upperUpdateIndices f x v d ε μ₁ ζ t₀ ↔
      μ₁ * dgTplisTrial f x v d ε μ₁ ζ t₀ i * ⟪v, d⟫_ℝ <
        f (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) - f x := by
  rw [mem_upperUpdateIndices_iff, dgTplisUpper_succ]
  have ht_lt_tu : dgTplisTrial f x v d ε μ₁ ζ t₀ i < dgTplisUpper f x v d ε μ₁ ζ t₀ i :=
    (dgTplisTrial_mem_Ioo f x v d μ₁ hζ ht₀ i).2
  split_ifs with hle
  · refine ⟨fun heq ↦ ?_, fun hlt ↦ (not_lt_of_ge hle hlt).elim⟩; linarith
  · exact ⟨fun _ ↦ lt_of_not_ge hle, fun _ ↦ rfl⟩

/-- Strict antitonicity of `i ↦ dgTplisTrial f x v d ε μ₁ ζ t₀ i - tStar` on
`upperUpdateIndices f x v d ε μ₁ ζ t₀` when `ζ ∈ (0, 1 / 2)` and `t₀ ∈ (0, ε)`. -/
theorem strictAntiOn_dgTplisTrial_sub {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    {ε : ℝ} (μ₁ : ℝ) {ζ t₀ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) ε) (tStar : ℝ) :
    StrictAntiOn (fun i ↦ dgTplisTrial f x v d ε μ₁ ζ t₀ i - tStar)
      (upperUpdateIndices f x v d ε μ₁ ζ t₀) := by
  intro i hi j hj hij
  have hAnti := antitone_dgTplisUpper f x v d μ₁ hζ ht₀
  have hi_eq : dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) = dgTplisTrial f x v d ε μ₁ ζ t₀ i := hi
  have hj_lt : dgTplisTrial f x v d ε μ₁ ζ t₀ j < dgTplisUpper f x v d ε μ₁ ζ t₀ j :=
    (dgTplisTrial_mem_Ioo f x v d μ₁ hζ ht₀ j).2
  have hle : dgTplisUpper f x v d ε μ₁ ζ t₀ j ≤ dgTplisUpper f x v d ε μ₁ ζ t₀ (i + 1) :=
    hAnti (Nat.succ_le_of_lt hij)
  exact sub_lt_sub_right (hj_lt.trans_le (hle.trans_eq hi_eq)) tStar

/-- If `DG-TPLiS` never terminates for locally Lipschitz `f`, `tLow ∈ (0, ε)`, `ζ ∈ (0, 1 / 2)`,
`0 < p`, and `t₀ ∈ (tLow, ε)`, then `upperUpdateIndices f x v d ε μ₁ ζ t₀` is infinite. -/
theorem infinite_upperUpdateIndices {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x v d : Euc n} {ε tLow μ₁ μ₂ ζ t₀ : ℝ} {p : ℕ} (htLow : tLow ∈ Set.Ioo (0 : ℝ) ε)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hp : 0 < p) (ht₀ : t₀ ∈ Set.Ioo tLow ε)
    {g : ℕ → Euc n} (hNonTerm : ∀ i, ¬ DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) :
    (upperUpdateIndices f x v d ε μ₁ ζ t₀).Infinite := by
  have ht₀_pos : 0 < t₀ := htLow.1.trans ht₀.1
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) ε := ⟨ht₀_pos, ht₀.2⟩
  set I := upperUpdateIndices f x v d ε μ₁ ζ t₀
  have hne : I.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0_notMem : (0 : ℕ) ∉ I := by simp [hemp]
    have hdec0 : f (x + t₀ • d) - f x ≤ μ₁ * t₀ * ⟪v, d⟫_ℝ := by
      simpa using not_lt.1 ((mem_upperUpdateIndices_iff_lt hζ ht₀_mem (i := 0)).not.1 h0_notMem)
    have haux_p : dgTplisAuxStep t₀ p p = t₀ := dgTplisAuxStep_self ht₀_pos hp
    refine hNonTerm p (Or.inl (isSeriousStepAt_iff.2 ⟨?_, ?_⟩))
    · rw [haux_p]; exact hdec0
    · rw [haux_p]; exact ht₀.1.le
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S : Finset ℕ := hfin.toFinset
  have hSne : S.Nonempty := hfin.toFinset_nonempty.2 hne
  let j : ℕ := S.max' hSne
  have hj_mem : j ∈ I := hfin.mem_toFinset.1 (Finset.max'_mem S hSne)
  have hj_max : ∀ k ∈ I, k ≤ j := fun k hk ↦ Finset.le_max' S k (hfin.mem_toFinset.2 hk)
  have hconst :
      ∀ m : ℕ, dgTplisUpper f x v d ε μ₁ ζ t₀ (j + 1 + m) =
        dgTplisTrial f x v d ε μ₁ ζ t₀ j := by
    intro m; induction m with
    | zero => exact hj_mem
    | succ m ih =>
      have hnotMem : j + 1 + m ∉ I := fun hm ↦ by have := hj_max (j + 1 + m) hm; omega
      rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, dgTplisUpper_succ]
      split_ifs with hdec
      · exact ih
      · exact (hnotMem ((mem_upperUpdateIndices_iff_lt hζ ht₀_mem).2 (lt_of_not_ge hdec))).elim
  obtain ⟨tStar, _, _, _, htu_lim, _, _, htStar_mem⟩ :=
    exists_dgTplis_limit hf x v d μ₁ hζ ht₀_mem
  have hshift_lim : Filter.Tendsto (fun m : ℕ ↦ dgTplisUpper f x v d ε μ₁ ζ t₀ (m + (j + 1)))
      Filter.atTop (nhds tStar) :=
    (Filter.tendsto_add_atTop_iff_nat (j + 1)).2 htu_lim
  have hconst_lim : Filter.Tendsto (fun m : ℕ ↦ dgTplisUpper f x v d ε μ₁ ζ t₀ (m + (j + 1)))
      Filter.atTop (nhds (dgTplisTrial f x v d ε μ₁ ζ t₀ j)) :=
    tendsto_const_nhds.congr fun m ↦ by rw [Nat.add_comm m (j + 1), hconst m]
  have htj_eq : dgTplisTrial f x v d ε μ₁ ζ t₀ j = tStar :=
    tendsto_nhds_unique hconst_lim hshift_lim
  have hfail := (mem_upperUpdateIndices_iff_lt hζ ht₀_mem).1 hj_mem
  rw [htj_eq] at hfail
  exact not_lt_of_ge htStar_mem.2 hfail

/-- For every nonterminating run and limit `tStar` of `dgTplisUpper`, every index
`i ∈ upperUpdateIndices f x v d ε μ₁ ζ t₀` satisfies `tStar < dgTplisTrial f x v d ε μ₁ ζ t₀ i`. -/
theorem lt_dgTplisTrial_of_mem_upperUpdateIndices {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {x v d : Euc n} {ε tLow μ₁ μ₂ ζ t₀ : ℝ} {p : ℕ}
    (htLow : tLow ∈ Set.Ioo (0 : ℝ) ε) (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hp : 0 < p)
    (ht₀ : t₀ ∈ Set.Ioo tLow ε) {g : ℕ → Euc n}
    (hNonTerm : ∀ i, ¬ DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) {tStar : ℝ}
    (htu : Filter.Tendsto (dgTplisUpper f x v d ε μ₁ ζ t₀) Filter.atTop (nhds tStar))
    {i : ℕ} (hi : i ∈ upperUpdateIndices f x v d ε μ₁ ζ t₀) :
    tStar < dgTplisTrial f x v d ε μ₁ ζ t₀ i := by
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) ε := ⟨htLow.1.trans ht₀.1, ht₀.2⟩
  obtain ⟨j, hj, hij⟩ := (infinite_upperUpdateIndices hf htLow hζ hp ht₀ hNonTerm).exists_gt i
  have hAnti := antitone_dgTplisUpper f x v d μ₁ hζ ht₀_mem
  have htStar_le : tStar ≤ dgTplisUpper f x v d ε μ₁ ζ t₀ (j + 1) :=
    le_of_tendsto htu (Filter.eventually_atTop.2 ⟨j + 1, fun k hk ↦ hAnti hk⟩)
  have hj_eq : dgTplisUpper f x v d ε μ₁ ζ t₀ (j + 1) = dgTplisTrial f x v d ε μ₁ ζ t₀ j := hj
  have hstrict := strictAntiOn_dgTplisTrial_sub f x v d μ₁ hζ ht₀_mem 0 hi hj hij
  simp only [sub_zero] at hstrict
  exact (htStar_le.trans_eq hj_eq).trans_lt hstrict

/-! ### Directional Consistency and Finite Termination of DG-TPLiS -/

/-- Subsequential directional secant-subgradient consistency along an index set `J : Set ℕ` in
`EReal`: `liminf_{i ∈ J} (f(z + h_i d) - f(z)) / h_i ≤ limsup_{i ∈ J} ⟪g_i, d⟫_ℝ`. -/
@[expose] def IsDirSeqConsistent {n : ℕ} (f : Euc n → ℝ) (z d : Euc n) (J : Set ℕ) (h : ℕ → ℝ)
    (g : ℕ → Euc n) : Prop :=
  Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal))
      (Filter.atTop ⊓ Filter.principal J) ≤
    Filter.limsup (fun i ↦ ((⟪g i, d⟫_ℝ : ℝ) : EReal))
      (Filter.atTop ⊓ Filter.principal J)
/-- Definitional unfolding of `IsDirSeqConsistent`. -/
theorem isDirSeqConsistent_def {n : ℕ} (f : Euc n → ℝ) (z d : Euc n) (J : Set ℕ)
    (h : ℕ → ℝ) (g : ℕ → Euc n) :
    IsDirSeqConsistent f z d J h g =
      (Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal))
          (Filter.atTop ⊓ Filter.principal J) ≤
        Filter.limsup (fun i ↦ ((⟪g i, d⟫_ℝ : ℝ) : EReal))
          (Filter.atTop ⊓ Filter.principal J)) := rfl
/-- Logical characterization of `IsDirSeqConsistent`. -/
@[simp, grind =] theorem isDirSeqConsistent_iff {n : ℕ} {f : Euc n → ℝ} {z d : Euc n}
    {J : Set ℕ} {h : ℕ → ℝ} {g : ℕ → Euc n} :
    IsDirSeqConsistent f z d J h g ↔
      Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal))
          (Filter.atTop ⊓ Filter.principal J) ≤
        Filter.limsup (fun i ↦ ((⟪g i, d⟫_ℝ : ℝ) : EReal))
          (Filter.atTop ⊓ Filter.principal J) := Iff.rfl

/-- Vanishing-step discrete-gradient directional consistency for fixed `(zInf, ω)`: whenever
`h_i ↓ 0` and `lam_i → 0⁺` along an infinite index set `J` and `g_i` belongs to
`discreteGradientSetParam f zInf ω (z + h_i • d) (lam_i)`, `IsDirSeqConsistent` holds. -/
@[expose] def IsVanishingDGDirConsistent {n : ℕ} (f : Euc n → ℝ) (zInf : ℝ → ℝ) (ω : ℝ) : Prop :=
  ∀ d : Euc n, d ≠ 0 →
    ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
      ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
        Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
        ∀ lam : ℕ → ℝ, ∀ g : ℕ → Euc n,
          (∀ i ∈ J, 0 < lam i ∧
            g i ∈ discreteGradientSetParam f zInf ω (z + h i • d) (lam i)) →
          Filter.Tendsto lam (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
          IsDirSeqConsistent f z d J h g
/-- Definitional unfolding of `IsVanishingDGDirConsistent`. -/
theorem isVanishingDGDirConsistent_def {n : ℕ} (f : Euc n → ℝ) (zInf : ℝ → ℝ) (ω : ℝ) :
    IsVanishingDGDirConsistent f zInf ω =
      (∀ d : Euc n, d ≠ 0 →
        ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
          ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
            Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
            ∀ lam : ℕ → ℝ, ∀ g : ℕ → Euc n,
              (∀ i ∈ J, 0 < lam i ∧
                g i ∈ discreteGradientSetParam f zInf ω (z + h i • d) (lam i)) →
              Filter.Tendsto lam (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
              IsDirSeqConsistent f z d J h g) := rfl
/-- Logical characterization of `IsVanishingDGDirConsistent`. -/
@[simp, grind =] theorem isVanishingDGDirConsistent_iff {n : ℕ} {f : Euc n → ℝ}
    {zInf : ℝ → ℝ} {ω : ℝ} :
    IsVanishingDGDirConsistent f zInf ω ↔
      ∀ d : Euc n, d ≠ 0 →
        ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
          ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
            Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
            ∀ lam : ℕ → ℝ, ∀ g : ℕ → Euc n,
              (∀ i ∈ J, 0 < lam i ∧
                g i ∈ discreteGradientSetParam f zInf ω (z + h i • d) (lam i)) →
              Filter.Tendsto lam (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
              IsDirSeqConsistent f z d J h g := Iff.rfl

/-- Fixed-step discrete-gradient directional consistency allowing arbitrary positive sequences
`lam_i > 0` (such as constant `lam_i = lam_k`) without requiring `lam_i → 0`. -/
@[expose] def IsFixedStepDGDirConsistent {n : ℕ} (f : Euc n → ℝ) (zInf : ℝ → ℝ) (ω : ℝ) : Prop :=
  ∀ d : Euc n, d ≠ 0 →
    ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
      ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
        Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
        ∀ lam : ℕ → ℝ, ∀ g : ℕ → Euc n,
          (∀ i ∈ J, 0 < lam i ∧
            g i ∈ discreteGradientSetParam f zInf ω (z + h i • d) (lam i)) →
          IsDirSeqConsistent f z d J h g
/-- Definitional unfolding of `IsFixedStepDGDirConsistent`. -/
theorem isFixedStepDGDirConsistent_def {n : ℕ} (f : Euc n → ℝ) (zInf : ℝ → ℝ) (ω : ℝ) :
    IsFixedStepDGDirConsistent f zInf ω =
      (∀ d : Euc n, d ≠ 0 →
        ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
          ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
            Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
            ∀ lam : ℕ → ℝ, ∀ g : ℕ → Euc n,
              (∀ i ∈ J, 0 < lam i ∧
                g i ∈ discreteGradientSetParam f zInf ω (z + h i • d) (lam i)) →
              IsDirSeqConsistent f z d J h g) := rfl
/-- Logical characterization of `IsFixedStepDGDirConsistent`. -/
@[simp, grind =] theorem isFixedStepDGDirConsistent_iff {n : ℕ} {f : Euc n → ℝ}
    {zInf : ℝ → ℝ} {ω : ℝ} :
    IsFixedStepDGDirConsistent f zInf ω ↔
      ∀ d : Euc n, d ≠ 0 →
        ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
          ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
            Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
            ∀ lam : ℕ → ℝ, ∀ g : ℕ → Euc n,
              (∀ i ∈ J, 0 < lam i ∧
                g i ∈ discreteGradientSetParam f zInf ω (z + h i • d) (lam i)) →
              IsDirSeqConsistent f z d J h g := Iff.rfl

/-- `IsFixedStepDGDirConsistent` implies `IsVanishingDGDirConsistent`. -/
theorem IsFixedStepDGDirConsistent.isVanishingDGDirConsistent {n : ℕ}
    {f : Euc n → ℝ} {zInf : ℝ → ℝ} {ω : ℝ} (h : IsFixedStepDGDirConsistent f zInf ω) :
    IsVanishingDGDirConsistent f zInf ω :=
  fun d hd z J hJ hseq hh_pos hh_anti hh_lim lam g hlg _ ↦
    h d hd z J hJ hseq hh_pos hh_anti hh_lim lam g hlg

private lemma inf_principal_neBot_of_infinite {J : Set ℕ} (hJ : J.Infinite) :
    (Filter.atTop ⊓ Filter.principal J).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hU
  obtain ⟨m, hmJ, hmgt⟩ := hJ.exists_gt N
  exact ⟨m, hN m hmgt.le, hmJ⟩

/-- Finite inner-loop termination of `DG-TPLiS` under local Lipschitz continuity, admissible step
and slope parameters, descent orientation `⟪v, d⟫_ℝ < 0`, and directional consistency along trial
points. -/
theorem exists_dgTplis_termination {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x v d : Euc n} {ε tLow μ₁ μ₂ ζ t₀ : ℝ} {p : ℕ} (htLow : tLow ∈ Set.Ioo (0 : ℝ) ε)
    (hp : 0 < p) (hμ₁₂ : μ₁ < μ₂) (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo tLow ε) (hq : ⟪v, d⟫_ℝ < 0) {g : ℕ → Euc n}
    (hCons : ∀ z : Euc n, ∀ J : Set ℕ, J.Infinite →
      ∀ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) → AntitoneOn h J →
        Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) →
        (∀ i ∈ J, z + h i • d = x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) →
        IsDirSeqConsistent f z d J h g) :
    ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i := by
  by_contra hNo
  push Not at hNo
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) ε := ⟨htLow.1.trans ht₀.1, ht₀.2⟩
  obtain ⟨tStar, _, _, _, htu_lim, _, ht_lim, htStar_mem⟩ :=
    exists_dgTplis_limit hf x v d μ₁ hζ ht₀_mem
  set J := upperUpdateIndices f x v d ε μ₁ ζ t₀
  have hJ_inf : J.Infinite := infinite_upperUpdateIndices hf htLow hζ hp ht₀ hNo
  set z : Euc n := x + tStar • d
  set h : ℕ → ℝ := fun i ↦ dgTplisTrial f x v d ε μ₁ ζ t₀ i - tStar
  have hh_pos : ∀ i ∈ J, 0 < h i := fun i hi ↦
    sub_pos.2 (lt_dgTplisTrial_of_mem_upperUpdateIndices hf htLow hζ hp ht₀ hNo htu_lim hi)
  have hh_anti : AntitoneOn h J :=
    (strictAntiOn_dgTplisTrial_sub f x v d μ₁ hζ ht₀_mem tStar).antitoneOn
  have hh_lim : Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) := by
    have hfull : Filter.Tendsto h Filter.atTop (nhds (tStar - tStar)) :=
      ht_lim.sub tendsto_const_nhds
    rw [sub_self] at hfull
    exact hfull.mono_left inf_le_left
  have hpt : ∀ i ∈ J, z + h i • d = x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d := fun i _ ↦ by
    simp only [z, h, add_assoc, ← add_smul, add_sub_cancel]
  have hseq := hCons z J hJ_inf h hh_pos hh_anti hh_lim hpt
  rw [isDirSeqConsistent_iff] at hseq
  set L := Filter.atTop ⊓ Filter.principal J
  have hlow : ((μ₁ * ⟪v, d⟫_ℝ : ℝ) : EReal) ≤
      Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal)) L := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    refine Filter.eventually_inf_principal.2 (.of_forall fun i hi ↦ ?_)
    rw [EReal.coe_le_coe_iff]
    have hfail := (mem_upperUpdateIndices_iff_lt hζ ht₀_mem).1 hi
    have htStar_le := htStar_mem.2
    have hdiff_gt : μ₁ * h i * ⟪v, d⟫_ℝ < f (z + h i • d) - f z := by
      rw [hpt i hi]
      have h1 : μ₁ * h i * ⟪v, d⟫_ℝ =
          μ₁ * dgTplisTrial f x v d ε μ₁ ζ t₀ i * ⟪v, d⟫_ℝ - μ₁ * tStar * ⟪v, d⟫_ℝ := by
        dsimp [h]; ring
      dsimp [z]; linarith
    exact ((lt_div_iff₀ (hh_pos i hi)).2 (by linarith)).le
  have hhigh : Filter.limsup (fun i ↦ ((⟪g i, d⟫_ℝ : ℝ) : EReal)) L ≤
      ((μ₂ * ⟪v, d⟫_ℝ : ℝ) : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun i ↦ ?_)
    rw [EReal.coe_le_coe_iff]
    exact (lt_of_not_ge fun henr ↦ hNo i (Or.inr henr)).le
  have hle_real : μ₁ * ⟪v, d⟫_ℝ ≤ μ₂ * ⟪v, d⟫_ℝ :=
    EReal.coe_le_coe_iff.1 ((hlow.trans hseq).trans hhigh)
  linarith [mul_lt_mul_of_neg_right hμ₁₂ hq]

/-- First inner iteration index at which `DG-TPLiS` satisfies `DGTPLiSTerminatesAt`. -/
@[expose] noncomputable def dgTplisFirstStep {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (g : ℕ → Euc n)
    (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) : ℕ :=
  @Nat.find _ (Classical.decPred _) hTerm
/-- Definitional unfolding of `dgTplisFirstStep`. -/
theorem dgTplisFirstStep_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ μ₂ : ℝ)
    (p : ℕ) (g : ℕ → Euc n) (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) :
    dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm =
      @Nat.find _ (Classical.decPred _) hTerm := rfl

/-- `dgTplisFirstStep` satisfies `DGTPLiSTerminatesAt`. -/
theorem dgTplisFirstStep_spec {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ μ₂ : ℝ)
    (p : ℕ) (g : ℕ → Euc n) (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) :
    DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g
      (dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm) :=
  @Nat.find_spec _ (Classical.decPred _) hTerm

/-- Minimality of `dgTplisFirstStep`: no strictly earlier index satisfies `DGTPLiSTerminatesAt`. -/
theorem not_dgTplisTerminatesAt_of_lt_dgTplisFirstStep {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (g : ℕ → Euc n)
    (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i)
    {j : ℕ} (hj : j < dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm) :
    ¬ DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g j :=
  @Nat.find_min _ (Classical.decPred _) hTerm j hj

/-- Returned output pair `(s_k, I_k)` of `DG-TPLiS` at `i = dgTplisFirstStep`: `I_k = true`
indicates a serious step `x + dgTplisAuxStep t₀ p i • d`, and `I_k = false` indicates an
enrichment discrete gradient `g i`. -/
@[expose] noncomputable def dgTplisOutput {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n)
    (t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (g : ℕ → Euc n)
    (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) : Euc n × Bool :=
  let i := dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm
  @ite _ (IsSeriousStepAt f x v d t₀ tLow μ₁ p i) (Classical.propDecidable _)
    (x + dgTplisAuxStep t₀ p i • d, true)
    (g i, false)
/-- Definitional unfolding of `dgTplisOutput`. -/
theorem dgTplisOutput_def {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ μ₂ : ℝ)
    (p : ℕ) (g : ℕ → Euc n) (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) :
    dgTplisOutput f x v d t₀ tLow μ₁ μ₂ p g hTerm =
      let i := dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm
      @ite _ (IsSeriousStepAt f x v d t₀ tLow μ₁ p i) (Classical.propDecidable _)
        (x + dgTplisAuxStep t₀ p i • d, true)
        (g i, false) := rfl

/-- Output specification for `dgTplisOutput`: either `I_k = true` with a serious step satisfying
sufficient decrease and `tLow ≤ dgTplisAuxStep t₀ p i`, or `I_k = false` with an enrichment vector
satisfying `μ₂ * ⟪v, d⟫_ℝ ≤ ⟪s_k, d⟫_ℝ`. -/
theorem dgTplisOutput_spec {n : ℕ} (f : Euc n → ℝ) (x v d : Euc n) (t₀ tLow μ₁ μ₂ : ℝ)
    (p : ℕ) (g : ℕ → Euc n) (hTerm : ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i) :
    let out := dgTplisOutput f x v d t₀ tLow μ₁ μ₂ p g hTerm
    let i := dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm
    (out.2 = true ∧ out.1 = x + dgTplisAuxStep t₀ p i • d ∧
        f out.1 - f x ≤ μ₁ * dgTplisAuxStep t₀ p i * ⟪v, d⟫_ℝ ∧
        tLow ≤ dgTplisAuxStep t₀ p i) ∨
      (out.2 = false ∧ out.1 = g i ∧ μ₂ * ⟪v, d⟫_ℝ ≤ ⟪out.1, d⟫_ℝ) := by
  dsimp only [dgTplisOutput]
  set i := dgTplisFirstStep f x v d t₀ tLow μ₁ μ₂ p g hTerm
  have hspec := dgTplisFirstStep_spec f x v d t₀ tLow μ₁ μ₂ p g hTerm
  split_ifs with hser
  · exact Or.inl ⟨rfl, rfl, hser.1, hser.2⟩
  · rcases hspec with h1 | henr
    · exact (hser h1).elim
    · exact Or.inr ⟨rfl, rfl, henr⟩

/-- Every continuously differentiable function `f : EuclideanSpace ℝ (Fin n) → ℝ` (`[NeZero n]`)
satisfies `IsVanishingDGDirConsistent f zInf ω` for any `zInf ∈ posInfinitesimals` and
`ω ∈ (0, 1]`. -/
theorem isVanishingDGDirConsistent_of_contDiff {n : ℕ} [NeZero n] {f : Euc n → ℝ}
    (hf : ContDiff ℝ 1 f) {zInf : ℝ → ℝ} (hzInf : zInf ∈ posInfinitesimals)
    {ω : ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1) :
    IsVanishingDGDirConsistent f zInf ω := by
  have hApprox := isClarkeDGConsistent_iff.1 (isClarkeDGConsistent_of_contDiff hf hzInf hω)
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_grad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  intro d hd z J hJ h hh_pos _ hh_lim lam g hlg hlam_lim
  set L := Filter.atTop ⊓ Filter.principal J
  have hL_neBot : L.NeBot := inf_principal_neBot_of_infinite hJ
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hsec_tendsto : Filter.Tendsto (fun i ↦ (f (z + h i • d) - f z) / h i)
      L (nhds ⟪gradient f z, d⟫_ℝ) := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    have hcomp :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa using (hdiff z).hasFDerivAt) hline
    simp only [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hcomp
    have hh_nhdsWithin : Filter.Tendsto h L (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hh_lim, Filter.eventually_inf_principal.2 (.of_forall hh_pos)⟩
    refine (hcomp.tendsto_slope_zero_right.comp hh_nhdsWithin).congr' ?_
    filter_upwards [Filter.eventually_inf_principal.2 (.of_forall hh_pos)] with i _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hdg_tendsto : Filter.Tendsto (fun i ↦ ⟪g i, d⟫_ℝ) L (nhds ⟪gradient f z, d⟫_ℝ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη_pos : 0 < ε / (2 * ‖d‖) := div_pos hε (mul_pos zero_lt_two hd_pos)
    obtain ⟨r, hr_pos, hr_grad⟩ :=
      Metric.continuousAt_iff.1 (hcont_grad.continuousAt (x := z)) _ hη_pos
    set δ : ℝ := min (r / 2) (ε / (2 * ‖d‖))
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) hη_pos
    obtain ⟨lam₀, hlam₀_pos, ρ, hρ_pos, hinc⟩ := hApprox z δ hδ_pos
    have hev_h : ∀ᶠ i in L, z + h i • d ∈ Metric.ball z ρ := by
      have hlim_ray : Filter.Tendsto (fun i ↦ z + h i • d) L (nhds z) := by
        simpa using tendsto_const_nhds.add (hh_lim.smul_const d)
      exact hlim_ray.eventually (Metric.ball_mem_nhds z hρ_pos)
    have hev_lam : ∀ᶠ i in L, lam i < lam₀ := hlam_lim.eventually (Iio_mem_nhds hlam₀_pos)
    filter_upwards [hev_h, hev_lam, Filter.eventually_inf_principal.2 (.of_forall hlg)]
      with i hy_ball hlam_lt ⟨hlam_pos, hgi_mem⟩
    obtain ⟨u, hu_ball, b, hb_ball, hgi_eq⟩ := hinc _ hy_ball _ ⟨hlam_pos, hlam_lt⟩ hgi_mem
    obtain ⟨w, hw_cb, hwu⟩ := NonsmoothOptimization.mem_clarkeGradBall_iff.1 hu_ball
    have hstrict_w : HasStrictFDerivAt f (InnerProductSpace.toDual ℝ (Euc n) (gradient f w)) w := by
      simpa [gradient] using (hf.contDiffAt (x := w)).hasStrictFDerivAt_fderiv one_ne_zero
    rw [hstrict_w.clarkeGradSet_eq_singleton, Set.mem_singleton_iff] at hwu
    subst hwu
    have hw_r : dist w z < r :=
      (Metric.mem_closedBall.1 hw_cb).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hgrad_lt : ‖gradient f w - gradient f z‖ < ε / (2 * ‖d‖) := by
      simpa [dist_eq_norm] using hr_grad hw_r
    have hb_norm : ‖b‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hb_ball
    have hb_le : ‖b‖ ≤ ε / (2 * ‖d‖) := hb_norm.trans (min_le_right _ _)
    have hdiff_norm : ‖g i - gradient f z‖ < ε / ‖d‖ := by
      rw [← hgi_eq, show gradient f w + b - gradient f z = (gradient f w - gradient f z) + b by
        abel]
      calc ‖(gradient f w - gradient f z) + b‖
          ≤ ‖gradient f w - gradient f z‖ + ‖b‖ := norm_add_le _ _
        _ < ε / (2 * ‖d‖) + ε / (2 * ‖d‖) := add_lt_add_of_lt_of_le hgrad_lt hb_le
        _ = ε / ‖d‖ := by ring
    rw [Real.dist_eq, ← inner_sub_left]
    calc |⟪g i - gradient f z, d⟫_ℝ|
        ≤ ‖g i - gradient f z‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ < (ε / ‖d‖) * ‖d‖ := mul_lt_mul_of_pos_right hdiff_norm hd_pos
      _ = ε := div_mul_cancel₀ ε hd_pos.ne'
  rw [isDirSeqConsistent_iff]
  have h1 : Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal)) L =
      ((⟪gradient f z, d⟫_ℝ : ℝ) : EReal) :=
    ((EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp hsec_tendsto).liminf_eq
  have h2 : Filter.limsup (fun i ↦ ((⟪g i, d⟫_ℝ : ℝ) : EReal)) L =
      ((⟪gradient f z, d⟫_ℝ : ℝ) : EReal) :=
    ((EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp hdg_tendsto).limsup_eq
  rw [h1, h2]

/-- Unconditional finite termination of `DG-TPLiS` under `IsVanishingDGDirConsistent` when the
inner discretization steps satisfy `0 < lam i` and `Tendsto lam atTop (nhds 0)`. -/
theorem exists_dgTplis_termination_of_vanishing_lambda {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {zInf : ℝ → ℝ} {ω : ℝ}
    (hCons : IsVanishingDGDirConsistent f zInf ω)
    {x v d : Euc n} {ε tLow μ₁ μ₂ ζ t₀ : ℝ} {p : ℕ} (htLow : tLow ∈ Set.Ioo (0 : ℝ) ε)
    (hp : 0 < p) (hμ₁₂ : μ₁ < μ₂) (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht₀ : t₀ ∈ Set.Ioo tLow ε) (hq : ⟪v, d⟫_ℝ < 0)
    {lam : ℕ → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_lim : Filter.Tendsto lam Filter.atTop (nhds 0))
    {g : ℕ → Euc n}
    (hg : ∀ i, g i ∈ discreteGradientSetParam f zInf ω
      (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) (lam i)) :
    ∃ i, DGTPLiSTerminatesAt f x v d t₀ tLow μ₁ μ₂ p g i := by
  have hd : d ≠ 0 := fun h0 ↦ by simp [h0] at hq
  refine exists_dgTplis_termination hf htLow hp hμ₁₂ hζ ht₀ hq
    fun z J hJ h hh_pos hh_anti hh_lim hpt ↦ ?_
  refine hCons d hd z J hJ h hh_pos hh_anti hh_lim lam g (fun i hi ↦ ⟨hlam_pos i, ?_⟩)
    (hlam_lim.mono_left inf_le_left)
  rw [hpt i hi]
  exact hg i

/-! ### Disproofs for Constant Inner Step Size -/

private lemma sgn_ray_le_of_fixedStepDGDirConsistency {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {zInf : ℝ → ℝ} {ω : ℝ}
    (hCons : IsFixedStepDGDirConsistent f zInf ω)
    {w : Euc n} (hw : DifferentiableAt ℝ f w) (u : Euc n) (hu : u ∈ unitDirections n)
    {i₀ : Fin n} (hi₀ : IsMaxAbsCoord u i₀) {lam s : ℝ} (hlam : 0 < lam) (hs : s ≠ 0) :
    s * ⟪gradient f w, u⟫_ℝ ≤ s * ((f (w + lam • u) - f w) / lam) := by
  let vtx : Euc n := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
  have hvtx : vtx ∈ hypercubeVertices n := mem_hypercubeVertices_iff.2 fun _ ↦ by simp [vtx]
  have hu_ne : u ≠ 0 := by
    rw [← norm_ne_zero_iff, mem_unitDirections_iff.1 hu]; exact one_ne_zero
  have hd_ne : s • u ≠ 0 := smul_ne_zero hs hu_ne
  have hui₀_ne : u i₀ ≠ 0 := coord_ne_zero_of_isMaxAbsCoord hu hi₀
  set J : Set ℕ := Set.univ
  have hJ_inf : J.Infinite := Set.infinite_univ
  let h : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
  have hh_pos : ∀ i ∈ J, 0 < h i := fun i _ ↦ by dsimp [h]; positivity
  have hh_anti : AntitoneOn h J := fun i _ j _ hij ↦ by
    dsimp [h]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hh_lim_top : Filter.Tendsto h Filter.atTop (nhds 0) := by
    simpa [h, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hL_eq : Filter.atTop ⊓ Filter.principal J = (Filter.atTop : Filter ℕ) := by simp [J]
  have hh_lim : Filter.Tendsto h (Filter.atTop ⊓ Filter.principal J) (nhds 0) := by rwa [hL_eq]
  have hh_nhdsWithin : Filter.Tendsto h Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hh_lim_top, .of_forall fun i ↦ hh_pos i trivial⟩
  let gSeq : ℕ → Euc n := fun i ↦ discreteGradient f (w + h i • (s • u)) u vtx zInf lam ω i₀
  have hg_mem : ∀ i ∈ J, 0 < lam ∧
      gSeq i ∈ discreteGradientSetParam f zInf ω (w + h i • (s • u)) lam := fun i _ ↦ by
    refine ⟨hlam, ?_⟩
    rw [discreteGradientSetParam_def]
    exact subset_closure (subset_convexHull ℝ _ ⟨u, hu, i₀, hi₀, vtx, hvtx, rfl⟩)
  have hcons := hCons (s • u) hd_ne w J hJ_inf h hh_pos hh_anti hh_lim (fun _ ↦ lam) gSeq hg_mem
  rw [isDirSeqConsistent_iff, hL_eq] at hcons
  have hsec_lim : Filter.Tendsto (fun i ↦ (f (w + h i • (s • u)) - f w) / h i)
      Filter.atTop (nhds (s * ⟪gradient f w, u⟫_ℝ)) := by
    have hline : HasDerivAt (fun t : ℝ ↦ w + t • (s • u)) (s • u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (s • u)).const_add w
    have hcomp :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa using hw.hasFDerivAt) hline
    simp only [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_right] at hcomp
    refine (hcomp.tendsto_slope_zero_right.comp hh_nhdsWithin).congr fun i ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hg_lim : Filter.Tendsto (fun i ↦ ⟪gSeq i, s • u⟫_ℝ) Filter.atTop
      (nhds (s * ((f (w + lam • u) - f w) / lam))) := by
    have hcont := hf.continuous
    have hy : Filter.Tendsto (fun i ↦ w + h i • (s • u)) Filter.atTop (nhds w) := by
      simpa using (tendsto_const_nhds.add (hh_lim_top.smul_const (s • u)))
    have hy_lam : Filter.Tendsto (fun i ↦ (w + h i • (s • u)) + lam • u)
        Filter.atTop (nhds (w + lam • u)) := hy.add tendsto_const_nhds
    have hquot : Filter.Tendsto
        (fun i ↦ s * ((f ((w + h i • (s • u)) + lam • u) - f (w + h i • (s • u))) / lam))
        Filter.atTop (nhds (s * ((f (w + lam • u) - f w) / lam))) :=
      ((((hcont.tendsto _).comp hy_lam).sub ((hcont.tendsto _).comp hy)).div_const lam).const_mul s
    refine hquot.congr fun i ↦ ?_
    have hsec := sub_eq_mul_inner_discreteGradient f (w + h i • (s • u)) u vtx zInf ω
      hlam.ne' hui₀_ne
    rw [hsec, mul_div_cancel_left₀ _ hlam.ne', real_inner_smul_right, real_inner_comm]
  have h1 : Filter.liminf
      (fun i ↦ (((f (w + h i • (s • u)) - f w) / h i : ℝ) : EReal)) Filter.atTop =
      ((s * ⟪gradient f w, u⟫_ℝ : ℝ) : EReal) :=
    ((EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp hsec_lim).liminf_eq
  have h2 : Filter.limsup (fun i ↦ ((⟪gSeq i, s • u⟫_ℝ : ℝ) : EReal)) Filter.atTop =
      ((s * ((f (w + lam • u) - f w) / lam) : ℝ) : EReal) :=
    ((EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp hg_lim).limsup_eq
  rw [h1, h2, EReal.coe_le_coe_iff] at hcons
  exact hcons

private lemma affine_step_of_fixedStepDGDirConsistency {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {zInf : ℝ → ℝ} {ω : ℝ}
    (hCons : IsFixedStepDGDirConsistent f zInf ω)
    {w : Euc n} (hw : DifferentiableAt ℝ f w) (u : Euc n) (hu : u ∈ unitDirections n)
    {i₀ : Fin n} (hi₀ : IsMaxAbsCoord u i₀) {lam : ℝ} (hlam : 0 < lam) :
    f (w + lam • u) - f w = lam * ⟪gradient f w, u⟫_ℝ := by
  have h1 := sgn_ray_le_of_fixedStepDGDirConsistency hf hCons hw u hu hi₀ hlam one_ne_zero
  have h2 := sgn_ray_le_of_fixedStepDGDirConsistency hf hCons hw u hu hi₀ hlam
    (neg_ne_zero.2 one_ne_zero)
  have heq_div : (f (w + lam • u) - f w) / lam = ⟪gradient f w, u⟫_ℝ := by linarith
  linarith [(div_eq_iff hlam.ne').1 heq_div]

private lemma contradict_bounded_of_neg_grad {n : ℕ} {f : Euc n → ℝ}
    (hf : LocallyLipschitz f) {zInf : ℝ → ℝ} {ω : ℝ}
    (hCons : IsFixedStepDGDirConsistent f zInf ω)
    {x₀ w : Euc n} {R : ℝ} (hR : initialLevelSet f x₀ ⊆ Metric.closedBall (0 : Euc n) R)
    (hw : DifferentiableAt ℝ f w) (u : Euc n) (hu : u ∈ unitDirections n)
    {i₀ : Fin n} (hi₀ : IsMaxAbsCoord u i₀) (hc : ⟪gradient f w, u⟫_ℝ < 0) : False := by
  set c := ⟪gradient f w, u⟫_ℝ
  set lam : ℝ := max (max R 0 + ‖w‖ + 1) ((|f w - f x₀| + 1) / (-c))
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have haff := affine_step_of_fixedStepDGDirConsistency hf hCons hw u hu hi₀ hlam_pos
  have hle_fx₀ : f (w + lam • u) ≤ f x₀ := by
    have hmul_ge : |f w - f x₀| + 1 ≤ lam * (-c) :=
      (div_le_iff₀ (neg_pos.2 hc)).1 (le_max_right _ _)
    linarith [le_abs_self (f w - f x₀)]
  have hmem_cb := hR (mem_initialLevelSet_iff.2 hle_fx₀)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem_cb
  have htri : ‖lam • u‖ ≤ ‖w‖ + ‖w + lam • u‖ := by
    calc ‖lam • u‖ = ‖-w + (w + lam • u)‖ := by rw [neg_add_cancel_left]
      _ ≤ ‖-w‖ + ‖w + lam • u‖ := norm_add_le _ _
      _ = ‖w‖ + ‖w + lam • u‖ := by rw [norm_neg]
  rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, mem_unitDirections_iff.1 hu, mul_one] at htri
  have hlam_ge : max R 0 + ‖w‖ + 1 ≤ lam := le_max_left _ _
  linarith [le_max_left R 0]

/-- No locally Lipschitz function `f : EuclideanSpace ℝ (Fin n) → ℝ` (`[NeZero n]`) with a bounded
initial sublevel set `Bornology.IsBounded (initialLevelSet f x₀)` can satisfy
`IsFixedStepDGDirConsistent f zInf ω`. -/
theorem not_isFixedStepDGDirConsistent_of_isBounded_initialLevelSet {n : ℕ} [NeZero n]
    {f : Euc n → ℝ} (hf : LocallyLipschitz f) {x₀ : Euc n}
    (hbd : Bornology.IsBounded (initialLevelSet f x₀)) (zInf : ℝ → ℝ) (ω : ℝ) :
    ¬ IsFixedStepDGDirConsistent f zInf ω := by
  intro hCons
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let e₀ : Euc n := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).norm_eq_one i₀
  have he₀_unit : e₀ ∈ unitDirections n := mem_unitDirections_iff.2 he₀_norm
  have hne₀_unit : -e₀ ∈ unitDirections n := by rw [mem_unitDirections_iff, norm_neg, he₀_norm]
  have hi₀_pos : IsMaxAbsCoord e₀ i₀ := isMaxAbsCoord_iff.2 fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; exact le_rfl
    · simp [e₀, hj]
  have hi₀_neg : IsMaxAbsCoord (-e₀) i₀ := isMaxAbsCoord_iff.2 fun j ↦ by
    simp only [PiLp.neg_apply, abs_neg]
    exact isMaxAbsCoord_iff.1 hi₀_pos j
  have hdense : ∀ k : ℕ, ∃ z ∈ diffPoints f, z ∈ Metric.ball x₀ (((k : ℝ) + 1)⁻¹) := fun k ↦ by
    have hr_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    by_contra hno
    push Not at hno
    have hsub : Metric.ball x₀ (((k : ℝ) + 1)⁻¹) ⊆ (diffPoints f)ᶜ := fun z hz hzd ↦
      hno z hzd hz
    have hvol0 : MeasureTheory.volume (Metric.ball x₀ (((k : ℝ) + 1)⁻¹)) = 0 :=
      MeasureTheory.measure_mono_null hsub (measure_compl_diffPoints_eq_zero hf)
    exact (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.2 hr_pos)) hvol0
  choose z hz_diff hz_ball using hdense
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds x₀) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hz_ball k)).le)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc n)).1 hbd
  by_cases hnz : ∃ k : ℕ, ⟪gradient f (z k), e₀⟫_ℝ ≠ 0
  · obtain ⟨k, hck⟩ := hnz
    rcases lt_or_gt_of_ne hck with hc_neg | hc_pos
    · exact contradict_bounded_of_neg_grad hf hCons hR (mem_diffPoints_iff.1 (hz_diff k))
        e₀ he₀_unit hi₀_pos hc_neg
    · exact contradict_bounded_of_neg_grad hf hCons hR (mem_diffPoints_iff.1 (hz_diff k))
        (-e₀) hne₀_unit hi₀_neg (by rw [inner_neg_right]; linarith)
  · push Not at hnz
    set lam : ℝ := max R 0 + ‖x₀‖ + 1
    have hlam_pos : 0 < lam := by positivity
    have hconst_k : ∀ k : ℕ, f (z k + lam • e₀) = f (z k) := fun k ↦ by
      have haff := affine_step_of_fixedStepDGDirConsistency hf hCons
        (mem_diffPoints_iff.1 (hz_diff k)) e₀ he₀_unit hi₀_pos hlam_pos
      rw [hnz k, mul_zero] at haff
      linarith
    have hlim_l : Filter.Tendsto (fun k ↦ f (z k + lam • e₀)) Filter.atTop
        (nhds (f (x₀ + lam • e₀))) :=
      (hf.continuous.tendsto _).comp (hz_lim.add tendsto_const_nhds)
    have hlim_r : Filter.Tendsto (fun k ↦ f (z k)) Filter.atTop (nhds (f x₀)) :=
      (hf.continuous.tendsto _).comp hz_lim
    have heq_fx₀ : f (x₀ + lam • e₀) = f x₀ :=
      tendsto_nhds_unique hlim_l (hlim_r.congr fun k ↦ (hconst_k k).symm)
    have hmem_cb : x₀ + lam • e₀ ∈ Metric.closedBall (0 : Euc n) R :=
      hR (mem_initialLevelSet_iff.2 heq_fx₀.le)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem_cb
    have htri : ‖lam • e₀‖ ≤ ‖x₀‖ + ‖x₀ + lam • e₀‖ := by
      calc ‖lam • e₀‖ = ‖-x₀ + (x₀ + lam • e₀)‖ := by rw [neg_add_cancel_left]
        _ ≤ ‖-x₀‖ + ‖x₀ + lam • e₀‖ := norm_add_le _ _
        _ = ‖x₀‖ + ‖x₀ + lam • e₀‖ := by rw [norm_neg]
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, he₀_norm, mul_one] at htri
    dsimp [lam] at htri
    linarith [le_max_left R 0]

/-- Disproof of fixed-step directional consistency on the smooth `1`-Lipschitz coercive benchmark
`smoothHypotFun(x) = √(1 + ‖x‖^2)` with `(zInf, ω) = (fun t ↦ t ^ 2, 1)`. -/
theorem not_isFixedStepDGDirConsistent_smoothHypotFun :
    ¬ IsFixedStepDGDirConsistent smoothHypotFun (fun t ↦ t ^ 2) 1 :=
  not_isFixedStepDGDirConsistent_of_isBounded_initialLevelSet
    locallyLipschitz_smoothHypotFun (isBounded_initialLevelSet_smoothHypotFun 0) (fun t ↦ t ^ 2) 1

private lemma smoothHypotFun_first_axis (s : ℝ) :
    smoothHypotFun (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = Real.sqrt (1 + s ^ 2) := by
  rw [smoothHypotFun_def, norm_smul,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0,
    mul_one, Real.norm_eq_abs, sq_abs]

/-- Nontermination counterexample for `DG-TPLiS` with constant inner discretization step
`lam_{i+1} = lam_k` on `smoothHypotFun`: there exist admissible scalar parameters
`(ε, tLow, μ₁, μ₂, ζ, t₀)` and `p`, point `x`, step `lam_k > 0`, nonzero base discrete gradient `v`
at `x`, unit bounded-angle descent direction `d`, and constant-`lam_k` inner discrete-gradient
sequence `g = dgTplisInnerGrad ...` for which `DGTPLiSTerminatesAt` fails at every inner iteration
`i`. -/
theorem exists_nonterminating_dgTplis_const_lambda_smoothHypotFun :
    ∃ (ε tLow μ₁ μ₂ ζ t₀ : ℝ) (p : ℕ) (x d₀ e₀ d : Euc 2) (lam_k : ℝ) (i₀ : Fin 2),
      let v := discreteGradient smoothHypotFun x d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 i₀
      let g := dgTplisInnerGrad smoothHypotFun x v d ε μ₁ ζ t₀
        (fun _ ↦ d₀) (fun _ ↦ e₀) (fun _ t ↦ t ^ 2) (fun _ ↦ lam_k) (fun _ ↦ 1) (fun _ ↦ i₀)
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ tLow ∈ Set.Ioo (0 : ℝ) ε ∧
      0 < μ₁ ∧ μ₁ < μ₂ ∧ μ₂ < 1 ∧ ζ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      0 < p ∧ t₀ ∈ Set.Ioo tLow ε ∧ 0 < lam_k ∧
      d₀ ∈ unitDirections 2 ∧ IsMaxAbsCoord d₀ i₀ ∧ e₀ ∈ hypercubeVertices 2 ∧
      v ≠ 0 ∧ ‖d‖ = 1 ∧ ⟪v, d⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖v‖ ∧ -(1 / 2 : ℝ) * ‖v‖ < 0 ∧
      ∀ i, ¬ DGTPLiSTerminatesAt smoothHypotFun x v d t₀ tLow μ₁ μ₂ p g i := by
  let ε : ℝ := 1 / 2; let tLow : ℝ := 1 / 8; let μ₁ : ℝ := 1 / 4; let μ₂ : ℝ := 1 / 2
  let ζ : ℝ := 1 / 4; let t₀ : ℝ := 1 / 4; let p : ℕ := 1
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by simp [ε]; norm_num
  have htLow : tLow ∈ Set.Ioo (0 : ℝ) ε := by simp [tLow, ε]; norm_num
  have hμ₁ : 0 < μ₁ := by norm_num [μ₁]
  have hμ₁₂ : μ₁ < μ₂ := by norm_num [μ₁, μ₂]
  have hμ₂ : μ₂ < 1 := by norm_num [μ₂]
  have hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simp [ζ]; norm_num
  have hp : 0 < p := Nat.one_pos
  have ht₀ : t₀ ∈ Set.Ioo tLow ε := by simp [t₀, tLow, ε]; norm_num
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) ε := ⟨htLow.1.trans ht₀.1, ht₀.2⟩
  let i₀ : Fin 2 := 0; let d₀ : Euc 2 := EuclideanSpace.single i₀ (1 : ℝ); let d : Euc 2 := -d₀
  let x : Euc 2 := (-1 / 4 : ℝ) • d₀; let e₀ : Euc 2 := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
  let lam_k : ℝ := 10
  have hd₀_norm : ‖d₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one i₀
  have hd₀_unit : d₀ ∈ unitDirections 2 := mem_unitDirections_iff.2 hd₀_norm
  have hi₀_max : IsMaxAbsCoord d₀ i₀ := isMaxAbsCoord_iff.2 fun j ↦ by
    fin_cases j <;> simp [d₀, i₀]
  have he₀_vert : e₀ ∈ hypercubeVertices 2 := mem_hypercubeVertices_iff.2 fun _ ↦ by simp [e₀]
  have hd_norm : ‖d‖ = 1 := by rw [norm_neg, hd₀_norm]
  set v := discreteGradient smoothHypotFun x d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 i₀
  set g := dgTplisInnerGrad smoothHypotFun x v d ε μ₁ ζ t₀
    (fun _ ↦ d₀) (fun _ ↦ e₀) (fun _ t ↦ t ^ 2) (fun _ ↦ lam_k) (fun _ ↦ 1) (fun _ ↦ i₀)
  have hd₀_i₀ : d₀ i₀ = 1 := by simp [d₀, i₀]
  have hv0_eq : v 0 =
      (Real.sqrt (1 + (39 / 4 : ℝ) ^ 2) - Real.sqrt (1 + (-1 / 4 : ℝ) ^ 2)) / 10 := by
    have hsec := sub_eq_mul_inner_discreteGradient smoothHypotFun x d₀ e₀ (fun t ↦ t ^ 2) 1
      (by norm_num : lam_k ≠ 0) (by rw [hd₀_i₀]; exact one_ne_zero)
    have hinner : ⟪d₀, v⟫_ℝ = v 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [d₀, i₀]
    have hx_add : x + lam_k • d₀ = (39 / 4 : ℝ) • d₀ := by
      dsimp [x, lam_k]; rw [← add_smul]; norm_num
    rw [hinner, hx_add, smoothHypotFun_first_axis (39 / 4),
      show x = (-1 / 4 : ℝ) • d₀ from rfl, smoothHypotFun_first_axis (-1 / 4)] at hsec
    dsimp [lam_k] at hsec; linarith
  have hv0_gt : (17 / 20 : ℝ) < v 0 := by
    have h1 : (39 / 4 : ℝ) < Real.sqrt (1 + (39 / 4 : ℝ) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h2 : Real.sqrt (1 + (-1 / 4 : ℝ) ^ 2) < 5 / 4 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [hv0_eq]; linarith
  have hv0_lt : v 0 < 9 / 10 := by
    have h1 : Real.sqrt (1 + (39 / 4 : ℝ) ^ 2) < 10 :=
      (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h2 : (1 : ℝ) < Real.sqrt (1 + (-1 / 4 : ℝ) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    rw [hv0_eq]; linarith
  have hv1_abs : |v 1| ≤ 1 := by
    have h10 : (1 : Fin 2) ≠ i₀ := by decide
    have hden_pos : (0 : ℝ) < (lam_k ^ 2) * (1 : ℝ) ^ ((1 : Fin 2).val + 1) * e₀ 1 := by
      simp [lam_k, e₀]
    dsimp [v]
    rw [discreteGradient_apply_of_ne smoothHypotFun x d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 h10,
      abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, one_mul]
    have hlip := lipschitzWith_one_smoothHypotFun.dist_le_mul
      (dgEvalPoint x d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 (1 : Fin 2).succ)
      (dgEvalPoint x d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 (1 : Fin 2).castSucc)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      dgEvalPoint_succ_sub_castSucc, norm_smul, Real.norm_eq_abs, abs_of_pos hden_pos,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 1, mul_one] at hlip
    exact hlip
  have hv_norm_lt : ‖v‖ < 7 / 5 := by
    have hsq : ‖v‖ ^ 2 < (7 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have h0sq : |v 0| ^ 2 < (9 / 10 : ℝ) ^ 2 := by rw [abs_of_pos (by linarith)]; nlinarith
      have h1sq : |v 1| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv1_abs 2
      linarith
    exact (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv00 : v 0 = 0 := by simp [hv0]
    linarith
  have hvd_eq : ⟪v, d⟫_ℝ = -v 0 := by
    dsimp [d]; rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_two]; simp [d₀, i₀]
  have hangle : ⟪v, d⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖v‖ := by rw [hvd_eq]; linarith
  have hneg_norm : -(1 / 2 : ℝ) * ‖v‖ < 0 := by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    linarith
  refine ⟨ε, tLow, μ₁, μ₂, ζ, t₀, p, x, d₀, e₀, d, lam_k, i₀, hε, htLow, hμ₁, hμ₁₂, hμ₂, hζ,
    hp, ht₀, by norm_num, hd₀_unit, hi₀_max, he₀_vert, hv_ne, hd_norm, hangle, hneg_norm,
    fun i hterm ↦ ?_⟩
  rcases hterm with hser | henr
  · set s := dgTplisAuxStep t₀ p i
    have hs_pos : 0 < s := dgTplisAuxStep_pos t₀ p i
    have hx_step : x + s • d = (-(1 / 4 + s)) • d₀ := by
      dsimp [x, d]; rw [smul_neg, ← neg_smul, ← add_smul]; ring_nf
    have hf_gt : smoothHypotFun x < smoothHypotFun (x + s • d) := by
      rw [hx_step, smoothHypotFun_first_axis (-(1 / 4 + s)),
        show x = (-1 / 4 : ℝ) • d₀ from rfl, smoothHypotFun_first_axis (-1 / 4)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hrhs_neg : μ₁ * s * ⟪v, d⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hμ₁ hs_pos) (hangle.trans_lt hneg_norm)
    linarith [hser.1]
  · set ti := dgTplisTrial smoothHypotFun x v d ε μ₁ ζ t₀ i
    obtain ⟨htl0, htl_lt_ti, hti_lt_tu, htu_le⟩ :=
      dgTplis_interval_and_trial_bounds smoothHypotFun x v d μ₁ hζ ht₀_mem i
    have hti_pos : 0 < ti := htl0.trans_lt htl_lt_ti
    have hti_lt : ti < 1 / 2 := hti_lt_tu.trans_le htu_le
    set yi := x + ti • d
    have hyi_eq : yi = (-(1 / 4 + ti)) • d₀ := by
      dsimp [yi, x, d]; rw [smul_neg, ← neg_smul, ← add_smul]; ring_nf
    have hyi_add : yi + lam_k • d₀ = (39 / 4 - ti) • d₀ := by
      rw [hyi_eq, ← add_smul]; dsimp [lam_k]; ring_nf
    have hgi_inner : ⟪g i, d⟫_ℝ =
        -(smoothHypotFun (yi + lam_k • d₀) - smoothHypotFun yi) / 10 := by
      dsimp [g, dgTplisInnerGrad]
      have hsec := sub_eq_mul_inner_discreteGradient smoothHypotFun yi d₀ e₀ (fun t ↦ t ^ 2) 1
        (by norm_num : lam_k ≠ 0) (by rw [hd₀_i₀]; exact one_ne_zero)
      have hcomm : ⟪discreteGradient smoothHypotFun yi d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 i₀, d⟫_ℝ =
          -⟪d₀, discreteGradient smoothHypotFun yi d₀ e₀ (fun t ↦ t ^ 2) lam_k 1 i₀⟫_ℝ := by
        dsimp [d]; rw [inner_neg_right, real_inner_comm]
      rw [hcomm]; dsimp [lam_k] at hsec; linarith
    have hf_yi_le : smoothHypotFun yi ≤ 5 / 4 := by
      rw [hyi_eq, smoothHypotFun_first_axis (-(1 / 4 + ti))]
      exact (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
    have hf_yi_add_ge : 37 / 4 ≤ smoothHypotFun (yi + lam_k • d₀) := by
      rw [hyi_add, smoothHypotFun_first_axis (39 / 4 - ti)]
      exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
    have hgi_le : ⟪g i, d⟫_ℝ ≤ -4 / 5 := by rw [hgi_inner]; linarith
    have hμ₂_gt : -(9 / 20 : ℝ) < μ₂ * ⟪v, d⟫_ℝ := by
      change -(9 / 20 : ℝ) < (1 / 2 : ℝ) * ⟪v, d⟫_ℝ; rw [hvd_eq]; linarith
    have henr' : μ₂ * ⟪v, d⟫_ℝ ≤ ⟪g i, d⟫_ℝ := henr
    have hbad : -(9 / 20 : ℝ) < -4 / 5 := (hμ₂_gt.trans_le henr').trans_le hgi_le
    norm_num at hbad

end Papers.arxiv_2606_29084

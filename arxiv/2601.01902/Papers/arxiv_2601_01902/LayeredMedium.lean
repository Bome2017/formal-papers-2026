module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.DiscreteOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous 1D Maxwell System, Exact Exponential Evolution, and Layered-Medium Propagation

Formalization of Section 2.1 (`\eqref{eq:oned-maxwell-model}`), Section 4 (exact matrix-exponential
semi-discrete evolution and relative energy drift diagnostic), and Section 4.11
(, eqs. (4.3)–(4.6), weighted electromagnetic energy conservation) of
Victory C. Obieke and Ameh Emmanuel Sunday, *An Energy Stable Approach for Learning Derivative
Operators from Noisy Data for Maxwells Equations* (`arXiv:2601.01902v7`). All theorems are proved
under standard Lean axioms.

## Main definitions

* `relEnergyDrift`, `relDiscreteEnergyDrift`: relative energy drift diagnostic (Section 4).
* `semiDiscreteMaxwellOp`, `maxwellExpE`, `maxwellExpH`: exact matrix-exponential semi-discrete
  evolution (Section 4).
* `layeredPermittivity`, `IsContinuousOneDMaxwellOn`, `IsLayeredContinuousMaxwellOn`,
  `layeredInitialE`, `layeredInitialH`, `layeredRightWaveE`, `layeredRightWaveH`: continuous 1D
  and layered-medium Maxwell systems and right-going Gaussian pulse (Sections 2.1 & 4.11).
* `IsSemiDiscreteLayeredMaxwell`, `weightedDiscreteEnergy`, `semiDiscreteLayeredMaxwellOp`,
  `layeredMaxwellExpE`, `layeredMaxwellExpH`: semi-discrete layered-medium evolution and weighted
  electromagnetic energy (Section 4.11).

## Main results

* `relDiscreteEnergyDrift_eq_zero_of_isSkewAdjoint`,
  `relDiscreteEnergyDrift_eq_zero_of_isSkewStencil`, `isSemiDiscreteMaxwell_maxwellExp`,
  `discreteEnergy_maxwellExp_eq_of_isSkewStencil`,
  `relDiscreteEnergyDrift_maxwellExp_eq_zero_of_isSkewStencil`.
* `layeredRightWave_zero_time`, `isLayeredContinuousMaxwellOn_layeredRightWave`.
* `hasDerivAt_weightedDiscreteEnergy_of_isSemiDiscreteLayeredMaxwell`,
  `weightedDiscreteEnergy_eq_const_of_isSkewAdjoint`,
  `weightedDiscreteEnergy_eq_const_of_isSkewStencil`,
  `relWeightedEnergyDrift_eq_zero_of_isSkewStencil`,
  `layeredMaxwell_norm_bound_of_isSkewStencil`,
  `layeredMaxwell_norm_div_bound_of_isSkewStencil`,
  `layeredMaxwell_norm_div_bound_layeredPermittivity`,
  `isSemiDiscreteLayeredMaxwell_layeredMaxwellExp`,
  `weightedDiscreteEnergy_layeredMaxwellExp_eq_of_isSkewStencil`,
  `layeredMedium_witness_four_one`.
-/

public section

namespace Papers.arxiv_2601_01902

/-! ### Relative Energy Drift Diagnostic -/

section RelativeEnergyDrift

/-- Relative energy drift diagnostic `drift(T) = |E(T) - E(0)| / |E(0)|` (Section 4). -/
noncomputable def relEnergyDrift (E0 Et : ℝ) : ℝ := |Et - E0| / |E0|

/-- Definitional characterization of `relEnergyDrift`. -/
theorem relEnergyDrift_def (E0 Et : ℝ) : relEnergyDrift E0 Et = |Et - E0| / |E0| := by rfl

/-- Relative energy drift vanishes whenever current energy equals initial energy. -/
@[simp, grind =]
theorem relEnergyDrift_self (E0 : ℝ) : relEnergyDrift E0 E0 = 0 := by simp [relEnergyDrift_def]

/-- Relative energy drift is always nonnegative. -/
theorem relEnergyDrift_nonneg (E0 Et : ℝ) : 0 ≤ relEnergyDrift E0 Et :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Relative discrete energy drift `drift(t) = |E_h(t) - E_h(0)| / |E_h(0)|`. -/
noncomputable def relDiscreteEnergyDrift {N : ℕ} [NeZero N] (dx : ℝ)
    (E H : ℝ → ZMod N → ℝ) (t : ℝ) : ℝ :=
  relEnergyDrift (discreteEnergy dx (E 0) (H 0)) (discreteEnergy dx (E t) (H t))

/-- Definitional characterization of `relDiscreteEnergyDrift`. -/
theorem relDiscreteEnergyDrift_def {N : ℕ} [NeZero N] (dx : ℝ)
    (E H : ℝ → ZMod N → ℝ) (t : ℝ) :
    relDiscreteEnergyDrift dx E H t =
      relEnergyDrift (discreteEnergy dx (E 0) (H 0)) (discreteEnergy dx (E t) (H t)) := by rfl

/-- Relative discrete energy drift vanishes at `t = 0`. -/
@[simp, grind =]
theorem relDiscreteEnergyDrift_zero {N : ℕ} [NeZero N] (dx : ℝ) (E H : ℝ → ZMod N → ℝ) :
    relDiscreteEnergyDrift dx E H 0 = 0 := relEnergyDrift_self _

/-- Relative discrete energy drift is always nonnegative. -/
theorem relDiscreteEnergyDrift_nonneg {N : ℕ} [NeZero N] (dx : ℝ)
    (E H : ℝ → ZMod N → ℝ) (t : ℝ) : 0 ≤ relDiscreteEnergyDrift dx E H t :=
  relEnergyDrift_nonneg _ _

/-- Every semi-discrete Maxwell solution with a skew-adjoint operator has zero relative drift. -/
theorem relDiscreteEnergyDrift_eq_zero_of_isSkewAdjoint {N : ℕ} [NeZero N] {dx : ℝ}
    {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)} (hD : IsSkewAdjointWrt dx D)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteMaxwell D E H) (t : ℝ) :
    relDiscreteEnergyDrift dx E H t = 0 := by
  rw [relDiscreteEnergyDrift_def, discreteEnergy_eq_const_of_isSkewAdjoint hD hsol t 0,
    relEnergyDrift_self]

/-- Every semi-discrete Maxwell solution with a skew-symmetric stencil has zero relative drift. -/
theorem relDiscreteEnergyDrift_eq_zero_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (t : ℝ) :
    relDiscreteEnergyDrift dx E H t = 0 :=
  relDiscreteEnergyDrift_eq_zero_of_isSkewAdjoint
    (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw) hsol t

end RelativeEnergyDrift

/-! ### Exact Matrix-Exponential Evolution for Semi-Discrete Maxwell -/

section MatrixExponentialEvolution

private def semiDiscreteMaxwellLinearMap {N : ℕ} (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    ((ZMod N → ℝ) × (ZMod N → ℝ)) →ₗ[ℝ] ((ZMod N → ℝ) × (ZMod N → ℝ)) where
  toFun p := (D p.2, D p.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Continuous linear generator `(E, H) ↦ (D H, D E)` of the semi-discrete 1D Maxwell system. -/
noncomputable def semiDiscreteMaxwellOp {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ((ZMod N → ℝ) × (ZMod N → ℝ)) :=
  LinearMap.toContinuousLinearMap (semiDiscreteMaxwellLinearMap D)

/-- Pointwise evaluation of `semiDiscreteMaxwellOp`. -/
@[simp, grind =]
theorem semiDiscreteMaxwellOp_apply {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (p : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    semiDiscreteMaxwellOp D p = (D p.2, D p.1) := by rfl

/-- Exact matrix-exponential electric field `E(t)` of `(E, H)' = (D H, D E)`. -/
noncomputable def maxwellExpE {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) : ZMod N → ℝ :=
  (NormedSpace.exp (t • semiDiscreteMaxwellOp D) (E0, H0)).1

/-- Exact matrix-exponential magnetic field `H(t)` of `(E, H)' = (D H, D E)`. -/
noncomputable def maxwellExpH {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) : ZMod N → ℝ :=
  (NormedSpace.exp (t • semiDiscreteMaxwellOp D) (E0, H0)).2

/-- Definitional characterization of `maxwellExpE`. -/
theorem maxwellExpE_def {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    maxwellExpE D E0 H0 =
      fun t ↦ (NormedSpace.exp (t • semiDiscreteMaxwellOp D) (E0, H0)).1 := by rfl

/-- Pointwise evaluation of `maxwellExpE`. -/
theorem maxwellExpE_apply {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    maxwellExpE D E0 H0 t =
      (NormedSpace.exp (t • semiDiscreteMaxwellOp D) (E0, H0)).1 := by rfl

/-- Definitional characterization of `maxwellExpH`. -/
theorem maxwellExpH_def {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    maxwellExpH D E0 H0 =
      fun t ↦ (NormedSpace.exp (t • semiDiscreteMaxwellOp D) (E0, H0)).2 := by rfl

/-- Pointwise evaluation of `maxwellExpH`. -/
theorem maxwellExpH_apply {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    maxwellExpH D E0 H0 t =
      (NormedSpace.exp (t • semiDiscreteMaxwellOp D) (E0, H0)).2 := by rfl

/-- Initial value at `t = 0` for `maxwellExpE`. -/
@[simp, grind =]
theorem maxwellExpE_zero {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    maxwellExpE D E0 H0 0 = E0 := by simp [maxwellExpE]

/-- Initial value at `t = 0` for `maxwellExpH`. -/
@[simp, grind =]
theorem maxwellExpH_zero {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    maxwellExpH D E0 H0 0 = H0 := by simp [maxwellExpH]

/-- Joint initial condition at `t = 0` for exact matrix-exponential Maxwell evolution. -/
theorem maxwellExp_zero {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    maxwellExpE D E0 H0 0 = E0 ∧ maxwellExpH D E0 H0 0 = H0 :=
  ⟨maxwellExpE_zero D E0 H0, maxwellExpH_zero D E0 H0⟩

private theorem hasDerivAt_exp_clm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (v : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
  simpa [mul_apply_eq_comp] using hexp.clm_apply (hasDerivAt_const t v)

/-- Exact matrix-exponential evolution solves `IsSemiDiscreteMaxwell D` for all initial data. -/
theorem isSemiDiscreteMaxwell_maxwellExp {N : ℕ} [NeZero N]
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    IsSemiDiscreteMaxwell D (maxwellExpE D E0 H0) (maxwellExpH D E0 H0) := by
  rw [isSemiDiscreteMaxwell_iff]
  intro t
  have hpair := hasDerivAt_exp_clm_apply (semiDiscreteMaxwellOp D) (E0, H0) t
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ZMod N → ℝ) (ZMod N → ℝ))).hasFDerivAt.comp_hasDerivAt t hpair
  · exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ))).hasFDerivAt.comp_hasDerivAt t hpair

/-- For any skew-symmetric stencil, matrix-exponential evolution preserves discrete energy. -/
theorem discreteEnergy_maxwellExp_eq_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    discreteEnergy dx (maxwellExpE (convOp w) E0 H0 t) (maxwellExpH (convOp w) E0 H0 t) =
      discreteEnergy dx E0 H0 := by
  simpa using discreteEnergy_eq_const_of_isSkewAdjoint
    (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw)
    (isSemiDiscreteMaxwell_maxwellExp (convOp w) E0 H0) t 0

/-- For any skew-symmetric stencil, matrix-exponential evolution has zero relative energy drift. -/
theorem relDiscreteEnergyDrift_maxwellExp_eq_zero_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    relDiscreteEnergyDrift dx (maxwellExpE (convOp w) E0 H0) (maxwellExpH (convOp w) E0 H0) t =
      0 :=
  relDiscreteEnergyDrift_eq_zero_of_isSkewStencil dx hw
    (isSemiDiscreteMaxwell_maxwellExp (convOp w) E0 H0) t

end MatrixExponentialEvolution

/-! ### Continuous 1D and Layered-Medium Variable-Coefficient Maxwell System -/

section ContinuousLayeredMedium

/-- Piecewise-constant permittivity (`\eqref{eq:layered-eps}`): `eps1` on `x < xI`, else `eps2`. -/
noncomputable def layeredPermittivity (eps1 eps2 xI x : ℝ) : ℝ := if x < xI then eps1 else eps2

/-- Definitional characterization of `layeredPermittivity`. -/
theorem layeredPermittivity_def (eps1 eps2 xI x : ℝ) :
    layeredPermittivity eps1 eps2 xI x = if x < xI then eps1 else eps2 := by rfl

/-- Left-layer value of `layeredPermittivity` when `x < xI`. -/
theorem layeredPermittivity_of_lt {eps1 eps2 xI x : ℝ} (hx : x < xI) :
    layeredPermittivity eps1 eps2 xI x = eps1 := by simp [layeredPermittivity_def, hx]

/-- Right-layer value of `layeredPermittivity` when `xI ≤ x`. -/
theorem layeredPermittivity_of_ge {eps1 eps2 xI x : ℝ} (hx : xI ≤ x) :
    layeredPermittivity eps1 eps2 xI x = eps2 := by simp [layeredPermittivity_def, not_lt.mpr hx]

/-- Positivity of `layeredPermittivity` when `0 < eps1` and `0 < eps2`. -/
theorem layeredPermittivity_pos {eps1 eps2 xI x : ℝ} (h1 : 0 < eps1) (h2 : 0 < eps2) :
    0 < layeredPermittivity eps1 eps2 xI x := by
  rw [layeredPermittivity_def]; split_ifs <;> assumption

/-- Lower bound `min eps1 eps2 ≤ layeredPermittivity eps1 eps2 xI x`. -/
theorem min_le_layeredPermittivity (eps1 eps2 xI x : ℝ) :
    min eps1 eps2 ≤ layeredPermittivity eps1 eps2 xI x := by
  rw [layeredPermittivity_def]; split_ifs
  · exact min_le_left eps1 eps2
  · exact min_le_right eps1 eps2

/-- Upper bound `layeredPermittivity eps1 eps2 xI x ≤ max eps1 eps2`. -/
theorem layeredPermittivity_le_max (eps1 eps2 xI x : ℝ) :
    layeredPermittivity eps1 eps2 xI x ≤ max eps1 eps2 := by
  rw [layeredPermittivity_def]; split_ifs
  · exact le_max_left eps1 eps2
  · exact le_max_right eps1 eps2

/-- Continuous nondimensional 1D Maxwell system `E_t = H_x`, `H_t = E_x` on `U ⊆ ℝ`
(`\eqref{eq:oned-maxwell-model}`, `\eqref{eq:oned-maxwell}`). -/
def IsContinuousOneDMaxwellOn (U : Set ℝ) (E H : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t : ℝ, ∃ Et Hx Ht Ex : ℝ,
    HasDerivAt (fun s ↦ E x s) Et t ∧ HasDerivAt (fun y ↦ H y t) Hx x ∧
    HasDerivAt (fun s ↦ H x s) Ht t ∧ HasDerivAt (fun y ↦ E y t) Ex x ∧
    Et = Hx ∧ Ht = Ex

/-- Definitional characterization of `IsContinuousOneDMaxwellOn`. -/
theorem isContinuousOneDMaxwellOn_def (U : Set ℝ) (E H : ℝ → ℝ → ℝ) :
    IsContinuousOneDMaxwellOn U E H =
      (∀ x ∈ U, ∀ t : ℝ, ∃ Et Hx Ht Ex : ℝ,
        HasDerivAt (fun s ↦ E x s) Et t ∧ HasDerivAt (fun y ↦ H y t) Hx x ∧
        HasDerivAt (fun s ↦ H x s) Ht t ∧ HasDerivAt (fun y ↦ E y t) Ex x ∧
        Et = Hx ∧ Ht = Ex) := by rfl

/-- Unfolding characterization of `IsContinuousOneDMaxwellOn`. -/
theorem isContinuousOneDMaxwellOn_iff (U : Set ℝ) (E H : ℝ → ℝ → ℝ) :
    IsContinuousOneDMaxwellOn U E H ↔
      ∀ x ∈ U, ∀ t : ℝ, ∃ Et Hx Ht Ex : ℝ,
        HasDerivAt (fun s ↦ E x s) Et t ∧ HasDerivAt (fun y ↦ H y t) Hx x ∧
        HasDerivAt (fun s ↦ H x s) Ht t ∧ HasDerivAt (fun y ↦ E y t) Ex x ∧
        Et = Hx ∧ Ht = Ex := Iff.rfl

/-- Continuous variable-coefficient 1D Maxwell system `\varepsilon(x) E_t = H_x`, `\mu H_t = E_x`
on `U ⊆ ℝ` (`\eqref{eq:layered-maxwell}`). -/
def IsLayeredContinuousMaxwellOn (U : Set ℝ) (eps : ℝ → ℝ) (mu : ℝ) (E H : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t : ℝ, ∃ Et Hx Ht Ex : ℝ,
    HasDerivAt (fun s ↦ E x s) Et t ∧ HasDerivAt (fun y ↦ H y t) Hx x ∧
    HasDerivAt (fun s ↦ H x s) Ht t ∧ HasDerivAt (fun y ↦ E y t) Ex x ∧
    eps x * Et = Hx ∧ mu * Ht = Ex

/-- Definitional characterization of `IsLayeredContinuousMaxwellOn`. -/
theorem isLayeredContinuousMaxwellOn_def (U : Set ℝ) (eps : ℝ → ℝ) (mu : ℝ)
    (E H : ℝ → ℝ → ℝ) :
    IsLayeredContinuousMaxwellOn U eps mu E H =
      (∀ x ∈ U, ∀ t : ℝ, ∃ Et Hx Ht Ex : ℝ,
        HasDerivAt (fun s ↦ E x s) Et t ∧ HasDerivAt (fun y ↦ H y t) Hx x ∧
        HasDerivAt (fun s ↦ H x s) Ht t ∧ HasDerivAt (fun y ↦ E y t) Ex x ∧
        eps x * Et = Hx ∧ mu * Ht = Ex) := by rfl

/-- Unfolding characterization of `IsLayeredContinuousMaxwellOn`. -/
theorem isLayeredContinuousMaxwellOn_iff (U : Set ℝ) (eps : ℝ → ℝ) (mu : ℝ)
    (E H : ℝ → ℝ → ℝ) :
    IsLayeredContinuousMaxwellOn U eps mu E H ↔
      ∀ x ∈ U, ∀ t : ℝ, ∃ Et Hx Ht Ex : ℝ,
        HasDerivAt (fun s ↦ E x s) Et t ∧ HasDerivAt (fun y ↦ H y t) Hx x ∧
        HasDerivAt (fun s ↦ H x s) Ht t ∧ HasDerivAt (fun y ↦ E y t) Ex x ∧
        eps x * Et = Hx ∧ mu * Ht = Ex := Iff.rfl

/-- Unit material coefficients recover the nondimensional 1D Maxwell system. -/
theorem isLayeredContinuousMaxwellOn_one_iff (U : Set ℝ) (E H : ℝ → ℝ → ℝ) :
    IsLayeredContinuousMaxwellOn U (fun _ ↦ 1) 1 E H ↔ IsContinuousOneDMaxwellOn U E H := by
  simp only [IsLayeredContinuousMaxwellOn, IsContinuousOneDMaxwellOn, one_mul]

/-- Initial Gaussian pulse `E(x, 0) = exp(-((x - x0)^2 / sigma^2))`
(`\eqref{eq:layered-initial-E}`). -/
noncomputable def layeredInitialE (x0 sigma x : ℝ) : ℝ := Real.exp (-((x - x0) ^ 2 / sigma ^ 2))

/-- Definitional characterization of `layeredInitialE`. -/
theorem layeredInitialE_def (x0 sigma x : ℝ) :
    layeredInitialE x0 sigma x = Real.exp (-((x - x0) ^ 2 / sigma ^ 2)) := by rfl

/-- The initial Gaussian pulse `layeredInitialE` is strictly positive everywhere. -/
theorem layeredInitialE_pos (x0 sigma x : ℝ) : 0 < layeredInitialE x0 sigma x := Real.exp_pos _

/-- Consistent right-going initial magnetic field `H(x, 0) = -sqrt(eps1 / mu) * E(x, 0)`
(`\eqref{eq:layered-initial-H}`). -/
noncomputable def layeredInitialH (eps1 mu x0 sigma x : ℝ) : ℝ :=
  -Real.sqrt (eps1 / mu) * layeredInitialE x0 sigma x

/-- Definitional characterization of `layeredInitialH`. -/
theorem layeredInitialH_def (eps1 mu x0 sigma x : ℝ) :
    layeredInitialH eps1 mu x0 sigma x =
      -Real.sqrt (eps1 / mu) * layeredInitialE x0 sigma x := by rfl

/-- Right-going Gaussian electric wave propagating at speed `1 / sqrt(eps1 * mu)`. -/
noncomputable def layeredRightWaveE (eps1 mu x0 sigma x t : ℝ) : ℝ :=
  layeredInitialE x0 sigma (x - t / Real.sqrt (eps1 * mu))

/-- Consistent right-going Gaussian magnetic wave `H(x, t) = -sqrt(eps1 / mu) * E(x, t)`. -/
noncomputable def layeredRightWaveH (eps1 mu x0 sigma x t : ℝ) : ℝ :=
  -Real.sqrt (eps1 / mu) * layeredRightWaveE eps1 mu x0 sigma x t

/-- Definitional characterization of `layeredRightWaveE`. -/
theorem layeredRightWaveE_def (eps1 mu x0 sigma : ℝ) :
    layeredRightWaveE eps1 mu x0 sigma =
      fun x t ↦ layeredInitialE x0 sigma (x - t / Real.sqrt (eps1 * mu)) := by rfl

/-- Pointwise evaluation of `layeredRightWaveE`. -/
theorem layeredRightWaveE_apply (eps1 mu x0 sigma x t : ℝ) :
    layeredRightWaveE eps1 mu x0 sigma x t =
      layeredInitialE x0 sigma (x - t / Real.sqrt (eps1 * mu)) := by rfl

/-- Definitional characterization of `layeredRightWaveH`. -/
theorem layeredRightWaveH_def (eps1 mu x0 sigma : ℝ) :
    layeredRightWaveH eps1 mu x0 sigma =
      fun x t ↦ -Real.sqrt (eps1 / mu) * layeredRightWaveE eps1 mu x0 sigma x t := by rfl

/-- Pointwise evaluation of `layeredRightWaveH`. -/
theorem layeredRightWaveH_apply (eps1 mu x0 sigma x t : ℝ) :
    layeredRightWaveH eps1 mu x0 sigma x t =
      -Real.sqrt (eps1 / mu) * layeredRightWaveE eps1 mu x0 sigma x t := by rfl

/-- At `t = 0`, `(layeredRightWaveE, layeredRightWaveH)` matches eqs. (4.5)–(4.6). -/
theorem layeredRightWave_zero_time (eps1 mu x0 sigma x : ℝ) :
    layeredRightWaveE eps1 mu x0 sigma x 0 = layeredInitialE x0 sigma x ∧
      layeredRightWaveH eps1 mu x0 sigma x 0 = layeredInitialH eps1 mu x0 sigma x := by
  simp [layeredRightWaveE, layeredRightWaveH, layeredInitialH]

private theorem hasDerivAt_layeredInitialE (x0 sigma u : ℝ) :
    HasDerivAt (layeredInitialE x0 sigma)
      (layeredInitialE x0 sigma u * (-(2 * (u - x0) / sigma ^ 2))) u := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - x0) 1 u := (hasDerivAt_id u).sub_const x0
  have hsq : HasDerivAt (fun y : ℝ ↦ (y - x0) ^ 2) (2 * (u - x0)) u := by
    have h := hsub.fun_pow 2
    simpa [pow_one] using h
  have hfun : layeredInitialE x0 sigma = fun y : ℝ ↦ Real.exp (-((y - x0) ^ 2 / sigma ^ 2)) := rfl
  rw [hfun]
  simpa [layeredInitialE_def] using ((hsq.div_const (sigma ^ 2)).neg).exp

/-- On the left material `{x : ℝ | x < xI}`, `(layeredRightWaveE, layeredRightWaveH)` solves the
continuous layered-medium Maxwell system `\eqref{eq:layered-maxwell}` for `0 < eps1`, `0 < mu`. -/
theorem isLayeredContinuousMaxwellOn_layeredRightWave {eps1 eps2 mu : ℝ}
    (heps1 : 0 < eps1) (hmu : 0 < mu) (xI x0 sigma : ℝ) :
    IsLayeredContinuousMaxwellOn {x : ℝ | x < xI}
      (layeredPermittivity eps1 eps2 xI) mu
      (layeredRightWaveE eps1 mu x0 sigma) (layeredRightWaveH eps1 mu x0 sigma) := by
  intro x hx t
  let c : ℝ := Real.sqrt (eps1 * mu)
  let z : ℝ := Real.sqrt (eps1 / mu)
  let u : ℝ := x - t / c
  let f' : ℝ := layeredInitialE x0 sigma u * (-(2 * (u - x0) / sigma ^ 2))
  have hf : HasDerivAt (layeredInitialE x0 sigma) f' u := hasDerivAt_layeredInitialE x0 sigma u
  have harg_t : HasDerivAt (fun s : ℝ ↦ x - s / c) (-(1 / c)) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).div_const c)
  have harg_x : HasDerivAt (fun y : ℝ ↦ y - t / c) 1 x := (hasDerivAt_id x).sub_const (t / c)
  have hEt : HasDerivAt (fun s ↦ layeredRightWaveE eps1 mu x0 sigma x s) (f' * (-(1 / c))) t :=
    hf.comp t harg_t
  have hEx : HasDerivAt (fun y ↦ layeredRightWaveE eps1 mu x0 sigma y t) f' x := by
    have h := hf.comp x harg_x
    rwa [mul_one] at h
  have hHt : HasDerivAt (fun s ↦ layeredRightWaveH eps1 mu x0 sigma x s)
      ((-z) * (f' * (-(1 / c)))) t := hEt.const_mul (-z)
  have hHx : HasDerivAt (fun y ↦ layeredRightWaveH eps1 mu x0 sigma y t) ((-z) * f') x :=
    hEx.const_mul (-z)
  have hse : Real.sqrt eps1 ≠ 0 := (Real.sqrt_pos.mpr heps1).ne'
  have hsm : Real.sqrt mu ≠ 0 := (Real.sqrt_pos.mpr hmu).ne'
  have hc_eq : c = Real.sqrt eps1 * Real.sqrt mu := Real.sqrt_mul heps1.le mu
  have hz_eq : z = Real.sqrt eps1 / Real.sqrt mu := Real.sqrt_div heps1.le mu
  have heq1 : layeredPermittivity eps1 eps2 xI x * (f' * (-(1 / c))) = (-z) * f' := by
    rw [layeredPermittivity_of_lt hx, hc_eq, hz_eq]
    field_simp [hse, hsm]
    rw [Real.sq_sqrt heps1.le]
    ring
  have heq2 : mu * ((-z) * (f' * (-(1 / c)))) = f' := by
    rw [hc_eq, hz_eq]
    field_simp [hse, hsm]
    rw [Real.sq_sqrt hmu.le]
  exact ⟨_, _, _, _, hEt, hHx, hHt, hEx, heq1, heq2⟩

end ContinuousLayeredMedium

/-! ### Semi-Discrete Layered-Medium Maxwell System and Weighted Energy Conservation -/

section SemiDiscreteLayeredMedium

/-- Semi-discrete variable-coefficient 1D Maxwell system on `ZMod N` (Section 4.11):
`eps_i E'_i(t) = (D H(t))_i` and `mu H'_i(t) = (D E(t))_i`. -/
def IsSemiDiscreteLayeredMaxwell {N : ℕ} (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) : Prop :=
  ∀ t : ℝ, ∃ E' H' : ZMod N → ℝ,
    HasDerivAt E E' t ∧ HasDerivAt H H' t ∧
    (∀ i : ZMod N, eps i * E' i = D (H t) i) ∧ (∀ i : ZMod N, mu * H' i = D (E t) i)

/-- Definitional characterization of `IsSemiDiscreteLayeredMaxwell`. -/
theorem isSemiDiscreteLayeredMaxwell_def {N : ℕ} (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) :
    IsSemiDiscreteLayeredMaxwell eps mu D E H =
      (∀ t : ℝ, ∃ E' H' : ZMod N → ℝ,
        HasDerivAt E E' t ∧ HasDerivAt H H' t ∧
        (∀ i : ZMod N, eps i * E' i = D (H t) i) ∧ (∀ i : ZMod N, mu * H' i = D (E t) i)) :=
  by rfl

/-- Unfolding characterization of `IsSemiDiscreteLayeredMaxwell`. -/
theorem isSemiDiscreteLayeredMaxwell_iff {N : ℕ} (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) :
    IsSemiDiscreteLayeredMaxwell eps mu D E H ↔
      ∀ t : ℝ, ∃ E' H' : ZMod N → ℝ,
        HasDerivAt E E' t ∧ HasDerivAt H H' t ∧
        (∀ i : ZMod N, eps i * E' i = D (H t) i) ∧ (∀ i : ZMod N, mu * H' i = D (E t) i) :=
  Iff.rfl

/-- Unit material parameters (`eps ≡ 1`, `mu = 1`) recover `IsSemiDiscreteMaxwell D E H`. -/
theorem isSemiDiscreteLayeredMaxwell_one_iff {N : ℕ}
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E H : ℝ → ZMod N → ℝ) :
    IsSemiDiscreteLayeredMaxwell (fun _ ↦ 1) 1 D E H ↔ IsSemiDiscreteMaxwell D E H := by
  rw [isSemiDiscreteMaxwell_iff]
  constructor
  · intro h t
    rcases h t with ⟨E', H', hE, hH, hEq, hHq⟩
    have hE' : E' = D (H t) := by ext i; simpa using hEq i
    have hH' : H' = D (E t) := by ext i; simpa using hHq i
    exact ⟨hE' ▸ hE, hH' ▸ hH⟩
  · intro h t
    exact ⟨D (H t), D (E t), (h t).1, (h t).2, fun _ ↦ one_mul _, fun _ ↦ one_mul _⟩

/-- Weighted discrete electromagnetic energy in a layered medium (Section 4.11). -/
noncomputable def weightedDiscreteEnergy {N : ℕ} [NeZero N] (dx : ℝ) (eps : ZMod N → ℝ) (mu : ℝ)
    (E H : ZMod N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dx * (∑ i : ZMod N, eps i * (E i * E i)) +
    (1 / 2 : ℝ) * dx * (∑ i : ZMod N, mu * (H i * H i))

/-- Definitional characterization of `weightedDiscreteEnergy`. -/
theorem weightedDiscreteEnergy_def {N : ℕ} [NeZero N] (dx : ℝ) (eps : ZMod N → ℝ) (mu : ℝ)
    (E H : ZMod N → ℝ) :
    weightedDiscreteEnergy dx eps mu E H =
      (1 / 2 : ℝ) * dx * (∑ i : ZMod N, eps i * (E i * E i)) +
        (1 / 2 : ℝ) * dx * (∑ i : ZMod N, mu * (H i * H i)) := by rfl

/-- When `eps ≡ 1` and `mu = 1`, `weightedDiscreteEnergy` reduces to `discreteEnergy`. -/
theorem weightedDiscreteEnergy_eq_discreteEnergy_of_one {N : ℕ} [NeZero N] (dx : ℝ)
    (E H : ZMod N → ℝ) :
    weightedDiscreteEnergy dx (fun _ ↦ 1) 1 E H = discreteEnergy dx E H := by
  simp only [weightedDiscreteEnergy_def, discreteEnergy_def, discreteL2NormSq_def,
    discreteL2Inner_def, dotProduct, one_mul]; ring

/-- Nonnegativity of `weightedDiscreteEnergy` when `0 ≤ dx`, `0 ≤ eps i`, and `0 ≤ mu`. -/
theorem weightedDiscreteEnergy_nonneg {N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 ≤ dx)
    {eps : ZMod N → ℝ} (heps : ∀ i : ZMod N, 0 ≤ eps i) {mu : ℝ} (hmu : 0 ≤ mu)
    (E H : ZMod N → ℝ) : 0 ≤ weightedDiscreteEnergy dx eps mu E H := by
  rw [weightedDiscreteEnergy_def]
  have h1 : 0 ≤ ∑ i : ZMod N, eps i * (E i * E i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (heps i) (mul_self_nonneg (E i))
  have h2 : 0 ≤ ∑ i : ZMod N, mu * (H i * H i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hmu (mul_self_nonneg (H i))
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdx) h1)
    (mul_nonneg (mul_nonneg (by norm_num) hdx) h2)

private theorem hasDerivAt_half_weightedSum {N : ℕ} [NeZero N] (dx : ℝ) (c : ZMod N → ℝ)
    {u : ℝ → ZMod N → ℝ} {u' v : ZMod N → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hcu : ∀ i : ZMod N, c i * u' i = v i) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * dx * ∑ i : ZMod N, c i * (u s i * u s i))
      (discreteL2Inner dx v (u t)) t := by
  have hcoord : ∀ i : ZMod N, HasDerivAt (fun s ↦ u s i) (u' i) t := hasDerivAt_pi.mp hu
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((hcoord i).mul (hcoord i)).const_mul (c i)
  have hscale := hsum.const_mul ((1 / 2 : ℝ) * dx)
  have hderiv :
      (1 / 2 : ℝ) * dx * ∑ i : ZMod N, c i * (u' i * u t i + u t i * u' i) =
        discreteL2Inner dx v (u t) := by
    rw [discreteL2Inner_def, dotProduct]
    have hterm : ∀ i : ZMod N, c i * (u' i * u t i + u t i * u' i) = 2 * (v i * u t i) :=
      fun i ↦ by rw [← hcu i]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rwa [hderiv] at hscale

/-- Exact time derivative of weighted electromagnetic energy along a layered-medium solution. -/
theorem hasDerivAt_weightedDiscreteEnergy_of_isSemiDiscreteLayeredMaxwell {N : ℕ} [NeZero N]
    (dx : ℝ) {eps : ZMod N → ℝ} {mu : ℝ} {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteLayeredMaxwell eps mu D E H) (t : ℝ) :
    HasDerivAt (fun s ↦ weightedDiscreteEnergy dx eps mu (E s) (H s))
      (discreteL2Inner dx (D (H t)) (E t) + discreteL2Inner dx (D (E t)) (H t)) t := by
  rcases hsol t with ⟨E', H', hE, hH, hEq, hHq⟩
  simpa [weightedDiscreteEnergy_def] using
    (hasDerivAt_half_weightedSum dx eps hE hEq).fun_add
      (hasDerivAt_half_weightedSum dx (fun _ ↦ mu) hH hHq)

/-- `deriv` form of the weighted discrete energy identity for layered media. -/
theorem deriv_weightedDiscreteEnergy_of_isSemiDiscreteLayeredMaxwell {N : ℕ} [NeZero N]
    (dx : ℝ) {eps : ZMod N → ℝ} {mu : ℝ} {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteLayeredMaxwell eps mu D E H) (t : ℝ) :
    deriv (fun s ↦ weightedDiscreteEnergy dx eps mu (E s) (H s)) t =
      discreteL2Inner dx (D (H t)) (E t) + discreteL2Inner dx (D (E t)) (H t) :=
  (hasDerivAt_weightedDiscreteEnergy_of_isSemiDiscreteLayeredMaxwell dx hsol t).deriv

/-- Weighted electromagnetic energy conservation for any skew-adjoint spatial operator `D`. -/
theorem weightedDiscreteEnergy_eq_const_of_isSkewAdjoint {N : ℕ} [NeZero N] {dx : ℝ}
    {eps : ZMod N → ℝ} {mu : ℝ} {D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    (hD : IsSkewAdjointWrt dx D) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteLayeredMaxwell eps mu D E H) (t t₀ : ℝ) :
    weightedDiscreteEnergy dx eps mu (E t) (H t) =
      weightedDiscreteEnergy dx eps mu (E t₀) (H t₀) := by
  refine is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_weightedDiscreteEnergy_of_isSemiDiscreteLayeredMaxwell
      dx hsol s).differentiableAt)
    (fun s ↦ ?_) t t₀
  rw [deriv_weightedDiscreteEnergy_of_isSemiDiscreteLayeredMaxwell dx hsol s,
    (isSkewAdjointWrt_iff dx D).mp hD (H s) (E s),
    discreteL2Inner_symm dx (H s) (D (E s)), neg_add_cancel]

/-- Weighted electromagnetic energy conservation for any skew-symmetric convolution stencil. -/
theorem weightedDiscreteEnergy_eq_const_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {eps : ZMod N → ℝ} {mu : ℝ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteLayeredMaxwell eps mu (convOp w) E H)
    (t t₀ : ℝ) :
    weightedDiscreteEnergy dx eps mu (E t) (H t) =
      weightedDiscreteEnergy dx eps mu (E t₀) (H t₀) :=
  weightedDiscreteEnergy_eq_const_of_isSkewAdjoint
    (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw) hsol t t₀

/-- Zero relative weighted energy drift for any skew-symmetric stencil in a layered medium. -/
theorem relWeightedEnergyDrift_eq_zero_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {eps : ZMod N → ℝ} {mu : ℝ} {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteLayeredMaxwell eps mu (convOp w) E H) (t : ℝ) :
    relEnergyDrift (weightedDiscreteEnergy dx eps mu (E 0) (H 0))
      (weightedDiscreteEnergy dx eps mu (E t) (H t)) = 0 := by
  rw [weightedDiscreteEnergy_eq_const_of_isSkewStencil dx hw hsol t 0, relEnergyDrift_self]

/-- Uniform discrete `L^2` stability bound for layered-medium solutions with a skew-symmetric
stencil: `cMin * (‖E(t)‖^2 + ‖H(t)‖^2) ≤ 2 * E_w(E(0), H(0))`. -/
theorem layeredMaxwell_norm_bound_of_isSkewStencil {N R : ℕ} [NeZero N] {dx cMin : ℝ}
    (hdx : 0 ≤ dx) {eps : ZMod N → ℝ} (heps : ∀ i : ZMod N, cMin ≤ eps i)
    {mu : ℝ} (hmu : cMin ≤ mu) {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteLayeredMaxwell eps mu (convOp w) E H) (t : ℝ) :
    cMin * (discreteL2NormSq dx (E t) + discreteL2NormSq dx (H t)) ≤
      2 * weightedDiscreteEnergy dx eps mu (E 0) (H 0) := by
  rw [← weightedDiscreteEnergy_eq_const_of_isSkewStencil dx hw hsol t 0,
    weightedDiscreteEnergy_def, discreteL2NormSq_def, discreteL2NormSq_def,
    discreteL2Inner_def, discreteL2Inner_def, dotProduct, dotProduct]
  have hE : cMin * ∑ i : ZMod N, E t i * E t i ≤ ∑ i : ZMod N, eps i * (E t i * E t i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (heps i) (mul_self_nonneg (E t i))
  have hH : cMin * ∑ i : ZMod N, H t i * H t i ≤ ∑ i : ZMod N, mu * (H t i * H t i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right hmu (mul_self_nonneg (H t i))
  have hE' := mul_le_mul_of_nonneg_left hE hdx
  have hH' := mul_le_mul_of_nonneg_left hH hdx
  linarith

/-- Divided uniform discrete `L^2` stability bound when `0 < cMin`. -/
theorem layeredMaxwell_norm_div_bound_of_isSkewStencil {N R : ℕ} [NeZero N] {dx cMin : ℝ}
    (hdx : 0 ≤ dx) (hcMin : 0 < cMin) {eps : ZMod N → ℝ} (heps : ∀ i : ZMod N, cMin ≤ eps i)
    {mu : ℝ} (hmu : cMin ≤ mu) {w : StencilIdx R → ℝ} (hw : IsSkewStencil w)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteLayeredMaxwell eps mu (convOp w) E H) (t : ℝ) :
    discreteL2NormSq dx (E t) + discreteL2NormSq dx (H t) ≤
      2 * weightedDiscreteEnergy dx eps mu (E 0) (H 0) / cMin := by
  rw [le_div_iff₀ hcMin, mul_comm]
  exact layeredMaxwell_norm_bound_of_isSkewStencil hdx heps hmu hw hsol t

/-- Divided uniform discrete `L^2` stability bound specialized to piecewise-constant layered
permittivity `eps_i = layeredPermittivity eps1 eps2 xI (gridPoint L N i)`. -/
theorem layeredMaxwell_norm_div_bound_layeredPermittivity {N R : ℕ} [NeZero N] {L : ℝ}
    (hL : 0 ≤ L) {eps1 eps2 xI mu : ℝ} (heps1 : 0 < eps1) (heps2 : 0 < eps2) (hmu : 0 < mu)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteLayeredMaxwell
      (fun i ↦ layeredPermittivity eps1 eps2 xI (gridPoint L N i)) mu (convOp w) E H)
    (t : ℝ) :
    discreteL2NormSq (gridStep L N) (E t) + discreteL2NormSq (gridStep L N) (H t) ≤
      2 * weightedDiscreteEnergy (gridStep L N)
        (fun i ↦ layeredPermittivity eps1 eps2 xI (gridPoint L N i)) mu (E 0) (H 0) /
        min (min eps1 eps2) mu :=
  layeredMaxwell_norm_div_bound_of_isSkewStencil (gridStep_nonneg hL)
    (lt_min (lt_min heps1 heps2) hmu)
    (fun i ↦ (min_le_left _ _).trans (min_le_layeredPermittivity eps1 eps2 xI (gridPoint L N i)))
    (min_le_right _ _) hw hsol t

private noncomputable def semiDiscreteLayeredMaxwellLinearMap {N : ℕ} (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    ((ZMod N → ℝ) × (ZMod N → ℝ)) →ₗ[ℝ] ((ZMod N → ℝ) × (ZMod N → ℝ)) where
  toFun p := (fun i ↦ (eps i)⁻¹ * D p.2 i, fun i ↦ mu⁻¹ * D p.1 i)
  map_add' _ _ := by ext i <;> simp [mul_add]
  map_smul' _ _ := by
    ext i
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring

/-- Continuous linear generator `(E, H) ↦ (eps⁻¹ * D H, mu⁻¹ * D E)` of the layered system. -/
noncomputable def semiDiscreteLayeredMaxwellOp {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ((ZMod N → ℝ) × (ZMod N → ℝ)) :=
  LinearMap.toContinuousLinearMap (semiDiscreteLayeredMaxwellLinearMap eps mu D)

/-- Pointwise evaluation of `semiDiscreteLayeredMaxwellOp`. -/
@[simp, grind =]
theorem semiDiscreteLayeredMaxwellOp_apply {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (p : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    semiDiscreteLayeredMaxwellOp eps mu D p =
      (fun i ↦ (eps i)⁻¹ * D p.2 i, fun i ↦ mu⁻¹ * D p.1 i) := by rfl

/-- Exact matrix-exponential electric field `E(t)` of the layered-medium semi-discrete system. -/
noncomputable def layeredMaxwellExpE {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) : ZMod N → ℝ :=
  (NormedSpace.exp (t • semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0)).1

/-- Exact matrix-exponential magnetic field `H(t)` of the layered-medium semi-discrete system. -/
noncomputable def layeredMaxwellExpH {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) : ZMod N → ℝ :=
  (NormedSpace.exp (t • semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0)).2

/-- Definitional characterization of `layeredMaxwellExpE`. -/
theorem layeredMaxwellExpE_def {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    layeredMaxwellExpE eps mu D E0 H0 = fun t ↦
      (NormedSpace.exp (t • semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0)).1 := by rfl

/-- Pointwise evaluation of `layeredMaxwellExpE`. -/
theorem layeredMaxwellExpE_apply {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    layeredMaxwellExpE eps mu D E0 H0 t =
      (NormedSpace.exp (t • semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0)).1 := by rfl

/-- Definitional characterization of `layeredMaxwellExpH`. -/
theorem layeredMaxwellExpH_def {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    layeredMaxwellExpH eps mu D E0 H0 = fun t ↦
      (NormedSpace.exp (t • semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0)).2 := by rfl

/-- Pointwise evaluation of `layeredMaxwellExpH`. -/
theorem layeredMaxwellExpH_apply {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    layeredMaxwellExpH eps mu D E0 H0 t =
      (NormedSpace.exp (t • semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0)).2 := by rfl

/-- Initial value at `t = 0` for `layeredMaxwellExpE`. -/
@[simp, grind =]
theorem layeredMaxwellExpE_zero {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    layeredMaxwellExpE eps mu D E0 H0 0 = E0 := by simp [layeredMaxwellExpE]

/-- Initial value at `t = 0` for `layeredMaxwellExpH`. -/
@[simp, grind =]
theorem layeredMaxwellExpH_zero {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    layeredMaxwellExpH eps mu D E0 H0 0 = H0 := by simp [layeredMaxwellExpH]

/-- Joint initial condition at `t = 0` for layered-medium exponential evolution. -/
theorem layeredMaxwellExp_zero {N : ℕ} [NeZero N] (eps : ZMod N → ℝ) (mu : ℝ)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    layeredMaxwellExpE eps mu D E0 H0 0 = E0 ∧ layeredMaxwellExpH eps mu D E0 H0 0 = H0 :=
  ⟨layeredMaxwellExpE_zero eps mu D E0 H0, layeredMaxwellExpH_zero eps mu D E0 H0⟩

/-- Whenever `∀ i, eps i ≠ 0` and `mu ≠ 0`, exact exponential evolution solves
`IsSemiDiscreteLayeredMaxwell eps mu D`. -/
theorem isSemiDiscreteLayeredMaxwell_layeredMaxwellExp {N : ℕ} [NeZero N]
    {eps : ZMod N → ℝ} (heps : ∀ i : ZMod N, eps i ≠ 0) {mu : ℝ} (hmu : mu ≠ 0)
    (D : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (E0 H0 : ZMod N → ℝ) :
    IsSemiDiscreteLayeredMaxwell eps mu D
      (layeredMaxwellExpE eps mu D E0 H0) (layeredMaxwellExpH eps mu D E0 H0) := by
  intro t
  have hpair := hasDerivAt_exp_clm_apply (semiDiscreteLayeredMaxwellOp eps mu D) (E0, H0) t
  refine ⟨fun i ↦ (eps i)⁻¹ * D (layeredMaxwellExpH eps mu D E0 H0 t) i,
    fun i ↦ mu⁻¹ * D (layeredMaxwellExpE eps mu D E0 H0 t) i,
    hasDerivAt_pi.mpr fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ZMod N → ℝ) (ZMod N → ℝ))).hasFDerivAt.comp_hasDerivAt t hpair,
    hasDerivAt_pi.mpr fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ))).hasFDerivAt.comp_hasDerivAt t hpair,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← mul_assoc, mul_inv_cancel₀ (heps i), one_mul]
  · rw [← mul_assoc, mul_inv_cancel₀ hmu, one_mul]

/-- For any skew-symmetric stencil and nonzero parameters, exact layered-medium exponential
evolution preserves `weightedDiscreteEnergy` identically for all `t : ℝ`. -/
theorem weightedDiscreteEnergy_layeredMaxwellExp_eq_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {eps : ZMod N → ℝ} (heps : ∀ i : ZMod N, eps i ≠ 0) {mu : ℝ} (hmu : mu ≠ 0)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) (E0 H0 : ZMod N → ℝ) (t : ℝ) :
    weightedDiscreteEnergy dx eps mu
      (layeredMaxwellExpE eps mu (convOp w) E0 H0 t)
      (layeredMaxwellExpH eps mu (convOp w) E0 H0 t) =
      weightedDiscreteEnergy dx eps mu E0 H0 := by
  simpa using weightedDiscreteEnergy_eq_const_of_isSkewStencil dx hw
    (isSemiDiscreteLayeredMaxwell_layeredMaxwellExp heps hmu (convOp w) E0 H0) t 0

end SemiDiscreteLayeredMedium

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Intended-domain non-vacuity witness for Section 4.11 on `N = 4`, `L = 4`, `dx = 1`, `xI = 2`,
`eps1 = 1`, `eps2 = 4`, `mu = 1`, `R = 1` with `centeredDiffStencil 1`: exhibits a genuine
material interface jump (`epsGrid 0 = 1`, `epsGrid 2 = 4`), strictly positive initial weighted
energy, exact energy preservation with zero drift, and the continuous right-going Gaussian pulse
solution on `{x | x < 2}`. -/
theorem layeredMedium_witness_four_one :
    let epsGrid : ZMod 4 → ℝ := fun i ↦ layeredPermittivity 1 4 2 (gridPoint 4 4 i)
    let D : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := convOp (centeredDiffStencil 1)
    let E0 : ZMod 4 → ℝ := fun i ↦ layeredInitialE 1 1 (gridPoint 4 4 i)
    let H0 : ZMod 4 → ℝ := fun i ↦ layeredInitialH 1 1 1 1 (gridPoint 4 4 i)
    let E := layeredMaxwellExpE epsGrid 1 D E0 H0
    let H := layeredMaxwellExpH epsGrid 1 D E0 H0
    epsGrid 0 = 1 ∧ epsGrid 2 = 4 ∧
      IsSemiDiscreteLayeredMaxwell epsGrid 1 D E H ∧
      0 < weightedDiscreteEnergy 1 epsGrid 1 E0 H0 ∧
      (∀ t : ℝ, weightedDiscreteEnergy 1 epsGrid 1 (E t) (H t) =
        weightedDiscreteEnergy 1 epsGrid 1 E0 H0) ∧
      (∀ t : ℝ, relEnergyDrift (weightedDiscreteEnergy 1 epsGrid 1 (E 0) (H 0))
        (weightedDiscreteEnergy 1 epsGrid 1 (E t) (H t)) = 0) ∧
      IsLayeredContinuousMaxwellOn {x : ℝ | x < 2} (layeredPermittivity 1 4 2) 1
        (layeredRightWaveE 1 1 1 1) (layeredRightWaveH 1 1 1 1) := by
  let epsGrid : ZMod 4 → ℝ := fun i ↦ layeredPermittivity 1 4 2 (gridPoint 4 4 i)
  let D : (ZMod 4 → ℝ) →ₗ[ℝ] (ZMod 4 → ℝ) := convOp (centeredDiffStencil 1)
  let E0 : ZMod 4 → ℝ := fun i ↦ layeredInitialE 1 1 (gridPoint 4 4 i)
  let H0 : ZMod 4 → ℝ := fun i ↦ layeredInitialH 1 1 1 1 (gridPoint 4 4 i)
  let E := layeredMaxwellExpE epsGrid 1 D E0 H0
  let H := layeredMaxwellExpH epsGrid 1 D E0 H0
  have heps_pos : ∀ i : ZMod 4, 0 < epsGrid i :=
    fun i ↦ layeredPermittivity_pos (by norm_num) (by norm_num)
  have heps_ne : ∀ i : ZMod 4, epsGrid i ≠ 0 := fun i ↦ (heps_pos i).ne'
  have hmu_ne : (1 : ℝ) ≠ 0 := one_ne_zero
  have hw : IsSkewStencil (centeredDiffStencil 1) := isSkewStencil_centeredDiffStencil 1
  have hsol : IsSemiDiscreteLayeredMaxwell epsGrid 1 D E H :=
    isSemiDiscreteLayeredMaxwell_layeredMaxwellExp heps_ne hmu_ne D E0 H0
  have hgrid2 : gridPoint 4 4 (2 : ZMod 4) = 2 := by
    have hval : (2 : ZMod 4).val = 2 := by decide
    rw [gridPoint_apply, hval, gridStep_def]; norm_num
  have hpos_energy : 0 < weightedDiscreteEnergy 1 epsGrid 1 E0 H0 := by
    rw [weightedDiscreteEnergy_def]
    have hE_sum : 0 < ∑ i : ZMod 4, epsGrid i * (E0 i * E0 i) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (heps_pos i).le (mul_self_nonneg (E0 i)))
        ⟨0, Finset.mem_univ 0,
          mul_pos (heps_pos 0) (mul_pos (layeredInitialE_pos _ _ _) (layeredInitialE_pos _ _ _))⟩
    have hH_sum : 0 ≤ ∑ i : ZMod 4, (1 : ℝ) * (H0 i * H0 i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_one (mul_self_nonneg (H0 i))
    nlinarith
  refine ⟨?_, ?_, hsol, hpos_energy,
    fun t ↦ weightedDiscreteEnergy_layeredMaxwellExp_eq_of_isSkewStencil
      1 heps_ne hmu_ne hw E0 H0 t,
    fun t ↦ relWeightedEnergyDrift_eq_zero_of_isSkewStencil 1 hw hsol t,
    isLayeredContinuousMaxwellOn_layeredRightWave (by norm_num) (by norm_num) 2 1 1⟩
  · change layeredPermittivity 1 4 2 (gridPoint 4 4 0) = 1
    rw [gridPoint_zero]; exact layeredPermittivity_of_lt (by norm_num)
  · change layeredPermittivity 1 4 2 (gridPoint 4 4 2) = 4
    rw [hgrid2]; exact layeredPermittivity_of_ge le_rfl

end Witnesses

end Papers.arxiv_2601_01902

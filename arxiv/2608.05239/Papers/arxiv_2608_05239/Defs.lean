module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.Topology.Instances.AddCircle.Lift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Twist Maps, Invariant Graphs, and Gevrey Regularity on the Cylinder

Foundational analytic, dynamical, and Gevrey-regularity structures on $\mathbb{T} = \mathbb{R} /
\mathbb{Z}$ and $\mathbb{T} \times \mathbb{R}$ for Qi Li, Yi Liu, and Lin Wang, *Persistence of
invariant graphs for twist maps under analytic perturbations* (`arXiv:2608.05239`), proved under
standard Lean axioms.

## Main declarations

- `circleLift`, `iteratedCircleDeriv`, `circleDeriv`, `circleAvg`, `c0CircleNorm`: $1$-periodic
  lifts, unconditional descended derivatives, averages, zero-mode Fourier bridge, and $C^0$ norm.
- `IsRealAnalyticCircle`, `IsRealAnalyticCircleMap`, `IsRealAnalyticCircleDiffeo`, `rigidRotation`,
  `rigidRotationHomeomorph`: real-analytic regularity on $\mathbb{T}$ and rigid rotations.
- `IsCylinderLift`, `IsExactSymplecticTwistLift`, `IsC0InvariantGraph`,
  `image_circleGraph_eq_iff_image_liftedGraph_eq`, `HasPropertyA`: cylinder lifts, linear homotopy
  to the identity, exact symplectic twist maps, invariant graphs, and rotational conjugacy.
- `integrableTwistLift`, `integrableTwistMap`, `rescaledProfile`, `perturbedTwistLift`,
  `perturbedTwistMap`, `periodicPrimitive`, `perturbedGeneratingFun`, `perturbedTwistLiftInv`,
  `isExactSymplecticTwistLift_perturbedTwistLift`: integrable and rescaled perturbed twist maps.
- `gevreyNorm`, `gevreySpace`, `trigPolyClass`, `gevreyClass`, `planarGevreyNorm`,
  `planarGevreyNorm_diag_circleLift`, `planarGevreyNorm_perturbedTwistLift_sub`,
  `StretchedDivisorBound`: Gevrey norms/spaces, trigonometric polynomials, planar perturbation norm
  identities, and stretched-exponential small-divisor bounds.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- Lines 89–109: `IsCylinderLift`, `IsExactSymplecticTwistLift`, `IsCylinderLift.homotopic_id`.
- `\label{def:invariant_graph}`, `\label{rem:properties}`: `circleGraph`, `liftedGraph`,
  `IsC0InvariantGraph`, `image_circleGraph_eq_iff_image_liftedGraph_eq`.
- `\label{def:property}`: `IsRealAnalyticCircle`, `IsRealAnalyticCircleMap`,
  `IsRealAnalyticCircleDiffeo`, `rigidRotation`, `rigidRotationHomeomorph`, `HasPropertyA`,
  `HasPropertyA.isC0InvariantGraph`, `hasPropertyA_of_conjugacy`.
- `\label{basmap}`, `\label{yp}` & lines 140–150, 258–295: `integrableTwistLift`,
  `integrableTwistMap`, `isExactSymplecticTwistLift_integrableTwistLift`,
  `hasPropertyA_zero_integrableTwistMap`, `rescaledProfile`, `perturbedTwistLift`,
  `perturbedTwistMap`, `deltaAmp`, `perturbedTwistLiftSeq`, `perturbedTwistMapSeq`,
  `circleAvg_rescaledProfile`, `periodicPrimitive`, `perturbedGeneratingFun`,
  `perturbedTwistLiftInv`, `isExactSymplecticTwistLift_perturbedTwistLift`,
  `planarGevreyNorm_perturbedTwistLift_sub`.
- `\label{gevr}` & lines 166–197: `circleAvg`, `fourierCoeff_zero_eq_circleAvg`, `c0CircleNorm`,
  `gevreyNorm`, `gevreySpace`, `trigPolyClass`, `gevreyClass`, `planarGevreyNorm`,
  `planarGevreyNorm_diag_circleLift`.
- `\label{eq:stretched-divisor}` (line 801): `StretchedDivisorBound`,
  `StretchedDivisorBound.irrational`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped ENNReal
namespace Papers.arxiv_2608_05239

/-! ### 1. Circle lifts, derivatives, averages, uniform norm, analyticity, and rotations -/

/-- Canonical $1$-periodic lift $\tilde{g}(x) = g(x \bmod 1)$ of $g : \mathbb{T} \to E$. -/
def circleLift {E : Type*} (g : UnitAddCircle → E) (x : ℝ) : E := g (x : UnitAddCircle)
/-- Definitional formula for `circleLift`. -/
theorem circleLift_def {E : Type*} (g : UnitAddCircle → E) (x : ℝ) :
    circleLift g x = g (x : UnitAddCircle) := rfl
/-- The lift $\tilde{g}$ of any $g : \mathbb{T} \to E$ is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_circleLift {E : Type*} (g : UnitAddCircle → E) :
    Function.Periodic (circleLift g) 1 := fun x ↦ by
  simp only [circleLift, AddCircle.coe_add_period]
/-- Unit-period invariance $\tilde{g}(x + 1) = \tilde{g}(x)$ of `circleLift`. -/
@[simp, grind =] theorem circleLift_add_one {E : Type*} (g : UnitAddCircle → E) (x : ℝ) :
    circleLift g (x + 1) = circleLift g x := periodic_circleLift g x
/-- Integer-shift invariance $\tilde{g}(x + k) = \tilde{g}(x)$ of `circleLift`. -/
@[simp, grind =] theorem circleLift_add_intCast {E : Type*} (g : UnitAddCircle → E) (x : ℝ)
    (k : ℤ) : circleLift g (x + k) = circleLift g x := by
  simpa using (periodic_circleLift g).int_mul k x
/-- Lifting a constant function on $\mathbb{T}$ yields a constant function on $\mathbb{R}$. -/
@[simp] theorem circleLift_const {E : Type*} (c : E) : circleLift (fun _ ↦ c) = fun _ ↦ c := rfl
/-- Lifting the zero function on $\mathbb{T}$ yields the zero function on $\mathbb{R}$. -/
@[simp, grind =] theorem circleLift_zero {E : Type*} [Zero E] :
    circleLift (0 : UnitAddCircle → E) = 0 := rfl
/-- `circleLift` commutes with pointwise addition. -/
@[simp, grind =] theorem circleLift_add {E : Type*} [Add E] (g₁ g₂ : UnitAddCircle → E) :
    circleLift (g₁ + g₂) = circleLift g₁ + circleLift g₂ := rfl
/-- `circleLift` commutes with pointwise subtraction. -/
@[simp, grind =] theorem circleLift_sub {E : Type*} [Sub E] (g₁ g₂ : UnitAddCircle → E) :
    circleLift (g₁ - g₂) = circleLift g₁ - circleLift g₂ := rfl
/-- `circleLift` commutes with pointwise negation. -/
@[simp, grind =] theorem circleLift_neg {E : Type*} [Neg E] (g : UnitAddCircle → E) :
    circleLift (-g) = -circleLift g := rfl
/-- `circleLift` commutes with scalar multiplication. -/
@[simp, grind =] theorem circleLift_smul {R E : Type*} [SMul R E] (c : R) (g : UnitAddCircle → E) :
    circleLift (c • g) = c • circleLift g := rfl
/-- Continuity of $\tilde{g}$ on $\mathbb{R}$ is equivalent to continuity of $g$ on $\mathbb{T}$. -/
theorem continuous_circleLift_iff {E : Type*} [TopologicalSpace E] {g : UnitAddCircle → E} :
    Continuous (circleLift g) ↔ Continuous g :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.symm

/-- Every iterated derivative $\partial^k \tilde{g}$ of a circle lift is $1$-periodic. -/
theorem periodic_iteratedDeriv_circleLift (k : ℕ) (g : UnitAddCircle → ℝ) :
    Function.Periodic (iteratedDeriv k (circleLift g)) 1 := (periodic_circleLift g).iteratedDeriv k
/-- Unconditional $k$-th derivative $\partial^k g : \mathbb{T} \to \mathbb{R}$ of $g$. -/
noncomputable def iteratedCircleDeriv (k : ℕ) (g : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  Function.Periodic.lift (periodic_iteratedDeriv_circleLift k g)
/-- Definitional formula for `iteratedCircleDeriv`. -/
theorem iteratedCircleDeriv_def (k : ℕ) (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv k g = Function.Periodic.lift (periodic_iteratedDeriv_circleLift k g) := rfl
/-- Evaluating $\partial^k g$ at $x \bmod 1$ agrees with $\partial^k \tilde{g}(x)$. -/
@[simp, grind =] theorem iteratedCircleDeriv_coe (k : ℕ) (g : UnitAddCircle → ℝ) (x : ℝ) :
    iteratedCircleDeriv k g (x : UnitAddCircle) = iteratedDeriv k (circleLift g) x :=
  Function.Periodic.lift_coe _ x
/-- Lifting $\partial^k g$ back to $\mathbb{R}$ recovers $\partial^k \tilde{g}$. -/
@[simp, grind =] theorem circleLift_iteratedCircleDeriv (k : ℕ) (g : UnitAddCircle → ℝ) :
    circleLift (iteratedCircleDeriv k g) = iteratedDeriv k (circleLift g) :=
  funext (iteratedCircleDeriv_coe k g)
/-- The zeroth circle derivative is the identity operator. -/
@[simp, grind =] theorem iteratedCircleDeriv_zero (g : UnitAddCircle → ℝ) :
    iteratedCircleDeriv 0 g = g := by
  ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; simp [circleLift_def]
/-- Every iterated circle derivative of the zero function vanishes. -/
@[simp, grind =] theorem iteratedCircleDeriv_zero_right (k : ℕ) :
    iteratedCircleDeriv k (0 : UnitAddCircle → ℝ) = 0 := by
  ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ; simp

/-- First derivative $g' : \mathbb{T} \to \mathbb{R}$ of a function on $\mathbb{T}$. -/
noncomputable def circleDeriv (g : UnitAddCircle → ℝ) : UnitAddCircle → ℝ := iteratedCircleDeriv 1 g
/-- Definitional formula for `circleDeriv`. -/
theorem circleDeriv_def (g : UnitAddCircle → ℝ) : circleDeriv g = iteratedCircleDeriv 1 g := rfl
/-- Evaluating $g'$ at $x \bmod 1$ agrees unconditionally with $(\tilde{g})'(x)$. -/
@[simp, grind =] theorem circleDeriv_coe (g : UnitAddCircle → ℝ) (x : ℝ) :
    circleDeriv g (x : UnitAddCircle) = deriv (circleLift g) x := by
  rw [circleDeriv, iteratedCircleDeriv_coe, iteratedDeriv_one]
/-- Lifting $g'$ to $\mathbb{R}$ recovers $(\tilde{g})'$. -/
@[simp, grind =] theorem circleLift_circleDeriv (g : UnitAddCircle → ℝ) :
    circleLift (circleDeriv g) = deriv (circleLift g) := funext (circleDeriv_coe g)
/-- If $\tilde{g}$ is $C^k$ on $\mathbb{R}$, then $\partial^k g$ is continuous on $\mathbb{T}$. -/
theorem continuous_iteratedCircleDeriv {k : ℕ} {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ k (circleLift g)) : Continuous (iteratedCircleDeriv k g) := by
  rw [← continuous_circleLift_iff, circleLift_iteratedCircleDeriv]
  exact hg.continuous_iteratedDeriv k le_rfl

/-- Mean value $\langle g \rangle = \int_0^1 \tilde{g}(\theta)\,d\theta$ on $\mathbb{T}$. -/
noncomputable def circleAvg (g : UnitAddCircle → ℝ) : ℝ := ∫ θ in (0 : ℝ)..1, circleLift g θ
/-- Definitional formula for `circleAvg`. -/
theorem circleAvg_def (g : UnitAddCircle → ℝ) :
    circleAvg g = ∫ θ in (0 : ℝ)..1, circleLift g θ := rfl
/-- The mean value of a constant function $c$ on $\mathbb{T}$ equals $c$. -/
@[simp] theorem circleAvg_const (c : ℝ) : circleAvg (fun _ ↦ c) = c := by simp [circleAvg]
/-- The mean value of the zero function on $\mathbb{T}$ is $0$. -/
@[simp, grind =] theorem circleAvg_zero : circleAvg 0 = 0 := by simp [circleAvg]
/-- Linearity of `circleAvg` under addition of continuous functions on $\mathbb{T}$. -/
theorem circleAvg_add {g₁ g₂ : UnitAddCircle → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    circleAvg (g₁ + g₂) = circleAvg g₁ + circleAvg g₂ :=
  intervalIntegral.integral_add
    ((continuous_circleLift_iff.mpr hg₁).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((continuous_circleLift_iff.mpr hg₂).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
/-- Linearity of `circleAvg` under subtraction of continuous functions on $\mathbb{T}$. -/
theorem circleAvg_sub {g₁ g₂ : UnitAddCircle → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    circleAvg (g₁ - g₂) = circleAvg g₁ - circleAvg g₂ :=
  intervalIntegral.integral_sub
    ((continuous_circleLift_iff.mpr hg₁).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((continuous_circleLift_iff.mpr hg₂).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
/-- Homogeneity $\langle c \cdot g \rangle = c \langle g \rangle$ of `circleAvg`. -/
@[simp, grind =] theorem circleAvg_smul (c : ℝ) (g : UnitAddCircle → ℝ) :
    circleAvg (c • g) = c * circleAvg g := by simp [circleAvg]
/-- Negation equivariance $\langle -g \rangle = -\langle g \rangle$ of `circleAvg`. -/
@[simp, grind =] theorem circleAvg_neg (g : UnitAddCircle → ℝ) : circleAvg (-g) = -circleAvg g := by
  simp [circleAvg]
/-- The zeroth Fourier coefficient of $g : \mathbb{T} \to \mathbb{R}$ equals $\langle g \rangle$. -/
theorem fourierCoeff_zero_eq_circleAvg (g : UnitAddCircle → ℝ) :
    fourierCoeff (Complex.ofReal ∘ g) 0 = (circleAvg g : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0]; simp only [div_one, neg_zero, zero_add, one_smul]
  have hcongr : (fun x : ℝ ↦ @fourier 1 0 (x : UnitAddCircle) • ((Complex.ofReal ∘ g) x)) =
      fun x : ℝ ↦ ((circleLift g x : ℝ) : ℂ) := by ext x; simp [circleLift_def]
  rw [hcongr, intervalIntegral.integral_ofReal, circleAvg_def]

/-- Uniform supremum norm $\|g\|_{C^0(\mathbb{T})} = \sup_{x \in \mathbb{T}} |g(x)|$. -/
noncomputable def c0CircleNorm (g : UnitAddCircle → ℝ) : ℝ :=
  sSup ((fun x : UnitAddCircle ↦ |g x|) '' Set.univ)
/-- Definitional formula for `c0CircleNorm`. -/
theorem c0CircleNorm_def (g : UnitAddCircle → ℝ) :
    c0CircleNorm g = sSup ((fun x : UnitAddCircle ↦ |g x|) '' Set.univ) := rfl
/-- Nonnegativity $0 \le \|g\|_{C^0(\mathbb{T})}$ for every $g : \mathbb{T} \to \mathbb{R}$. -/
theorem c0CircleNorm_nonneg (g : UnitAddCircle → ℝ) : 0 ≤ c0CircleNorm g := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨x, -, rfl⟩; exact abs_nonneg (g x)
/-- Pointwise bound $|g(x)| \le \|g\|_{C^0(\mathbb{T})}$ for continuous $g$. -/
theorem abs_le_c0CircleNorm {g : UnitAddCircle → ℝ} (hg : Continuous g) (x : UnitAddCircle) :
    |g x| ≤ c0CircleNorm g :=
  le_csSup (isCompact_univ.image hg.abs).bddAbove ⟨x, Set.mem_univ x, rfl⟩
/-- Bound characterization $\|g\|_{C^0(\mathbb{T})} \le M$ for continuous $g$. -/
theorem c0CircleNorm_le_iff {g : UnitAddCircle → ℝ} (hg : Continuous g) {M : ℝ} :
    c0CircleNorm g ≤ M ↔ ∀ x : UnitAddCircle, |g x| ≤ M := by
  rw [c0CircleNorm, csSup_le_iff (isCompact_univ.image hg.abs).bddAbove (Set.univ_nonempty.image _)]
  simp
/-- Mean-value bound $|\langle g \rangle| \le \|g\|_{C^0(\mathbb{T})}$ for continuous $g$. -/
theorem abs_circleAvg_le_c0CircleNorm {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    |circleAvg g| ≤ c0CircleNorm g := by
  have hle : ‖∫ θ in (0 : ℝ)..1, circleLift g θ‖ ≤ c0CircleNorm g * |1 - (0 : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ abs_le_c0CircleNorm hg θ
  simpa [circleAvg_def, Real.norm_eq_abs] using hle
/-- The $C^0$ norm of the zero function is $0$. -/
@[simp, grind =] theorem c0CircleNorm_zero : c0CircleNorm 0 = 0 := by simp [c0CircleNorm]
private theorem c0CircleNorm_smul_le (c : ℝ) (g : UnitAddCircle → ℝ) :
    c0CircleNorm (c • g) ≤ |c| * c0CircleNorm g := by
  let S : Set ℝ := (fun x : UnitAddCircle ↦ |g x|) '' Set.univ
  let S' : Set ℝ := (fun x : UnitAddCircle ↦ |(c • g) x|) '' Set.univ
  change sSup S' ≤ |c| * sSup S
  rcases eq_or_ne c 0 with rfl | hc
  · simp [S']
  · have hpos : 0 < |c| := abs_pos.mpr hc
    by_cases hbdd : BddAbove S
    · obtain ⟨B, hB⟩ := hbdd
      refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨x, -, rfl⟩
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨x, Set.mem_univ x, rfl⟩) hpos.le
    · have hbdd' : ¬BddAbove S' := fun ⟨B, hB⟩ ↦ hbdd ⟨|c|⁻¹ * B, by
        rintro _ ⟨x, -, rfl⟩
        exact (le_inv_mul_iff₀ hpos).mpr (by
          simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using hB ⟨x, Set.mem_univ x, rfl⟩)⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]

/-- Positive homogeneity $\|c \cdot g\|_{C^0(\mathbb{T})} = |c| \|g\|_{C^0(\mathbb{T})}$. -/
@[simp, grind =] theorem c0CircleNorm_smul (c : ℝ) (g : UnitAddCircle → ℝ) :
    c0CircleNorm (c • g) = |c| * c0CircleNorm g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (c0CircleNorm_smul_le c g) ?_
    have hinv := c0CircleNorm_smul_le c⁻¹ (c • g)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

/-- Real analyticity of $\Psi : \mathbb{T} \to \mathbb{R}$ via its lift $\tilde{\Psi}$. -/
def IsRealAnalyticCircle (Ψ : UnitAddCircle → ℝ) : Prop := ∀ x : ℝ, AnalyticAt ℝ (circleLift Ψ) x
/-- Definitional formula for `IsRealAnalyticCircle`. -/
theorem isRealAnalyticCircle_def (Ψ : UnitAddCircle → ℝ) :
    IsRealAnalyticCircle Ψ = ∀ x : ℝ, AnalyticAt ℝ (circleLift Ψ) x := rfl
/-- Unfolding characterization of `IsRealAnalyticCircle`. -/
@[simp, grind =] theorem isRealAnalyticCircle_iff {Ψ : UnitAddCircle → ℝ} :
    IsRealAnalyticCircle Ψ ↔ ∀ x : ℝ, AnalyticAt ℝ (circleLift Ψ) x := Iff.rfl
/-- Every real-analytic function on $\mathbb{T}$ has a $C^\infty$ lift on $\mathbb{R}$. -/
theorem IsRealAnalyticCircle.contDiff {Ψ : UnitAddCircle → ℝ} (hΨ : IsRealAnalyticCircle Ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleLift Ψ) := contDiff_iff_contDiffAt.mpr fun x ↦ (hΨ x).contDiffAt
/-- Every real-analytic function on $\mathbb{T}$ is continuous. -/
theorem IsRealAnalyticCircle.continuous {Ψ : UnitAddCircle → ℝ} (hΨ : IsRealAnalyticCircle Ψ) :
    Continuous Ψ := continuous_circleLift_iff.mp hΨ.contDiff.continuous
/-- Every constant function on $\mathbb{T}$ is real analytic. -/
theorem IsRealAnalyticCircle.const (c : ℝ) : IsRealAnalyticCircle (fun _ ↦ c) := fun _ ↦
  analyticAt_const

/-- Real analyticity of $h : \mathbb{T} \to \mathbb{T}$ via existence of an analytic lift. -/
def IsRealAnalyticCircleMap (h : UnitAddCircle → UnitAddCircle) : Prop :=
  ∃ H : ℝ → ℝ, (∀ x : ℝ, h (x : UnitAddCircle) = (H x : UnitAddCircle)) ∧ ∀ x : ℝ, AnalyticAt ℝ H x
/-- Definitional formula for `IsRealAnalyticCircleMap`. -/
theorem isRealAnalyticCircleMap_def (h : UnitAddCircle → UnitAddCircle) :
    IsRealAnalyticCircleMap h = (∃ H : ℝ → ℝ,
      (∀ x : ℝ, h (x : UnitAddCircle) = (H x : UnitAddCircle)) ∧ ∀ x : ℝ, AnalyticAt ℝ H x) := rfl
/-- Unfolding characterization of `IsRealAnalyticCircleMap`. -/
@[simp, grind =] theorem isRealAnalyticCircleMap_iff {h : UnitAddCircle → UnitAddCircle} :
    IsRealAnalyticCircleMap h ↔ ∃ H : ℝ → ℝ,
      (∀ x : ℝ, h (x : UnitAddCircle) = (H x : UnitAddCircle)) ∧ ∀ x : ℝ, AnalyticAt ℝ H x :=
  Iff.rfl
/-- The identity map on $\mathbb{T}$ is real analytic. -/
theorem IsRealAnalyticCircleMap.id : IsRealAnalyticCircleMap _root_.id :=
  ⟨_root_.id, fun _ ↦ rfl, fun _ ↦ analyticAt_id⟩
/-- Real-analytic circle maps are closed under composition. -/
theorem IsRealAnalyticCircleMap.comp {h₁ h₂ : UnitAddCircle → UnitAddCircle}
    (hh₁ : IsRealAnalyticCircleMap h₁) (hh₂ : IsRealAnalyticCircleMap h₂) :
    IsRealAnalyticCircleMap (h₁ ∘ h₂) := by
  obtain ⟨H₁, hH₁, ha₁⟩ := hh₁; obtain ⟨H₂, hH₂, ha₂⟩ := hh₂
  exact ⟨H₁ ∘ H₂, fun x ↦ by simp only [Function.comp_apply, hH₂ x, hH₁ (H₂ x)],
    fun x ↦ (ha₁ (H₂ x)).comp (ha₂ x)⟩

/-- Real-analytic circle diffeomorphism predicate on $h : \mathbb{T} \simeq_{\mathrm{top}}
\mathbb{T}$. -/
def IsRealAnalyticCircleDiffeo (h : UnitAddCircle ≃ₜ UnitAddCircle) : Prop :=
  IsRealAnalyticCircleMap h ∧ IsRealAnalyticCircleMap h.symm
/-- Definitional formula for `IsRealAnalyticCircleDiffeo`. -/
theorem isRealAnalyticCircleDiffeo_def (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    IsRealAnalyticCircleDiffeo h =
      (IsRealAnalyticCircleMap h ∧ IsRealAnalyticCircleMap h.symm) := rfl
/-- Unfolding characterization of `IsRealAnalyticCircleDiffeo`. -/
@[simp, grind =] theorem isRealAnalyticCircleDiffeo_iff {h : UnitAddCircle ≃ₜ UnitAddCircle} :
    IsRealAnalyticCircleDiffeo h ↔ IsRealAnalyticCircleMap h ∧ IsRealAnalyticCircleMap h.symm :=
  Iff.rfl
/-- The identity homeomorphism of $\mathbb{T}$ is a real-analytic circle diffeomorphism. -/
theorem IsRealAnalyticCircleDiffeo.refl :
    IsRealAnalyticCircleDiffeo (Homeomorph.refl UnitAddCircle) :=
  ⟨IsRealAnalyticCircleMap.id, IsRealAnalyticCircleMap.id⟩
/-- Symmetry of real-analytic circle diffeomorphisms under inversion. -/
theorem IsRealAnalyticCircleDiffeo.symm {h : UnitAddCircle ≃ₜ UnitAddCircle}
    (hh : IsRealAnalyticCircleDiffeo h) : IsRealAnalyticCircleDiffeo h.symm := ⟨hh.2, hh.1⟩
/-- Transitivity of real-analytic circle diffeomorphisms under composition. -/
theorem IsRealAnalyticCircleDiffeo.trans {h₁ h₂ : UnitAddCircle ≃ₜ UnitAddCircle}
    (hh₁ : IsRealAnalyticCircleDiffeo h₁) (hh₂ : IsRealAnalyticCircleDiffeo h₂) :
    IsRealAnalyticCircleDiffeo (h₁.trans h₂) := ⟨hh₂.1.comp hh₁.1, hh₁.2.comp hh₂.2⟩

/-- Rigid rotation $R_\omega(\theta) = \theta + \omega$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
def rigidRotation (ω : ℝ) (θ : UnitAddCircle) : UnitAddCircle := θ + (ω : UnitAddCircle)
/-- Definitional formula for `rigidRotation`. -/
theorem rigidRotation_def (ω : ℝ) (θ : UnitAddCircle) :
    rigidRotation ω θ = θ + (ω : UnitAddCircle) := rfl
/-- Pointwise evaluation of `rigidRotation`. -/
@[simp, grind =] theorem rigidRotation_apply (ω : ℝ) (θ : UnitAddCircle) :
    rigidRotation ω θ = θ + (ω : UnitAddCircle) := rfl
/-- Bundled homeomorphism $\mathbb{T} \simeq_{\mathrm{top}} \mathbb{T}$ given by $R_\omega$. -/
def rigidRotationHomeomorph (ω : ℝ) : UnitAddCircle ≃ₜ UnitAddCircle where
  toFun := rigidRotation ω
  invFun := rigidRotation (-ω)
  left_inv θ := by simp [rigidRotation, add_assoc]
  right_inv θ := by simp [rigidRotation, add_assoc]
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.add continuous_const
/-- Coercion of `rigidRotationHomeomorph` to a function is `rigidRotation`. -/
@[simp, grind =] theorem coe_rigidRotationHomeomorph (ω : ℝ) :
    ⇑(rigidRotationHomeomorph ω) = rigidRotation ω := rfl
/-- Inverse of `rigidRotationHomeomorph ω` is `rigidRotationHomeomorph (-ω)`. -/
@[simp] theorem rigidRotationHomeomorph_symm (ω : ℝ) :
    (rigidRotationHomeomorph ω).symm = rigidRotationHomeomorph (-ω) := by ext θ; rfl
/-- Every rigid rotation $R_\omega$ is a real-analytic circle diffeomorphism. -/
theorem isRealAnalyticCircleDiffeo_rigidRotationHomeomorph (ω : ℝ) :
    IsRealAnalyticCircleDiffeo (rigidRotationHomeomorph ω) :=
  ⟨⟨fun x ↦ x + ω, fun x ↦ by simp [rigidRotation], fun _ ↦ analyticAt_id.add analyticAt_const⟩,
    ⟨fun x ↦ x + -ω, fun x ↦ by
      rw [rigidRotationHomeomorph_symm, coe_rigidRotationHomeomorph, rigidRotation_apply,
        AddCircle.coe_add, AddCircle.coe_neg], fun _ ↦ analyticAt_id.add analyticAt_const⟩⟩

/-! ### 2. Exact symplectic twist maps, invariant graphs, Property $A_\omega$, and perturbations -/

/-- Degree-one horizontal lift predicate for $F : \mathbb{R}^2 \to \mathbb{R}^2$ over $f$. -/
def IsCylinderLift (F : ℝ × ℝ → ℝ × ℝ) (f : UnitAddCircle × ℝ → UnitAddCircle × ℝ) : Prop :=
  ∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + 1, (F (x, y)).2) ∧
    f ((x : UnitAddCircle), y) = (((F (x, y)).1 : UnitAddCircle), (F (x, y)).2)
/-- Definitional formula for `IsCylinderLift`. -/
theorem isCylinderLift_def (F : ℝ × ℝ → ℝ × ℝ) (f : UnitAddCircle × ℝ → UnitAddCircle × ℝ) :
    IsCylinderLift F f = (∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + 1, (F (x, y)).2) ∧
      f ((x : UnitAddCircle), y) = (((F (x, y)).1 : UnitAddCircle), (F (x, y)).2)) := rfl
/-- Unfolding characterization of `IsCylinderLift`. -/
@[simp, grind =] theorem isCylinderLift_iff {F : ℝ × ℝ → ℝ × ℝ}
    {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ} :
    IsCylinderLift F f ↔ ∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + 1, (F (x, y)).2) ∧
      f ((x : UnitAddCircle), y) = (((F (x, y)).1 : UnitAddCircle), (F (x, y)).2) := Iff.rfl

private theorem IsCylinderLift.add_intCast {F : ℝ × ℝ → ℝ × ℝ}
    {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ} (hFf : IsCylinderLift F f)
    (x y : ℝ) (k : ℤ) : F (x + k, y) = ((F (x, y)).1 + k, (F (x, y)).2) := by
  have hfst : ∀ t : ℝ, (F (t + 1, y)).1 = (F (t, y)).1 + 1 := fun t ↦ by rw [(hFf t y).1]
  have hsnd : Function.Periodic (fun t : ℝ ↦ (F (t, y)).2) 1 := fun t ↦ by
    dsimp only; rw [(hFf t y).1]
  refine Prod.ext ?_ ?_
  · simpa using AddCircle.lift_add_int_mul (T := (1 : ℝ)) (F := fun t ↦ (F (t, y)).1) hfst x k
  · simpa using hsnd.int_mul k x

/-- Continuity of the cylinder map $f$ descended from a continuous lift $F$. -/
theorem IsCylinderLift.continuous {F : ℝ × ℝ → ℝ × ℝ}
    {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ} (hFf : IsCylinderLift F f)
    (hF : Continuous F) : Continuous f := by
  have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → UnitAddCircle) (_root_.id : ℝ → ℝ)) :=
    IsOpenQuotientMap.prodMap QuotientAddGroup.isOpenQuotientMap_mk IsOpenQuotientMap.id
  rw [hq.isQuotientMap.continuous_iff]
  have hcomp : f ∘ Prod.map ((↑) : ℝ → UnitAddCircle) _root_.id =
      Prod.map ((↑) : ℝ → UnitAddCircle) _root_.id ∘ F := by ext ⟨x, y⟩ <;> simp [(hFf x y).2]
  exact hcomp ▸ ((continuous_quotient_mk'.prodMap continuous_id).comp hF)

/-- Every cylinder map $f$ with a continuous degree-one lift $F$ is homotopic to the identity. -/
theorem IsCylinderLift.homotopic_id {F : ℝ × ℝ → ℝ × ℝ}
    {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ} (hFf : IsCylinderLift F f) (hF : Continuous F) :
    (ContinuousMap.id (UnitAddCircle × ℝ)).Homotopic ⟨f, hFf.continuous hF⟩ := by
  have hper₁ : ∀ y : ℝ, Function.Periodic (fun x : ℝ ↦ (F (x, y)).1 - x) 1 := fun y x ↦ by
    dsimp only; rw [(hFf x y).1]; ring
  have hper₂ : ∀ y : ℝ, Function.Periodic (fun x : ℝ ↦ (F (x, y)).2 - y) 1 := fun y x ↦ by
    dsimp only; rw [(hFf x y).1]
  let d₁ : UnitAddCircle × ℝ → ℝ := fun p ↦ Function.Periodic.lift (hper₁ p.2) p.1
  let d₂ : UnitAddCircle × ℝ → ℝ := fun p ↦ Function.Periodic.lift (hper₂ p.2) p.1
  have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → UnitAddCircle) (_root_.id : ℝ → ℝ)) :=
    IsOpenQuotientMap.prodMap QuotientAddGroup.isOpenQuotientMap_mk IsOpenQuotientMap.id
  have hd₁ : Continuous d₁ := hq.isQuotientMap.continuous_iff.mpr (hF.fst.sub continuous_fst)
  have hd₂ : Continuous d₂ := hq.isQuotientMap.continuous_iff.mpr (hF.snd.sub continuous_snd)
  refine ⟨{
    toFun := fun tp ↦ (tp.2.1 + (((tp.1 : ℝ) * d₁ tp.2 : ℝ) : UnitAddCircle),
      tp.2.2 + (tp.1 : ℝ) * d₂ tp.2)
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_snd.fst.add (continuous_quotient_mk'.comp
          ((continuous_subtype_val.comp continuous_fst).mul (hd₁.comp continuous_snd)))
      · exact continuous_snd.snd.add
          ((continuous_subtype_val.comp continuous_fst).mul (hd₂.comp continuous_snd))
    map_zero_left := fun ⟨θ, y⟩ ↦ by simp
    map_one_left := fun ⟨θ, y⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      dsimp only [d₁, d₂, ContinuousMap.coe_mk]
      rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe, (hFf x y).2]
      ext1 <;> dsimp only <;> rw [Set.Icc.coe_one]
      · rw [one_mul, ← AddCircle.coe_add, add_sub_cancel]
      · ring }⟩

/-- Planar lift predicate for an exact symplectic monotone twist diffeomorphism. -/
def IsExactSymplecticTwistLift (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 F ∧
    (∃ G : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
    (∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + 1, (F (x, y)).2)) ∧
    (∀ x y : ℝ, 0 < deriv (fun y' ↦ (F (x, y')).1) y) ∧
    (∃ M : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 M ∧
      Function.LeftInverse M (fun p : ℝ × ℝ ↦ (p.1, (F p).1)) ∧
      Function.RightInverse M (fun p : ℝ × ℝ ↦ (p.1, (F p).1))) ∧
    (∃ S : ℝ × ℝ → ℝ, ContDiff ℝ 1 S ∧ (∀ x X : ℝ, S (x + 1, X + 1) = S (x, X)) ∧
      ∀ x y : ℝ, y = -deriv (fun x' ↦ S (x', (F (x, y)).1)) x ∧
        (F (x, y)).2 = deriv (fun X' ↦ S (x, X')) (F (x, y)).1)
/-- Definitional formula for `IsExactSymplecticTwistLift`. -/
theorem isExactSymplecticTwistLift_def (F : ℝ × ℝ → ℝ × ℝ) :
    IsExactSymplecticTwistLift F = (ContDiff ℝ 1 F ∧
      (∃ G : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 G ∧
        Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
      (∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + 1, (F (x, y)).2)) ∧
      (∀ x y : ℝ, 0 < deriv (fun y' ↦ (F (x, y')).1) y) ∧
      (∃ M : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 M ∧
        Function.LeftInverse M (fun p : ℝ × ℝ ↦ (p.1, (F p).1)) ∧
        Function.RightInverse M (fun p : ℝ × ℝ ↦ (p.1, (F p).1))) ∧
      (∃ S : ℝ × ℝ → ℝ, ContDiff ℝ 1 S ∧ (∀ x X : ℝ, S (x + 1, X + 1) = S (x, X)) ∧
        ∀ x y : ℝ, y = -deriv (fun x' ↦ S (x', (F (x, y)).1)) x ∧
          (F (x, y)).2 = deriv (fun X' ↦ S (x, X')) (F (x, y)).1)) := rfl
/-- Unfolding characterization of `IsExactSymplecticTwistLift`. -/
@[simp, grind =] theorem isExactSymplecticTwistLift_iff {F : ℝ × ℝ → ℝ × ℝ} :
    IsExactSymplecticTwistLift F ↔ ContDiff ℝ 1 F ∧
      (∃ G : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 G ∧
        Function.LeftInverse G F ∧ Function.RightInverse G F) ∧
      (∀ x y : ℝ, F (x + 1, y) = ((F (x, y)).1 + 1, (F (x, y)).2)) ∧
      (∀ x y : ℝ, 0 < deriv (fun y' ↦ (F (x, y')).1) y) ∧
      (∃ M : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 1 M ∧
        Function.LeftInverse M (fun p : ℝ × ℝ ↦ (p.1, (F p).1)) ∧
        Function.RightInverse M (fun p : ℝ × ℝ ↦ (p.1, (F p).1))) ∧
      (∃ S : ℝ × ℝ → ℝ, ContDiff ℝ 1 S ∧ (∀ x X : ℝ, S (x + 1, X + 1) = S (x, X)) ∧
        ∀ x y : ℝ, y = -deriv (fun x' ↦ S (x', (F (x, y)).1)) x ∧
          (F (x, y)).2 = deriv (fun X' ↦ S (x, X')) (F (x, y)).1) := Iff.rfl
/-- Every cylinder map induced by an `IsExactSymplecticTwistLift` is homotopic to the identity. -/
theorem IsExactSymplecticTwistLift.homotopic_id {F : ℝ × ℝ → ℝ × ℝ}
    {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ} (hF : IsExactSymplecticTwistLift F)
    (hFf : IsCylinderLift F f) :
    (ContinuousMap.id (UnitAddCircle × ℝ)).Homotopic ⟨f, hFf.continuous hF.1.continuous⟩ :=
  hFf.homotopic_id hF.1.continuous

/-- Graph $\Gamma_\Psi = \{(x, \Psi(x)) : x \in \mathbb{T}\}$ on $\mathbb{T} \times \mathbb{R}$. -/
def circleGraph (Ψ : UnitAddCircle → ℝ) : Set (UnitAddCircle × ℝ) := {p | p.2 = Ψ p.1}
/-- Definitional formula for `circleGraph`. -/
theorem circleGraph_def (Ψ : UnitAddCircle → ℝ) : circleGraph Ψ = {p | p.2 = Ψ p.1} := rfl
/-- Membership characterization for `circleGraph`. -/
@[simp, grind =] theorem mem_circleGraph_iff {Ψ : UnitAddCircle → ℝ} {p : UnitAddCircle × ℝ} :
    p ∈ circleGraph Ψ ↔ p.2 = Ψ p.1 := Iff.rfl

/-- Lifted graph $\tilde{\Gamma}_\Psi = \{(x, \tilde{\Psi}(x)) : x \in \mathbb{R}\}$. -/
def liftedGraph (Ψ : UnitAddCircle → ℝ) : Set (ℝ × ℝ) := {p | p.2 = circleLift Ψ p.1}
/-- Definitional formula for `liftedGraph`. -/
theorem liftedGraph_def (Ψ : UnitAddCircle → ℝ) :
    liftedGraph Ψ = {p | p.2 = circleLift Ψ p.1} := rfl
/-- Membership characterization for `liftedGraph`. -/
@[simp, grind =] theorem mem_liftedGraph_iff {Ψ : UnitAddCircle → ℝ} {p : ℝ × ℝ} :
    p ∈ liftedGraph Ψ ↔ p.2 = circleLift Ψ p.1 := Iff.rfl

/-- Predicate stating that $\Gamma \subset \mathbb{T} \times \mathbb{R}$ is a $C^0$-invariant
graph. -/
def IsC0InvariantGraph (f : UnitAddCircle × ℝ → UnitAddCircle × ℝ)
    (Γ : Set (UnitAddCircle × ℝ)) : Prop :=
  (∃ Ψ : UnitAddCircle → ℝ, Continuous Ψ ∧ Γ = circleGraph Ψ) ∧ f '' Γ = Γ
/-- Definitional formula for `IsC0InvariantGraph`. -/
theorem isC0InvariantGraph_def (f : UnitAddCircle × ℝ → UnitAddCircle × ℝ)
    (Γ : Set (UnitAddCircle × ℝ)) : IsC0InvariantGraph f Γ =
      ((∃ Ψ : UnitAddCircle → ℝ, Continuous Ψ ∧ Γ = circleGraph Ψ) ∧ f '' Γ = Γ) := rfl
/-- Unfolding characterization of `IsC0InvariantGraph`. -/
@[simp, grind =] theorem isC0InvariantGraph_iff {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ}
    {Γ : Set (UnitAddCircle × ℝ)} : IsC0InvariantGraph f Γ ↔
      (∃ Ψ : UnitAddCircle → ℝ, Continuous Ψ ∧ Γ = circleGraph Ψ) ∧ f '' Γ = Γ := Iff.rfl

/-- Equivalence between invariance of $\Gamma_\Psi$ under $f$ and $\tilde{\Gamma}_\Psi$ under
$F$. -/
theorem image_circleGraph_eq_iff_image_liftedGraph_eq {F : ℝ × ℝ → ℝ × ℝ}
    {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ} (hFf : IsCylinderLift F f)
    (Ψ : UnitAddCircle → ℝ) :
    f '' circleGraph Ψ = circleGraph Ψ ↔ F '' liftedGraph Ψ = liftedGraph Ψ := by
  refine ⟨fun hf ↦ Set.Subset.antisymm ?_ ?_, fun hF ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    rw [mem_liftedGraph_iff] at hxy ⊢
    have hmem : f ((x : UnitAddCircle), y) ∈ f '' circleGraph Ψ :=
      ⟨((x : UnitAddCircle), y), hxy, rfl⟩
    rwa [hf, (hFf x y).2, mem_circleGraph_iff] at hmem
  · rintro ⟨x', y'⟩ hxy'
    rw [mem_liftedGraph_iff] at hxy'
    have hmem' : ((x' : UnitAddCircle), y') ∈ f '' circleGraph Ψ := by rwa [hf, mem_circleGraph_iff]
    obtain ⟨⟨θ, y⟩, hθy, hf_eq⟩ := hmem'
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [mem_circleGraph_iff] at hθy; rw [(hFf x₀ y).2, Prod.mk.injEq] at hf_eq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hf_eq.1)
    refine ⟨(x₀ + k, y), by rw [mem_liftedGraph_iff, circleLift_add_intCast]; exact hθy, ?_⟩
    rw [hFf.add_intCast x₀ y k, hf_eq.2]; refine Prod.ext ?_ rfl; dsimp only
    have hk' : (k : ℝ) = -(F (x₀, y)).1 + x' := by simpa [zsmul_eq_mul] using hk
    linarith
  · rintro _ ⟨⟨θ, y⟩, hθy, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hmem : F (x, y) ∈ F '' liftedGraph Ψ := ⟨(x, y), hθy, rfl⟩
    rw [hF, mem_liftedGraph_iff] at hmem; rwa [(hFf x y).2, mem_circleGraph_iff]
  · rintro ⟨θ', y'⟩ hθy'
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective θ'
    have hmem' : (x', y') ∈ F '' liftedGraph Ψ := by rwa [hF, mem_liftedGraph_iff]
    obtain ⟨⟨x, y⟩, hxy, hF_eq⟩ := hmem'
    exact ⟨((x : UnitAddCircle), y), hxy, by rw [(hFf x y).2, hF_eq]⟩

/-- Real-analytic invariant graph predicate with dynamics analytically conjugate to $R_\omega$. -/
def HasPropertyA (ω : ℝ) (f : UnitAddCircle × ℝ → UnitAddCircle × ℝ)
    (Γ : Set (UnitAddCircle × ℝ)) : Prop :=
  ∃ Ψ : UnitAddCircle → ℝ, IsRealAnalyticCircle Ψ ∧ Γ = circleGraph Ψ ∧ f '' Γ = Γ ∧
    ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, IsRealAnalyticCircleDiffeo h ∧ ∀ θ : UnitAddCircle,
      f (h θ, Ψ (h θ)) = (h (rigidRotation ω θ), Ψ (h (rigidRotation ω θ)))
/-- Definitional formula for `HasPropertyA`. -/
theorem hasPropertyA_def (ω : ℝ) (f : UnitAddCircle × ℝ → UnitAddCircle × ℝ)
    (Γ : Set (UnitAddCircle × ℝ)) : HasPropertyA ω f Γ =
      (∃ Ψ : UnitAddCircle → ℝ, IsRealAnalyticCircle Ψ ∧ Γ = circleGraph Ψ ∧ f '' Γ = Γ ∧
        ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, IsRealAnalyticCircleDiffeo h ∧ ∀ θ : UnitAddCircle,
          f (h θ, Ψ (h θ)) = (h (rigidRotation ω θ), Ψ (h (rigidRotation ω θ)))) := rfl
/-- Unfolding characterization of `HasPropertyA`. -/
@[simp, grind =] theorem hasPropertyA_iff {ω : ℝ} {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ}
    {Γ : Set (UnitAddCircle × ℝ)} : HasPropertyA ω f Γ ↔
      ∃ Ψ : UnitAddCircle → ℝ, IsRealAnalyticCircle Ψ ∧ Γ = circleGraph Ψ ∧ f '' Γ = Γ ∧
        ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, IsRealAnalyticCircleDiffeo h ∧ ∀ θ : UnitAddCircle,
          f (h θ, Ψ (h θ)) = (h (rigidRotation ω θ), Ψ (h (rigidRotation ω θ))) := Iff.rfl
/-- Every graph satisfying `HasPropertyA` is in particular a $C^0$-invariant graph. -/
theorem HasPropertyA.isC0InvariantGraph {ω : ℝ} {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ}
    {Γ : Set (UnitAddCircle × ℝ)} (hΓ : HasPropertyA ω f Γ) : IsC0InvariantGraph f Γ := by
  obtain ⟨Ψ, hΨ, rfl, hinv, -⟩ := hΓ; exact ⟨⟨Ψ, hΨ.continuous, rfl⟩, hinv⟩

/-- Constructor establishing `HasPropertyA` directly from a real-analytic rotational conjugacy. -/
theorem hasPropertyA_of_conjugacy {ω : ℝ} {f : UnitAddCircle × ℝ → UnitAddCircle × ℝ}
    (Ψ : UnitAddCircle → ℝ) (hΨ : IsRealAnalyticCircle Ψ)
    (h : UnitAddCircle ≃ₜ UnitAddCircle) (hh : IsRealAnalyticCircleDiffeo h)
    (hconj : ∀ θ : UnitAddCircle,
      f (h θ, Ψ (h θ)) = (h (rigidRotation ω θ), Ψ (h (rigidRotation ω θ)))) :
    HasPropertyA ω f (circleGraph Ψ) := by
  refine ⟨Ψ, hΨ, rfl, Set.Subset.antisymm ?_ ?_, h, hh, hconj⟩
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; rw [mem_circleGraph_iff] at hxy; dsimp only at hxy; subst hxy
    simpa [h.apply_symm_apply] using
      show f (h (h.symm x), Ψ (h (h.symm x))) ∈ circleGraph Ψ by
        rw [hconj (h.symm x), mem_circleGraph_iff]
  · rintro ⟨x, y⟩ hxy; rw [mem_circleGraph_iff] at hxy; dsimp only at hxy; subst hxy
    let θ := (rigidRotationHomeomorph ω).symm (h.symm x)
    have hθ : h (rigidRotation ω θ) = x := by change h (rigidRotationHomeomorph ω θ) = x; simp [θ]
    exact ⟨(h θ, Ψ (h θ)), rfl, by rw [hconj θ, hθ]⟩

/-- Planar lift $\tilde{T}_\omega(x, y) = (x + \omega + y, y)$ of the integrable twist map. -/
def integrableTwistLift (ω : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + ω + p.2, p.2)
/-- Definitional formula for `integrableTwistLift`. -/
theorem integrableTwistLift_def (ω : ℝ) (p : ℝ × ℝ) :
    integrableTwistLift ω p = (p.1 + ω + p.2, p.2) := rfl
/-- Pointwise evaluation of `integrableTwistLift`. -/
@[simp, grind =] theorem integrableTwistLift_apply (ω : ℝ) (p : ℝ × ℝ) :
    integrableTwistLift ω p = (p.1 + ω + p.2, p.2) := rfl
/-- Integrable twist map $T_\omega(x, y) = (x + \omega + y, y)$ on $\mathbb{T} \times
\mathbb{R}$. -/
def integrableTwistMap (ω : ℝ) (p : UnitAddCircle × ℝ) : UnitAddCircle × ℝ :=
  (p.1 + (ω : UnitAddCircle) + (p.2 : UnitAddCircle), p.2)
/-- Definitional formula for `integrableTwistMap`. -/
theorem integrableTwistMap_def (ω : ℝ) (p : UnitAddCircle × ℝ) :
    integrableTwistMap ω p = (p.1 + (ω : UnitAddCircle) + (p.2 : UnitAddCircle), p.2) := rfl
/-- Pointwise evaluation of `integrableTwistMap`. -/
@[simp, grind =] theorem integrableTwistMap_apply (ω : ℝ) (p : UnitAddCircle × ℝ) :
    integrableTwistMap ω p = (p.1 + (ω : UnitAddCircle) + (p.2 : UnitAddCircle), p.2) := rfl
/-- `integrableTwistLift ω` is a degree-one cylinder lift of `integrableTwistMap ω`. -/
theorem isCylinderLift_integrableTwist (ω : ℝ) :
    IsCylinderLift (integrableTwistLift ω) (integrableTwistMap ω) := fun x y ↦
  ⟨by simp only [integrableTwistLift_apply, Prod.mk.injEq, and_true]; ring,
    by simp [integrableTwistLift_apply, integrableTwistMap_apply]⟩
/-- The zero graph $\{y = 0\}$ satisfies Property $A_\omega$ for $T_\omega$. -/
theorem hasPropertyA_zero_integrableTwistMap (ω : ℝ) :
    HasPropertyA ω (integrableTwistMap ω) (circleGraph (fun _ ↦ 0)) :=
  hasPropertyA_of_conjugacy (fun _ ↦ 0) (IsRealAnalyticCircle.const 0)
    (Homeomorph.refl UnitAddCircle) IsRealAnalyticCircleDiffeo.refl fun θ ↦ by
      simp [integrableTwistMap_apply, rigidRotation_apply]

/-- Frequency-$N$ rescaled profile $\varphi_N(x) = \varphi(N x)$ on $\mathbb{T}$. -/
def rescaledProfile (φ : UnitAddCircle → ℝ) (N : ℕ) (x : UnitAddCircle) : ℝ := φ (N • x)
/-- Definitional formula for `rescaledProfile`. -/
theorem rescaledProfile_def (φ : UnitAddCircle → ℝ) (N : ℕ) (x : UnitAddCircle) :
    rescaledProfile φ N x = φ (N • x) := rfl
/-- Lifting $\varphi(N \cdot)$ to $\mathbb{R}$ rescales the argument of $\tilde{\varphi}$ by $N$. -/
@[simp, grind =] theorem circleLift_rescaledProfile (φ : UnitAddCircle → ℝ) (N : ℕ) (x : ℝ) :
    circleLift (rescaledProfile φ N) x = circleLift φ ((N : ℝ) * x) := by
  rw [circleLift_def, circleLift_def, rescaledProfile_def, ← QuotientAddGroup.mk_nsmul,
    nsmul_eq_mul]

/-- Planar lift $\tilde{f}(x, y)$ of the high-frequency perturbed twist map. -/
def perturbedTwistLift (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + ω + p.2 + δ * circleLift (rescaledProfile φ N) p.1,
    p.2 + δ * circleLift (rescaledProfile φ N) p.1)
/-- Definitional formula for `perturbedTwistLift`. -/
theorem perturbedTwistLift_def (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) (p : ℝ × ℝ) :
    perturbedTwistLift ω δ φ N p = (p.1 + ω + p.2 + δ * circleLift (rescaledProfile φ N) p.1,
      p.2 + δ * circleLift (rescaledProfile φ N) p.1) := rfl
/-- Pointwise evaluation of `perturbedTwistLift`. -/
@[simp, grind =] theorem perturbedTwistLift_apply (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ)
    (p : ℝ × ℝ) : perturbedTwistLift ω δ φ N p =
      (p.1 + ω + p.2 + δ * circleLift φ ((N : ℝ) * p.1),
        p.2 + δ * circleLift φ ((N : ℝ) * p.1)) := by
  rw [perturbedTwistLift_def, circleLift_rescaledProfile]

/-- High-frequency perturbed twist map $f(x, y)$ on $\mathbb{T} \times \mathbb{R}$. -/
def perturbedTwistMap (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ)
    (p : UnitAddCircle × ℝ) : UnitAddCircle × ℝ :=
  (p.1 + (ω : UnitAddCircle) + ((p.2 + δ * rescaledProfile φ N p.1 : ℝ) : UnitAddCircle),
    p.2 + δ * rescaledProfile φ N p.1)
/-- Definitional formula for `perturbedTwistMap`. -/
theorem perturbedTwistMap_def (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ)
    (p : UnitAddCircle × ℝ) : perturbedTwistMap ω δ φ N p =
      (p.1 + (ω : UnitAddCircle) + ((p.2 + δ * rescaledProfile φ N p.1 : ℝ) : UnitAddCircle),
        p.2 + δ * rescaledProfile φ N p.1) := rfl
/-- Pointwise evaluation of `perturbedTwistMap`. -/
@[simp, grind =] theorem perturbedTwistMap_apply (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ)
    (p : UnitAddCircle × ℝ) : perturbedTwistMap ω δ φ N p =
      (p.1 + (ω : UnitAddCircle) + ((p.2 + δ * rescaledProfile φ N p.1 : ℝ) : UnitAddCircle),
        p.2 + δ * rescaledProfile φ N p.1) := rfl
/-- `perturbedTwistLift ω δ φ N` is a degree-one cylinder lift of `perturbedTwistMap ω δ φ N`. -/
theorem isCylinderLift_perturbedTwist (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) :
    IsCylinderLift (perturbedTwistLift ω δ φ N) (perturbedTwistMap ω δ φ N) := fun x y ↦ by
  have hper : circleLift φ ((N : ℝ) * (x + 1)) = circleLift φ ((N : ℝ) * x) := by
    rw [mul_add, mul_one]; simpa using circleLift_add_intCast φ ((N : ℝ) * x) (N : ℤ)
  have hx : rescaledProfile φ N (x : UnitAddCircle) = circleLift φ ((N : ℝ) * x) :=
    circleLift_rescaledProfile φ N x
  refine ⟨by simp only [perturbedTwistLift_apply, hper, Prod.mk.injEq, and_true]; ring, ?_⟩
  simp only [perturbedTwistLift_apply, perturbedTwistMap_apply, hx, AddCircle.coe_add, add_assoc]

/-- Stretched-exponential perturbation amplitude $\delta_N = \exp(-N^{\tau_*})$. -/
noncomputable def deltaAmp (τ_star : ℝ) (N : ℕ) : ℝ := Real.exp (-((N : ℝ) ^ τ_star))
/-- Definitional formula for `deltaAmp`. -/
theorem deltaAmp_def (τ_star : ℝ) (N : ℕ) :
    deltaAmp τ_star N = Real.exp (-((N : ℝ) ^ τ_star)) := rfl
/-- Strict positivity $0 < \delta_N$ of `deltaAmp`. -/
theorem deltaAmp_pos (τ_star : ℝ) (N : ℕ) : 0 < deltaAmp τ_star N := Real.exp_pos _
/-- Sequence of planar perturbed twist lifts $\tilde{f}_m$ associated with $(N_m)$ and $\tau_*$. -/
noncomputable def perturbedTwistLiftSeq (ω τ_star : ℝ) (φ : UnitAddCircle → ℝ)
    (Nseq : ℕ → ℕ) (m : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  perturbedTwistLift ω (deltaAmp τ_star (Nseq m)) φ (Nseq m)
/-- Definitional formula for `perturbedTwistLiftSeq`. -/
theorem perturbedTwistLiftSeq_def (ω τ_star : ℝ) (φ : UnitAddCircle → ℝ)
    (Nseq : ℕ → ℕ) (m : ℕ) : perturbedTwistLiftSeq ω τ_star φ Nseq m =
      perturbedTwistLift ω (deltaAmp τ_star (Nseq m)) φ (Nseq m) := rfl
/-- Sequence of cylinder perturbed twist maps $f_m$ associated with $(N_m)$ and $\tau_*$. -/
noncomputable def perturbedTwistMapSeq (ω τ_star : ℝ) (φ : UnitAddCircle → ℝ)
    (Nseq : ℕ → ℕ) (m : ℕ) : UnitAddCircle × ℝ → UnitAddCircle × ℝ :=
  perturbedTwistMap ω (deltaAmp τ_star (Nseq m)) φ (Nseq m)
/-- Definitional formula for `perturbedTwistMapSeq`. -/
theorem perturbedTwistMapSeq_def (ω τ_star : ℝ) (φ : UnitAddCircle → ℝ)
    (Nseq : ℕ → ℕ) (m : ℕ) : perturbedTwistMapSeq ω τ_star φ Nseq m =
      perturbedTwistMap ω (deltaAmp τ_star (Nseq m)) φ (Nseq m) := rfl

/-- Rescaling a continuous profile $\varphi$ by any integer $N \ge 1$ preserves its mean value. -/
theorem circleAvg_rescaledProfile {φ : UnitAddCircle → ℝ} (hφ : Continuous φ)
    {N : ℕ} (hN : 1 ≤ N) : circleAvg (rescaledProfile φ N) = circleAvg φ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∀ a b : ℝ, IntervalIntegrable (circleLift φ) MeasureTheory.volume a b :=
    (continuous_circleLift_iff.mpr hφ).intervalIntegrable
  rw [circleAvg_def]; simp_rw [circleLift_rescaledProfile]
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ circleLift φ t) hN0]
  have hper := (periodic_circleLift φ).intervalIntegral_add_zsmul_eq (N : ℤ) 0 hint
  simp only [mul_zero, mul_one, zero_add, zsmul_eq_mul, Int.cast_natCast, smul_eq_mul] at hper ⊢
  rw [hper, ← circleAvg_def, inv_mul_cancel_left₀ hN0]

/-- Rescaled primitive $W_N(x) = N^{-1} \int_0^{N x} \tilde{\varphi}(t)\,dt$ on $\mathbb{R}$. -/
noncomputable def periodicPrimitive (φ : UnitAddCircle → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((N : ℝ) * x), circleLift φ t
/-- Definitional formula for `periodicPrimitive`. -/
theorem periodicPrimitive_def (φ : UnitAddCircle → ℝ) (N : ℕ) (x : ℝ) :
    periodicPrimitive φ N x = (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((N : ℝ) * x), circleLift φ t := rfl
/-- For continuous zero-average $\varphi$, the primitive $W_N$ is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_periodicPrimitive {φ : UnitAddCircle → ℝ} (hφ : Continuous φ)
    (havg : circleAvg φ = 0) (N : ℕ) : Function.Periodic (periodicPrimitive φ N) 1 := fun x ↦ by
  have hint : ∀ a b : ℝ, IntervalIntegrable (circleLift φ) MeasureTheory.volume a b :=
    (continuous_circleLift_iff.mpr hφ).intervalIntegrable
  simp only [periodicPrimitive_def, mul_add, mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ((N : ℝ) * x))
    (hint ((N : ℝ) * x) ((N : ℝ) * x + N))]
  have hz := (periodic_circleLift φ).intervalIntegral_add_zsmul_eq (N : ℤ) ((N : ℝ) * x) hint
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at hz
  rw [hz, (periodic_circleLift φ).intervalIntegral_add_eq ((N : ℝ) * x) 0, zero_add,
    ← circleAvg_def, havg, mul_zero, add_zero]
/-- For continuous $\varphi$ and $N \ge 1$, $W_N'(x) = \tilde{\varphi}(N x)$ everywhere. -/
theorem hasDerivAt_periodicPrimitive {φ : UnitAddCircle → ℝ} (hφ : Continuous φ)
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    HasDerivAt (periodicPrimitive φ N) (circleLift (rescaledProfile φ N) x) x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcont : Continuous (circleLift φ) := continuous_circleLift_iff.mpr hφ
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 ((N : ℝ) * x))
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hlin : HasDerivAt (fun y : ℝ ↦ (N : ℝ) * y) (N : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (N : ℝ)
  refine ((hftc.comp x hlin).const_mul (N : ℝ)⁻¹).congr_deriv ?_
  rw [circleLift_rescaledProfile]; field_simp [hN0]

/-- Generating function $S_N(x, x') = \frac{1}{2}(x' - x - \omega)^2 + \delta W_N(x)$. -/
noncomputable def perturbedGeneratingFun (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ)
    (p : ℝ × ℝ) : ℝ := (1 / 2) * (p.2 - p.1 - ω) ^ 2 + δ * periodicPrimitive φ N p.1
/-- Definitional formula for `perturbedGeneratingFun`. -/
theorem perturbedGeneratingFun_def (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) (p : ℝ × ℝ) :
    perturbedGeneratingFun ω δ φ N p =
      (1 / 2) * (p.2 - p.1 - ω) ^ 2 + δ * periodicPrimitive φ N p.1 := rfl

/-- Explicit inverse of `perturbedTwistLift`. -/
def perturbedTwistLiftInv (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - ω - p.2, p.2 - δ * circleLift (rescaledProfile φ N) (p.1 - ω - p.2))
/-- Definitional formula for `perturbedTwistLiftInv`. -/
theorem perturbedTwistLiftInv_def (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) (p : ℝ × ℝ) :
    perturbedTwistLiftInv ω δ φ N p =
      (p.1 - ω - p.2, p.2 - δ * circleLift (rescaledProfile φ N) (p.1 - ω - p.2)) := rfl
/-- Left-inverse identity for `perturbedTwistLiftInv` and `perturbedTwistLift`. -/
theorem leftInverse_perturbedTwistLiftInv (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) :
    Function.LeftInverse (perturbedTwistLiftInv ω δ φ N) (perturbedTwistLift ω δ φ N) := by
  intro ⟨x, y⟩
  simp only [perturbedTwistLiftInv_def, perturbedTwistLift_apply, circleLift_rescaledProfile]
  have harg : x + ω + y + δ * circleLift φ ((N : ℝ) * x) - ω -
      (y + δ * circleLift φ ((N : ℝ) * x)) = x := by ring
  exact Prod.ext harg (by dsimp only; rw [harg]; ring)
/-- Right-inverse identity for `perturbedTwistLiftInv` and `perturbedTwistLift`. -/
theorem rightInverse_perturbedTwistLiftInv (ω δ : ℝ) (φ : UnitAddCircle → ℝ) (N : ℕ) :
    Function.RightInverse (perturbedTwistLiftInv ω δ φ N) (perturbedTwistLift ω δ φ N) := by
  intro ⟨x', y'⟩
  simp only [perturbedTwistLiftInv_def, perturbedTwistLift_apply, circleLift_rescaledProfile]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- For $C^1$ zero-average $\varphi$ and $N \ge 1$, `perturbedTwistLift ω δ φ N` is an exact
symplectic monotone twist lift. -/
theorem isExactSymplecticTwistLift_perturbedTwistLift (ω δ : ℝ) {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ 1 (circleLift φ)) (havg : circleAvg φ = 0) {N : ℕ} (hN : 1 ≤ N) :
    IsExactSymplecticTwistLift (perturbedTwistLift ω δ φ N) := by
  have hφ_cont : Continuous φ := continuous_circleLift_iff.mp hφ.continuous
  have hψ : ContDiff ℝ 1 (fun x : ℝ ↦ circleLift φ ((N : ℝ) * x)) :=
    hφ.comp (contDiff_const.mul contDiff_id)
  have hW_c1 : ContDiff ℝ 1 (periodicPrimitive φ N) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_periodicPrimitive hφ_cont hN x).differentiableAt, ?_⟩
    have hder : deriv (periodicPrimitive φ N) = fun x : ℝ ↦ circleLift φ ((N : ℝ) * x) := by
      ext x
      simpa [circleLift_rescaledProfile] using (hasDerivAt_periodicPrimitive hφ_cont hN x).deriv
    exact hder ▸ hψ.continuous
  have hψ1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ circleLift φ ((N : ℝ) * p.1)) := hψ.comp contDiff_fst
  refine ⟨?_, ?_, fun x y ↦ (isCylinderLift_perturbedTwist ω δ φ N x y).1, ?_, ?_, ?_⟩
  · have hF_eq : perturbedTwistLift ω δ φ N = fun p : ℝ × ℝ ↦
        (p.1 + ω + p.2 + δ * circleLift φ ((N : ℝ) * p.1),
          p.2 + δ * circleLift φ ((N : ℝ) * p.1)) := funext fun _ ↦ perturbedTwistLift_apply ..
    exact hF_eq ▸ ((contDiff_fst.add contDiff_const).add contDiff_snd |>.add
      (contDiff_const.mul hψ1)).prodMk (contDiff_snd.add (contDiff_const.mul hψ1))
  · refine ⟨perturbedTwistLiftInv ω δ φ N, ?_,
      leftInverse_perturbedTwistLiftInv ω δ φ N, rightInverse_perturbedTwistLiftInv ω δ φ N⟩
    have hG_eq : perturbedTwistLiftInv ω δ φ N = fun p : ℝ × ℝ ↦
        (p.1 - ω - p.2, p.2 - δ * circleLift φ ((N : ℝ) * (p.1 - ω - p.2))) := by
      ext p <;> simp [perturbedTwistLiftInv_def]
    have hsub : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - ω - p.2) :=
      (contDiff_fst.sub contDiff_const).sub contDiff_snd
    exact hG_eq ▸ hsub.prodMk (contDiff_snd.sub (contDiff_const.mul (hψ.comp hsub)))
  · intro x y
    have hd : HasDerivAt (fun y' : ℝ ↦ (perturbedTwistLift ω δ φ N (x, y')).1) 1 y := by
      simp only [perturbedTwistLift_apply]
      have h1 : HasDerivAt (fun y' : ℝ ↦ x + ω + y') 1 y := by
        simpa using (hasDerivAt_id y).const_add (x + ω)
      simpa using h1.add_const (δ * circleLift φ ((N : ℝ) * x))
    rw [hd.deriv]; exact zero_lt_one
  · refine ⟨fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1 - ω - δ * circleLift φ ((N : ℝ) * p.1)),
      contDiff_fst.prodMk (((contDiff_snd.sub contDiff_fst).sub contDiff_const).sub
        (contDiff_const.mul hψ1)), ?_, ?_⟩
    · intro ⟨x, y⟩; simp only [perturbedTwistLift_apply]; exact Prod.ext rfl (by dsimp only; ring)
    · intro ⟨x, X⟩; simp only [perturbedTwistLift_apply]; exact Prod.ext rfl (by dsimp only; ring)
  · refine ⟨perturbedGeneratingFun ω δ φ N,
      (contDiff_const.mul (((contDiff_snd.sub contDiff_fst).sub contDiff_const).pow 2)).add
        (contDiff_const.mul (hW_c1.comp contDiff_fst)), fun x X ↦ ?_, fun x y ↦ ?_⟩
    · simp only [perturbedGeneratingFun_def]; rw [periodic_periodicPrimitive hφ_cont havg N x]; ring
    · set X := (perturbedTwistLift ω δ φ N (x, y)).1
      have hX : X - x - ω = y + δ * circleLift φ ((N : ℝ) * x) := by
        simp only [X, perturbedTwistLift_apply]; ring
      refine ⟨?_, ?_⟩
      · have hinner : HasDerivAt (fun x' : ℝ ↦ X - x' - ω) (-1) x := by
          simpa using ((hasDerivAt_const x X).sub (hasDerivAt_id x)).sub_const ω
        have hq : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * (X - x' - ω) ^ 2) (-(X - x - ω)) x :=
          ((hinner.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        have hW := (hasDerivAt_periodicPrimitive hφ_cont hN x).const_mul δ
        rw [circleLift_rescaledProfile] at hW
        have hsum : HasDerivAt
            (fun x' : ℝ ↦ (1 / 2 : ℝ) * (X - x' - ω) ^ 2 + δ * periodicPrimitive φ N x')
            (-(X - x - ω) + δ * circleLift φ ((N : ℝ) * x)) x := hq.add hW
        simp only [perturbedGeneratingFun_def]; rw [hsum.deriv, hX]; ring
      · have hinner : HasDerivAt (fun X' : ℝ ↦ X' - x - ω) 1 X := by
          simpa using ((hasDerivAt_id X).sub_const x).sub_const ω
        have hq : HasDerivAt (fun X' : ℝ ↦ (1 / 2 : ℝ) * (X' - x - ω) ^ 2) (X - x - ω) X :=
          ((hinner.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        have hsum := hq.add_const (δ * periodicPrimitive φ N x)
        simp only [perturbedGeneratingFun_def]; rw [hsum.deriv, hX]; simp [perturbedTwistLift_apply]

/-- The integrable twist lift $\tilde{T}_\omega$ is an exact symplectic monotone twist lift. -/
theorem isExactSymplecticTwistLift_integrableTwistLift (ω : ℝ) :
    IsExactSymplecticTwistLift (integrableTwistLift ω) := by
  have heq : integrableTwistLift ω = perturbedTwistLift ω 0 0 1 := by ext ⟨x, y⟩ <;> simp
  exact heq ▸ isExactSymplecticTwistLift_perturbedTwistLift ω 0 contDiff_const circleAvg_zero le_rfl

/-! ### 3. Gevrey norms, trigonometric polynomials, planar norms, and stretched divisors -/

/-- Extended-nonnegative Gevrey-$(\gamma, L)$ norm $\|\varphi\|_{\gamma, L}$ on $\mathbb{T}$. -/
noncomputable def gevreyNorm (γ L : ℝ) (φ : UnitAddCircle → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (L ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ) *
    ⨆ x : UnitAddCircle, ENNReal.ofReal |iteratedCircleDeriv k φ x|
/-- Definitional formula for `gevreyNorm`. -/
theorem gevreyNorm_def (γ L : ℝ) (φ : UnitAddCircle → ℝ) :
    gevreyNorm γ L φ = ∑' k : ℕ, ENNReal.ofReal (L ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ) *
      ⨆ x : UnitAddCircle, ENNReal.ofReal |iteratedCircleDeriv k φ x| := rfl

private theorem iSup_ofReal_abs_eq_ofReal_c0CircleNorm {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    (⨆ x : UnitAddCircle, ENNReal.ofReal |g x|) = ENNReal.ofReal (c0CircleNorm g) := by
  refine le_antisymm (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (abs_le_c0CircleNorm hg x)) ?_
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
  exact (ENNReal.ofReal_le_ofReal ((c0CircleNorm_le_iff hg).mpr fun x ↦ hx₀ (Set.mem_univ x))).trans
    (le_iSup (fun x ↦ ENNReal.ofReal |g x|) x₀)

/-- Series representation of `gevreyNorm` via $C^0$ norms for $C^\infty$ circle functions. -/
theorem gevreyNorm_eq_tsum_c0CircleNorm (γ L : ℝ) {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) :
    gevreyNorm γ L φ = ∑' k : ℕ, ENNReal.ofReal (L ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ) *
      ENNReal.ofReal (c0CircleNorm (iteratedCircleDeriv k φ)) := by
  unfold gevreyNorm; congr with k
  rw [iSup_ofReal_abs_eq_ofReal_c0CircleNorm
    (continuous_iteratedCircleDeriv (hφ.of_le (WithTop.coe_le_coe.mpr le_top)))]
/-- The Gevrey norm of the zero function is $0$. -/
@[simp, grind =] theorem gevreyNorm_zero (γ L : ℝ) : gevreyNorm γ L 0 = 0 := by simp [gevreyNorm]

private theorem iteratedDeriv_const_mul_uncond (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun x ↦ c * f x) = fun x ↦ c * iteratedDeriv k f x := by
  induction k with
  | zero => simp
  | succ k ih => ext x; rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, deriv_const_mul_field]

/-- Positive homogeneity $\|\delta \cdot \varphi\|_{\gamma, L} =
|\delta| \|\varphi\|_{\gamma, L}$. -/
theorem gevreyNorm_smul (γ L c : ℝ) (φ : UnitAddCircle → ℝ) :
    gevreyNorm γ L (c • φ) = ENNReal.ofReal |c| * gevreyNorm γ L φ := by
  unfold gevreyNorm; rw [← ENNReal.tsum_mul_left]; congr with k
  have hderiv : ∀ θ : UnitAddCircle,
      |iteratedCircleDeriv k (c • φ) θ| = |c| * |iteratedCircleDeriv k φ θ| := fun θ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [iteratedCircleDeriv_coe, iteratedCircleDeriv_coe]
    change |iteratedDeriv k (fun y ↦ c * circleLift φ y) t| = _
    rw [iteratedDeriv_const_mul_uncond, abs_mul]
  simp_rw [hderiv, ENNReal.ofReal_mul (abs_nonneg c), ← ENNReal.mul_iSup]; ring

/-- Gevrey space $G^{\gamma, L}(\mathbb{T}) = \{\varphi \in C^\infty(\mathbb{T}) :
\|\varphi\|_{\gamma, L} < \infty\}$. -/
def gevreySpace (γ L : ℝ) : Set (UnitAddCircle → ℝ) :=
  {φ | ContDiff ℝ (⊤ : ℕ∞) (circleLift φ) ∧ gevreyNorm γ L φ < ⊤}
/-- Definitional formula for `gevreySpace`. -/
theorem gevreySpace_def (γ L : ℝ) :
    gevreySpace γ L = {φ | ContDiff ℝ (⊤ : ℕ∞) (circleLift φ) ∧ gevreyNorm γ L φ < ⊤} := rfl
/-- Membership characterization for `gevreySpace`. -/
@[simp, grind =] theorem mem_gevreySpace_iff {γ L : ℝ} {φ : UnitAddCircle → ℝ} :
    φ ∈ gevreySpace γ L ↔ ContDiff ℝ (⊤ : ℕ∞) (circleLift φ) ∧ gevreyNorm γ L φ < ⊤ := Iff.rfl

/-- Space $G^0(\mathbb{T})$ of real-valued trigonometric polynomials on $\mathbb{T}$. -/
def trigPolyClass : Set (UnitAddCircle → ℝ) :=
  {φ : UnitAddCircle → ℝ | Continuous φ ∧ ∃ J : ℕ, ∀ x : UnitAddCircle,
    (φ x : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J, fourierCoeff (Complex.ofReal ∘ φ) j * fourier j x}
/-- Definitional formula for `trigPolyClass`. -/
theorem trigPolyClass_def : trigPolyClass = {φ : UnitAddCircle → ℝ | Continuous φ ∧ ∃ J : ℕ,
    ∀ x : UnitAddCircle, (φ x : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j * fourier j x} := rfl
/-- Membership characterization for `trigPolyClass`. -/
@[simp, grind =] theorem mem_trigPolyClass_iff {φ : UnitAddCircle → ℝ} :
    φ ∈ trigPolyClass ↔ Continuous φ ∧ ∃ J : ℕ, ∀ x : UnitAddCircle,
      (φ x : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
        fourierCoeff (Complex.ofReal ∘ φ) j * fourier j x := Iff.rfl

/-- Characterization of $G^0(\mathbb{T})$ via arbitrary finite complex Fourier expansions. -/
theorem mem_trigPolyClass_iff_exists_coeffs {φ : UnitAddCircle → ℝ} :
    φ ∈ trigPolyClass ↔ ∃ (J : ℕ) (c : ℤ → ℂ), ∀ x : UnitAddCircle,
      (φ x : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J, c j * fourier j x := by
  refine ⟨fun ⟨_, J, hJ⟩ ↦ ⟨J, fourierCoeff (Complex.ofReal ∘ φ), hJ⟩, ?_⟩
  rintro ⟨J, c, hc⟩; let S := Finset.Icc (-(J : ℤ)) J
  have hΦ_eq : (Complex.ofReal ∘ φ) = ∑ j ∈ S, fun x : UnitAddCircle ↦ c j * fourier j x := by
    ext x; simp [S, hc x]
  have hcont_Φ : Continuous (Complex.ofReal ∘ φ) := (funext hc : (Complex.ofReal ∘ φ) = _) ▸ by
    fun_prop
  have hcont_φ : Continuous φ := (show φ = Complex.re ∘ (Complex.ofReal ∘ φ) by ext x; simp) ▸
    Complex.continuous_re.comp hcont_Φ
  refine ⟨hcont_φ, J, fun x ↦ ?_⟩
  have hcoeff : ∀ k ∈ S, fourierCoeff (Complex.ofReal ∘ φ) k = c k := fun k hk ↦ by
    have hint : ∀ j ∈ S, MeasureTheory.Integrable
        (fun y : UnitAddCircle ↦ c j * fourier j y) AddCircle.haarAddCircle := fun j _ ↦
      (continuous_const.mul (fourier j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum := congr_fun (fourierCoeff.sum S
      (fun j (y : UnitAddCircle) ↦ c j * fourier j y) hint) k
    rw [← hΦ_eq] at hsum; rw [hsum, Finset.sum_apply]
    have hterm : ∀ j ∈ S, fourierCoeff (fun y : UnitAddCircle ↦ c j * fourier j y) k =
        if k = j then c j else 0 := fun j _ ↦ by
      rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]; simp [hk]
  rw [hc x]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff j hj]

/-- Every trigonometric polynomial $\varphi \in G^0(\mathbb{T})$ has a $C^\infty$ lift. -/
theorem contDiff_circleLift_of_mem_trigPolyClass {φ : UnitAddCircle → ℝ}
    (hφ : φ ∈ trigPolyClass) : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ) := by
  obtain ⟨J, c, hc⟩ := mem_trigPolyClass_iff_exists_coeffs.mp hφ
  have hform : circleLift φ = fun x : ℝ ↦ ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      ((c j).re * Real.cos (2 * Real.pi * (j : ℝ) * x) -
        (c j).im * Real.sin (2 * Real.pi * (j : ℝ) * x)) := by
    ext x; have hx := congrArg Complex.re (hc (x : UnitAddCircle))
    simp only [Complex.ofReal_re, Complex.re_sum] at hx; rw [circleLift_def, hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : fourier j (x : UnitAddCircle) = (Real.cos (2 * Real.pi * (j : ℝ) * x) : ℂ) +
        (Real.sin (2 * Real.pi * (j : ℝ) * x) : ℂ) * Complex.I := by
      rw [fourier_coe_apply]
      have harg : (2 : ℂ) * Real.pi * Complex.I * j * x / (1 : ℝ) =
          ((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hform]; refine ContDiff.sum fun j _ ↦ ?_
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 2 * Real.pi * (j : ℝ) * x) :=
    contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).sub
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

/-- Gevrey class $G^\gamma(\mathbb{T})$ on $\mathbb{T}$. -/
noncomputable def gevreyClass (γ : ℝ) : Set (UnitAddCircle → ℝ) :=
  if γ = 0 then trigPolyClass else if 0 < γ then ⋃ L > 0, gevreySpace γ L else ∅
/-- Definitional formula for `gevreyClass`. -/
theorem gevreyClass_def (γ : ℝ) : gevreyClass γ =
    if γ = 0 then trigPolyClass else if 0 < γ then ⋃ L > 0, gevreySpace γ L else ∅ := rfl
/-- At $\gamma = 0$, `gevreyClass 0` equals `trigPolyClass`. -/
@[simp, grind =] theorem gevreyClass_zero : gevreyClass 0 = trigPolyClass := by simp [gevreyClass]
/-- For $\gamma > 0$, `gevreyClass γ` is $\bigcup_{L > 0} G^{\gamma, L}(\mathbb{T})$. -/
theorem gevreyClass_of_pos {γ : ℝ} (hγ : 0 < γ) :
    gevreyClass γ = ⋃ L > 0, gevreySpace γ L := by simp [gevreyClass, hγ.ne', hγ]
/-- Every $\varphi \in G^\gamma(\mathbb{T})$ has a $C^\infty$ lift on $\mathbb{R}$. -/
theorem contDiff_circleLift_of_mem_gevreyClass {γ : ℝ} {φ : UnitAddCircle → ℝ}
    (hφ : φ ∈ gevreyClass γ) : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ) := by
  unfold gevreyClass at hφ; split_ifs at hφ with h0 hpos
  · exact contDiff_circleLift_of_mem_trigPolyClass hφ
  · simp only [Set.mem_iUnion, exists_prop, mem_gevreySpace_iff] at hφ
    obtain ⟨_, -, hsmooth, -⟩ := hφ; exact hsmooth
  · exact False.elim hφ

/-- Extended-nonnegative Gevrey-$(\gamma, L)$ norm $\|U\|_{\gamma, L}$ for planar vector fields. -/
noncomputable def planarGevreyNorm (γ L : ℝ) (U : ℝ × ℝ → ℝ × ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (L ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ) *
    ⨆ (ij : {p : ℕ × ℕ // p.1 + p.2 = k}) (z : ℝ × ℝ),
      ENNReal.ofReal ‖iteratedDeriv ij.1.1
        (fun x ↦ iteratedDeriv ij.1.2 (fun y ↦ U (x, y)) z.2) z.1‖
/-- Definitional formula for `planarGevreyNorm`. -/
theorem planarGevreyNorm_def (γ L : ℝ) (U : ℝ × ℝ → ℝ × ℝ) : planarGevreyNorm γ L U =
    ∑' k : ℕ, ENNReal.ofReal (L ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ) *
      ⨆ (ij : {p : ℕ × ℕ // p.1 + p.2 = k}) (z : ℝ × ℝ),
        ENNReal.ofReal ‖iteratedDeriv ij.1.1
          (fun x ↦ iteratedDeriv ij.1.2 (fun y ↦ U (x, y)) z.2) z.1‖ := rfl

private theorem deriv_diag_uncond (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t : ℝ ↦ (f t, f t)) x = (deriv f x, deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasDerivAt.prodMk hf.hasDerivAt).deriv
  · have hnot : ¬DifferentiableAt ℝ (fun t : ℝ ↦ (f t, f t)) x := fun hd ↦ hf hd.fst
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot]; rfl

private theorem iteratedDeriv_diag_uncond (k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t, f t)) =
      fun t : ℝ ↦ (iteratedDeriv k f t, iteratedDeriv k f t) := by
  induction k with
  | zero => simp
  | succ k ih => funext x; rw [iteratedDeriv_succ, ih, deriv_diag_uncond, iteratedDeriv_succ]

/-- For $z \mapsto (\tilde{\varphi}(z_1), \tilde{\varphi}(z_1))$, the planar Gevrey norm equals
$\|\varphi\|_{\gamma, L}$. -/
theorem planarGevreyNorm_diag_circleLift (γ L : ℝ) (φ : UnitAddCircle → ℝ) :
    planarGevreyNorm γ L (fun z : ℝ × ℝ ↦ (circleLift φ z.1, circleLift φ z.1)) =
      gevreyNorm γ L φ := by
  unfold planarGevreyNorm gevreyNorm; congr with k; congr 1
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨⟨i, j⟩, hij⟩ ↦ iSup_le fun ⟨x, y⟩ ↦ ?_
    cases j with
    | zero =>
      have hi : i = k := by omega
      subst hi
      simp only [iteratedDeriv_zero, iteratedDeriv_diag_uncond, Prod.norm_def, Real.norm_eq_abs,
        max_self, ← iteratedCircleDeriv_coe]
      exact le_iSup (fun θ : UnitAddCircle ↦ ENNReal.ofReal |iteratedCircleDeriv i φ θ|)
        (x : UnitAddCircle)
    | succ m => simp [iteratedDeriv_const]
  · refine iSup_le fun θ ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let ij₀ : {p : ℕ × ℕ // p.1 + p.2 = k} := ⟨(k, 0), Nat.add_zero k⟩
    refine le_trans ?_ (le_iSup_of_le ij₀ (le_iSup (fun z : ℝ × ℝ ↦
      ENNReal.ofReal ‖iteratedDeriv ij₀.1.1
        (fun x' ↦ iteratedDeriv ij₀.1.2
          (fun _ : ℝ ↦ (circleLift φ x', circleLift φ x')) z.2) z.1‖) (x, 0)))
    simp [ij₀, iteratedDeriv_zero, iteratedDeriv_diag_uncond, Prod.norm_def, Real.norm_eq_abs,
      max_self]

/-- Exact Gevrey norm identity $\|\tilde{f} - \tilde{T}_\omega\|_{s, L} =
\delta \|\varphi(N \cdot)\|_{s, L}$ for $\delta \ge 0$. -/
theorem planarGevreyNorm_perturbedTwistLift_sub (ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (s L : ℝ)
    (φ : UnitAddCircle → ℝ) (N : ℕ) :
    planarGevreyNorm s L (perturbedTwistLift ω δ φ N - integrableTwistLift ω) =
      ENNReal.ofReal δ * gevreyNorm s L (rescaledProfile φ N) := by
  have hdiff : perturbedTwistLift ω δ φ N - integrableTwistLift ω =
      fun z : ℝ × ℝ ↦ (circleLift (δ • rescaledProfile φ N) z.1,
        circleLift (δ • rescaledProfile φ N) z.1) := by ext ⟨x, y⟩ <;> simp [circleLift_smul]
  rw [hdiff, planarGevreyNorm_diag_circleLift, gevreyNorm_smul, abs_of_nonneg hδ]

/-- Stretched-exponential small-divisor bound $\|k \omega\| > 0$ and
$\|k \omega\|^{-1} \le D \exp(A |k|^p)$ for all $k \in \mathbb{Z} \setminus \{0\}$. -/
def StretchedDivisorBound (ω p D A : ℝ) : Prop :=
  ∀ k : ℤ, k ≠ 0 → 0 < Real.distInt ((k : ℝ) * ω) ∧
    (Real.distInt ((k : ℝ) * ω))⁻¹ ≤ D * Real.exp (A * |(k : ℝ)| ^ p)
/-- Definitional formula for `StretchedDivisorBound`. -/
theorem stretchedDivisorBound_def (ω p D A : ℝ) : StretchedDivisorBound ω p D A =
    (∀ k : ℤ, k ≠ 0 → 0 < Real.distInt ((k : ℝ) * ω) ∧
      (Real.distInt ((k : ℝ) * ω))⁻¹ ≤ D * Real.exp (A * |(k : ℝ)| ^ p)) := rfl
/-- Unfolding characterization of `StretchedDivisorBound`. -/
@[simp, grind =] theorem stretchedDivisorBound_iff {ω p D A : ℝ} : StretchedDivisorBound ω p D A ↔
    ∀ k : ℤ, k ≠ 0 → 0 < Real.distInt ((k : ℝ) * ω) ∧
      (Real.distInt ((k : ℝ) * ω))⁻¹ ≤ D * Real.exp (A * |(k : ℝ)| ^ p) := Iff.rfl

/-- Any frequency $\omega \in \mathbb{R}$ satisfying `StretchedDivisorBound ω p D A` is
irrational. -/
theorem StretchedDivisorBound.irrational {ω p D A : ℝ}
    (h : StretchedDivisorBound ω p D A) : Irrational ω := by
  rw [irrational_iff_ne_rational]; rintro a b hb rfl
  have hb_pos := (h b hb).1
  rw [mul_div_cancel₀ (a : ℝ) (Int.cast_ne_zero.mpr hb), Real.distInt_intCast] at hb_pos
  exact lt_irrefl 0 hb_pos

end Papers.arxiv_2608_05239

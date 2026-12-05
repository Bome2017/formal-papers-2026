module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Mean-Field Langevin Descent-Ascent Dynamics

Foundational definitions and analytic identities for Jean-Christophe Mourrat and Loucas
Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin descent-ascent flow*
(`arXiv:2604.11134`, `wasserstein_gda.tex`).

## Main declarations

- `planarPt`, `rot90`: canonical `EuclideanSpace ℝ (Fin 2)` constructors and quarter-turn rotation.
- `payoff`, `partialXPayoff`, `partialYPayoff`: double-well bilinear payoff
  $f_\alpha(x, y) = \alpha x y - x^2/2 + x^4/12 + y^2/2 - y^4/12$ (`(1.3)`).
- `annulus`: invariant trapping annulus
  $\mathcal{A} = \{(m, n) \in \mathbb{R}^2 : 3 \le m^2 + n^2 \le 6\}$ (`(1.5)`).
- `driftVec`, `driftVecFDeriv`: deterministic vector field
  $F_\alpha(m, n) = (-\alpha n + m - m^3/3, \alpha m + n - n^3/3)$ (`(2.2)`), its Jacobian,
  Lipschitz bounds on balls, radial/angular algebraic identities, and $\pi/2$-rotation symmetry.
- `IsDetTrajectory`, `IsPeriodicOrbit`, `IsMinimalPeriod`: deterministic ODE trajectories
  (`(2.1)`), periodic orbits, and minimal periods.
- `meanProcess`, `centeredProcess`, `IsMFLDASolution`: mean-field Langevin descent-ascent SDE
  system (`(1.4)`) formulated via `ProbabilityTheory.IsItoProcess`.

## Source correspondence

- Equations `(1.3)`, `(1.4)`, `(1.5)`, `(2.1)`, `(2.2)` in
  `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory NNReal

namespace Papers.arxiv_2604_11134

public section

/-! ### Planar points and quarter-turn rotation -/

/-- Canonical planar point `(m, n)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarPt (m n : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[m, n]

@[simp]
lemma planarPt_apply_zero (m n : ℝ) : planarPt m n 0 = m := rfl

@[simp]
lemma planarPt_apply_one (m n : ℝ) : planarPt m n 1 = n := rfl

@[simp]
lemma planarPt_zero : planarPt 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

lemma planarPt_eq_iff {m₁ n₁ m₂ n₂ : ℝ} :
    planarPt m₁ n₁ = planarPt m₂ n₂ ↔ m₁ = m₂ ∧ n₁ = n₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every point in `EuclideanSpace ℝ (Fin 2)` reconstructs from its two coordinates. -/
lemma planarPt_self (p : EuclideanSpace ℝ (Fin 2)) : planarPt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` as the sum of coordinate squares. -/
lemma norm_sq_eq_sum_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

@[simp]
lemma norm_sq_planarPt (m n : ℝ) : ‖planarPt m n‖ ^ 2 = m ^ 2 + n ^ 2 := by
  simp [norm_sq_eq_sum_sq]

/-- Euclidean inner product on `EuclideanSpace ℝ (Fin 2)` expanded in coordinates. -/
lemma inner_eq_sum (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Counterclockwise rotation by `π / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def rot90 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (-p 1) (p 0)

@[simp]
lemma rot90_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 0 = -p 1 := rfl

@[simp]
lemma rot90_apply_one (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 1 = p 0 := rfl

@[simp]
lemma rot90_zero : rot90 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma norm_rot90 (p : EuclideanSpace ℝ (Fin 2)) : ‖rot90 p‖ = ‖p‖ := by
  have hsq : ‖rot90 p‖ ^ 2 = ‖p‖ ^ 2 := by
    simp only [norm_sq_eq_sum_sq, rot90_apply_zero, rot90_apply_one]
    ring
  nlinarith [norm_nonneg (rot90 p), norm_nonneg p]

/-- Quarter-turn rotation `rot90 p` is orthogonal to `p`. -/
lemma inner_rot90_self (p : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rot90 p) p = 0 := by
  simp only [inner_eq_sum, rot90_apply_zero, rot90_apply_one]
  ring

/-- Applying `rot90` twice negates a point in `EuclideanSpace ℝ (Fin 2)`. -/
lemma rot90_rot90 (p : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 p) = -p := by
  ext i
  fin_cases i <;> simp

/-- Continuous linear map realizing `rot90`. -/
noncomputable def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then -EuclideanSpace.proj (𝕜 := ℝ) 1 else EuclideanSpace.proj (𝕜 := ℝ) 0

@[simp]
lemma rot90CLM_apply (p : EuclideanSpace ℝ (Fin 2)) : rot90CLM p = rot90 p := by
  ext i
  fin_cases i <;> simp [rot90CLM]

/-! ### Double-well payoff function and partial derivatives -/

/-- Double-well coupled payoff function
$f_\alpha(x, y) = \alpha x y - x^2 / 2 + x^4 / 12 + y^2 / 2 - y^4 / 12$. -/
@[expose] noncomputable def payoff (α x y : ℝ) : ℝ :=
  α * x * y - x ^ 2 / 2 + x ^ 4 / 12 + y ^ 2 / 2 - y ^ 4 / 12

/-- Partial derivative $\partial_x f_\alpha(x, y) = \alpha y - x + x^3 / 3$. -/
@[expose] noncomputable def partialXPayoff (α x y : ℝ) : ℝ :=
  α * y - x + x ^ 3 / 3

/-- Partial derivative $\partial_y f_\alpha(x, y) = \alpha x + y - y^3 / 3$. -/
@[expose] noncomputable def partialYPayoff (α x y : ℝ) : ℝ :=
  α * x + y - y ^ 3 / 3

lemma payoff_def (α x y : ℝ) :
    payoff α x y = α * x * y - x ^ 2 / 2 + x ^ 4 / 12 + y ^ 2 / 2 - y ^ 4 / 12 := rfl

/-- Derivative of `u ↦ payoff α u y` at `x` equals `partialXPayoff α x y`. -/
lemma hasDerivAt_payoff_left (α x y : ℝ) :
    HasDerivAt (fun u ↦ payoff α u y) (partialXPayoff α x y) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ α * u * y) (α * 1 * y) x :=
    ((hasDerivAt_id x).const_mul α).mul_const y
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 12) ((4 * x ^ 3) / 12) x :=
    (hasDerivAt_pow 4 x).div_const 12
  have hsum : HasDerivAt (fun u ↦ payoff α u y) (α * 1 * y - 2 * x ^ 1 / 2 + 4 * x ^ 3 / 12) x :=
    (((h1.sub h2).add h3).add_const (y ^ 2 / 2 - y ^ 4 / 12)).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp only [payoff, Pi.sub_apply, Pi.add_apply]; ring)
  convert hsum using 1
  simp only [partialXPayoff]
  ring

/-- Derivative of `v ↦ payoff α x v` at `y` equals `partialYPayoff α x y`. -/
lemma hasDerivAt_payoff_right (α x y : ℝ) :
    HasDerivAt (fun v ↦ payoff α x v) (partialYPayoff α x y) y := by
  have h1 : HasDerivAt (fun v : ℝ ↦ α * x * v) ((α * x) * 1) y :=
    (hasDerivAt_id y).const_mul (α * x)
  have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) ((2 * y ^ 1) / 2) y :=
    (hasDerivAt_pow 2 y).div_const 2
  have h3 : HasDerivAt (fun v : ℝ ↦ v ^ 4 / 12) ((4 * y ^ 3) / 12) y :=
    (hasDerivAt_pow 4 y).div_const 12
  have hsum : HasDerivAt (fun v ↦ payoff α x v) (α * x * 1 + 2 * y ^ 1 / 2 - 4 * y ^ 3 / 12) y :=
    (((h1.const_add (-x ^ 2 / 2 + x ^ 4 / 12)).add h2).sub h3).congr_of_eventuallyEq
      (.of_forall fun v ↦ by simp only [payoff, Pi.sub_apply, Pi.add_apply]; ring)
  convert hsum using 1
  simp only [partialYPayoff]
  ring

/-! ### Annulus and deterministic drift vector field -/

/-- Trapping annulus
$\mathcal{A} = \{(m, n) \in \mathbb{R}^2 : 3 \le m^2 + n^2 \le 6\}$. -/
def annulus : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 3 ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 ≤ 6}

lemma mem_annulus_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ annulus ↔ 3 ≤ ‖p‖ ^ 2 ∧ ‖p‖ ^ 2 ≤ 6 := Iff.rfl

/-- The trapping annulus `annulus` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
lemma isClosed_annulus : IsClosed annulus := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) :=
    continuous_norm.pow 2
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- The trapping annulus `annulus` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
lemma isCompact_annulus : IsCompact annulus := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_annulus, isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 6, fun p hp ↦ ?_⟩⟩
  rw [← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt hp.2

/-- Deterministic vector field
$F_\alpha(m, n) = (-\alpha n + m - m^3 / 3, \alpha m + n - n^3 / 3)$. -/
@[expose] noncomputable def driftVec (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPt (-α * p 1 + p 0 - p 0 ^ 3 / 3) (α * p 0 + p 1 - p 1 ^ 3 / 3)

@[simp]
lemma driftVec_apply_zero (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    driftVec α p 0 = -α * p 1 + p 0 - p 0 ^ 3 / 3 := rfl

@[simp]
lemma driftVec_apply_one (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    driftVec α p 1 = α * p 0 + p 1 - p 1 ^ 3 / 3 := rfl

@[simp]
lemma driftVec_zero (α : ℝ) : driftVec α 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Equivariance of `driftVec α` under quarter-turn rotation `rot90`. -/
lemma driftVec_rot90 (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    driftVec α (rot90 p) = rot90 (driftVec α p) := by
  ext i
  fin_cases i <;> simp; ring

/-- Radial inner product $\langle p, F_\alpha(p) \rangle = \|p\|^2 - (p_0^4 + p_1^4) / 3$. -/
lemma inner_self_driftVec (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p (driftVec α p) = ‖p‖ ^ 2 - (p 0 ^ 4 + p 1 ^ 4) / 3 := by
  simp only [inner_eq_sum, driftVec_apply_zero, driftVec_apply_one, norm_sq_eq_sum_sq]
  ring

/-- Planar cross term $p_0 F_{\alpha, 1}(p) - p_1 F_{\alpha, 0}(p)$ driving angular speed. -/
lemma angular_cross_driftVec (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 * driftVec α p 1 - p 1 * driftVec α p 0 =
      α * ‖p‖ ^ 2 + p 0 * p 1 * (p 0 ^ 2 - p 1 ^ 2) / 3 := by
  simp only [driftVec_apply_zero, driftVec_apply_one, norm_sq_eq_sum_sq]
  ring

/-- Fréchet derivative of `driftVec α` at `p`, representing the Jacobian matrix
$\begin{pmatrix} 1 - m^2 & -\alpha \\ \alpha & 1 - n^2 \end{pmatrix}$. -/
noncomputable def driftVecFDeriv (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then (1 - p 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
        α • EuclideanSpace.proj (𝕜 := ℝ) 1
      else α • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (1 - p 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1

lemma driftVecFDeriv_apply_zero (α : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    driftVecFDeriv α p v 0 = (1 - p 0 ^ 2) * v 0 - α * v 1 := by
  simp [driftVecFDeriv]

lemma driftVecFDeriv_apply_one (α : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) :
    driftVecFDeriv α p v 1 = α * v 0 + (1 - p 1 ^ 2) * v 1 := by
  simp [driftVecFDeriv]

/-- Fréchet differentiability of `driftVec α` with derivative `driftVecFDeriv α p`. -/
lemma hasFDerivAt_driftVec (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (driftVec α) (driftVecFDeriv α p) p := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) p := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have h0cube : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 3 / 3)
      ((p 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0) p := by
    have hpow := (h0.pow 3).const_mul (1 / 3 : ℝ)
    convert hpow using 1
    · ext x
      ring
    · ext v
      simp
      ring
  have h1cube : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 3 / 3)
      ((p 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have hpow := (h1.pow 3).const_mul (1 / 3 : ℝ)
    convert hpow using 1
    · ext x
      ring
    · ext v
      simp
      ring
  have hc0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ driftVec α x 0)
      ((1 - p 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
        α • EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    ((((h1.const_mul (-α)).add h0).sub h0cube).congr_fderiv
      (by ext v; simp; ring)).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [Pi.sub_apply, Pi.add_apply])
  have hc1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ driftVec α x 1)
      (α • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (1 - p 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    ((((h0.const_mul α).add h1).sub h1cube).congr_fderiv
      (by ext v; simp; ring)).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp [Pi.sub_apply, Pi.add_apply])
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (driftVec α x : Fin 2 → ℝ))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (1 - p 0 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
          α • EuclideanSpace.proj (𝕜 := ℝ) 1
        else α • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (1 - p 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hc0
    · simpa using hc1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp p hpi

/-- Quadratic remainder bound for the first-order Taylor expansion of `driftVec α` at `p`. -/
lemma driftVec_sub_fderiv_bound (α : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖driftVec α q - driftVec α p - driftVecFDeriv α p (q - p)‖ ≤
      (‖p‖ + ‖q - p‖ / 3) * ‖q - p‖ ^ 2 := by
  have h0 : (driftVec α q - driftVec α p - driftVecFDeriv α p (q - p)) 0 =
      -(q 0 - p 0) ^ 2 * (p 0 + (q 0 - p 0) / 3) := by
    simp only [PiLp.sub_apply, driftVec_apply_zero, driftVecFDeriv_apply_zero]
    ring
  have h1 : (driftVec α q - driftVec α p - driftVecFDeriv α p (q - p)) 1 =
      -(q 1 - p 1) ^ 2 * (p 1 + (q 1 - p 1) / 3) := by
    simp only [PiLp.sub_apply, driftVec_apply_one, driftVecFDeriv_apply_one]
    ring
  have hp0 : |p 0| ≤ ‖p‖ := PiLp.norm_apply_le p 0
  have hp1 : |p 1| ≤ ‖p‖ := PiLp.norm_apply_le p 1
  have hd0 : |q 0 - p 0| ≤ ‖q - p‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (q - p) 0
  have hd1 : |q 1 - p 1| ≤ ‖q - p‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (q - p) 1
  have hb0 : |p 0 + (q 0 - p 0) / 3| ≤ ‖p‖ + ‖q - p‖ / 3 := by
    calc |p 0 + (q 0 - p 0) / 3| ≤ |p 0| + |(q 0 - p 0) / 3| := abs_add_le _ _
      _ = |p 0| + |q 0 - p 0| / 3 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ ‖p‖ + ‖q - p‖ / 3 := add_le_add hp0 (div_le_div_of_nonneg_right hd0 (by norm_num))
  have hb1 : |p 1 + (q 1 - p 1) / 3| ≤ ‖p‖ + ‖q - p‖ / 3 := by
    calc |p 1 + (q 1 - p 1) / 3| ≤ |p 1| + |(q 1 - p 1) / 3| := abs_add_le _ _
      _ = |p 1| + |q 1 - p 1| / 3 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ ‖p‖ + ‖q - p‖ / 3 := add_le_add hp1 (div_le_div_of_nonneg_right hd1 (by norm_num))
  have hsq : ‖driftVec α q - driftVec α p - driftVecFDeriv α p (q - p)‖ ^ 2 ≤
      ((‖p‖ + ‖q - p‖ / 3) * ‖q - p‖ ^ 2) ^ 2 := by
    rw [norm_sq_eq_sum_sq, h0, h1]
    have hc0 : (-(q 0 - p 0) ^ 2 * (p 0 + (q 0 - p 0) / 3)) ^ 2 ≤
        ((‖p‖ + ‖q - p‖ / 3) * (q 0 - p 0) ^ 2) ^ 2 := by
      have ha : |-(q 0 - p 0) ^ 2 * (p 0 + (q 0 - p 0) / 3)| ≤
          (‖p‖ + ‖q - p‖ / 3) * (q 0 - p 0) ^ 2 := by
        rw [abs_mul, abs_neg, abs_pow, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hb0 (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hc1 : (-(q 1 - p 1) ^ 2 * (p 1 + (q 1 - p 1) / 3)) ^ 2 ≤
        ((‖p‖ + ‖q - p‖ / 3) * (q 1 - p 1) ^ 2) ^ 2 := by
      have ha : |-(q 1 - p 1) ^ 2 * (p 1 + (q 1 - p 1) / 3)| ≤
          (‖p‖ + ‖q - p‖ / 3) * (q 1 - p 1) ^ 2 := by
        rw [abs_mul, abs_neg, abs_pow, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hb1 (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hsum4 : ((q 0 - p 0) ^ 2) ^ 2 + ((q 1 - p 1) ^ 2) ^ 2 ≤
        ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have hqsub : ‖q - p‖ ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
      simp [norm_sq_eq_sum_sq, PiLp.sub_apply]
    calc (-(q 0 - p 0) ^ 2 * (p 0 + (q 0 - p 0) / 3)) ^ 2 +
          (-(q 1 - p 1) ^ 2 * (p 1 + (q 1 - p 1) / 3)) ^ 2
      _ ≤ ((‖p‖ + ‖q - p‖ / 3) * (q 0 - p 0) ^ 2) ^ 2 +
          ((‖p‖ + ‖q - p‖ / 3) * (q 1 - p 1) ^ 2) ^ 2 := add_le_add hc0 hc1
      _ = (‖p‖ + ‖q - p‖ / 3) ^ 2 * (((q 0 - p 0) ^ 2) ^ 2 + ((q 1 - p 1) ^ 2) ^ 2) := by ring
      _ ≤ (‖p‖ + ‖q - p‖ / 3) ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum4 (sq_nonneg _)
      _ = ((‖p‖ + ‖q - p‖ / 3) * ‖q - p‖ ^ 2) ^ 2 := by rw [← hqsub]; ring
  have hrhs : 0 ≤ (‖p‖ + ‖q - p‖ / 3) * ‖q - p‖ ^ 2 :=
    mul_nonneg (add_nonneg (norm_nonneg p) (div_nonneg (norm_nonneg _) (by norm_num))) (sq_nonneg _)
  nlinarith [norm_nonneg (driftVec α q - driftVec α p - driftVecFDeriv α p (q - p))]

/-- Operator-norm bound on `driftVecFDeriv α p v` when `‖p‖ ≤ R`. -/
lemma norm_driftVecFDeriv_apply_le {α R : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ ≤ R) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖driftVecFDeriv α p v‖ ≤ Real.sqrt 2 * (|α| + 1 + R ^ 2) * ‖v‖ := by
  have hp0 : |p 0| ≤ R := (PiLp.norm_apply_le p 0).trans hp
  have hp1 : |p 1| ≤ R := (PiLp.norm_apply_le p 1).trans hp
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have h1m0 : |1 - p 0 ^ 2| ≤ 1 + R ^ 2 := by
    calc |1 - p 0 ^ 2| ≤ |(1 : ℝ)| + |p 0 ^ 2| := abs_sub _ _
      _ = 1 + |p 0| ^ 2 := by norm_num
      _ ≤ 1 + R ^ 2 := add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hp0 2) 1
  have h1m1 : |1 - p 1 ^ 2| ≤ 1 + R ^ 2 := by
    calc |1 - p 1 ^ 2| ≤ |(1 : ℝ)| + |p 1 ^ 2| := abs_sub _ _
      _ = 1 + |p 1| ^ 2 := by norm_num
      _ ≤ 1 + R ^ 2 := add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hp1 2) 1
  have hc0 : |driftVecFDeriv α p v 0| ≤ (|α| + 1 + R ^ 2) * ‖v‖ := by
    rw [driftVecFDeriv_apply_zero]
    calc |(1 - p 0 ^ 2) * v 0 - α * v 1|
      _ ≤ |(1 - p 0 ^ 2) * v 0| + |α * v 1| := abs_sub _ _
      _ = |1 - p 0 ^ 2| * |v 0| + |α| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ (1 + R ^ 2) * ‖v‖ + |α| * ‖v‖ :=
          add_le_add (mul_le_mul h1m0 hv0 (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
      _ = (|α| + 1 + R ^ 2) * ‖v‖ := by ring
  have hc1 : |driftVecFDeriv α p v 1| ≤ (|α| + 1 + R ^ 2) * ‖v‖ := by
    rw [driftVecFDeriv_apply_one]
    calc |α * v 0 + (1 - p 1 ^ 2) * v 1|
      _ ≤ |α * v 0| + |(1 - p 1 ^ 2) * v 1| := abs_add_le _ _
      _ = |α| * |v 0| + |1 - p 1 ^ 2| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * ‖v‖ + (1 + R ^ 2) * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv0 (abs_nonneg _))
            (mul_le_mul h1m1 hv1 (abs_nonneg _) (by positivity))
      _ = (|α| + 1 + R ^ 2) * ‖v‖ := by ring
  have hsq : ‖driftVecFDeriv α p v‖ ^ 2 ≤ (Real.sqrt 2 * (|α| + 1 + R ^ 2) * ‖v‖) ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    have h0sq : driftVecFDeriv α p v 0 ^ 2 ≤ ((|α| + 1 + R ^ 2) * ‖v‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have h1sq : driftVecFDeriv α p v 1 ^ 2 ≤ ((|α| + 1 + R ^ 2) * ‖v‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    calc driftVecFDeriv α p v 0 ^ 2 + driftVecFDeriv α p v 1 ^ 2
      _ ≤ ((|α| + 1 + R ^ 2) * ‖v‖) ^ 2 + ((|α| + 1 + R ^ 2) * ‖v‖) ^ 2 := add_le_add h0sq h1sq
      _ = (Real.sqrt 2) ^ 2 * ((|α| + 1 + R ^ 2) * ‖v‖) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; ring
      _ = (Real.sqrt 2 * (|α| + 1 + R ^ 2) * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (driftVecFDeriv α p v),
    show 0 ≤ Real.sqrt 2 * (|α| + 1 + R ^ 2) * ‖v‖ by positivity]

/-- Lipschitz bound for `driftVec α` on the closed ball of radius `R`. -/
lemma norm_driftVec_sub_le_of_ball {α R : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    ‖driftVec α q - driftVec α p‖ ≤ Real.sqrt 2 * (|α| + 1 + R ^ 2) * ‖q - p‖ := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    convex_closedBall 0 R
  have hp' : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by simpa using hp
  have hq' : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by simpa using hq
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ ↦ (hasFDerivAt_driftVec α x).hasFDerivWithinAt)
    (fun x hx ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      norm_driftVecFDeriv_apply_le (by simpa using hx) v) hconv hp' hq'

/-! ### Deterministic ODE trajectories and periodic orbits -/

/-- A global solution $t \mapsto \gamma(t) \in \mathbb{R}^2$ to the deterministic system
$\partial_t \gamma(t) = F_\alpha(\gamma(t))$. -/
@[expose] def IsDetTrajectory (α : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (driftVec α (γ t)) t

lemma isDetTrajectory_iff {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsDetTrajectory α γ ↔ ∀ t : ℝ, HasDerivAt γ (driftVec α (γ t)) t := Iff.rfl

/-- Every global deterministic trajectory is continuous. -/
lemma IsDetTrajectory.continuous {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt

/-- Time-shifts of a global deterministic trajectory remain global deterministic trajectories. -/
lemma IsDetTrajectory.shift {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) (s : ℝ) : IsDetTrajectory α (fun t ↦ γ (t + s)) := by
  intro t
  have h1 : HasDerivAt (fun u : ℝ ↦ u + s) 1 t := (hasDerivAt_id t).add_const s
  have hcomp := HasDerivAt.scomp t (hγ (t + s)) h1
  rw [one_smul] at hcomp
  exact hcomp

/-- Quarter-turn rotation maps global deterministic trajectories to deterministic trajectories. -/
lemma IsDetTrajectory.rot90_traj {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) :
    IsDetTrajectory α (fun t ↦ Papers.arxiv_2604_11134.rot90 (γ t)) := by
  intro t
  have hcomp := rot90CLM.hasFDerivAt.comp_hasDerivAt t (hγ t)
  convert hcomp using 1
  · ext s
    simp
  · simp [driftVec_rot90]

/-- A non-constant periodic orbit $C \subseteq \mathbb{R}^2$ of the deterministic flow. -/
@[expose] def IsPeriodicOrbit (α : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ T > 0,
    IsDetTrajectory α γ ∧ Function.Periodic γ T ∧ (∀ t, γ t ≠ 0) ∧ C = Set.range γ

lemma isPeriodicOrbit_iff {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPeriodicOrbit α C ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ T > 0,
        IsDetTrajectory α γ ∧ Function.Periodic γ T ∧ (∀ t, γ t ≠ 0) ∧ C = Set.range γ :=
  Iff.rfl

/-- Predicate stating that $T > 0$ is the minimal period of a periodic trajectory tracing $C$. -/
@[expose] def IsMinimalPeriod (α : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2))) (T : ℝ) : Prop :=
  0 < T ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    IsDetTrajectory α γ ∧ C = Set.range γ ∧ Function.Periodic γ T ∧
      ∀ T' > 0, Function.Periodic γ T' → T ≤ T'

lemma isMinimalPeriod_iff {α : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} {T : ℝ} :
    IsMinimalPeriod α C T ↔
      0 < T ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsDetTrajectory α γ ∧ C = Set.range γ ∧ Function.Periodic γ T ∧
          ∀ T' > 0, Function.Periodic γ T' → T ≤ T' :=
  Iff.rfl

/-! ### Mean-field Langevin descent-ascent SDE system -/

/-- Marginal expectation $t \mapsto \mathbb{E}[X_t]$ of a real-valued stochastic process. -/
@[expose] noncomputable def meanProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, X t ω ∂P

lemma meanProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    meanProcess P X = fun t ↦ ∫ ω, X t ω ∂P := rfl

@[simp]
lemma meanProcess_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    meanProcess P X t = ∫ ω, X t ω ∂P := rfl

/-- Centered fluctuation $\tilde X_t = X_t - \mathbb{E}[X_t]$. -/
@[expose] noncomputable def centeredProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω - meanProcess P X t

lemma centeredProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    centeredProcess P X = fun t ω ↦ X t ω - meanProcess P X t := rfl

@[simp]
lemma centeredProcess_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    centeredProcess P X t ω = X t ω - meanProcess P X t := rfl

/-- Solution $(X_t, Y_t)_{t \ge 0}$ to the mean-field Langevin descent-ascent SDE system:
$$dX_t = (-\alpha n_t + X_t - X_t^3 / 3) \, dt + \sqrt{2\varepsilon} \, dB_t,$$
$$dY_t = (\alpha m_t + Y_t - Y_t^3 / 3) \, dt + \sqrt{2\varepsilon} \, dB'_t,$$
where $m_t = \mathbb{E}[X_t]$ and $n_t = \mathbb{E}[Y_t]$. -/
structure IsMFLDASolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B B' : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (α ε : ℝ) (X Y : ℝ≥0 → Ω → ℝ) : Prop where
  /-- First coordinate solves the mean-field Langevin SDE driven by `B` with mean `n_t`. -/
  isItoProcess_X : ProbabilityTheory.IsItoProcess ℱ B P X
    (fun t ω ↦ -α * meanProcess P Y t + X t ω - X t ω ^ 3 / 3)
    (fun _ _ ↦ Real.sqrt (2 * ε))
  /-- Second coordinate solves the mean-field Langevin SDE driven by `B'` with mean `m_t`. -/
  isItoProcess_Y : ProbabilityTheory.IsItoProcess ℱ B' P Y
    (fun t ω ↦ α * meanProcess P X t + Y t ω - Y t ω ^ 3 / 3)
    (fun _ _ ↦ Real.sqrt (2 * ε))
  /-- Mean trajectory `t ↦ E[X_t]` is continuous. -/
  continuous_mean_X : Continuous (meanProcess P X)
  /-- Mean trajectory `t ↦ E[Y_t]` is continuous. -/
  continuous_mean_Y : Continuous (meanProcess P Y)

end

end Papers.arxiv_2604_11134

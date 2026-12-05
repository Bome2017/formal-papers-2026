module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Saether, Amir Kolic, Tomaso Poggio,
   Pierfrancesco Beneventano, "Does Weight Decay Enhance Training Stability?", arXiv:2605.16622
   (v1), https://arxiv.org/abs/2605.16622. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16622.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamical Analysis of the Reduced Edge of Stability System and Limit Cycle Collapse

Formalizes Section 4.1–4.2 and Appendix B.3 of Marius Saether, Amir Kolic, Tomaso Poggio, and
Pierfrancesco Beneventano, *"Does Weight Decay Enhance Training Stability?"* (`arXiv:2605.16622v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Period-2 oscillation ansatz `x_t = (-1)^t Δ + M`, unique resting parameters `y* = -γ` and
  `M = -(η γ c_x) / 2`, and cycle-averaged squared amplitude `Δ² = 2 (α + γ² - γ c_y) / β`;
- Continuous-time envelope vector field `(dX/dτ, dY/dτ) = (X (Y + γ), α - (β / 2) X² - γ Y)`,
  positive equilibrium `(X*, Y*) = (√(2 (α + γ²) / β), -γ)`, linearization Jacobian and
  characteristic polynomial `r² + γ r + 2 (α + γ²) = 0`, and underdamped harmonic oscillator
  solution decaying exponentially at rate `γ / 2`;
- Theorem B.1 (`limit_cycle_collapse`): bifurcation across `c_y^crit = α / γ + γ` between
  sustained period-2 oscillations at sharpness `2 / η - γ` and limit cycle collapse to
  `y* = α / γ - c_y ≤ -γ` (strictly `< -γ` for `c_y > c_y^crit`).
-/

namespace Papers.arxiv_2605_16622

public section

open scoped Matrix

/-! ### 1. Period-2 Oscillation Ansatz and Cycle-Averaged Amplitude -/

section PeriodTwoAnsatz

/-- Period-2 oscillation ansatz `x_t = (-1) ^ t * Δ + M` with oscillation amplitude `Δ` and
constant center offset `M` (`arXiv:2605.16622v1`, Appendix B.3). -/
@[expose] def periodTwoX (Δ M : ℝ) (t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * Δ + M

theorem periodTwoX_def (Δ M : ℝ) (t : ℕ) :
    periodTwoX Δ M t = (-1 : ℝ) ^ t * Δ + M := rfl

@[simp]
theorem periodTwoX_zero (Δ M : ℝ) :
    periodTwoX Δ M 0 = Δ + M := by
  simp [periodTwoX_def]

@[simp]
theorem periodTwoX_succ (Δ M : ℝ) (t : ℕ) :
    periodTwoX Δ M (t + 1) = -((-1 : ℝ) ^ t * Δ) + M := by
  simp [periodTwoX_def, pow_succ']

theorem periodTwoX_even (Δ M : ℝ) (k : ℕ) :
    periodTwoX Δ M (2 * k) = Δ + M := by
  simp [periodTwoX_def, pow_mul]

theorem periodTwoX_odd (Δ M : ℝ) (k : ℕ) :
    periodTwoX Δ M (2 * k + 1) = -Δ + M := by
  simp [pow_succ', pow_mul]

/-- The period-2 ansatz `x_t = (-1)^t Δ + M` solves the `x`-recurrence
`x_{t+1} = -x_t (1 + η y* + η γ) - η γ c_x` for all `t : ℕ` if and only if the oscillating and
constant coefficients vanish independently (`arXiv:2605.16622v1`, Appendix B.3).
-/
theorem periodTwoX_step_iff {η γ c_x Δ M yStar : ℝ} :
    (∀ t : ℕ,
      periodTwoX Δ M (t + 1) = -(periodTwoX Δ M t) * (1 + η * yStar + η * γ) - η * γ * c_x) ↔
      Δ * (η * yStar + η * γ) = 0 ∧ M * (2 + η * yStar + η * γ) = -η * γ * c_x := by
  constructor
  · intro hstep
    have h0 := hstep 0
    have h1 := hstep 1
    simp only [periodTwoX_zero, periodTwoX_succ, pow_zero, one_mul] at h0 h1
    constructor <;> linarith
  · rintro ⟨hosc, hconst⟩ t
    rw [periodTwoX_succ, periodTwoX_def]
    calc
      -((-1 : ℝ) ^ t * Δ) + M
          = -((-1 : ℝ) ^ t * Δ + M) * (1 + η * yStar + η * γ) - η * γ * c_x +
              ((-1 : ℝ) ^ t * (Δ * (η * yStar + η * γ)) +
                (M * (2 + η * yStar + η * γ) + η * γ * c_x)) := by ring
      _ = -((-1 : ℝ) ^ t * Δ + M) * (1 + η * yStar + η * γ) - η * γ * c_x := by
          rw [hosc, hconst]
          ring

/-- Connection between `periodTwoX_step_iff` and the first coordinate of `reducedStep`. -/
theorem reducedStep_fst_periodTwoX_iff {η γ α β c_x c_y Δ M yStar : ℝ} :
    (∀ t : ℕ,
      (reducedStep η γ α β c_x c_y (periodTwoX Δ M t, yStar)).1 = periodTwoX Δ M (t + 1)) ↔
      Δ * (η * yStar + η * γ) = 0 ∧ M * (2 + η * yStar + η * γ) = -η * γ * c_x := by
  have hrew :
      (∀ t : ℕ,
        (reducedStep η γ α β c_x c_y (periodTwoX Δ M t, yStar)).1 = periodTwoX Δ M (t + 1)) ↔
        (∀ t : ℕ,
          periodTwoX Δ M (t + 1) =
            -(periodTwoX Δ M t) * (1 + η * yStar + η * γ) - η * γ * c_x) := by
    refine forall_congr' fun t => ?_
    rw [reducedStep_fst, eq_comm]
  exact hrew.trans periodTwoX_step_iff

/-- Uniqueness of the resting parameters `y* = -γ` and `M = -(η γ c_x) / 2` for any non-trivial
(`Δ ≠ 0`) period-2 oscillation with step size `η > 0`, yielding the `c_x`-independent shifted
sharpness `2 / η + y* = 2 / η - γ` (`arXiv:2605.16622v1`, Appendix B.3).
-/
theorem periodTwo_ansatz_unique {η γ c_x Δ M yStar : ℝ} (hη : 0 < η) (hΔ : Δ ≠ 0)
    (hstep : ∀ t : ℕ,
      periodTwoX Δ M (t + 1) = -(periodTwoX Δ M t) * (1 + η * yStar + η * γ) - η * γ * c_x) :
    yStar = -γ ∧ M = -(η * γ * c_x) / 2 ∧ 2 / η + yStar = 2 / η - γ := by
  obtain ⟨hosc, hconst⟩ := periodTwoX_step_iff.mp hstep
  have hy_lin : η * yStar + η * γ = 0 := (mul_eq_zero.mp hosc).resolve_left hΔ
  have hy_fac : η * (yStar + γ) = 0 := by linarith
  have hy_sum : yStar + γ = 0 := (mul_eq_zero.mp hy_fac).resolve_left hη.ne'
  have hyStar : yStar = -γ := eq_neg_of_add_eq_zero_left hy_sum
  have htwo : 2 + η * yStar + η * γ = 2 := by linarith
  have hM : M = -(η * γ * c_x) / 2 := by
    rw [htwo] at hconst
    linarith
  refine ⟨hyStar, hM, ?_⟩
  rw [hyStar]
  ring

/-- Two-step cycle average of `x_t ^ 2` along `x_t = (-1)^t Δ + M`:
`(x_t ^ 2 + x_{t+1} ^ 2) / 2 = Δ ^ 2 + M ^ 2` (`arXiv:2605.16622v1`, Appendix B.3). -/
theorem periodTwo_cycle_avg_sq (Δ M : ℝ) (t : ℕ) :
    (periodTwoX Δ M t ^ 2 + periodTwoX Δ M (t + 1) ^ 2) / 2 = Δ ^ 2 + M ^ 2 := by
  rw [periodTwoX_def, periodTwoX_succ]
  have hsign : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc
    (((-1 : ℝ) ^ t * Δ + M) ^ 2 + (-((-1 : ℝ) ^ t * Δ) + M) ^ 2) / 2
        = ((-1 : ℝ) ^ t) ^ 2 * Δ ^ 2 + M ^ 2 := by ring
    _ = Δ ^ 2 + M ^ 2 := by rw [hsign, one_mul]

/-- Exact two-step cycle average of the `y`-update along `x_t = periodTwoX Δ M t` at `y_t = -γ`. -/
theorem reducedStep_snd_cycle_avg (η γ α β c_x c_y Δ M : ℝ) (t : ℕ) :
    ((reducedStep η γ α β c_x c_y (periodTwoX Δ M t, -γ)).2 +
      (reducedStep η γ α β c_x c_y (periodTwoX Δ M (t + 1), -γ)).2) / 2 =
      -γ * (1 - η * γ) + η * α - (η * β / 2) * (Δ ^ 2 + M ^ 2) - η * γ * c_y := by
  simp only [reducedStep_snd]
  have havg := periodTwo_cycle_avg_sq Δ M t
  linear_combination -(η * β / 2) * havg

/-- At `y* = -γ`, the leading-order cycle-averaged `y`-equilibrium determines the squared
oscillation amplitude `Δ² = 2 (α + γ² - γ c_y) / β` (`arXiv:2605.16622v1`, Appendix B.3). -/
theorem cycle_averaged_amplitude_sq_iff {η α β γ c_y ΔSq : ℝ} (hη : 0 < η) (hβ : 0 < β) :
    -γ = -γ * (1 - η * γ) + η * α - (η * β / 2) * ΔSq - η * γ * c_y ↔
      ΔSq = periodTwoAmplitudeSq α β γ c_y := by
  rw [periodTwoAmplitudeSq_def]
  have hη_ne : η ≠ 0 := hη.ne'
  have hβ_ne : β ≠ 0 := hβ.ne'
  constructor
  · intro heq
    have h1 : η * (β * ΔSq - 2 * (α + γ ^ 2 - γ * c_y)) = 0 := by linarith
    have h2 : β * ΔSq - 2 * (α + γ ^ 2 - γ * c_y) = 0 :=
      (mul_eq_zero.mp h1).resolve_left hη_ne
    field_simp [hβ_ne]
    linarith
  · intro hΔSq
    have h1 : β * ΔSq = 2 * (α + γ ^ 2 - γ * c_y) := by
      rw [hΔSq]
      field_simp [hβ_ne]
    calc
      -γ = -γ * (1 - η * γ) + η * α - (η / 2) * (2 * (α + γ ^ 2 - γ * c_y)) - η * γ * c_y := by
        ring
      _ = -γ * (1 - η * γ) + η * α - (η / 2) * (β * ΔSq) - η * γ * c_y := by rw [← h1]
      _ = -γ * (1 - η * γ) + η * α - (η * β / 2) * ΔSq - η * γ * c_y := by ring

/-- Positivity of the squared period-2 amplitude `Δ²` is equivalent to `c_y < c_y^crit = α / γ + γ`
(`arXiv:2605.16622v1`, Section 4.2 Eq. (4) and Appendix B.3). -/
theorem periodTwoAmplitudeSq_pos_iff {α β γ c_y : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 < periodTwoAmplitudeSq α β γ c_y ↔ c_y < criticalGlobalOffset α γ := by
  rw [periodTwoAmplitudeSq_def, criticalGlobalOffset_def, div_pos_iff_of_pos_right hβ]
  have hcrit : α / γ + γ = (α + γ ^ 2) / γ := by
    field_simp [hγ.ne']
  rw [hcrit, lt_div_iff₀' hγ]
  constructor <;> intro h <;> linarith

/-- Non-positivity of `Δ²` (collapse of the period-2 limit cycle) is equivalent to
`c_y^crit ≤ c_y` (`arXiv:2605.16622v1`, Appendix B.3 and Theorem B.1). -/
theorem periodTwoAmplitudeSq_nonpos_iff {α β γ c_y : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    periodTwoAmplitudeSq α β γ c_y ≤ 0 ↔ criticalGlobalOffset α γ ≤ c_y := by
  rw [← not_lt, periodTwoAmplitudeSq_pos_iff hβ hγ, not_lt]

/-- Non-negativity of `Δ²` is equivalent to `c_y ≤ c_y^crit`. -/
theorem periodTwoAmplitudeSq_nonneg_iff {α β γ c_y : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 ≤ periodTwoAmplitudeSq α β γ c_y ↔ c_y ≤ criticalGlobalOffset α γ := by
  rw [periodTwoAmplitudeSq_def, criticalGlobalOffset_def, div_nonneg_iff]
  have hβ_not_le : ¬ β ≤ 0 := not_le.mpr hβ
  simp only [hβ.le, hβ_not_le, and_true, and_false, or_false]
  have hcrit : α / γ + γ = (α + γ ^ 2) / γ := by
    field_simp [hγ.ne']
  rw [hcrit, le_div_iff₀' hγ]
  constructor <;> intro h <;> linarith

end PeriodTwoAnsatz

/-! ### 2. Continuous-Time Envelope ODE and Underdamped Harmonic Oscillator -/

section EnvelopeODE

/-- Characterization of positive equilibria `(X, Y)` (`X > 0`) of the continuous-time envelope
vector field `envelopeVectorField α β γ (X, Y) = (X (Y + γ), α - (β / 2) X² - γ Y)`
(`arXiv:2605.16622v1`, Appendix B.3). -/
theorem envelope_equilibrium_iff {α β γ X Y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hX : 0 < X) :
    envelopeVectorField α β γ (X, Y) = (0, 0) ↔
      X = Real.sqrt (2 * (α + γ ^ 2) / β) ∧ Y = -γ := by
  have hnum_pos : 0 < 2 * (α + γ ^ 2) / β := by positivity
  rw [Prod.mk.injEq, envelopeVectorField_fst, envelopeVectorField_snd]
  constructor
  · rintro ⟨h1, h2⟩
    have hY_add : Y + γ = 0 := (mul_eq_zero.mp h1).resolve_left hX.ne'
    have hY : Y = -γ := eq_neg_of_add_eq_zero_left hY_add
    have hX_sq : X ^ 2 = 2 * (α + γ ^ 2) / β := by
      rw [hY] at h2
      have hmul : β * X ^ 2 = 2 * (α + γ ^ 2) := by linarith
      field_simp [hβ.ne']
      linarith
    refine ⟨?_, hY⟩
    rw [← Real.sqrt_sq hX.le, hX_sq]
  · rintro ⟨rfl, rfl⟩
    have hsq : Real.sqrt (2 * (α + γ ^ 2) / β) ^ 2 = 2 * (α + γ ^ 2) / β :=
      Real.sq_sqrt hnum_pos.le
    refine ⟨by ring, ?_⟩
    rw [hsq]
    field_simp [hβ.ne']
    ring

/-- Uniqueness of the positive envelope equilibrium `(X*, Y*) = (√(2 (α + γ²) / β), -γ)`
(`arXiv:2605.16622v1`, Appendix B.3). -/
theorem envelope_equilibrium_unique {α β γ X Y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hX : 0 < X) (heq : envelopeVectorField α β γ (X, Y) = (0, 0)) :
    X = Real.sqrt (2 * (α + γ ^ 2) / β) ∧ Y = -γ :=
  (envelope_equilibrium_iff hα hβ hγ hX).mp heq

/-- The point `(√(2 (α + γ²) / β), -γ)` is a positive equilibrium of `envelopeVectorField`. -/
theorem envelope_equilibrium_holds {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    envelopeVectorField α β γ (Real.sqrt (2 * (α + γ ^ 2) / β), -γ) = (0, 0) := by
  have hX : 0 < Real.sqrt (2 * (α + γ ^ 2) / β) := Real.sqrt_pos.mpr (by positivity)
  exact (envelope_equilibrium_iff hα hβ hγ hX).mpr ⟨rfl, rfl⟩

/-- Jacobian matrix of `envelopeVectorField α β γ` at the equilibrium `(X*, -γ)`
(`arXiv:2605.16622v1`, Appendix B.3):
`J = !![0, X*; -β * X*, -γ]`. -/
@[expose] def envelopeJacobian (XStar β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, XStar; -β * XStar, -γ]

theorem envelopeJacobian_def (XStar β γ : ℝ) :
    envelopeJacobian XStar β γ = !![0, XStar; -β * XStar, -γ] := rfl

@[simp]
theorem envelopeJacobian_trace (XStar β γ : ℝ) :
    (envelopeJacobian XStar β γ).trace = -γ := by
  simp [envelopeJacobian_def, Matrix.trace_fin_two]

@[simp]
theorem envelopeJacobian_det (XStar β γ : ℝ) :
    (envelopeJacobian XStar β γ).det = β * XStar ^ 2 := by
  simp [envelopeJacobian_def, Matrix.det_fin_two]
  ring

/-- Fréchet derivative of `envelopeVectorField α β γ` at `(X*, -γ)`, whose coordinate matrix is
`envelopeJacobian XStar β γ = !![0, X*; -β * X*, -γ]`
(`arXiv:2605.16622v1`, Appendix B.3). -/
theorem hasFDerivAt_envelopeVectorField (α β γ XStar : ℝ) :
    HasFDerivAt (envelopeVectorField α β γ)
      ((XStar • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-β * XStar) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (XStar, -γ) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1 * (p.2 + γ))
      (XStar • ContinuousLinearMap.snd ℝ ℝ ℝ) (XStar, -γ) := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (XStar, -γ))).mul
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (XStar, -γ))).add_const γ)
    exact h.congr_fderiv (by ext <;> simp)
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => α - (β / 2) * p.1 ^ 2 - γ * p.2)
      ((-β * XStar) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (XStar, -γ) := by
    have hp1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2)
        ((2 * XStar) • ContinuousLinearMap.fst ℝ ℝ ℝ) (XStar, -γ) := by
      simpa [Nat.cast_ofNat, smul_smul, mul_comm] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (XStar, -γ))).pow 2
    have hsub1 := ((hasFDerivAt_const α (XStar, -γ)).sub (hp1.const_mul (β / 2))).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (XStar, -γ))).const_mul γ)
    exact hsub1.congr_fderiv (by ext <;> simp; ring)
  exact hfst.prodMk hsnd

/-- Characteristic polynomial of the envelope Jacobian at `X* = √(2 (α + γ²) / β)`:
`det(r I - J) = r² + γ r + 2 (α + γ²)` (`arXiv:2605.16622v1`, Appendix B.3). -/
theorem envelopeJacobian_charpoly {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (envelopeJacobian (Real.sqrt (2 * (α + γ ^ 2) / β)) β γ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + Polynomial.C (2 * (α + γ ^ 2)) := by
  have hpos : 0 ≤ 2 * (α + γ ^ 2) / β := by positivity
  rw [Matrix.charpoly_fin_two, envelopeJacobian_trace, envelopeJacobian_det, Real.sq_sqrt hpos]
  have hdet : β * (2 * (α + γ ^ 2) / β) = 2 * (α + γ ^ 2) := by
    field_simp [hβ.ne']
  rw [hdet, map_neg, neg_mul, sub_neg_eq_add]

/-- For `α > 0` and `γ > 0`, the characteristic quadratic `r² + γ r + 2 (α + γ²)` has strictly
negative discriminant `-(8 α + 7 γ²) < 0` and strictly positive underdamped frequency `ω_d > 0`
(`arXiv:2605.16622v1`, Appendix B.3). -/
theorem underdamped_discriminant_neg {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    γ ^ 2 - 4 * (2 * (α + γ ^ 2)) = -(8 * α + 7 * γ ^ 2) ∧
      γ ^ 2 - 4 * (2 * (α + γ ^ 2)) < 0 ∧
      0 < underdampedFrequency α γ := by
  have hdisc_eq : γ ^ 2 - 4 * (2 * (α + γ ^ 2)) = -(8 * α + 7 * γ ^ 2) := by ring
  have hpos : 0 < 8 * α + 7 * γ ^ 2 := by positivity
  refine ⟨hdisc_eq, ?_, ?_⟩
  · linarith
  · rw [underdampedFrequency_def]
    exact half_pos (Real.sqrt_pos.mpr hpos)

/-- Underdamped harmonic oscillator solution `V(τ) = A exp(-(γ / 2) τ) cos(ω_d τ + φ)` for the
linearized sharpness deviation (`arXiv:2605.16622v1`, Appendix B.3). -/
@[expose] noncomputable def underdampedOscillatorSol (A φ γ ω_d τ : ℝ) : ℝ :=
  A * Real.exp (-(γ / 2) * τ) * Real.cos (ω_d * τ + φ)

theorem underdampedOscillatorSol_def (A φ γ ω_d τ : ℝ) :
    underdampedOscillatorSol A φ γ ω_d τ =
      A * Real.exp (-(γ / 2) * τ) * Real.cos (ω_d * τ + φ) := rfl

private lemma hasDerivAt_exp_damping (A γ τ : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.exp (-(γ / 2) * s))
      (A * (-(γ / 2)) * Real.exp (-(γ / 2) * τ)) τ := by
  have hlin : HasDerivAt (fun s : ℝ => -(γ / 2) * s) (-(γ / 2)) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-(γ / 2))
  convert hlin.exp.const_mul A using 1
  ring

private lemma hasDerivAt_phase (ω_d φ τ : ℝ) :
    HasDerivAt (fun s : ℝ => ω_d * s + φ) ω_d τ := by
  simpa using ((hasDerivAt_id τ).const_mul ω_d).add_const φ

/-- Explicit first derivative `HasDerivAt` formula for `underdampedOscillatorSol A φ γ ω_d`. -/
theorem hasDerivAt_underdampedOscillatorSol (A φ γ ω_d τ : ℝ) :
    HasDerivAt (underdampedOscillatorSol A φ γ ω_d)
      (A * Real.exp (-(γ / 2) * τ) *
        (-(γ / 2) * Real.cos (ω_d * τ + φ) - ω_d * Real.sin (ω_d * τ + φ))) τ := by
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (ω_d * s + φ))
      (-Real.sin (ω_d * τ + φ) * ω_d) τ :=
    (hasDerivAt_phase ω_d φ τ).cos
  have hprod := (hasDerivAt_exp_damping A γ τ).mul hcos
  exact hprod.congr_deriv (by ring)

/-- Closed-form expression for `deriv (underdampedOscillatorSol A φ γ ω_d) τ`. -/
theorem deriv_underdampedOscillatorSol (A φ γ ω_d τ : ℝ) :
    deriv (underdampedOscillatorSol A φ γ ω_d) τ =
      A * Real.exp (-(γ / 2) * τ) *
        (-(γ / 2) * Real.cos (ω_d * τ + φ) - ω_d * Real.sin (ω_d * τ + φ)) :=
  (hasDerivAt_underdampedOscillatorSol A φ γ ω_d τ).deriv

/-- Explicit second derivative `HasDerivAt` formula for `underdampedOscillatorSol A φ γ ω_d`. -/
theorem hasDerivAt_deriv_underdampedOscillatorSol (A φ γ ω_d τ : ℝ) :
    HasDerivAt (deriv (underdampedOscillatorSol A φ γ ω_d))
      (A * Real.exp (-(γ / 2) * τ) *
        (((γ / 2) ^ 2 - ω_d ^ 2) * Real.cos (ω_d * τ + φ) +
          γ * ω_d * Real.sin (ω_d * τ + φ))) τ := by
  have hfn : deriv (underdampedOscillatorSol A φ γ ω_d) =
      fun s : ℝ => (A * Real.exp (-(γ / 2) * s)) *
        (-(γ / 2) * Real.cos (ω_d * s + φ) - ω_d * Real.sin (ω_d * s + φ)) :=
    funext (deriv_underdampedOscillatorSol A φ γ ω_d)
  rw [hfn]
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (ω_d * s + φ))
      (-Real.sin (ω_d * τ + φ) * ω_d) τ :=
    (hasDerivAt_phase ω_d φ τ).cos
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (ω_d * s + φ))
      (Real.cos (ω_d * τ + φ) * ω_d) τ :=
    (hasDerivAt_phase ω_d φ τ).sin
  have htrig : HasDerivAt
      (fun s : ℝ => -(γ / 2) * Real.cos (ω_d * s + φ) - ω_d * Real.sin (ω_d * s + φ))
      (-(γ / 2) * (-Real.sin (ω_d * τ + φ) * ω_d) -
        ω_d * (Real.cos (ω_d * τ + φ) * ω_d)) τ :=
    (hcos.const_mul (-(γ / 2))).sub (hsin.const_mul ω_d)
  have hprod := (hasDerivAt_exp_damping A γ τ).mul htrig
  convert hprod using 1
  ring

/-- Closed-form expression for `deriv (deriv (underdampedOscillatorSol A φ γ ω_d)) τ`. -/
theorem deriv_deriv_underdampedOscillatorSol (A φ γ ω_d τ : ℝ) :
    deriv (deriv (underdampedOscillatorSol A φ γ ω_d)) τ =
      A * Real.exp (-(γ / 2) * τ) *
        (((γ / 2) ^ 2 - ω_d ^ 2) * Real.cos (ω_d * τ + φ) +
          γ * ω_d * Real.sin (ω_d * τ + φ)) :=
  (hasDerivAt_deriv_underdampedOscillatorSol A φ γ ω_d τ).deriv

/-- `V(τ) = underdampedOscillatorSol A φ γ (underdampedFrequency α γ) τ` solves the linearized
underdamped harmonic oscillator ODE `V''(τ) + γ V'(τ) + 2 (α + γ²) V(τ) = 0`
(`arXiv:2605.16622v1`, Appendix B.3). -/
theorem underdampedOscillatorSol_solves_ode (A φ α γ τ : ℝ) (hdisc : 0 ≤ 8 * α + 7 * γ ^ 2) :
    let ω_d := underdampedFrequency α γ
    let V := underdampedOscillatorSol A φ γ ω_d
    deriv (deriv V) τ + γ * deriv V τ + 2 * (α + γ ^ 2) * V τ = 0 := by
  intro ω_d V
  have hω_sq : ω_d ^ 2 = (8 * α + 7 * γ ^ 2) / 4 := by
    dsimp [ω_d]
    rw [underdampedFrequency_def]
    calc
      (Real.sqrt (8 * α + 7 * γ ^ 2) / 2) ^ 2
          = Real.sqrt (8 * α + 7 * γ ^ 2) ^ 2 / 4 := by ring
      _ = (8 * α + 7 * γ ^ 2) / 4 := by rw [Real.sq_sqrt hdisc]
  dsimp [V]
  rw [deriv_deriv_underdampedOscillatorSol, deriv_underdampedOscillatorSol,
    underdampedOscillatorSol_def]
  calc
    A * Real.exp (-(γ / 2) * τ) *
          (((γ / 2) ^ 2 - ω_d ^ 2) * Real.cos (ω_d * τ + φ) +
            γ * ω_d * Real.sin (ω_d * τ + φ)) +
        γ * (A * Real.exp (-(γ / 2) * τ) *
          (-(γ / 2) * Real.cos (ω_d * τ + φ) - ω_d * Real.sin (ω_d * τ + φ))) +
        2 * (α + γ ^ 2) * (A * Real.exp (-(γ / 2) * τ) * Real.cos (ω_d * τ + φ))
        = A * Real.exp (-(γ / 2) * τ) * Real.cos (ω_d * τ + φ) *
            ((8 * α + 7 * γ ^ 2) / 4 - ω_d ^ 2) := by ring
    _ = 0 := by rw [hω_sq]; ring

/-- Exponential decay envelope bound `|V(τ)| ≤ |A| exp(-(γ / 2) τ)` at damping rate `γ / 2`
(`arXiv:2605.16622v1`, Appendix B.3). -/
theorem underdampedOscillatorSol_abs_le (A φ γ ω_d τ : ℝ) :
    |underdampedOscillatorSol A φ γ ω_d τ| ≤ |A| * Real.exp (-(γ / 2) * τ) := by
  rw [underdampedOscillatorSol_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

end EnvelopeODE

/-! ### 3. Theorem B.1: Limit Cycle Collapse and Dynamic Threshold Crossing -/

section LimitCycleCollapse

/-- **Theorem B.1, Subcritical Regime (`c_y < c_y^crit`)**:
When `c_y < α / γ + γ`, there is a unique positive amplitude `Δ = periodTwoAmplitude α β γ c_y > 0`
satisfying `Δ² = periodTwoAmplitudeSq α β γ c_y`, and `y* = -γ` together with
`M = -(η γ c_x) / 2` solves both the period-2 `x`-recurrence and the cycle-averaged `y`-equilibrium,
with stabilized sharpness `2 / η + y* = 2 / η - γ` (`arXiv:2605.16622v1`, Theorem B.1). -/
theorem limit_cycle_sustained {η γ α β c_x c_y : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hβ : 0 < β) (hcy : c_y < criticalGlobalOffset α γ) :
    let Δ := periodTwoAmplitude α β γ c_y
    let M := -(η * γ * c_x) / 2
    0 < Δ ∧
      Δ ^ 2 = periodTwoAmplitudeSq α β γ c_y ∧
      (∀ Δ' : ℝ, 0 < Δ' → Δ' ^ 2 = periodTwoAmplitudeSq α β γ c_y → Δ' = Δ) ∧
      (∀ t : ℕ,
        periodTwoX Δ M (t + 1) = -(periodTwoX Δ M t) * (1 + η * (-γ) + η * γ) - η * γ * c_x) ∧
      -γ = -γ * (1 - η * γ) + η * α - (η * β / 2) * Δ ^ 2 - η * γ * c_y ∧
      2 / η + (-γ) = 2 / η - γ := by
  intro Δ M
  have hΔSq_pos : 0 < periodTwoAmplitudeSq α β γ c_y :=
    (periodTwoAmplitudeSq_pos_iff hβ hγ).mpr hcy
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hΔSq_pos
  have hΔ_sq : Δ ^ 2 = periodTwoAmplitudeSq α β γ c_y := Real.sq_sqrt hΔSq_pos.le
  refine ⟨hΔ_pos, hΔ_sq, ?_, ?_, ?_, ?_⟩
  · intro Δ' hΔ'_pos hΔ'_sq
    rw [← Real.sqrt_sq hΔ'_pos.le, hΔ'_sq, ← periodTwoAmplitude_def]
  · refine periodTwoX_step_iff.mpr ⟨?_, ?_⟩
    · ring
    · dsimp [M]
      ring
  · exact (cycle_averaged_amplitude_sq_iff hη hβ).mpr hΔ_sq
  · ring

/-- At zero global offset `c_y = 0` with `α > 0`, `γ > 0`, `β > 0`, `η > 0`, we always have
`0 < c_y^crit = α / γ + γ`, so the period-2 limit cycle is sustained with amplitude
`Δ = √(2 (α + γ²) / β) > 0` (`arXiv:2605.16622v1`, Section 4.1 & Appendix B.3). -/
theorem limit_cycle_sustained_zero_offset {η γ α β c_x : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    (hα : 0 < α) (hβ : 0 < β) :
    0 < criticalGlobalOffset α γ ∧
      0 < periodTwoAmplitude α β γ 0 ∧
      periodTwoAmplitudeSq α β γ 0 = 2 * (α + γ ^ 2) / β ∧
      (∀ t : ℕ,
        periodTwoX (periodTwoAmplitude α β γ 0) (-(η * γ * c_x) / 2) (t + 1) =
          -(periodTwoX (periodTwoAmplitude α β γ 0) (-(η * γ * c_x) / 2) t) *
            (1 + η * (-γ) + η * γ) - η * γ * c_x) := by
  have hcrit_pos : 0 < criticalGlobalOffset α γ := by
    rw [criticalGlobalOffset_def]
    positivity
  obtain ⟨hΔ_pos, _, _, hstep, _, _⟩ :=
    limit_cycle_sustained (c_x := c_x) hη hγ hβ hcrit_pos
  refine ⟨hcrit_pos, hΔ_pos, ?_, hstep⟩
  rw [periodTwoAmplitudeSq_def]
  ring

/-- **Theorem B.1, Supercritical Regime (`c_y ≥ c_y^crit`)**:
When `c_y ≥ α / γ + γ`, `periodTwoAmplitudeSq α β γ c_y ≤ 0` so no positive period-2 oscillation
amplitude exists, and at the collapsed state (`Δ² = 0`) the unique `y`-equilibrium is
`y* = α / γ - c_y ≤ -γ`, with strict inequality `y* < -γ` (hence `2 / η + y* < 2 / η - γ`)
whenever `c_y > α / γ + γ` (`arXiv:2605.16622v1`, Theorem B.1). -/
theorem limit_cycle_collapsed {η γ α β c_y : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β)
    (hcy : criticalGlobalOffset α γ ≤ c_y) :
    periodTwoAmplitudeSq α β γ c_y ≤ 0 ∧
      periodTwoAmplitude α β γ c_y = 0 ∧
      (∀ Δ : ℝ, 0 < Δ → Δ ^ 2 ≠ periodTwoAmplitudeSq α β γ c_y) ∧
      (∀ yStar : ℝ,
        yStar = yStar * (1 - η * γ) + η * α - η * γ * c_y ↔ yStar = α / γ - c_y) ∧
      α / γ - c_y ≤ -γ ∧
      (criticalGlobalOffset α γ < c_y →
        α / γ - c_y < -γ ∧ 2 / η + (α / γ - c_y) < 2 / η - γ) := by
  have hΔSq_nonpos : periodTwoAmplitudeSq α β γ c_y ≤ 0 :=
    (periodTwoAmplitudeSq_nonpos_iff hβ hγ).mpr hcy
  have hcrit : α / γ + γ ≤ c_y := by
    simpa [criticalGlobalOffset_def] using hcy
  refine ⟨hΔSq_nonpos, Real.sqrt_eq_zero_of_nonpos hΔSq_nonpos, ?_, ?_, ?_, ?_⟩
  · intro Δ hΔ hsq
    have hpos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
    linarith
  · intro yStar
    have hη_ne : η ≠ 0 := hη.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    constructor
    · intro hy
      have h1 : η * (γ * yStar - (α - γ * c_y)) = 0 := by linarith
      have h2 : γ * yStar = α - γ * c_y := by
        have h3 := (mul_eq_zero.mp h1).resolve_left hη_ne
        linarith
      field_simp [hγ_ne]
      linarith
    · intro hy
      have h2 : γ * yStar = α - γ * c_y := by
        rw [hy]
        field_simp [hγ_ne]
      calc
        yStar = yStar - η * (γ * yStar) + η * (α - γ * c_y) := by
          rw [h2]
          ring
        _ = yStar * (1 - η * γ) + η * α - η * γ * c_y := by ring
  · linarith
  · intro hcy_strict
    have hcrit_strict : α / γ + γ < c_y := by
      simpa [criticalGlobalOffset_def] using hcy_strict
    refine ⟨by linarith, by linarith⟩

/-- **Theorem B.1 (Limit Cycle Collapse, `arXiv:2605.16622v1`, Appendix B.3)**:
Complete dichotomy for the reduced weight-decay Edge of Stability dynamical system across the
critical threshold `c_y^crit = α / γ + γ`:
1. If `c_y < c_y^crit`, the system sustains a unique period-2 limit cycle with amplitude
   `Δ = √(2 (α + γ² - γ c_y) / β) > 0`, bounce center `M = -(η γ c_x) / 2`, and resting
   sharpness `y* = -γ` (`2 / η + y* = 2 / η - γ`);
2. If `c_y ≥ c_y^crit`, `Δ² ≤ 0` so the limit cycle collapses (`Δ = 0`), and the resting
   sharpness settles at the unique collapsed fixed point `y* = α / γ - c_y ≤ -γ` (strictly
   `y* < -γ`, i.e., `2 / η + y* < 2 / η - γ`, when `c_y > c_y^crit`). -/
theorem limit_cycle_collapse {η γ α β c_x c_y : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β) :
    (c_y < criticalGlobalOffset α γ →
      let Δ := periodTwoAmplitude α β γ c_y
      let M := -(η * γ * c_x) / 2
      0 < Δ ∧
        Δ ^ 2 = periodTwoAmplitudeSq α β γ c_y ∧
        (∀ Δ' : ℝ, 0 < Δ' → Δ' ^ 2 = periodTwoAmplitudeSq α β γ c_y → Δ' = Δ) ∧
        (∀ t : ℕ,
          periodTwoX Δ M (t + 1) = -(periodTwoX Δ M t) * (1 + η * (-γ) + η * γ) - η * γ * c_x) ∧
        -γ = -γ * (1 - η * γ) + η * α - (η * β / 2) * Δ ^ 2 - η * γ * c_y ∧
        2 / η + (-γ) = 2 / η - γ) ∧
    (criticalGlobalOffset α γ ≤ c_y →
      periodTwoAmplitudeSq α β γ c_y ≤ 0 ∧
        periodTwoAmplitude α β γ c_y = 0 ∧
        (∀ Δ : ℝ, 0 < Δ → Δ ^ 2 ≠ periodTwoAmplitudeSq α β γ c_y) ∧
        (∀ yStar : ℝ,
          yStar = yStar * (1 - η * γ) + η * α - η * γ * c_y ↔ yStar = α / γ - c_y) ∧
        α / γ - c_y ≤ -γ ∧
        (criticalGlobalOffset α γ < c_y →
          α / γ - c_y < -γ ∧ 2 / η + (α / γ - c_y) < 2 / η - γ)) :=
  ⟨limit_cycle_sustained hη hγ hβ, limit_cycle_collapsed hη hγ hβ⟩

/-- Dynamic threshold crossing criterion along a training trajectory: `c_y(t)` exceeds the
time-varying critical threshold `c_y^crit(t) = α(t) / γ + γ` if and only if the collapsed
fixed point `α(t) / γ - c_y(t)` lies strictly below `-γ` (`arXiv:2605.16622v1`, Section 4.2
and Appendix B.3). -/
theorem dynamic_crossing_iff (α_t γ c_y_t : ℝ) :
    criticalGlobalOffset α_t γ < c_y_t ↔ α_t / γ - c_y_t < -γ := by
  rw [criticalGlobalOffset_def]
  constructor <;> intro h <;> linarith

/-- When `c_y(t)` crosses `c_y^crit(t)`, the stabilized sharpness `2 / η + (α(t) / γ - c_y(t))`
lies strictly below the standard shifted Edge of Stability threshold `2 / η - γ`. -/
theorem dynamic_crossing_sharpness_lt {η α_t γ c_y_t : ℝ}
    (hcross : criticalGlobalOffset α_t γ < c_y_t) :
    2 / η + (α_t / γ - c_y_t) < 2 / η - γ := by
  have hlt := (dynamic_crossing_iff α_t γ c_y_t).mp hcross
  linarith

end LimitCycleCollapse

end

end Papers.arxiv_2605_16622

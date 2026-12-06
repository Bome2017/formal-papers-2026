module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2606_06796.Model
public import Papers.arxiv_2606_06796.Equilibria

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Center-Manifold Normal Forms and Quadratic Tangency at Critical Equilibria

This module formalizes the local coordinate shifts, Taylor expansions, Jacobian diagonalizations,
quadratic center-manifold approximations, tangency estimates `O(u^3)`, and reduced scalar ODEs
(Sections 3.1 and 3.4) for the desingularized MEMS actuator system of `arXiv:2606.06796` under
standard Lean axioms.

## Main declarations

- `shiftCrit`, `invShiftCrit`, `shiftedDesingVecField`: translation to a degenerate finite
  equilibrium `(φ₀, 0)` and the exact Taylor expansion at a root `F(φ*) = G(φ*) = 0`
  (`pullbackPolyF_taylor_at_crit`, `shiftedDesingVecField_eq_sp1`).
- `linearDiagCoord`, `linearDiagCoordInv`, `linearDiagVecField`, `linearTildeCMQuad`,
  `linearCMQuad`: diagonalization of the `b = 0` critical system at `(2g/3, 0)`, exact vector
  field pullback, quadratic center-manifold tangency (`O(u^3)`), and reduced scalar ODE
  `φ' = -(kg/c)(φ - 2g/3)^2 + O(u^3)`.
- `critDiagCoord`, `critDiagCoordInv`, `critDiagVecField`, `critHatCMQuad`, `critCMQuad`:
  general (`b ∈ ℝ`) diagonalization at `(φ*, 0)`, exact vector field pullback, quadratic
  center-manifold tangency (`O(u^3)`), and reduced scalar ODE `φ' = -(H(φ*)/c)(φ - φ*)^2 + O(u^3)`.
- `eq_IKYsh_b02_discrepancy_witness`, `sourceCritF1_ne_repaired_witness`,
  `eq_IKYsh_sp4_sp5_discrepancy_witness`: positive-parameter witnesses for the repaired normal
  forms and quadratic center-manifold factors.

## Source correspondence

- Section 3.1 (`(3.4)`–`(3.7)`, `eq:IKYsh-b01`–`eq:IKYsh-b04`):
  `shiftedDesingVecField_linear_eq_b01`, `linearDiagVecField_eq_b02_repaired`,
  `linearTildeCM_tangency_isBigO`, `linearCM_tangency_isBigO`, `linearCM_reducedODE_sub_isBigO`.
- Section 3.4 (`(3.24)`–`(3.28)`, `eq:IKYsh-sp1`–`eq:IKYsh-sp5`): `shiftedDesingVecField_eq_sp1`,
  `critDiagVecField_eq_sp2_repaired`, `critHatCM_tangency_isBigO`, `critCM_tangency_isBigO`,
  `critCM_reducedODE_sub_isBigO`.

See `Papers/arxiv_2606_06796/README.md` (`## Formalization Notes`) for details on the repaired
normal-form coefficients and quadratic center-manifold factors.
-/

public section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2606_06796

private lemma isBigO_cube_mul_of_continuousAt {q : ℝ → ℝ} (hq : ContinuousAt q 0) :
    (fun u ↦ u ^ 3 * q u) =O[𝓝 0] (fun u ↦ u ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (|q 0| + 1) ?_
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), dist (q u) (q 0) < 1 :=
    hq.eventually (Metric.ball_mem_nhds (q 0) one_pos)
  refine hev.mono fun u hu ↦ ?_
  rw [Real.dist_eq] at hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm (|u ^ 3|)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := abs_sub_abs_le_abs_sub (q u) (q 0)
  linarith

/-! ### 1. Shifted coordinates and exact Taylor expansion at a critical equilibrium -/

/-- Translation to a critical equilibrium `(φ₀, 0)` in gap-velocity coordinates:
`(φ, ψ) ↦ (φ - φ₀, ψ)`. -/
def shiftCrit (φ₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - φ₀, p.2)

/-- Definitional unfolding for `shiftCrit`. -/
theorem shiftCrit_def (φ₀ : ℝ) (p : ℝ × ℝ) : shiftCrit φ₀ p = (p.1 - φ₀, p.2) := by rfl

@[simp] theorem shiftCrit_fst (φ₀ : ℝ) (p : ℝ × ℝ) : (shiftCrit φ₀ p).1 = p.1 - φ₀ := by rfl
@[simp] theorem shiftCrit_snd (φ₀ : ℝ) (p : ℝ × ℝ) : (shiftCrit φ₀ p).2 = p.2 := by rfl

/-- Inverse translation from shifted coordinates back to `(φ, ψ)`: `(u, ψ) ↦ (u + φ₀, ψ)`. -/
def invShiftCrit (φ₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + φ₀, q.2)

/-- Definitional unfolding for `invShiftCrit`. -/
theorem invShiftCrit_def (φ₀ : ℝ) (q : ℝ × ℝ) : invShiftCrit φ₀ q = (q.1 + φ₀, q.2) := by rfl

@[simp] theorem invShiftCrit_fst (φ₀ : ℝ) (q : ℝ × ℝ) : (invShiftCrit φ₀ q).1 = q.1 + φ₀ := by rfl
@[simp] theorem invShiftCrit_snd (φ₀ : ℝ) (q : ℝ × ℝ) : (invShiftCrit φ₀ q).2 = q.2 := by rfl

@[simp] theorem shiftCrit_invShiftCrit (φ₀ : ℝ) (q : ℝ × ℝ) :
    shiftCrit φ₀ (invShiftCrit φ₀ q) = q := by
  ext <;> simp [shiftCrit_def, invShiftCrit_def]

@[simp] theorem invShiftCrit_shiftCrit (φ₀ : ℝ) (p : ℝ × ℝ) :
    invShiftCrit φ₀ (shiftCrit φ₀ p) = p := by
  ext <;> simp [shiftCrit_def, invShiftCrit_def]

/-- `shiftCrit φ₀` has constant identity Fréchet derivative. -/
theorem hasFDerivAt_shiftCrit (φ₀ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (shiftCrit φ₀) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  refine ((hasFDerivAt_id p).sub_const (φ₀, (0 : ℝ))).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  ext <;> simp [shiftCrit_def]

/-- Desingularized vector field pulled back to shifted coordinates `(u, v) = (φ - φ₀, ψ)`. -/
noncomputable def shiftedDesingVecField (m c k b g ε₀ S V φ₀ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  desingVecField m c k b g ε₀ S V (invShiftCrit φ₀ q)

/-- Definitional unfolding for `shiftedDesingVecField`. -/
theorem shiftedDesingVecField_def (m c k b g ε₀ S V φ₀ : ℝ) (q : ℝ × ℝ) :
    shiftedDesingVecField m c k b g ε₀ S V φ₀ q =
      desingVecField m c k b g ε₀ S V (invShiftCrit φ₀ q) := by rfl

/-- Repaired quadratic coefficient `f₁ = -H(φ*)/m` in the shifted Taylor expansion of `ψ'`. -/
noncomputable def critF1 (b k g m φStar : ℝ) : ℝ :=
  -pullbackPolyH b k g φStar / m

/-- Definitional unfolding for `critF1`. -/
theorem critF1_def (b k g m φStar : ℝ) :
    critF1 b k g m φStar = -pullbackPolyH b k g φStar / m := by rfl

/-- Expanded formula for `critF1` showing the exact `+18 b g (φ*)^2 / m` term. -/
theorem critF1_eq_expanded (b k g m φStar : ℝ) :
    critF1 b k g m φStar =
      (k * g + b * g ^ 3) / m - 3 * φStar * ((k + 3 * b * g ^ 2) / m) +
        18 * b * g / m * φStar ^ 2 - 10 * b / m * φStar ^ 3 := by
  rw [critF1_def, pullbackPolyH_def]; ring

/-- Source formula for `f₁` omitting `+18 b g (φ*)^2 / m`. -/
noncomputable def sourceCritF1 (b k g m φStar : ℝ) : ℝ :=
  (k * g + b * g ^ 3) / m - 3 * φStar * ((k + 3 * b * g ^ 2) / m) - 10 * b / m * φStar ^ 3

/-- Cubic coefficient `f₂` in the shifted Taylor expansion of `ψ'`. -/
noncomputable def critF2 (b k g m φStar : ℝ) : ℝ :=
  12 * b * g / m * φStar - (k + 3 * b * g ^ 2) / m - 10 * b / m * φStar ^ 2

/-- Quartic coefficient `f₃` in the shifted Taylor expansion of `ψ'`. -/
noncomputable def critF3 (b g m φStar : ℝ) : ℝ :=
  3 * b * g / m - 5 * b / m * φStar

/-- Cubic remainder polynomial `R(u)` in `F(φ* + u) = H(φ*) u^2 + u^3 * R(u)`. -/
def pullbackPolyRemainder (b k g φStar u : ℝ) : ℝ :=
  (10 * b * φStar ^ 2 - 12 * b * g * φStar + k + 3 * b * g ^ 2) +
    (5 * b * φStar - 3 * b * g) * u + b * u ^ 2

/-- Definitional unfolding for `pullbackPolyRemainder`. -/
theorem pullbackPolyRemainder_def (b k g φStar u : ℝ) :
    pullbackPolyRemainder b k g φStar u =
      (10 * b * φStar ^ 2 - 12 * b * g * φStar + k + 3 * b * g ^ 2) +
        (5 * b * φStar - 3 * b * g) * u + b * u ^ 2 := by rfl

/-- Continuity of the Taylor remainder polynomial `pullbackPolyRemainder b k g φStar`. -/
theorem continuous_pullbackPolyRemainder (b k g φStar : ℝ) :
    Continuous (pullbackPolyRemainder b k g φStar) := by
  unfold pullbackPolyRemainder; fun_prop

/-- Exact Taylor expansion of `pullbackPolyF` around a degenerate equilibrium `F(φ*) = G(φ*) = 0`:
`F(φ* + u) = H(φ*) u^2 + u^3 * R(u)`. -/
theorem pullbackPolyF_taylor_at_crit {b k g ε₀ S V φStar : ℝ}
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0) (hG : pullbackPolyG b k g φStar = 0)
    (u : ℝ) :
    pullbackPolyF b k g ε₀ S V (φStar + u) =
      pullbackPolyH b k g φStar * u ^ 2 + u ^ 3 * pullbackPolyRemainder b k g φStar u := by
  have hid :
      pullbackPolyF b k g ε₀ S V (φStar + u) =
        pullbackPolyF b k g ε₀ S V φStar + (φStar * pullbackPolyG b k g φStar) * u +
          pullbackPolyH b k g φStar * u ^ 2 + u ^ 3 * pullbackPolyRemainder b k g φStar u := by
    rw [pullbackPolyF_def, pullbackPolyF_def, pullbackPolyG_def, pullbackPolyH_def,
      pullbackPolyRemainder_def]
    ring
  rw [hid, hF, hG]; ring

/-- Value of `pullbackPolyH` at the `b = 0` critical gap `φ* = 2g / 3`: `H(2g/3) = k g`. -/
@[simp]
theorem pullbackPolyH_linear_crit (k g : ℝ) :
    pullbackPolyH 0 k g (2 * g / 3) = k * g := by
  rw [pullbackPolyH_def]; ring

/-- Exact polynomial identity expressing `desingVecField` in terms of `pullbackPolyF`. -/
theorem desingVecField_snd_eq_sub_pullbackPolyF (m c k b g ε₀ S V : ℝ) (hm : m ≠ 0)
    (p : ℝ × ℝ) :
    (desingVecField m c k b g ε₀ S V p).2 =
      -(c / m) * p.1 ^ 2 * p.2 - pullbackPolyF b k g ε₀ S V p.1 / m := by
  rw [desingVecField_snd, pullbackPolyF_def]; field_simp [hm]; ring

/-- Exact shifted normal form (repaired) at any critical equilibrium `F(φ*) = G(φ*) = 0`. -/
theorem shiftedDesingVecField_eq_sp1 {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0) (hG : pullbackPolyG b k g φStar = 0)
    (q : ℝ × ℝ) :
    shiftedDesingVecField m c k b g ε₀ S V φStar q =
      (q.1 ^ 2 * q.2 + 2 * φStar * q.1 * q.2 + φStar ^ 2 * q.2,
        -(c / m) * φStar ^ 2 * q.2 - 2 * c / m * φStar * q.1 * q.2 +
          critF1 b k g m φStar * q.1 ^ 2 - (c / m) * q.1 ^ 2 * q.2 +
          critF2 b k g m φStar * q.1 ^ 3 + critF3 b g m φStar * q.1 ^ 4 -
          (b / m) * q.1 ^ 5) := by
  rw [shiftedDesingVecField_def, invShiftCrit_def]
  ext
  · rw [desingVecField_fst]; ring
  · rw [desingVecField_snd_eq_sub_pullbackPolyF m c k b g ε₀ S V hm,
      show q.1 + φStar = φStar + q.1 by ring, pullbackPolyF_taylor_at_crit hF hG,
      critF1_def, critF2, critF3, pullbackPolyRemainder_def]
    field_simp [hm]; ring

/-- Exact shifted normal form at `φ₀ = 2g/3` when `b = 0` and `F(2g/3) = 0`. -/
theorem shiftedDesingVecField_linear_eq_b01 {m c k g ε₀ S V : ℝ} (hm : m ≠ 0)
    (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) (q : ℝ × ℝ) :
    shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) q =
      (q.1 ^ 2 * q.2 + 4 * g / 3 * q.1 * q.2 + 4 * g ^ 2 / 9 * q.2,
        -(c / m) * q.1 ^ 2 * q.2 - 4 * c * g / (3 * m) * q.1 * q.2 -
          4 * c * g ^ 2 / (9 * m) * q.2 - k / m * q.1 ^ 3 - k * g / m * q.1 ^ 2) := by
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  rw [shiftedDesingVecField_eq_sp1 hm hF hG]
  simp only [critF1_def, critF2, critF3, pullbackPolyH_linear_crit]
  ext <;> dsimp only <;> field_simp [hm] <;> ring

/-! ### 2. Diagonalizing coordinates, pullbacks, and quadratic center-manifold tangency -/

/-- Scaled diagonalizing coordinate map `(φ̃, ψ̃) = P⁻¹ (φ̄, ψ̄)` for the `b = 0` critical
system at `(2g/3, 0)` using `v₁ = (1, 0)^T` and `v₂ = (4g²/9, -4cg²/(9m))^T`. -/
noncomputable def linearDiagCoord (m c g : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + (m / c) * q.2, -(9 * m / (4 * c * g ^ 2)) * q.2)

/-- Definitional unfolding for `linearDiagCoord`. -/
theorem linearDiagCoord_def (m c g : ℝ) (q : ℝ × ℝ) :
    linearDiagCoord m c g q = (q.1 + (m / c) * q.2, -(9 * m / (4 * c * g ^ 2)) * q.2) := by rfl

/-- Inverse linear transformation `(φ̃, ψ̃) ↦ (φ̄, ψ̄) = (φ̃ + (4g²/9)ψ̃, -(4cg²/(9m))ψ̃)`. -/
noncomputable def linearDiagCoordInv (m c g : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.1 + (4 * g ^ 2 / 9) * r.2, -(4 * c * g ^ 2 / (9 * m)) * r.2)

/-- Definitional unfolding for `linearDiagCoordInv`. -/
theorem linearDiagCoordInv_def (m c g : ℝ) (r : ℝ × ℝ) :
    linearDiagCoordInv m c g r =
      (r.1 + (4 * g ^ 2 / 9) * r.2, -(4 * c * g ^ 2 / (9 * m)) * r.2) := by rfl

@[simp]
theorem linearDiagCoord_inv {m c g : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (r : ℝ × ℝ) :
    linearDiagCoord m c g (linearDiagCoordInv m c g r) = r := by
  rw [linearDiagCoord_def, linearDiagCoordInv_def]
  ext
  · dsimp only; field_simp [hm, hc, hg]; ring
  · dsimp only; field_simp [hm, hc, hg]

@[simp]
theorem linearDiagCoordInv_diag {m c g : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (q : ℝ × ℝ) :
    linearDiagCoordInv m c g (linearDiagCoord m c g q) = q := by
  rw [linearDiagCoord_def, linearDiagCoordInv_def]
  ext
  · dsimp only; field_simp [hm, hc, hg]; ring
  · dsimp only; field_simp [hm, hc, hg]

/-- Conjugation of `desingJacobian` at `(2g/3, 0)` (`b = 0`) to diagonal form
`diag(0, -4cg²/(9m))`. -/
theorem linearDiagCoord_jacobian {m c k g : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0)
    (r : ℝ × ℝ) :
    let q := linearDiagCoordInv m c g r
    let jv := Matrix.mulVec (desingJacobian m c k 0 g (2 * g / 3)) ![q.1, q.2]
    linearDiagCoord m c g (jv 0, jv 1) = (0, -(4 * c * g ^ 2 / (9 * m)) * r.2) := by
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  dsimp only
  rw [desingJacobian_mulVec_eq, hG, linearDiagCoord_def, linearDiagCoordInv_def]
  ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hm, hc, hg] <;> ring

/-- Linear-spring (`b = 0`) vector field pulled back into diagonalized coordinates `(φ̃, ψ̃)`. -/
noncomputable def linearDiagVecField (m c k g ε₀ S V : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  linearDiagCoord m c g
    (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (linearDiagCoordInv m c g r))

/-- Definitional unfolding for `linearDiagVecField`. -/
theorem linearDiagVecField_def (m c k g ε₀ S V : ℝ) (r : ℝ × ℝ) :
    linearDiagVecField m c k g ε₀ S V r =
      linearDiagCoord m c g
        (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (linearDiagCoordInv m c g r)) := by rfl

/-- Repaired exact formula for the diagonalized `b = 0` critical system, giving the exact
quadratic terms (`-8kg³/(9c)`, `(6kmg - 4c²g)/(3mc)`, and `(12kmg³ - 16c²g³)/(27mc)`) and
explicit cubic remainder. -/
theorem linearDiagVecField_eq_b02_repaired {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) (r : ℝ × ℝ) :
    linearDiagVecField m c k g ε₀ S V r =
      (-(k * g / c) * r.1 ^ 2 - (8 * k * g ^ 3 / (9 * c)) * r.1 * r.2 -
          (16 * k * g ^ 5 / (81 * c)) * r.2 ^ 2 -
          (k / c) * (r.1 + (4 * g ^ 2 / 9) * r.2) ^ 3,
        -(4 * c * g ^ 2 / (9 * m)) * r.2 + (9 * k / (4 * c * g)) * r.1 ^ 2 +
          ((6 * k * m * g - 4 * c ^ 2 * g) / (3 * m * c)) * r.1 * r.2 +
          ((12 * k * m * g ^ 3 - 16 * c ^ 2 * g ^ 3) / (27 * m * c)) * r.2 ^ 2 -
          (c / m) * (r.1 + (4 * g ^ 2 / 9) * r.2) ^ 2 * r.2 +
          (9 * k / (4 * c * g ^ 2)) * (r.1 + (4 * g ^ 2 / 9) * r.2) ^ 3) := by
  rw [linearDiagVecField_def, linearDiagCoord_def, linearDiagCoordInv_def,
    shiftedDesingVecField_linear_eq_b01 hm hF]
  ext <;> dsimp only <;> field_simp [hm, hc, hg] <;> ring

/-- Quadratic center-manifold approximation in diagonalized `b = 0` coordinates:
`ψ̃ = (81 k m / (16 c^2 g^3)) φ̃^2`. -/
noncomputable def linearTildeCMQuad (m c k g u : ℝ) : ℝ :=
  81 * k * m / (16 * c ^ 2 * g ^ 3) * u ^ 2

/-- Quadratic center-manifold approximation in shifted `(φ - 2g/3, ψ)` coordinates:
`ψ = -(9k / (4cg)) (φ - 2g/3)^2`. -/
noncomputable def linearCMQuad (c k g u : ℝ) : ℝ :=
  -(9 * k / (4 * c * g)) * u ^ 2

/-- Pullback of `linearTildeCMQuad` under `linearDiagCoordInv` matches `linearCMQuad` in the
`ψ`-component and differs in `φ` by `O(u^2)`. -/
theorem linearDiagCoordInv_linearTildeCMQuad {m c k g : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (u : ℝ) :
    linearDiagCoordInv m c g (u, linearTildeCMQuad m c k g u) =
      (u + 9 * k * m / (4 * c ^ 2 * g) * u ^ 2, linearCMQuad c k g u) := by
  rw [linearDiagCoordInv_def, linearTildeCMQuad, linearCMQuad]
  ext <;> dsimp only <;> field_simp [hm, hc, hg] <;> ring

/-- Exact polynomial factorization of the tangency residual
`h'(u) φ̃'(u, h(u)) - ψ̃'(u, h(u)) = u^3 * q(u)` for `linearTildeCMQuad`. -/
theorem linearTildeCM_tangency_exact {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) (u : ℝ) :
    let h := linearTildeCMQuad m c k g
    let h' := fun u : ℝ ↦ 81 * k * m / (8 * c ^ 2 * g ^ 3) * u
    let F := linearDiagVecField m c k g ε₀ S V
    let α := 81 * k * m / (16 * c ^ 2 * g ^ 3)
    let β := 9 * k * m / (4 * c ^ 2 * g)
    h' u * (F (u, h u)).1 - (F (u, h u)).2 =
      u ^ 3 * (-(2 * α * (k / c) * (1 + β * u) ^ 2 * (g + u + β * u ^ 2)) -
        (-(c / m) * α * ((4 * g / 3) * (1 + β * u) + u * (1 + β * u) ^ 2) +
          (9 * k / (4 * c * g ^ 2)) * (g * (2 * β + β ^ 2 * u) + (1 + β * u) ^ 3))) := by
  intro h h' F α β
  dsimp only [h, h', F]
  rw [linearDiagVecField_eq_b02_repaired hm hc hg hF]
  dsimp only [linearTildeCMQuad, α, β]
  field_simp [hm, hc, hg]; ring

/-- Quadratic center-manifold tangency `h'(u) φ̃'(u, h(u)) - ψ̃'(u, h(u)) = O(u^3)` for
`linearTildeCMQuad` at `u = 0`. -/
theorem linearTildeCM_tangency_isBigO {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) :
    (fun u ↦ (81 * k * m / (8 * c ^ 2 * g ^ 3) * u) *
        (linearDiagVecField m c k g ε₀ S V (u, linearTildeCMQuad m c k g u)).1 -
        (linearDiagVecField m c k g ε₀ S V (u, linearTildeCMQuad m c k g u)).2) =O[𝓝 0]
      (fun u ↦ u ^ 3) := by
  have heq : (fun u ↦ (81 * k * m / (8 * c ^ 2 * g ^ 3) * u) *
        (linearDiagVecField m c k g ε₀ S V (u, linearTildeCMQuad m c k g u)).1 -
        (linearDiagVecField m c k g ε₀ S V (u, linearTildeCMQuad m c k g u)).2) =
      fun u ↦ u ^ 3 * _ := funext (linearTildeCM_tangency_exact hm hc hg hF)
  rw [heq]
  exact isBigO_cube_mul_of_continuousAt (by fun_prop)

/-- Exact tangency residual in shifted `(φ - 2g/3, ψ)` coordinates for `linearCMQuad`. -/
theorem linearCM_tangency_exact {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) (u : ℝ) :
    let h := linearCMQuad c k g
    let h' := fun u : ℝ ↦ -(9 * k / (2 * c * g)) * u
    let F := shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3)
    h' u * (F (u, h u)).1 - (F (u, h u)).2 =
      u ^ 3 * (81 * k ^ 2 / (8 * c ^ 2 * g ^ 2) * (u + 2 * g / 3) ^ 2 -
        (9 * k / (4 * m * g) * (u + 4 * g / 3) - k / m)) := by
  intro h h' F
  dsimp only [h, h', F]
  rw [shiftedDesingVecField_linear_eq_b01 hm hF]
  dsimp only [linearCMQuad]
  field_simp [hm, hc, hg]; ring

/-- Quadratic center-manifold tangency `h'(u) φ'(u, h(u)) - ψ'(u, h(u)) = O(u^3)` for
`linearCMQuad` in `(φ - 2g/3, ψ)` coordinates. -/
theorem linearCM_tangency_isBigO {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) :
    (fun u ↦ (-(9 * k / (2 * c * g)) * u) *
        (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (u, linearCMQuad c k g u)).1 -
        (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (u, linearCMQuad c k g u)).2) =O[𝓝 0]
      (fun u ↦ u ^ 3) := by
  have heq : (fun u ↦ (-(9 * k / (2 * c * g)) * u) *
        (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (u, linearCMQuad c k g u)).1 -
        (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (u, linearCMQuad c k g u)).2) =
      fun u ↦ u ^ 3 * _ := funext (linearCM_tangency_exact hm hc hg hF)
  rw [heq]
  exact isBigO_cube_mul_of_continuousAt (by fun_prop)

/-- Exact reduced ODE expansion `φ' = -(kg/c)(φ - 2g/3)^2 + O(u^3)` on the quadratic center
manifold `linearCMQuad`. -/
theorem linearCM_reducedODE_exact {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) (u : ℝ) :
    (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3) (u, linearCMQuad c k g u)).1 +
        (k * g / c) * u ^ 2 =
      u ^ 3 * (-(9 * k / (4 * c * g)) * (u + 4 * g / 3)) := by
  rw [shiftedDesingVecField_linear_eq_b01 hm hF]
  dsimp only [linearCMQuad]
  field_simp [hm, hc, hg]; ring

/-- Asymptotic `O(u^3)` bound on the reduced `b = 0` critical ODE along `linearCMQuad`. -/
theorem linearCM_reducedODE_sub_isBigO {m c k g ε₀ S V : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hg : g ≠ 0) (hF : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) :
    (fun u ↦ (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3)
        (u, linearCMQuad c k g u)).1 + (k * g / c) * u ^ 2) =O[𝓝 0]
      (fun u ↦ u ^ 3) := by
  have heq : (fun u ↦ (shiftedDesingVecField m c k 0 g ε₀ S V (2 * g / 3)
        (u, linearCMQuad c k g u)).1 + (k * g / c) * u ^ 2) =
      fun u ↦ u ^ 3 * _ := funext (linearCM_reducedODE_exact hm hc hg hF)
  rw [heq]
  exact isBigO_cube_mul_of_continuousAt (by fun_prop)

/-- Positive-parameter discrepancy witness for the `b = 0` diagonalized pullback: at
`m = 1, c = 1, k = 2, g = 3, ε₀ = 16, S = 1, V = 1` (so `F(2) = 0`), the actual quadratic
coefficients of `linearDiagVecField` differ from the `g^5`, `6kmg^3`, and missing-`k` source
expressions. -/
theorem eq_IKYsh_b02_discrepancy_witness :
    pullbackPolyF 0 2 3 16 1 1 (2 * 3 / 3) = 0 ∧
      (-(8 * (2 : ℝ) * 3 ^ 3 / (9 * 1)) ≠ -(8 * 2 * 3 ^ 5 / (9 * 1))) ∧
      ((6 * (2 : ℝ) * 1 * 3 - 4 * 1 ^ 2 * 3) / (3 * 1 * 1) ≠
        (6 * 2 * 1 * 3 ^ 3 - 4 * 1 ^ 2 * 3) / (3 * 1 * 1)) ∧
      ((12 * (2 : ℝ) * 1 * 3 ^ 3 - 16 * 1 ^ 2 * 3 ^ 3) / (27 * 1 * 1) ≠
        (12 * (3 : ℝ) ^ 3 - 16 * 1 ^ 2 * 3 ^ 3) / (27 * 1 * 1)) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [pullbackPolyF_two_thirds_linear]; norm_num

/-- Diagonalizing coordinate map `(φ̂, ψ̂) = P⁻¹ (φ̃, ψ̃)` for a general critical equilibrium
`(φ*, 0)` using `v₁ = (1, 0)^T` and `v₂ = (1, -c/m)^T`. -/
noncomputable def critDiagCoord (m c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + (m / c) * q.2, -(m / c) * q.2)

/-- Definitional unfolding for `critDiagCoord`. -/
theorem critDiagCoord_def (m c : ℝ) (q : ℝ × ℝ) :
    critDiagCoord m c q = (q.1 + (m / c) * q.2, -(m / c) * q.2) := by rfl

/-- Inverse transformation `(φ̂, ψ̂) ↦ (φ̃, ψ̃) = (φ̂ + ψ̂, -(c/m) ψ̂)`. -/
noncomputable def critDiagCoordInv (m c : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.1 + r.2, -(c / m) * r.2)

/-- Definitional unfolding for `critDiagCoordInv`. -/
theorem critDiagCoordInv_def (m c : ℝ) (r : ℝ × ℝ) :
    critDiagCoordInv m c r = (r.1 + r.2, -(c / m) * r.2) := by rfl

@[simp]
theorem critDiagCoord_inv {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (r : ℝ × ℝ) :
    critDiagCoord m c (critDiagCoordInv m c r) = r := by
  rw [critDiagCoord_def, critDiagCoordInv_def]
  ext
  · dsimp only; field_simp [hm, hc]; ring
  · dsimp only; field_simp [hm, hc]

@[simp]
theorem critDiagCoordInv_diag {m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (q : ℝ × ℝ) :
    critDiagCoordInv m c (critDiagCoord m c q) = q := by
  rw [critDiagCoord_def, critDiagCoordInv_def]
  ext
  · dsimp only; field_simp [hm, hc]; ring
  · dsimp only; field_simp [hm, hc]

/-- Conjugation of `desingJacobian` at a critical root `G(φ*) = 0` to diagonal form
`diag(0, -c(φ*)²/m)`. -/
theorem critDiagCoord_jacobian {m c k b g φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hG : pullbackPolyG b k g φStar = 0) (r : ℝ × ℝ) :
    let q := critDiagCoordInv m c r
    let jv := Matrix.mulVec (desingJacobian m c k b g φStar) ![q.1, q.2]
    critDiagCoord m c (jv 0, jv 1) = (0, -(c * φStar ^ 2 / m) * r.2) := by
  dsimp only
  rw [desingJacobian_mulVec_eq, hG, critDiagCoord_def, critDiagCoordInv_def]
  ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hm, hc] <;> ring

/-- General (`b ∈ ℝ`) critical vector field pulled back into diagonalized coordinates
`(φ̂, ψ̂)`. -/
noncomputable def critDiagVecField (m c k b g ε₀ S V φStar : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  critDiagCoord m c
    (shiftedDesingVecField m c k b g ε₀ S V φStar (critDiagCoordInv m c r))

/-- Definitional unfolding for `critDiagVecField`. -/
theorem critDiagVecField_def (m c k b g ε₀ S V φStar : ℝ) (r : ℝ × ℝ) :
    critDiagVecField m c k b g ε₀ S V φStar r =
      critDiagCoord m c
        (shiftedDesingVecField m c k b g ε₀ S V φStar (critDiagCoordInv m c r)) := by rfl

/-- Exact polynomial formula for `critDiagVecField` at any critical root `F(φ*) = G(φ*) = 0`,
showing zero linear term in `φ̂'` and linear term `-m⁻¹ c (φ*)² ψ̂` in `ψ̂'`. -/
theorem critDiagVecField_eq_exact {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hF : pullbackPolyF b k g ε₀ S V φStar = 0) (hG : pullbackPolyG b k g φStar = 0)
    (r : ℝ × ℝ) :
    let s := r.1 + r.2
    let H := pullbackPolyH b k g φStar
    let R := pullbackPolyRemainder b k g φStar s
    critDiagVecField m c k b g ε₀ S V φStar r =
      (-(H / c) * s ^ 2 - (1 / c) * s ^ 3 * R,
        -(c / m) * φStar ^ 2 * r.2 - (2 * c * φStar / m) * s * r.2 -
          (c / m) * s ^ 2 * r.2 + (H / c) * s ^ 2 + (1 / c) * s ^ 3 * R) := by
  intro s H R
  rw [critDiagVecField_def, critDiagCoord_def, shiftedDesingVecField_def, invShiftCrit_def,
    critDiagCoordInv_def]
  ext
  · dsimp only
    rw [desingVecField_fst, desingVecField_snd_eq_sub_pullbackPolyF m c k b g ε₀ S V hm]
    dsimp only
    rw [show r.1 + r.2 + φStar = φStar + s by dsimp only [s]; ring,
      pullbackPolyF_taylor_at_crit hF hG s]
    dsimp only [H, R]
    field_simp [hm, hc]; ring
  · dsimp only
    rw [desingVecField_snd_eq_sub_pullbackPolyF m c k b g ε₀ S V hm]
    dsimp only
    rw [show r.1 + r.2 + φStar = φStar + s by dsimp only [s]; ring,
      pullbackPolyF_taylor_at_crit hF hG s]
    dsimp only [H, R]
    field_simp [hm, hc]; ring

/-- Repaired quadratic normal form separating the linear/quadratic terms from the
cubic-and-higher remainder `O(3)`. -/
theorem critDiagVecField_eq_sp2_repaired {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0)
    (hc : c ≠ 0) (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0) (r : ℝ × ℝ) :
    let H := pullbackPolyH b k g φStar
    let s := r.1 + r.2
    let R := pullbackPolyRemainder b k g φStar s
    critDiagVecField m c k b g ε₀ S V φStar r =
      (-(H / c) * r.1 ^ 2 - (2 * H / c) * r.1 * r.2 - (H / c) * r.2 ^ 2 -
          (1 / c) * s ^ 3 * R,
        -(c / m) * φStar ^ 2 * r.2 + (H / c) * r.1 ^ 2 +
          (2 * H / c - 2 * c * φStar / m) * r.1 * r.2 +
          (H / c - 2 * c * φStar / m) * r.2 ^ 2 -
          (c / m) * s ^ 2 * r.2 + (1 / c) * s ^ 3 * R) := by
  intro H s R
  rw [critDiagVecField_eq_exact hm hc hF hG]
  dsimp only [H, s, R]
  ext <;> dsimp only <;> ring

/-- Quadratic center-manifold approximation in diagonalized `(φ̂, ψ̂)` coordinates:
`ψ̂ = (m H(φ*) / (c² (φ*)²)) φ̂²`. -/
noncomputable def critHatCMQuad (m c b k g φStar u : ℝ) : ℝ :=
  m * pullbackPolyH b k g φStar / (c ^ 2 * φStar ^ 2) * u ^ 2

/-- Repaired quadratic center-manifold approximation in shifted `(φ - φ*, ψ)` coordinates:
`ψ = -(H(φ*) / (c (φ*)²)) (φ - φ*)²`. -/
noncomputable def critCMQuad (c b k g φStar u : ℝ) : ℝ :=
  -(pullbackPolyH b k g φStar / (c * φStar ^ 2)) * u ^ 2

/-- At `b = 0` and `φ* = 2g/3`, `critCMQuad` coincides identically with `linearCMQuad`. -/
theorem critCMQuad_linear_eq {c k g : ℝ} (hg : g ≠ 0) (u : ℝ) :
    critCMQuad c 0 k g (2 * g / 3) u = linearCMQuad c k g u := by
  rw [critCMQuad, linearCMQuad, pullbackPolyH_linear_crit]
  field_simp [hg]; ring

/-- Pullback of `critHatCMQuad` under `critDiagCoordInv` matches `critCMQuad` in the `ψ`
coordinate. -/
theorem critDiagCoordInv_critHatCMQuad {m c b k g φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (u : ℝ) :
    critDiagCoordInv m c (u, critHatCMQuad m c b k g φStar u) =
      (u + critHatCMQuad m c b k g φStar u, critCMQuad c b k g φStar u) := by
  rw [critDiagCoordInv_def, critHatCMQuad, critCMQuad]
  ext
  · rfl
  · dsimp only; field_simp [hm, hc]

/-- Exact polynomial factorization of the tangency residual for `critHatCMQuad` in diagonalized
`(φ̂, ψ̂)` coordinates. -/
theorem critHatCM_tangency_exact {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hφ : φStar ≠ 0) (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0) (u : ℝ) :
    let H := pullbackPolyH b k g φStar
    let α := m * H / (c ^ 2 * φStar ^ 2)
    let h := critHatCMQuad m c b k g φStar
    let h' := fun u : ℝ ↦ 2 * α * u
    let F := critDiagVecField m c k b g ε₀ S V φStar
    let R := pullbackPolyRemainder b k g φStar (u * (1 + α * u))
    h' u * (F (u, h u)).1 - (F (u, h u)).2 =
      u ^ 3 * (2 * α * (-(H / c) * (1 + α * u) ^ 2 - (1 / c) * u * (1 + α * u) ^ 3 * R) -
        (-(c / m) * α * (2 * φStar * (1 + α * u) + u * (1 + α * u) ^ 2) +
          (H / c) * (2 * α + α ^ 2 * u) + (1 / c) * (1 + α * u) ^ 3 * R)) := by
  intro H α h h' F R
  dsimp only [h, h', F]
  rw [critDiagVecField_eq_exact hm hc hF hG]
  dsimp only [critHatCMQuad]
  have hs : u + m * pullbackPolyH b k g φStar / (c ^ 2 * φStar ^ 2) * u ^ 2 =
      u * (1 + α * u) := by dsimp only [α, H]; ring
  rw [hs]
  dsimp only [H, α, R]
  field_simp [hm, hc, hφ]; ring

/-- Quadratic center-manifold tangency `h'(u) φ̂'(u, h(u)) - ψ̂'(u, h(u)) = O(u^3)` for
`critHatCMQuad`. -/
theorem critHatCM_tangency_isBigO {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hφ : φStar ≠ 0) (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0) :
    (fun u ↦ (2 * (m * pullbackPolyH b k g φStar / (c ^ 2 * φStar ^ 2)) * u) *
        (critDiagVecField m c k b g ε₀ S V φStar (u, critHatCMQuad m c b k g φStar u)).1 -
        (critDiagVecField m c k b g ε₀ S V φStar (u, critHatCMQuad m c b k g φStar u)).2) =O[𝓝 0]
      (fun u ↦ u ^ 3) := by
  have heq : (fun u ↦ (2 * (m * pullbackPolyH b k g φStar / (c ^ 2 * φStar ^ 2)) * u) *
        (critDiagVecField m c k b g ε₀ S V φStar (u, critHatCMQuad m c b k g φStar u)).1 -
        (critDiagVecField m c k b g ε₀ S V φStar (u, critHatCMQuad m c b k g φStar u)).2) =
      fun u ↦ u ^ 3 * _ := funext (critHatCM_tangency_exact hm hc hφ hF hG)
  rw [heq]
  exact isBigO_cube_mul_of_continuousAt (by simp only [pullbackPolyRemainder_def]; fun_prop)

/-- Exact tangency residual in shifted `(φ - φ*, ψ)` coordinates for `critCMQuad`. -/
theorem critCM_tangency_exact {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hφ : φStar ≠ 0) (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0) (u : ℝ) :
    let H := pullbackPolyH b k g φStar
    let h := critCMQuad c b k g φStar
    let h' := fun u : ℝ ↦ -(2 * H / (c * φStar ^ 2)) * u
    let F := shiftedDesingVecField m c k b g ε₀ S V φStar
    let R := pullbackPolyRemainder b k g φStar u
    h' u * (F (u, h u)).1 - (F (u, h u)).2 =
      u ^ 3 * (2 * H ^ 2 / (c ^ 2 * φStar ^ 4) * (φStar + u) ^ 2 -
        H / (m * φStar ^ 2) * (2 * φStar + u) + R / m) := by
  intro H h h' F R
  dsimp only [h, h', F]
  rw [shiftedDesingVecField_def, invShiftCrit_def]
  dsimp only
  rw [desingVecField_fst, desingVecField_snd_eq_sub_pullbackPolyF m c k b g ε₀ S V hm]
  dsimp only [critCMQuad]
  rw [show u + φStar = φStar + u by ring, pullbackPolyF_taylor_at_crit hF hG u]
  dsimp only [H, R]
  field_simp [hm, hc, hφ]; ring

/-- Quadratic center-manifold tangency `h'(u) φ'(u, h(u)) - ψ'(u, h(u)) = O(u^3)` for
`critCMQuad` in shifted `(φ - φ*, ψ)` coordinates. -/
theorem critCM_tangency_isBigO {m c k b g ε₀ S V φStar : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hφ : φStar ≠ 0) (hF : pullbackPolyF b k g ε₀ S V φStar = 0)
    (hG : pullbackPolyG b k g φStar = 0) :
    (fun u ↦ (-(2 * pullbackPolyH b k g φStar / (c * φStar ^ 2)) * u) *
        (shiftedDesingVecField m c k b g ε₀ S V φStar (u, critCMQuad c b k g φStar u)).1 -
        (shiftedDesingVecField m c k b g ε₀ S V φStar (u, critCMQuad c b k g φStar u)).2) =O[𝓝 0]
      (fun u ↦ u ^ 3) := by
  have heq : (fun u ↦ (-(2 * pullbackPolyH b k g φStar / (c * φStar ^ 2)) * u) *
        (shiftedDesingVecField m c k b g ε₀ S V φStar (u, critCMQuad c b k g φStar u)).1 -
        (shiftedDesingVecField m c k b g ε₀ S V φStar (u, critCMQuad c b k g φStar u)).2) =
      fun u ↦ u ^ 3 * _ := funext (critCM_tangency_exact hm hc hφ hF hG)
  rw [heq]
  exact isBigO_cube_mul_of_continuousAt (by simp only [pullbackPolyRemainder_def]; fun_prop)

/-- Exact reduced ODE expansion `φ' = -(H(φ*)/c)(φ - φ*)^2 + O(u^3)` along `critCMQuad`. -/
theorem critCM_reducedODE_exact {m c k b g ε₀ S V φStar : ℝ} (hc : c ≠ 0) (hφ : φStar ≠ 0)
    (u : ℝ) :
    (shiftedDesingVecField m c k b g ε₀ S V φStar (u, critCMQuad c b k g φStar u)).1 +
        (pullbackPolyH b k g φStar / c) * u ^ 2 =
      u ^ 3 * (-(pullbackPolyH b k g φStar / (c * φStar ^ 2)) * (u + 2 * φStar)) := by
  rw [shiftedDesingVecField_def, invShiftCrit_def]
  dsimp only
  rw [desingVecField_fst]
  dsimp only [critCMQuad]
  field_simp [hc, hφ]; ring

/-- Asymptotic `O(u^3)` bound on the reduced critical ODE along `critCMQuad`. -/
theorem critCM_reducedODE_sub_isBigO {m c k b g ε₀ S V φStar : ℝ} (hc : c ≠ 0)
    (hφ : φStar ≠ 0) :
    (fun u ↦ (shiftedDesingVecField m c k b g ε₀ S V φStar
        (u, critCMQuad c b k g φStar u)).1 + (pullbackPolyH b k g φStar / c) * u ^ 2) =O[𝓝 0]
      (fun u ↦ u ^ 3) := by
  have heq : (fun u ↦ (shiftedDesingVecField m c k b g ε₀ S V φStar
        (u, critCMQuad c b k g φStar u)).1 + (pullbackPolyH b k g φStar / c) * u ^ 2) =
      fun u ↦ u ^ 3 * _ := funext (critCM_reducedODE_exact hc hφ)
  rw [heq]
  exact isBigO_cube_mul_of_continuousAt (by fun_prop)

/-- Positive-parameter witness (`m = 1, c = 1, b = 1, k = 9/4, g = 3, ε₀ = 243/8, S = 1, V = 1`,
`φ* = 3/2`) satisfying `F(φ*) = 0`, `G(φ*) = 0`, `hardCriticalPhi 1 (9/4) 3 = 3/2`, and
`H(φ*) > 0`, where `sourceCritF1` differs from `critF1`. -/
theorem sourceCritF1_ne_repaired_witness :
    let φStar : ℝ := 3 / 2
    pullbackPolyF 1 (9 / 4) 3 (243 / 8) 1 1 φStar = 0 ∧
      pullbackPolyG 1 (9 / 4) 3 φStar = 0 ∧
      hardCriticalPhi 1 (9 / 4) 3 = φStar ∧
      0 < pullbackPolyH 1 (9 / 4) 3 φStar ∧
      sourceCritF1 1 (9 / 4) 3 1 φStar ≠ critF1 1 (9 / 4) 3 1 φStar := by
  have hF : pullbackPolyF 1 (9 / 4) 3 (243 / 8) 1 1 (3 / 2) = 0 := by
    rw [pullbackPolyF_def]; norm_num
  have hG : pullbackPolyG 1 (9 / 4) 3 (3 / 2) = 0 := by
    rw [pullbackPolyG_def]; norm_num
  have hcrit : hardCriticalPhi 1 (9 / 4) 3 = 3 / 2 :=
    (hardCriticalPhi_eq_of_mem_Ioo one_pos (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ hG).symm
  have hH : 0 < pullbackPolyH 1 (9 / 4) 3 (3 / 2) := by
    rw [pullbackPolyH_def]; norm_num
  have hne : sourceCritF1 1 (9 / 4) 3 1 (3 / 2) ≠ critF1 1 (9 / 4) 3 1 (3 / 2) := by
    rw [sourceCritF1, critF1_eq_expanded]; norm_num
  exact ⟨hF, hG, hcrit, hH, hne⟩

private lemma not_isBigO_cube_of_sq_add_cube_mul {a : ℝ} {q : ℝ → ℝ} (ha : a ≠ 0)
    (hq : ContinuousAt q 0) :
    ¬ ((fun u ↦ a * u ^ 2 + u ^ 3 * q u) =O[𝓝 0] (fun u ↦ u ^ 3)) := by
  intro hbig
  have hsq : (fun u ↦ a * u ^ 2) =O[𝓝 0] (fun u ↦ u ^ 3) := by
    have hsub := hbig.sub (isBigO_cube_mul_of_continuousAt hq)
    simpa only [add_sub_cancel_right] using hsub
  obtain ⟨C, hC⟩ := hsq.bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hδ_prop⟩ := hC
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  let u : ℝ := min (δ / 2) (|a| / (2 * M))
  have hu_pos : 0 < u := lt_min (half_pos hδ) (div_pos (abs_pos.mpr ha) (by positivity))
  have hu_dist : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hle := hδ_prop hu_dist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos),
    abs_of_pos (pow_pos hu_pos 3)] at hle
  have hCu : C * u ^ 3 ≤ M * u ^ 3 := by
    have hCM : C ≤ M := (le_max_left C 0).trans (by dsimp only [M]; linarith)
    exact mul_le_mul_of_nonneg_right hCM (pow_pos hu_pos 3).le
  have hu_le : u ≤ |a| / (2 * M) := min_le_right _ _
  have hMu : M * u ≤ |a| / 2 := by
    calc M * u ≤ M * (|a| / (2 * M)) := mul_le_mul_of_nonneg_left hu_le hM.le
      _ = |a| / 2 := by field_simp [hM.ne']
  have hlt : M * u ^ 3 < |a| * u ^ 2 := by
    rw [show M * u ^ 3 = (M * u) * u ^ 2 by ring]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hMu (half_lt_self (abs_pos.mpr ha)))
      (sq_pos_of_pos hu_pos)
  linarith

/-- Positive-parameter discrepancy witness showing that the `1/2` factor in the source
center-manifold approximation leaves an exact `u^2` residual `+(H(φ*) / (2m)) u^2` (breaking
`O(u^3)` tangency) and causes the reduced ODE along `critCMQuad` to violate the source's `1/2`
factor up to `O(u^3)`, whereas `critCMQuad` cancels the `u^2` term identically. -/
theorem eq_IKYsh_sp4_sp5_discrepancy_witness :
    let φStar : ℝ := 3 / 2
    let H := pullbackPolyH 1 (9 / 4) 3 φStar
    let hSrc := fun u : ℝ ↦ -(H / (2 * 6 * φStar ^ 2)) * u ^ 2
    let F := shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 φStar
    0 < H ∧
      (∀ u : ℝ,
        (-(H / (6 * φStar ^ 2)) * u) * (F (u, hSrc u)).1 - (F (u, hSrc u)).2 =
          H / 2 * u ^ 2 + u ^ 3 * (H ^ 2 / (2 * 6 ^ 2 * φStar ^ 4) * (φStar + u) ^ 2 -
            H / (2 * φStar ^ 2) * (2 * φStar + u) +
            pullbackPolyRemainder 1 (9 / 4) 3 φStar u)) ∧
      ¬ ((fun u ↦ (-(H / (6 * φStar ^ 2)) * u) * (F (u, hSrc u)).1 - (F (u, hSrc u)).2)
          =O[𝓝 0] (fun u ↦ u ^ 3)) ∧
      ¬ ((fun u ↦ (F (u, critCMQuad 6 1 (9 / 4) 3 φStar u)).1 + H / (2 * 6) * u ^ 2)
          =O[𝓝 0] (fun u ↦ u ^ 3)) ∧
      (∀ u : ℝ, u ≠ 0 →
        (F (u, hSrc u)).1 ≠ -(H / 6) * u ^ 2 +
          u ^ 3 * (-(H / (2 * 6 * φStar ^ 2)) * (u + 2 * φStar))) := by
  have hF := sourceCritF1_ne_repaired_witness.1
  have hG := sourceCritF1_ne_repaired_witness.2.1
  have hHpos : 0 < pullbackPolyH 1 (9 / 4) 3 (3 / 2) := sourceCritF1_ne_repaired_witness.2.2.2.1
  have hφ_ne : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have htan_eq : ∀ u : ℝ,
      (-(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (6 * (3 / 2) ^ 2)) * u) *
          (shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 (3 / 2)
            (u, -(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6 * (3 / 2) ^ 2)) * u ^ 2)).1 -
          (shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 (3 / 2)
            (u, -(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6 * (3 / 2) ^ 2)) * u ^ 2)).2 =
        pullbackPolyH 1 (9 / 4) 3 (3 / 2) / 2 * u ^ 2 +
          u ^ 3 * (pullbackPolyH 1 (9 / 4) 3 (3 / 2) ^ 2 / (2 * 6 ^ 2 * (3 / 2) ^ 4) *
            ((3 / 2) + u) ^ 2 -
            pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * (3 / 2) ^ 2) * (2 * (3 / 2) + u) +
            pullbackPolyRemainder 1 (9 / 4) 3 (3 / 2) u) := by
    intro u
    rw [shiftedDesingVecField_def, invShiftCrit_def]
    dsimp only
    rw [desingVecField_fst, desingVecField_snd_eq_sub_pullbackPolyF 1 6 (9 / 4) 1 3 (243 / 8) 1 1
      one_ne_zero]
    dsimp only
    rw [show u + (3 / 2 : ℝ) = 3 / 2 + u by ring, pullbackPolyF_taylor_at_crit hF hG u]
    field_simp [hφ_ne]; ring
  refine ⟨hHpos, htan_eq, ?_, ?_, fun u hu heq ↦ ?_⟩
  · rw [show (fun u : ℝ ↦ (-(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (6 * (3 / 2) ^ 2)) * u) *
        (shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 (3 / 2)
          (u, -(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6 * (3 / 2) ^ 2)) * u ^ 2)).1 -
        (shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 (3 / 2)
          (u, -(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6 * (3 / 2) ^ 2)) * u ^ 2)).2) =
      fun u ↦ pullbackPolyH 1 (9 / 4) 3 (3 / 2) / 2 * u ^ 2 + _ from funext htan_eq]
    refine not_isBigO_cube_of_sq_add_cube_mul (by linarith) ?_
    simp only [pullbackPolyRemainder_def]; fun_prop
  · have hred : (fun u : ℝ ↦ (shiftedDesingVecField 1 6 (9 / 4) 1 3 (243 / 8) 1 1 (3 / 2)
          (u, critCMQuad 6 1 (9 / 4) 3 (3 / 2) u)).1 +
        pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6) * u ^ 2) =
        fun u ↦ -(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6)) * u ^ 2 +
          u ^ 3 * (-(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (6 * (3 / 2) ^ 2) *
            (u + 2 * (3 / 2)))) := by
      funext u
      have hex := critCM_reducedODE_exact (m := 1) (c := 6) (k := 9 / 4) (b := 1) (g := 3)
        (ε₀ := 243 / 8) (S := 1) (V := 1) (φStar := 3 / 2) (by norm_num) hφ_ne u
      linarith
    rw [hred]
    exact not_isBigO_cube_of_sq_add_cube_mul (by linarith) (by fun_prop)
  · rw [shiftedDesingVecField_eq_sp1 one_ne_zero hF hG] at heq
    dsimp only at heq
    have h1 : ((3 / 2 : ℝ) + u) ^ 2 * (-(pullbackPolyH 1 (9 / 4) 3 (3 / 2) /
        (2 * 6 * (3 / 2) ^ 2)) * u ^ 2) =
        -(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6)) * u ^ 2 +
        u ^ 3 * (-(pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6 * (3 / 2) ^ 2)) *
          (u + 2 * (3 / 2))) := by ring
    have h0 : pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6) * u ^ 2 = 0 := by linarith
    have hpos : 0 < pullbackPolyH 1 (9 / 4) 3 (3 / 2) / (2 * 6) * u ^ 2 := by
      positivity [sq_pos_of_ne_zero hu]
    linarith

attribute [nolint defsWithUnderscore] shiftCrit invShiftCrit shiftedDesingVecField
attribute [nolint defsWithUnderscore] critF1 sourceCritF1 critF2 critF3 pullbackPolyRemainder
attribute [nolint defsWithUnderscore] linearDiagCoord linearDiagCoordInv linearDiagVecField
attribute [nolint defsWithUnderscore] linearTildeCMQuad linearCMQuad critDiagCoord critDiagCoordInv
attribute [nolint defsWithUnderscore] critDiagVecField critHatCMQuad critCMQuad

end Papers.arxiv_2606_06796

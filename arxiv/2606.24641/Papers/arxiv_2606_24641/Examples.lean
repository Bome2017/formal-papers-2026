module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2606_24641.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_24641.MainTheorem

/-!
# Worked Examples for SMART-MPC

This module formalizes the two worked examples of `arXiv:2606.24641` under standard Lean axioms:

1. **Underactuated two-link robotic arm (PenduBot) with DC motor** (Section 2.1, numerical
   benchmark from Table 1, reduced-order model in Section 5.1): defines the mechanical mass,
   Coriolis, damping, and gravity terms, proves strict positivity of `det M(q)` and positive
   definiteness `M(q).PosDef` for all joint configurations, assembles the state-space plant
   `(f^c, g^c)`, and verifies `FastSubsystemAssumption`.
2. **Nonlinear scalar toy example** (Section 3.3): constructs the exact global nonlinear ODE flow
   via `ODE.nonautFlowGlobal`, proves `IsPlantFlow`, verifies `PlantSlowness`,
   `FastSubsystemAssumption`, `MPCOptimizerAssumption`, and `ReducedStabilityAssumption`,
   computes the exact feasible set `[-T δ_m u_max, T δ_m u_max]` and maximal level
   `gammaMax = 10 (T δ_m u_max)^2`, establishes the composite Lyapunov formula, proves
   boundary tangency on the equilibrium manifolds, and jointly instantiates `th_main` to prove
   recursive feasibility and exponential stability of the nonlinear closed-loop system.

## Main declarations

- `Papers.arxiv_2606_24641.PenduBot`, `Papers.arxiv_2606_24641.PenduBot.benchmark`
- `Papers.arxiv_2606_24641.penduBotMassMatrix`,
  `Papers.arxiv_2606_24641.penduBotMassMatrix_det_pos`,
  `Papers.arxiv_2606_24641.penduBotMassMatrix_posDef`
- `Papers.arxiv_2606_24641.penduBotPlant`, `Papers.arxiv_2606_24641.penduBotXiEq`,
  `Papers.arxiv_2606_24641.penduBotFastAssumption`
- `Papers.arxiv_2606_24641.toyPlant`, `Papers.arxiv_2606_24641.toyPlant_isPlantFlow`,
  `Papers.arxiv_2606_24641.toyPlantSlowness`, `Papers.arxiv_2606_24641.toyPlantFast`
- `Papers.arxiv_2606_24641.toyMPC`, `Papers.arxiv_2606_24641.toyMPC_feasSet`,
  `Papers.arxiv_2606_24641.toyMPCAssump`, `Papers.arxiv_2606_24641.toyReduced`
- `Papers.arxiv_2606_24641.toyExample_gammaMax`,
  `Papers.arxiv_2606_24641.toyExample_compositeLyap_eq`,
  `Papers.arxiv_2606_24641.toyExample_boundary_tangency`,
  `Papers.arxiv_2606_24641.toyExample_th_main`,
  `Papers.arxiv_2606_24641.toyExample_paper_benchmark`
-/

public section

open Filter Matrix Metric PaperLib Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_24641

/-! ### Private Scalar Helpers -/

private theorem hasFDerivAt_const_mul_sq (c x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ c * t ^ 2) (innerSL ℝ (2 * c * x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x :=
    ((hasDerivAt_pow 2 x).const_mul c).congr_deriv (by ring)
  convert hd.hasFDerivAt using 1
  ext
  simp [mul_comm]

private theorem abs_sub_const_mul_le {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    |u - a * v| ≤ |u| + a * |v| := by
  simpa [abs_mul, abs_of_pos ha] using abs_sub u (a * v)

private theorem abs_add_const_mul_le {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    |u + a * v| ≤ |u| + a * |v| := by
  simpa [abs_mul, abs_of_pos ha] using abs_add_le u (a * v)

/-! ### 1. Underactuated Robotic Arm (PenduBot) with DC Motor -/

section PenduBotExample

/-- Physical mechanical and electrical parameters of the two-link underactuated PenduBot driven
by an armature-controlled DC motor at the first joint. -/
structure PenduBot where
  /-- Mass `m₁` of link 1. -/
  m₁ : ℝ
  /-- Mass `m₂` of link 2. -/
  m₂ : ℝ
  /-- Length `l₁` of link 1. -/
  l₁ : ℝ
  /-- Length `l₂` of link 2. -/
  l₂ : ℝ
  /-- Center-of-mass distance `l_{c,1}` of link 1. -/
  l_c1 : ℝ
  /-- Center-of-mass distance `l_{c,2}` of link 2. -/
  l_c2 : ℝ
  /-- Moment of inertia `J₁` of link 1. -/
  J₁ : ℝ
  /-- Moment of inertia `J₂` of link 2. -/
  J₂ : ℝ
  /-- Viscous damping `b₁` at joint 1. -/
  b₁ : ℝ
  /-- Viscous damping `b₂` at joint 2. -/
  b₂ : ℝ
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Armature resistance `R`. -/
  R : ℝ
  /-- Back-EMF constant `K_e`. -/
  K_e : ℝ
  /-- Motor torque constant `K_t`. -/
  K_t : ℝ
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
  l₁_pos : 0 < l₁
  l₂_pos : 0 < l₂
  l_c1_pos : 0 < l_c1
  l_c2_pos : 0 < l_c2
  J₁_pos : 0 < J₁
  J₂_pos : 0 < J₂
  b₁_nonneg : 0 ≤ b₁
  b₂_nonneg : 0 ≤ b₂
  g_pos : 0 < g
  R_pos : 0 < R
  K_e_pos : 0 < K_e
  K_t_pos : 0 < K_t

/-- First lumped inertial parameter `J₁ + J₂ + m₁ l_c1² + m₂ (l₁² + l_c2²)`. -/
@[expose] def PenduBot.p₁ (p : PenduBot) : ℝ :=
  p.J₁ + p.J₂ + p.m₁ * p.l_c1 ^ 2 + p.m₂ * (p.l₁ ^ 2 + p.l_c2 ^ 2)

/-- Second lumped inertial parameter `m₂ l₁ l_c2`. -/
@[expose] def PenduBot.p₂ (p : PenduBot) : ℝ := p.m₂ * p.l₁ * p.l_c2

/-- Third lumped inertial parameter `J₂ + m₂ l_c2²`. -/
@[expose] def PenduBot.p₃ (p : PenduBot) : ℝ := p.J₂ + p.m₂ * p.l_c2 ^ 2

/-- Fourth lumped gravitational parameter `m₁ g l_c1 + m₂ g l₁`. -/
@[expose] def PenduBot.p₄ (p : PenduBot) : ℝ := p.m₁ * p.g * p.l_c1 + p.m₂ * p.g * p.l₁

/-- Fifth lumped gravitational parameter `m₂ g l_c2`. -/
@[expose] def PenduBot.p₅ (p : PenduBot) : ℝ := p.m₂ * p.g * p.l_c2

/-- Definitional equality for `PenduBot.p₁`. -/
theorem PenduBot.p₁_def (p : PenduBot) :
    p.p₁ = p.J₁ + p.J₂ + p.m₁ * p.l_c1 ^ 2 + p.m₂ * (p.l₁ ^ 2 + p.l_c2 ^ 2) := rfl

/-- Definitional equality for `PenduBot.p₂`. -/
theorem PenduBot.p₂_def (p : PenduBot) : p.p₂ = p.m₂ * p.l₁ * p.l_c2 := rfl

/-- Definitional equality for `PenduBot.p₃`. -/
theorem PenduBot.p₃_def (p : PenduBot) : p.p₃ = p.J₂ + p.m₂ * p.l_c2 ^ 2 := rfl

/-- Definitional equality for `PenduBot.p₄`. -/
theorem PenduBot.p₄_def (p : PenduBot) : p.p₄ = p.m₁ * p.g * p.l_c1 + p.m₂ * p.g * p.l₁ := rfl

/-- Definitional equality for `PenduBot.p₅`. -/
theorem PenduBot.p₅_def (p : PenduBot) : p.p₅ = p.m₂ * p.g * p.l_c2 := rfl

/-- Strict positivity of the lumped inertial parameter `p₃`. -/
theorem PenduBot.p₃_pos (p : PenduBot) : 0 < p.p₃ :=
  add_pos p.J₂_pos (mul_pos p.m₂_pos (sq_pos_of_pos p.l_c2_pos))

/-- Identical-link numerical parameter benchmark for the PenduBot system. -/
noncomputable def PenduBot.benchmark : PenduBot :=
  { m₁ := 1, m₂ := 1, l₁ := 1, l₂ := 1, l_c1 := 1 / 2, l_c2 := 1 / 2,
    J₁ := 83 / 1000, J₂ := 83 / 1000, b₁ := 2, b₂ := 2, g := 981 / 100,
    R := 3 / 5, K_e := 2 / 5, K_t := 2 / 5,
    m₁_pos := by norm_num, m₂_pos := by norm_num, l₁_pos := by norm_num,
    l₂_pos := by norm_num, l_c1_pos := by norm_num, l_c2_pos := by norm_num,
    J₁_pos := by norm_num, J₂_pos := by norm_num, b₁_nonneg := by norm_num,
    b₂_nonneg := by norm_num, g_pos := by norm_num, R_pos := by norm_num,
    K_e_pos := by norm_num, K_t_pos := by norm_num }

/-- Configuration-dependent mass matrix `M(q)` of the two-link PenduBot. -/
@[expose] noncomputable def penduBotMassMatrix (p : PenduBot) (q : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.p₁ + 2 * p.p₂ * Real.cos (q 1), p.p₃ + p.p₂ * Real.cos (q 1);
     p.p₃ + p.p₂ * Real.cos (q 1), p.p₃]

/-- Definitional equality for `penduBotMassMatrix`. -/
theorem penduBotMassMatrix_def (p : PenduBot) (q : Fin 2 → ℝ) :
    penduBotMassMatrix p q =
      !![p.p₁ + 2 * p.p₂ * Real.cos (q 1), p.p₃ + p.p₂ * Real.cos (q 1);
         p.p₃ + p.p₂ * Real.cos (q 1), p.p₃] := rfl

/-- Gravitational torque vector `G(q)` of the two-link PenduBot. -/
@[expose] noncomputable def penduBotGravity (p : PenduBot) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.p₄ * Real.sin (q 0) + p.p₅ * Real.sin (q 0 + q 1), p.p₅ * Real.sin (q 0 + q 1)]

/-- Definitional equality for `penduBotGravity`. -/
theorem penduBotGravity_def (p : PenduBot) (q : Fin 2 → ℝ) :
    penduBotGravity p q =
      ![p.p₄ * Real.sin (q 0) + p.p₅ * Real.sin (q 0 + q 1), p.p₅ * Real.sin (q 0 + q 1)] := rfl

/-- Coriolis and centrifugal torque vector `C(q, dq) dq` of the two-link PenduBot. -/
@[expose] noncomputable def penduBotCoriolis (p : PenduBot) (q dq : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-p.p₂ * Real.sin (q 1) * dq 1 * (2 * dq 0 + dq 1), p.p₂ * Real.sin (q 1) * dq 0 ^ 2]

/-- Definitional equality for `penduBotCoriolis`. -/
theorem penduBotCoriolis_def (p : PenduBot) (q dq : Fin 2 → ℝ) :
    penduBotCoriolis p q dq =
      ![-p.p₂ * Real.sin (q 1) * dq 1 * (2 * dq 0 + dq 1), p.p₂ * Real.sin (q 1) * dq 0 ^ 2] := rfl

/-- Viscous joint-damping matrix `B = diag(b₁, b₂)` of the two-link PenduBot. -/
@[expose] def penduBotDamping (p : PenduBot) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![p.b₁, p.b₂]

/-- Definitional equality for `penduBotDamping`. -/
theorem penduBotDamping_def (p : PenduBot) :
    penduBotDamping p = Matrix.diagonal ![p.b₁, p.b₂] := rfl

/-- The PenduBot mass matrix has strictly positive determinant for every joint configuration. -/
theorem penduBotMassMatrix_det_pos (p : PenduBot) (q : Fin 2 → ℝ) :
    0 < (penduBotMassMatrix p q).det := by
  rw [penduBotMassMatrix_def, Matrix.det_fin_two_of]
  have hsplit :
      (p.p₁ + 2 * p.p₂ * Real.cos (q 1)) * p.p₃ -
        (p.p₃ + p.p₂ * Real.cos (q 1)) * (p.p₃ + p.p₂ * Real.cos (q 1)) =
      (p.J₁ + p.m₁ * p.l_c1 ^ 2) * (p.J₂ + p.m₂ * p.l_c2 ^ 2) +
        p.m₂ * p.l₁ ^ 2 * p.J₂ +
        (p.m₂ * p.l₁ * p.l_c2) ^ 2 * (1 - Real.cos (q 1) ^ 2) := by
    rw [PenduBot.p₁_def, PenduBot.p₂_def, PenduBot.p₃_def]; ring
  rw [hsplit]
  have h1 : 0 < (p.J₁ + p.m₁ * p.l_c1 ^ 2) * (p.J₂ + p.m₂ * p.l_c2 ^ 2) :=
    mul_pos (add_pos p.J₁_pos (mul_pos p.m₁_pos (sq_pos_of_pos p.l_c1_pos)))
      (add_pos p.J₂_pos (mul_pos p.m₂_pos (sq_pos_of_pos p.l_c2_pos)))
  have h2 : 0 < p.m₂ * p.l₁ ^ 2 * p.J₂ :=
    mul_pos (mul_pos p.m₂_pos (sq_pos_of_pos p.l₁_pos)) p.J₂_pos
  have h3 : 0 ≤ (p.m₂ * p.l₁ * p.l_c2) ^ 2 * (1 - Real.cos (q 1) ^ 2) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_sq_le_one (q 1)))
  linarith

/-- The PenduBot mass matrix is symmetric positive definite for every joint configuration. -/
theorem penduBotMassMatrix_posDef (p : PenduBot) (q : Fin 2 → ℝ) :
    (penduBotMassMatrix p q).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [penduBotMassMatrix_def], ?_⟩
  intro v hv
  set a := p.p₁ + 2 * p.p₂ * Real.cos (q 1)
  set b := p.p₃ + p.p₂ * Real.cos (q 1)
  set d := p.p₃
  have hdet : 0 < a * d - b ^ 2 := by
    have h := penduBotMassMatrix_det_pos p q
    rw [penduBotMassMatrix_def, Matrix.det_fin_two_of] at h; linarith
  have hd : 0 < d := p.p₃_pos
  have hquad : star v ⬝ᵥ (penduBotMassMatrix p q *ᵥ v) =
      a * (v 0) ^ 2 + 2 * b * (v 0) * (v 1) + d * (v 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, penduBotMassMatrix_def, a, b, d]; ring
  rw [hquad]
  have hident :
      d * (a * (v 0) ^ 2 + 2 * b * (v 0) * (v 1) + d * (v 1) ^ 2) =
      (a * d - b ^ 2) * (v 0) ^ 2 + (b * v 0 + d * v 1) ^ 2 := by ring
  have hrhs_pos : 0 < (a * d - b ^ 2) * (v 0) ^ 2 + (b * v 0 + d * v 1) ^ 2 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv0]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hd.ne' hv1)]
    · linarith [mul_pos hdet (sq_pos_of_ne_zero hv0), sq_nonneg (b * v 0 + d * v 1)]
  exact pos_of_mul_pos_right (hident ▸ hrhs_pos) hd.le

/-- Slow mechanical state-space vector field `f^c(x, ξ, u)` of the PenduBot with DC motor torque
`τ_m = K_t ξ`, where `x = [θ₁, θ₂, ω₁, ω₂]`. -/
@[expose] noncomputable def penduBotSlowField (p : PenduBot)
    (x : EuclideanSpace ℝ (Fin 4)) (ξ _u : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let q : Fin 2 → ℝ := ![x 0, x 1]
  let dq : Fin 2 → ℝ := ![x 2, x 3]
  let ddq : Fin 2 → ℝ :=
    (penduBotMassMatrix p q)⁻¹.mulVec
      (-(penduBotCoriolis p q dq + (penduBotDamping p).mulVec dq) -
        penduBotGravity p q + ![p.K_t * ξ, 0])
  WithLp.toLp 2 ![x 2, x 3, ddq 0, ddq 1]

/-- Definitional equality for `penduBotSlowField`. -/
theorem penduBotSlowField_def (p : PenduBot) (x : EuclideanSpace ℝ (Fin 4)) (ξ u : ℝ) :
    penduBotSlowField p x ξ u =
      let q : Fin 2 → ℝ := ![x 0, x 1]
      let dq : Fin 2 → ℝ := ![x 2, x 3]
      let ddq : Fin 2 → ℝ := (penduBotMassMatrix p q)⁻¹.mulVec
        (-(penduBotCoriolis p q dq + (penduBotDamping p).mulVec dq) -
          penduBotGravity p q + ![p.K_t * ξ, 0])
      WithLp.toLp 2 ![x 2, x 3, ddq 0, ddq 1] := rfl

/-- Fast armature electrical vector field `g^c(x, ξ, u) = -R ξ - K_e ω₁ + u` of the DC motor. -/
@[expose] def penduBotFastField (p : PenduBot) (x : EuclideanSpace ℝ (Fin 4)) (ξ u : ℝ) : ℝ :=
  -p.R * ξ - p.K_e * x 2 + u

/-- Definitional equality for `penduBotFastField`. -/
theorem penduBotFastField_def (p : PenduBot) :
    penduBotFastField p = fun x ξ u ↦ -p.R * ξ - p.K_e * x 2 + u := rfl

/-- Evaluation formula for `penduBotFastField`. -/
@[simp, grind =]
theorem penduBotFastField_apply (p : PenduBot) (x : EuclideanSpace ℝ (Fin 4)) (ξ u : ℝ) :
    penduBotFastField p x ξ u = -p.R * ξ - p.K_e * x 2 + u := rfl

/-- Two-timescale vector-field model `(f^c, g^c)` of the PenduBot with DC motor equipped with its
canonical Picard-Lindelöf flow `plantFlow`. -/
@[expose] noncomputable def penduBotPlant (p : PenduBot) :
    PlantDynamics (EuclideanSpace ℝ (Fin 4)) ℝ ℝ :=
  PlantDynamics.ofUniv Set.univ (penduBotSlowField p) (penduBotFastField p)

/-- Steady-state armature-current equilibrium map `ξ^{eq}(x, u) = (1 / R) (-K_e x₂ + u)`. -/
@[expose] noncomputable def penduBotXiEq (p : PenduBot) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    ℝ := (1 / p.R) * (-p.K_e * x 2 + u)

/-- Definitional equality for `penduBotXiEq`. -/
theorem penduBotXiEq_def (p : PenduBot) :
    penduBotXiEq p = fun x u ↦ (1 / p.R) * (-p.K_e * x 2 + u) := rfl

/-- Evaluation formula for `penduBotXiEq`. -/
@[simp, grind =]
theorem penduBotXiEq_apply (p : PenduBot) (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    penduBotXiEq p x u = (1 / p.R) * (-p.K_e * x 2 + u) := rfl

/-- Verification of the fast-subsystem global exponential stability assumption for the DC motor
coupled to the PenduBot, using the quadratic Lyapunov function `G(η) = η² / 2`. -/
@[expose] noncomputable def penduBotFastAssumption (p : PenduBot) :
    FastSubsystemAssumption (penduBotPlant p) :=
  { xiEq := penduBotXiEq p, L_xi := (p.K_e + 1) / p.R,
    L_xi_pos := div_pos (by linarith [p.K_e_pos]) p.R_pos,
    xiEq_mem := fun _ _ _ _ ↦ Set.mem_univ _,
    xiEq_lipschitz := fun x x' _ _ u u' _ _ ↦ by
      have hdiff : penduBotXiEq p x u - penduBotXiEq p x' u' =
          (1 / p.R) * ((u - u') - p.K_e * (x 2 - x' 2)) := by
        simp only [penduBotXiEq_apply]; ring
      have hx2 : |x 2 - x' 2| ≤ ‖x - x'‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x') (2 : Fin 4)
      have hxle : ‖x - x'‖ ≤ ‖WithLp.toLp 2 (x - x', u - u')‖ := norm_fst_le_toLp_two _ _
      have hule : |u - u'| ≤ ‖WithLp.toLp 2 (x - x', u - u')‖ := by
        simpa [Real.norm_eq_abs] using norm_snd_le_toLp_two (x - x') (u - u')
      have hRinv : 0 < 1 / p.R := one_div_pos.mpr p.R_pos
      rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hRinv]
      have htri := abs_sub_const_mul_le p.K_e_pos (u - u') (x 2 - x' 2)
      have hsum : |u - u'| + p.K_e * |x 2 - x' 2| ≤
          (p.K_e + 1) * ‖WithLp.toLp 2 (x - x', u - u')‖ := by nlinarith [p.K_e_pos]
      calc (1 / p.R) * |(u - u') - p.K_e * (x 2 - x' 2)|
        _ ≤ (1 / p.R) * ((p.K_e + 1) * ‖WithLp.toLp 2 (x - x', u - u')‖) :=
            mul_le_mul_of_nonneg_left (htri.trans hsum) hRinv.le
        _ = (p.K_e + 1) / p.R * ‖WithLp.toLp 2 (x - x', u - u')‖ := by ring,
    xiEq_root := fun x _ u _ ↦ by
      change -p.R * ((1 / p.R) * (-p.K_e * x 2 + u)) - p.K_e * x 2 + u = 0
      have hR : p.R ≠ 0 := p.R_pos.ne'
      field_simp [hR]; ring,
    G := fun η ↦ (1 / 2) * η ^ 2, G_grad := fun η ↦ η,
    a₁ := 1 / 2, a₂ := 1 / 2, a₃ := p.R, a₄ := 1,
    a₁_pos := by norm_num, a₂_pos := by norm_num, a₃_pos := p.R_pos, a₄_pos := by norm_num,
    G_nonneg := fun η ↦ by positivity,
    G_hasDeriv := fun η ↦ by simpa [one_mul] using hasFDerivAt_const_mul_sq (1 / 2) η,
    G_grad_lip := fun η η' ↦ by simp,
    G_bounds := fun x _ ξ _ u _ ↦ by simp [Real.norm_eq_abs, sq_abs],
    G_descent := fun x _ ξ _ u _ ↦ by
      change ⟪ξ - penduBotXiEq p x u, penduBotFastField p x ξ u⟫_ℝ ≤
        -p.R * ‖ξ - penduBotXiEq p x u‖ ^ 2
      rw [Real.inner_apply, Real.norm_eq_abs, sq_abs, penduBotXiEq_apply, penduBotFastField_apply]
      have hR : p.R ≠ 0 := p.R_pos.ne'
      have hident :
          (ξ - 1 / p.R * (-p.K_e * x 2 + u)) * (-p.R * ξ - p.K_e * x 2 + u) =
          -p.R * (ξ - 1 / p.R * (-p.K_e * x 2 + u)) ^ 2 := by
        field_simp [hR]; ring
      linarith }

/-- Equilibrium map extracted from `penduBotFastAssumption`. -/
@[simp, grind =]
theorem penduBotFastAssumption_xiEq (p : PenduBot) :
    (penduBotFastAssumption p).xiEq = penduBotXiEq p := rfl

/-- Substituting the steady-state armature current `ξ^{eq}(x, u)` into the PenduBot slow field
yields the reduced-order mechanical dynamics driven by `τ_m = (K_t / R) (u - K_e ω₁)`. -/
theorem penduBot_reducedField (p : PenduBot)
    (x : EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    reducedField (penduBotPlant p) (penduBotFastAssumption p).xiEq x u =
      penduBotSlowField p x ((1 / p.R) * (-p.K_e * x 2 + u)) u := rfl

end PenduBotExample

/-! ### 2. Nonlinear Scalar Toy Example -/

section ToyExample

/-- Continuous-time plant of the scalar nonlinear toy example, equipped with its canonical
global Picard-Lindelöf solution flow `plantFlow` via `PlantDynamics.ofUniv`. -/
@[expose] noncomputable def toyPlant (α : ℝ) : PlantDynamics ℝ ℝ ℝ :=
  PlantDynamics.ofUniv Set.univ (fun x ξ _ ↦ ξ - α * Real.sin x)
    (fun x ξ u ↦ u + α * Real.sin x - ξ)

private theorem triple_norm_bounds (a b c : ℝ) :
    |a| ≤ ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖ ∧
      |b| ≤ ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖ ∧
      |c| ≤ ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖ := by
  have hb : |b| ≤ ‖WithLp.toLp 2 (b, c)‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le_toLp_two b c
  have hc : |c| ≤ ‖WithLp.toLp 2 (b, c)‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le_toLp_two b c
  refine ⟨by simpa [Real.norm_eq_abs] using norm_fst_le_toLp_two a (WithLp.toLp 2 (b, c)),
    hb.trans (norm_snd_le_toLp_two a _), hc.trans (norm_snd_le_toLp_two a _)⟩

/-- Global Lipschitz continuity of `toyPlant α` with constants `L_fc = 1 + α`, `L_gc = 2 + α`. -/
@[expose] noncomputable def toyPlantSlowness {α : ℝ} (hα : 0 < α) : PlantSlowness (toyPlant α) :=
  { L_fc := 1 + α, L_gc := 2 + α, L_fc_pos := by linarith, L_gc_pos := by linarith,
    fc_lipschitz := fun x x' _ _ ξ ξ' _ _ u u' _ _ ↦ by
      change |(ξ - α * Real.sin x) - (ξ' - α * Real.sin x')| ≤ _
      obtain ⟨hxle, hξle, _⟩ := triple_norm_bounds (x - x') (ξ - ξ') (u - u')
      have hsin := Real.abs_sin_sub_sin_le x x'
      have hrew : (ξ - α * Real.sin x) - (ξ' - α * Real.sin x') =
          (ξ - ξ') - α * (Real.sin x - Real.sin x') := by ring
      rw [hrew]; nlinarith [abs_sub_const_mul_le hα (ξ - ξ') (Real.sin x - Real.sin x')],
    gc_lipschitz := fun x x' _ _ ξ ξ' _ _ u u' _ _ ↦ by
      change |(u + α * Real.sin x - ξ) - (u' + α * Real.sin x' - ξ')| ≤ _
      obtain ⟨hxle, hξle, hule⟩ := triple_norm_bounds (x - x') (ξ - ξ') (u - u')
      have hsin := Real.abs_sin_sub_sin_le x x'
      have hrew : (u + α * Real.sin x - ξ) - (u' + α * Real.sin x' - ξ') =
          ((u - u') - (ξ - ξ')) + α * (Real.sin x - Real.sin x') := by ring
      rw [hrew]
      nlinarith [abs_add_const_mul_le hα ((u - u') - (ξ - ξ')) (Real.sin x - Real.sin x'),
        abs_sub (u - u') (ξ - ξ')] }

/-- The global Picard-Lindelöf flow of `toyPlant α` satisfies `IsPlantFlow` for every `α > 0`. -/
theorem toyPlant_isPlantFlow {α : ℝ} (hα : 0 < α) : IsPlantFlow (toyPlant α) :=
  isPlantFlow_ofUniv (toyPlantSlowness hα)

/-- Fast-subsystem global exponential stability verification for `toyPlant α` with equilibrium
manifold `ξ^{eq}(x, u) = u + α sin(x)` and Lyapunov function `G(η) = η²`. -/
@[expose] noncomputable def toyPlantFast {α : ℝ} (hα : 0 < α) :
    FastSubsystemAssumption (toyPlant α) :=
  { xiEq := fun x u ↦ u + α * Real.sin x, L_xi := 1 + α, L_xi_pos := by linarith,
    xiEq_mem := fun _ _ _ _ ↦ Set.mem_univ _,
    xiEq_lipschitz := fun x x' _ _ u u' _ _ ↦ by
      have hsin := Real.abs_sin_sub_sin_le x x'
      have hxle : |x - x'| ≤ ‖WithLp.toLp 2 (x - x', u - u')‖ := by
        simpa [Real.norm_eq_abs] using norm_fst_le_toLp_two (x - x') (u - u')
      have hule : |u - u'| ≤ ‖WithLp.toLp 2 (x - x', u - u')‖ := by
        simpa [Real.norm_eq_abs] using norm_snd_le_toLp_two (x - x') (u - u')
      rw [Real.norm_eq_abs]
      have hrew : u + α * Real.sin x - (u' + α * Real.sin x') =
          (u - u') + α * (Real.sin x - Real.sin x') := by ring
      rw [hrew]
      have htri := abs_add_const_mul_le hα (u - u') (Real.sin x - Real.sin x')
      nlinarith,
    xiEq_root := fun x _ u _ ↦ by
      change u + α * Real.sin x - (u + α * Real.sin x) = 0; ring,
    G := fun η ↦ η ^ 2, G_grad := fun η ↦ 2 * η,
    a₁ := 1, a₂ := 1, a₃ := 2, a₄ := 2,
    a₁_pos := by norm_num, a₂_pos := by norm_num, a₃_pos := by norm_num, a₄_pos := by norm_num,
    G_nonneg := fun η ↦ sq_nonneg η,
    G_hasDeriv := fun η ↦ by simpa [one_mul, mul_one] using hasFDerivAt_const_mul_sq 1 η,
    G_grad_lip := fun η η' ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h : 2 * η - 2 * η' = 2 * (η - η') := by ring
      rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
    G_bounds := fun x _ ξ _ u _ ↦ by simp [Real.norm_eq_abs, sq_abs],
    G_descent := fun x _ ξ _ u _ ↦ by
      change ⟪2 * (ξ - (u + α * Real.sin x)), u + α * Real.sin x - ξ⟫_ℝ ≤
        -2 * ‖ξ - (u + α * Real.sin x)‖ ^ 2
      rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]; linarith }

/-- Evaluating the slow dynamics of `toyPlant α` on the equilibrium manifold yields the single
integrator `f_R^c(x, u) = u`. -/
theorem toyPlant_reducedField {α : ℝ} (hα : 0 < α) (x u : ℝ) :
    reducedField (toyPlant α) (toyPlantFast hα).xiEq x u = u := by
  change (u + α * Real.sin x) - α * Real.sin x = u; ring

/-- Forward-Euler reduced-order MPC system for the scalar nonlinear toy example with horizon `T`,
model discretization step `δ_m`, symmetric input bound `u_max`, and contracting suboptimal
optimizer `A(z, x) = (z - k_fb x) / 2` toward the linear feedback manifold `z⋆(x) = -k_fb x`. -/
@[expose] noncomputable def toyMPC (T : ℕ) (δ_m u_max k_fb : ℝ) : MPCOptimizerSystem ℝ ℝ ℝ :=
  { stateSet := Set.univ, inputSet := Set.Icc (-u_max) u_max, terminalSet := {0},
    domZ := Set.univ, horizon := T, redModel := fun x u ↦ x + δ_m * u,
    stageCost := fun x u ↦ x ^ 2 + u ^ 2, termCost := fun x ↦ x ^ 2,
    alg := fun z x ↦ (z - k_fb * x) / 2, proj := fun z ↦ z }

private theorem toyMPC_rollout_abs_sub_le (δ_m u_max : ℝ) (hδm : 0 < δ_m) (x : ℝ)
    (u : ℕ → ℝ) (k : ℕ) (hu : ∀ j < k, u j ∈ Set.Icc (-u_max) u_max) :
    |Dynamics.stateRollout (fun _ y v ↦ y + δ_m * v) x u k - x| ≤ (k : ℝ) * δ_m * u_max := by
  induction k with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ k ih =>
    have ihk := ih (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj))
    have huk : |u k| ≤ u_max := abs_le.mpr (hu k (Nat.lt_succ_self k))
    rw [Dynamics.stateRollout_succ]
    have hrew : Dynamics.stateRollout (fun _ y v ↦ y + δ_m * v) x u k + δ_m * u k - x =
        (Dynamics.stateRollout (fun _ y v ↦ y + δ_m * v) x u k - x) + δ_m * u k := by ring
    rw [hrew]
    have htri := abs_add_const_mul_le hδm
      (Dynamics.stateRollout (fun _ y v ↦ y + δ_m * v) x u k - x) (u k)
    push_cast
    nlinarith

private theorem toyMPC_rollout_const (δ_m x c : ℝ) (k : ℕ) :
    Dynamics.stateRollout (fun _ y v ↦ y + δ_m * v) x (fun _ ↦ c) k =
      x + (k : ℝ) * (δ_m * c) := by
  induction k with
  | zero => simp [Dynamics.stateRollout_zero]
  | succ k ih => rw [Dynamics.stateRollout_succ, ih]; push_cast; ring

/-- Exact characterization of the finite-horizon feasible set of `toyMPC`:
`feasSet = {x ∈ ℝ | |x| ≤ T δ_m u_max}`. -/
theorem toyMPC_feasSet {T : ℕ} {δ_m u_max k_fb : ℝ} (hδm : 0 < δ_m) :
    feasSet (toyMPC T δ_m u_max k_fb) = {x : ℝ | |x| ≤ (T : ℝ) * δ_m * u_max} := by
  ext x
  simp only [mem_feasSet_iff, toyMPC, Set.mem_univ, true_and, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu_bd, hterm⟩
    have hbd := toyMPC_rollout_abs_sub_le δ_m u_max hδm x u T (fun j hj ↦ (hu_bd j hj).1)
    rw [hterm, zero_sub, abs_neg] at hbd; exact hbd
  · intro hx
    by_cases hT : T = 0
    · subst hT
      simp only [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hx
      refine ⟨fun _ ↦ 0, fun k hk ↦ (Nat.not_lt_zero k hk).elim, ?_⟩
      simp [Dynamics.stateRollout_zero, hx]
    · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have hTd : 0 < (T : ℝ) * δ_m := mul_pos hTpos hδm
      let c : ℝ := -x / ((T : ℝ) * δ_m)
      have hc : c ∈ Set.Icc (-u_max) u_max := by
        refine Set.mem_Icc.mpr (abs_le.mp ?_)
        dsimp [c]
        rw [abs_div, abs_neg, abs_of_pos hTd, div_le_iff₀ hTd]; linarith
      refine ⟨fun _ ↦ c, fun _ _ ↦ ⟨hc, trivial⟩, ?_⟩
      rw [toyMPC_rollout_const]
      dsimp [c]
      have hTd_ne : (T : ℝ) * δ_m ≠ 0 := hTd.ne'
      field_simp [hTd_ne]; ring

/-- Verification of the suboptimal MPC optimizer stability assumption for `toyMPC` with
equilibrium map `z⋆(x) = -k_fb x` and Lyapunov function `L(ζ) = ζ² / 2`. -/
@[expose] noncomputable def toyMPCAssump (α : ℝ) (T : ℕ) (δ_m u_max : ℝ) {k_fb : ℝ}
    (hk : 0 < k_fb) : MPCOptimizerAssumption (toyPlant α) (toyMPC T δ_m u_max k_fb) :=
  { stateSet_subset := subset_rfl, proj_mem := fun _ _ ↦ Set.mem_univ _,
    alg_mem := fun _ _ _ _ ↦ Set.mem_univ _, zStar := fun x ↦ -k_fb * x,
    zStar_mem := fun _ _ ↦ Set.mem_univ _,
    zStar_fixed := fun x _ ↦ by change -k_fb * x = (-k_fb * x - k_fb * x) / 2; ring,
    L := fun ζ ↦ (1 / 2) * ζ ^ 2, L_grad := fun ζ ↦ ζ,
    d₁ := 1 / 2, d₂ := 1 / 2, d₃ := 3 / 8, d₄ := 1,
    L_zStar := k_fb, L_alg := (1 + k_fb) / 2, L_proj := 1,
    d₁_pos := by norm_num, d₂_pos := by norm_num, d₃_pos := by norm_num, d₄_pos := by norm_num,
    L_zStar_pos := hk, L_alg_pos := by linarith, L_proj_pos := by norm_num,
    L_nonneg := fun ζ ↦ by positivity,
    L_hasDeriv := fun ζ ↦ by simpa [one_mul] using hasFDerivAt_const_mul_sq (1 / 2) ζ,
    L_grad_lip := fun ζ ζ' ↦ by simp,
    L_bounds := fun z _ x _ ↦ by simp [Real.norm_eq_abs, sq_abs],
    L_descent := fun z _ x _ ↦ by
      change (1 / 2) * ((z - k_fb * x) / 2 - (-k_fb * x)) ^ 2 -
        (1 / 2) * (z - (-k_fb * x)) ^ 2 ≤ -(3 / 8) * ‖z - (-k_fb * x)‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]; linarith,
    zStar_lipschitz := fun x x' _ _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h : -k_fb * x - -k_fb * x' = -k_fb * (x - x') := by ring
      rw [h, abs_mul, abs_neg, abs_of_pos hk],
    alg_lipschitz := fun z z' _ _ x x' _ _ ↦ by
      change ‖(z - k_fb * x) / 2 - (z' - k_fb * x') / 2‖ ≤ _
      have hzle : |z - z'| ≤ ‖WithLp.toLp 2 (z - z', x - x')‖ := by
        simpa [Real.norm_eq_abs] using norm_fst_le_toLp_two (z - z') (x - x')
      have hxle : |x - x'| ≤ ‖WithLp.toLp 2 (z - z', x - x')‖ := by
        simpa [Real.norm_eq_abs] using norm_snd_le_toLp_two (z - z') (x - x')
      rw [Real.norm_eq_abs]
      have hrew : (z - k_fb * x) / 2 - (z' - k_fb * x') / 2 =
          ((z - z') - k_fb * (x - x')) / 2 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_sub_const_mul_le hk (z - z') (x - x')
      nlinarith,
    proj_lipschitz := fun z z' _ _ ↦ by simp [toyMPC] }

/-- Verification of the reduced-order closed-loop stability assumption for the scalar nonlinear
toy example with equilibrium `x⋆ = 0` and Lyapunov function `W(x) = 10 x²`. -/
@[expose] noncomputable def toyReduced {α δ_m u_max k_fb : ℝ} {T : ℕ}
    (hα : 0 < α) (hu : 0 ≤ u_max) (hk : 0 < k_fb) :
    ReducedStabilityAssumption (toyPlant α) (toyMPC T δ_m u_max k_fb)
      (toyPlantFast hα) (toyMPCAssump α T δ_m u_max hk) :=
  { xStar := 0,
    xStar_mem := by
      simp only [mem_feasSet_iff, toyMPC, Set.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨fun _ ↦ 0, fun _ _ ↦ ⟨⟨by linarith, hu⟩, trivial⟩, ?_⟩
      rw [toyMPC_rollout_const]; ring,
    xStar_eq := by rw [toyPlant_reducedField]; change -k_fb * 0 = 0; ring,
    W := fun x ↦ 10 * x ^ 2, W_grad := fun x ↦ 20 * x,
    c₁ := 10, c₂ := 10, c₃ := 20 * k_fb, c₄ := 20,
    c₁_pos := by norm_num, c₂_pos := by norm_num, c₃_pos := by linarith, c₄_pos := by norm_num,
    W_nonneg := fun x ↦ by positivity,
    W_hasDeriv := fun x ↦ by
      have h := hasFDerivAt_const_mul_sq 10 x
      have hcoeff : (2 * 10 * x : ℝ) = 20 * x := by ring
      rwa [hcoeff] at h,
    W_grad_lip := fun x x' ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h : 20 * x - 20 * x' = 20 * (x - x') := by ring
      rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)],
    W_bounds := fun x _ ↦ by simp [Real.norm_eq_abs, sq_abs],
    W_descent := fun x _ ↦ by
      rw [toyPlant_reducedField]
      change ⟪20 * x, -k_fb * x⟫_ℝ ≤ -(20 * k_fb) * ‖x - 0‖ ^ 2
      rw [Real.inner_apply, sub_zero, Real.norm_eq_abs, sq_abs]; linarith }

/-- Exact maximal feasible Lyapunov level `γ_max = 10 (T δ_m u_max)²` for the scalar nonlinear
toy example. -/
theorem toyExample_gammaMax {α δ_m u_max k_fb : ℝ} {T : ℕ}
    (hα : 0 < α) (hδm : 0 < δ_m) (hu : 0 ≤ u_max) (hk : 0 < k_fb) :
    gammaMax (toyReduced (T := T) (δ_m := δ_m) hα hu hk).W
        (feasSet (toyMPC T δ_m u_max k_fb)) =
      ENNReal.ofReal (10 * ((T : ℝ) * δ_m * u_max) ^ 2) := by
  set X_max : ℝ := (T : ℝ) * δ_m * u_max
  have hX : 0 ≤ X_max := by positivity
  rw [gammaMax_def, toyMPC_feasSet hδm]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨γ, ⟨hγ, hsub⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    push Not at hlt
    let x : ℝ := Real.sqrt (γ / 10)
    have hxsq : x ^ 2 = γ / 10 := Real.sq_sqrt (by linarith)
    have hxmem : x ∈ sublevelSet Set.univ (toyReduced (T := T) (δ_m := δ_m) hα hu hk).W γ := by
      refine ⟨Set.mem_univ _, ?_⟩
      change 10 * x ^ 2 ≤ γ; rw [hxsq]; linarith
    have hxle : |x| ≤ X_max := hsub hxmem
    have hsq : |x| ^ 2 ≤ X_max ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs, hxsq] at hsq; linarith
  · refine le_sSup (Set.mem_image_of_mem ENNReal.ofReal ⟨by positivity, ?_⟩)
    intro x hx
    have hWx : 10 * x ^ 2 ≤ 10 * X_max ^ 2 := hx.2
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith) hX

/-- Strict positivity of `gammaMax` whenever horizon, discretization step, and input bound are
positive, witnessing a nonempty admissible level interval `(0, γ_max)`. -/
theorem toyExample_gammaMax_pos {α δ_m u_max k_fb : ℝ} {T : ℕ}
    (hα : 0 < α) (hT : 0 < T) (hδm : 0 < δ_m) (hu : 0 < u_max) (hk : 0 < k_fb) :
    0 < gammaMax (toyReduced (T := T) (δ_m := δ_m) hα hu.le hk).W
      (feasSet (toyMPC T δ_m u_max k_fb)) := by
  rw [toyExample_gammaMax hα hδm hu.le hk, ENNReal.ofReal_pos]
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  positivity

/-- Closed-form expression for the composite Lyapunov function of the scalar nonlinear toy
example. -/
theorem toyExample_compositeLyap_eq {α δ_m u_max k_fb : ℝ} {T : ℕ}
    (hα : 0 < α) (hu : 0 ≤ u_max) (hk : 0 < k_fb) (κ x ξ z : ℝ) :
    compositeLyap (toyReduced (T := T) (δ_m := δ_m) hα hu hk) κ (x, ξ, z) =
      10 * x ^ 2 + (ξ - (z + α * Real.sin x)) ^ 2 + κ * ((1 / 2) * (z + k_fb * x) ^ 2) := by
  rw [compositeLyap_apply]
  change 10 * x ^ 2 + (ξ - (z + α * Real.sin x)) ^ 2 +
    κ * ((1 / 2) * (z - -k_fb * x) ^ 2) = _
  ring

/-- On the optimal MPC manifold `z = -k_fb x`, the composite Lyapunov function reduces to
`10 x² + (ξ - (-k_fb x + α sin(x)))²`. -/
theorem toyExample_compositeLyap_on_manifold {α δ_m u_max k_fb : ℝ} {T : ℕ}
    (hα : 0 < α) (hu : 0 ≤ u_max) (hk : 0 < k_fb) (κ x ξ : ℝ) :
    compositeLyap (toyReduced (T := T) (δ_m := δ_m) hα hu hk) κ (x, ξ, -k_fb * x) =
      10 * x ^ 2 + (ξ - (-k_fb * x + α * Real.sin x)) ^ 2 := by
  rw [toyExample_compositeLyap_eq]; ring

/-- Tangency of the maximal Lyapunov sublevel set `Ω_V(γ_max)` to the boundary `|x| = T δ_m u_max`
of the feasible set: any boundary point in the sublevel set lies simultaneously on the optimal
optimizer manifold and the fast equilibrium manifold. -/
theorem toyExample_boundary_tangency {α δ_m u_max k_fb : ℝ} {T : ℕ}
    (hα : 0 < α) (hu : 0 ≤ u_max) (hk : 0 < k_fb) {κ x ξ z : ℝ} (hκ : 0 < κ)
    (hV : compositeLyap (toyReduced (T := T) (δ_m := δ_m) hα hu hk) κ (x, ξ, z) ≤
      10 * ((T : ℝ) * δ_m * u_max) ^ 2)
    (hbdry : |x| = (T : ℝ) * δ_m * u_max) :
    z = -k_fb * x ∧ ξ = -k_fb * x + α * Real.sin x := by
  rw [toyExample_compositeLyap_eq] at hV
  have hxsq : x ^ 2 = ((T : ℝ) * δ_m * u_max) ^ 2 := by rw [← sq_abs, hbdry]
  rw [hxsq] at hV
  have h1 : (ξ - (z + α * Real.sin x)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ξ - (z + α * Real.sin x)), sq_nonneg (z + k_fb * x)]
  have h2 : κ * ((1 / 2) * (z + k_fb * x) ^ 2) = 0 := by
    nlinarith [sq_nonneg (ξ - (z + α * Real.sin x)), sq_nonneg (z + k_fb * x)]
  have hz : z + k_fb * x = 0 := sq_eq_zero_iff.mp <| by
    rcases mul_eq_zero.mp h2 with hκ0 | hhalf
    · exact (hκ.ne' hκ0).elim
    · linarith
  have hξ : ξ - (z + α * Real.sin x) = 0 := sq_eq_zero_iff.mp h1
  exact ⟨by linarith, by linarith⟩

/-- Joint instantiation of `th_main` on the scalar nonlinear toy example (`toyPlant α` and
`toyMPC T δ_m u_max k_fb`): for every `α, δ_m, u_max, k_fb, η > 0`, and
`0 < γ < 10 (T δ_m u_max)²`, all assumptions of `th_main` hold simultaneously and yield
recursive feasibility in `[-T δ_m u_max, T δ_m u_max]` and exponential stability of `(0, 0, 0)`
within `Ω_V(γ)`. -/
theorem toyExample_th_main {α δ_m u_max k_fb γ η : ℝ} {T : ℕ}
    (hα : 0 < α) (hδm : 0 < δ_m) (hu : 0 < u_max) (hk : 0 < k_fb)
    (hγ_pos : 0 < γ) (hγ_lt : γ < 10 * ((T : ℝ) * δ_m * u_max) ^ 2) (hη : 0 < η) :
    ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar ≤ κ →
      ∃ δ_bar > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
        let hRed := toyReduced (T := T) (δ_m := δ_m) hα hu.le hk
        let Ω := sublevelSet (feasSet (toyMPC T δ_m u_max k_fb) ×ˢ
          (toyPlant α).domXi ×ˢ (toyMPC T δ_m u_max k_fb).domZ) (compositeLyap hRed κ) γ
        (∀ s ∈ Ω,
          interconnectedStep (toyPlant α) (toyMPC T δ_m u_max k_fb) (η * δ) δ s ∈ Ω) ∧
        (∀ s₀ ∈ Ω, ∀ t : ℕ,
          (interconnectedTraj (toyPlant α) (toyMPC T δ_m u_max k_fb) (η * δ) δ s₀ t).1 ∈
            {x : ℝ | |x| ≤ (T : ℝ) * δ_m * u_max}) ∧
        IsExpStableIn (interconnectedStep (toyPlant α) (toyMPC T δ_m u_max k_fb) (η * δ) δ)
          Ω (0, 0, 0) := by
  have hγ_max : ENNReal.ofReal γ <
      gammaMax (toyReduced (T := T) (δ_m := δ_m) hα hu.le hk).W
        (feasSet (toyMPC T δ_m u_max k_fb)) := by
    rw [toyExample_gammaMax hα hδm hu.le hk]
    exact (ENNReal.ofReal_lt_ofReal_iff (hγ_pos.trans hγ_lt)).mpr hγ_lt
  obtain ⟨κ_bar, hκ_bar, hMain⟩ := th_main (toyPlantSlowness hα)
    (toyPlantFast hα) (toyMPCAssump α T δ_m u_max hk) (toyReduced hα hu.le hk) hγ_pos hγ_max hη
  refine ⟨κ_bar, hκ_bar, fun κ hκ ↦ ?_⟩
  obtain ⟨δ_bar, hδ_bar, hStep⟩ := hMain hκ
  refine ⟨δ_bar, hδ_bar, fun δ hδ0 hδ_lt ↦ ?_⟩
  obtain ⟨_, ⟨hInv, hFeas⟩, hExp⟩ := hStep hδ0 hδ_lt
  have hFeas' : ∀ s₀ ∈ sublevelSet (feasSet (toyMPC T δ_m u_max k_fb) ×ˢ
      (toyPlant α).domXi ×ˢ (toyMPC T δ_m u_max k_fb).domZ)
      (compositeLyap (toyReduced (T := T) (δ_m := δ_m) hα hu.le hk) κ) γ, ∀ t : ℕ,
      (interconnectedTraj (toyPlant α) (toyMPC T δ_m u_max k_fb) (η * δ) δ s₀ t).1 ∈
        {x : ℝ | |x| ≤ (T : ℝ) * δ_m * u_max} := by
    intro s₀ hs₀ t
    rw [← toyMPC_feasSet (T := T) (k_fb := k_fb) hδm]
    exact hFeas s₀ hs₀ t
  have hsStar : ((toyReduced (T := T) (δ_m := δ_m) hα hu.le hk).xStar,
      (toyPlantFast hα).xiEq (toyReduced (T := T) (δ_m := δ_m) hα hu.le hk).xStar
        ((toyMPC T δ_m u_max k_fb).proj
          ((toyMPCAssump α T δ_m u_max hk).zStar
            (toyReduced (T := T) (δ_m := δ_m) hα hu.le hk).xStar)),
      (toyMPCAssump α T δ_m u_max hk).zStar
        (toyReduced (T := T) (δ_m := δ_m) hα hu.le hk).xStar) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    change (0, (-k_fb * 0) + α * Real.sin 0, -k_fb * 0) = (0, 0, 0)
    simp
  rw [hsStar] at hExp
  exact ⟨hInv, hFeas', hExp⟩

/-- Concrete numerical joint instantiation of `th_main` matching the prediction horizon `T = 30`
of the toy example in Section 3.3 (`α = 1`, `δ_m = 1 / 10`, `u_max = 1`, `k_fb = 1`, `γ = 50`,
`η = 1`). -/
theorem toyExample_paper_benchmark :
    ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar ≤ κ →
      ∃ δ_bar > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar →
        let hRed := toyReduced (α := 1) (δ_m := 1 / 10) (u_max := 1) (k_fb := 1) (T := 30)
          (by norm_num) (by norm_num) (by norm_num)
        let Ω := sublevelSet (feasSet (toyMPC 30 (1 / 10) 1 1) ×ˢ
          (toyPlant 1).domXi ×ˢ (toyMPC 30 (1 / 10) 1 1).domZ) (compositeLyap hRed κ) 50
        (∀ s ∈ Ω, interconnectedStep (toyPlant 1) (toyMPC 30 (1 / 10) 1 1) (1 * δ) δ s ∈ Ω) ∧
        (∀ s₀ ∈ Ω, ∀ t : ℕ,
          (interconnectedTraj (toyPlant 1) (toyMPC 30 (1 / 10) 1 1) (1 * δ) δ s₀ t).1 ∈
            {x : ℝ | |x| ≤ 3}) ∧
        IsExpStableIn (interconnectedStep (toyPlant 1) (toyMPC 30 (1 / 10) 1 1) (1 * δ) δ)
          Ω (0, 0, 0) := by
  simpa only [show ((30 : ℕ) : ℝ) * (1 / 10 : ℝ) * (1 : ℝ) = 3 by norm_num] using
    toyExample_th_main (T := 30) (α := 1) (δ_m := 1 / 10) (u_max := 1) (k_fb := 1) (γ := 50)
      (η := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end ToyExample

end Papers.arxiv_2606_24641

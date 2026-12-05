module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Zakwan, Vaibhav Gupta, Alireza
   Karimi, Efe C. Balta, Giancarlo Ferrari-Trecate, "Controller Design for Structured
   State-space Models via Contraction Theory", arXiv:2604.07069 (v1),
   https://arxiv.org/abs/2604.07069. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07069.Controllability
public import Papers.arxiv_2604_07069.SeparationPrinciple

import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section IV Benchmark Model, Leaky-ReLU Scaffoldings, and Non-Degenerate Joint Witness

Formalization of the nonlinear two-mass DC motor benchmark model (`content/example.tex:4-93`),
leaky-ReLU and single-hidden-layer neural network scaffoldings (`content/example.tex:103-105`),
and a non-degenerate coupled 2D structured state-space model satisfying all hypotheses of
Theorems 0a, 0b, 1, 2, and 3 (`separation_principle_origin`) jointly under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2604.07069».DCMotorParams`, `Papers.«arxiv-2604.07069».paperDCMotorParams`,
  `Papers.«arxiv-2604.07069».coulombFriction`, `Papers.«arxiv-2604.07069».deadZoneVoltage`,
  `Papers.«arxiv-2604.07069».dcMotorVectorField`,
  `Papers.«arxiv-2604.07069».deadZoneVoltage_lipschitz`,
  `Papers.«arxiv-2604.07069».dcMotorEquilibrium_zero`: continuous-time electrical and two-mass
  mechanical DC motor equations with Coulomb friction and voltage dead-zone (`tab:params`).
- `Papers.«arxiv-2604.07069».leakyRelu`, `Papers.«arxiv-2604.07069».leakyReluVec`,
  `Papers.«arxiv-2604.07069».incrementalDiskBound_leakyReluVec`,
  `Papers.«arxiv-2604.07069».incrementalDiskBound_paperLeakyRelu`,
  `Papers.«arxiv-2604.07069».singleLayerNNScaffolding`: exact incremental disk bounds for
  leaky-ReLU activations ($\alpha \in (0, 1]$, including the paper's $[0.01, 1]$ range) and
  spectral-norm Lipschitz bounds for single-hidden-layer MLP scaffoldings.
- `Papers.«arxiv-2604.07069».coupled2DSSM`,
  `Papers.«arxiv-2604.07069».coupled2DSSM_controllable`,
  `Papers.«arxiv-2604.07069».coupled2DSSM_observable`,
  `Papers.«arxiv-2604.07069».coupled2DSSM_stateFeedback_feasible`,
  `Papers.«arxiv-2604.07069».coupled2DSSM_stateObserver_feasible`,
  `Papers.«arxiv-2604.07069».coupled2DSSM_joint_separation_witness`: concrete non-diagonal 2D
  coupled SSM with leaky-ReLU scaffoldings jointly satisfying controllability, observability,
  both synthesis LMIs, and Theorem 3 (`separation_principle_origin`).

## Source correspondence

- `content/example.tex:6-93`: nonlinear DC motor electrical/mechanical equations, Coulomb friction,
  dead-zone input nonlinearity, and Table I parameters (`tab:params`).
- `content/example.tex:103-105`: single-hidden-layer leaky-ReLU scaffolding (`α ∈ [0.01, 1]`) and
  spectral-norm Lipschitz bound.
-/

public section

namespace Papers.arxiv_2604_07069

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### Section IV Nonlinear Two-Mass DC Motor Benchmark (`content/example.tex:6-93`) -/

section DCMotorModel

/-- Physical parameters of the nonlinear two-mass DC motor benchmark (`content/example.tex:6-93`,
Table I `tab:params`). -/
structure DCMotorParams where
  /-- Armature coil resistance $R_a$ ($\Omega$). -/
  Ra : ℝ
  /-- Armature coil inductance $L_a$ ($\mathrm{H}$). -/
  La : ℝ
  /-- Motor torque / back-EMF constant $K_m$ ($\mathrm{N\cdot m/A} = \mathrm{V\cdot s/rad}$). -/
  Km : ℝ
  /-- Motor moment of inertia $J_m$ ($\mathrm{kg\cdot m^2}$). -/
  Jm : ℝ
  /-- Load moment of inertia $J_L$ ($\mathrm{kg\cdot m^2}$). -/
  JL : ℝ
  /-- Flexible shaft stiffness $k_s$ ($\mathrm{N\cdot m/rad}$). -/
  ks : ℝ
  /-- Motor viscous friction coefficient $B_m$ ($\mathrm{N\cdot m\cdot s/rad}$). -/
  Bm : ℝ
  /-- Load viscous friction coefficient $B_L$ ($\mathrm{N\cdot m\cdot s/rad}$). -/
  BL : ℝ
  /-- Inner shaft damping coefficient $B_s$ ($\mathrm{N\cdot m\cdot s/rad}$). -/
  Bs : ℝ
  /-- Input dead-zone threshold voltage $v_{\mathrm{dz}}$ ($\mathrm{V}$). -/
  vdz : ℝ
  /-- Coulomb friction amplitude $a_0$ ($\mathrm{N\cdot m}$). -/
  a0 : ℝ
  /-- Coulomb friction velocity scale $b_0$ ($\mathrm{s/rad}$). -/
  b0 : ℝ

/-- Numerical parameters reported in Table I (`tab:params`, `content/example.tex:73-93`). -/
def paperDCMotorParams : DCMotorParams where
  Ra := 3.3
  La := 2.75e-3
  Km := 3.24e-2
  Jm := 1.16e-4
  JL := 4.0e-4
  ks := 1.35
  Bm := 1.0e-4
  BL := 1.0e-4
  Bs := 0
  vdz := 0.4
  a0 := 0
  b0 := 0

/-- Coulomb friction torque $T_f(\omega) = a_0 \mathrm{sgn}(b_0 \omega)$
(`content/example.tex:46-49`). -/
noncomputable def coulombFriction (a0 b0 ω : ℝ) : ℝ :=
  a0 * Real.sign (b0 * ω)

/-- Input voltage dead-zone nonlinearity (`content/example.tex:51-58`):
$u_{\mathrm{eff}}(v_a) = 0$ if $|v_a| < v_{\mathrm{dz}}$, and
$v_a - \mathrm{sgn}(v_a)\,v_{\mathrm{dz}}$ if $|v_a| \ge v_{\mathrm{dz}}$. -/
noncomputable def deadZoneVoltage (vdz va : ℝ) : ℝ :=
  if |va| < vdz then 0 else va - Real.sign va * vdz

private lemma deadZoneVoltage_cases {vdz v : ℝ} (hvdz : 0 ≤ vdz) :
    (v < -vdz ∧ deadZoneVoltage vdz v = v + vdz) ∨
      (-vdz ≤ v ∧ v ≤ vdz ∧ deadZoneVoltage vdz v = 0) ∨
      (vdz < v ∧ deadZoneVoltage vdz v = v - vdz) := by
  by_cases hlt : v < -vdz
  · left
    have hneg : v < 0 := by linarith
    have habs : ¬(|v| < vdz) := by
      rw [abs_of_neg hneg]
      linarith
    refine ⟨hlt, ?_⟩
    simp [deadZoneVoltage, habs, Real.sign_of_neg hneg]
  · push Not at hlt
    by_cases hgt : vdz < v
    · right; right
      have hpos : 0 < v := by linarith
      have habs : ¬(|v| < vdz) := by
        rw [abs_of_pos hpos]
        linarith
      refine ⟨hgt, ?_⟩
      simp [deadZoneVoltage, habs, Real.sign_of_pos hpos]
    · push Not at hgt
      right; left
      refine ⟨hlt, hgt, ?_⟩
      dsimp only [deadZoneVoltage]
      split_ifs with habs
      · rfl
      · have habs_le : |v| ≤ vdz := abs_le.mpr ⟨hlt, hgt⟩
        have habs_eq : |v| = vdz := le_antisymm habs_le (not_lt.mp habs)
        rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
        · rw [abs_of_neg hv_neg] at habs_eq
          simp [Real.sign_of_neg hv_neg, ← habs_eq]
        · simp
        · rw [abs_of_pos hv_pos] at habs_eq
          rw [Real.sign_of_pos hv_pos]
          simp [habs_eq]

/-- At zero armature voltage, the dead-zone output vanishes for any $v_{\mathrm{dz}} \ge 0$. -/
theorem deadZoneVoltage_zero {vdz : ℝ} (hvdz : 0 ≤ vdz) :
    deadZoneVoltage vdz 0 = 0 := by
  rcases deadZoneVoltage_cases (v := 0) hvdz with ⟨h, _⟩ | ⟨_, _, h0⟩ | ⟨h, _⟩
  · linarith
  · exact h0
  · linarith

/-- Global 1-Lipschitz continuity of the dead-zone nonlinearity for any $v_{\mathrm{dz}} \ge 0$. -/
theorem deadZoneVoltage_lipschitz {vdz : ℝ} (hvdz : 0 ≤ vdz) (v₁ v₂ : ℝ) :
    |deadZoneVoltage vdz v₁ - deadZoneVoltage vdz v₂| ≤ |v₁ - v₂| := by
  rcases deadZoneVoltage_cases (v := v₁) hvdz with
      ⟨h1, heq1⟩ | ⟨h1a, h1b, heq1⟩ | ⟨h1, heq1⟩ <;>
    rcases deadZoneVoltage_cases (v := v₂) hvdz with
      ⟨h2, heq2⟩ | ⟨h2a, h2b, heq2⟩ | ⟨h2, heq2⟩ <;>
    rw [heq1, heq2]
  · simp
  · rw [sub_zero, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [zero_sub, abs_neg, abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith
  · simp
  · rw [zero_sub, abs_neg, abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  · rw [sub_zero, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  · simp [sub_sub_sub_cancel_right]

/-- Continuous-time state-space vector field of the nonlinear two-mass DC motor
(`content/example.tex:6-59`) on state
$x = (i_a, \theta_m, \omega_m, \theta_L, \omega_L) \in \mathbb{R}^5$, armature voltage input
$v_a \in \mathbb{R}$, and external load disturbance torque $T_d \in \mathbb{R}$. -/
noncomputable def dcMotorVectorField (p : DCMotorParams) (va Td : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => (deadZoneVoltage p.vdz va - p.Ra * x 0 - p.Km * x 2) / p.La
  | 1 => x 2
  | 2 =>
      let Ts := p.ks * (x 1 - x 3) + p.Bs * (x 2 - x 4)
      (p.Km * x 0 - Ts - p.Bm * x 2 - coulombFriction p.a0 p.b0 (x 2)) / p.Jm
  | 3 => x 4
  | 4 =>
      let Ts := p.ks * (x 1 - x 3) + p.Bs * (x 2 - x 4)
      (Ts - p.BL * x 4 - Td - coulombFriction p.a0 p.b0 (x 4)) / p.JL

/-- The origin $x = 0$ is an equilibrium of `dcMotorVectorField` under zero voltage and zero
disturbance torque whenever $v_{\mathrm{dz}} \ge 0$. -/
theorem dcMotorEquilibrium_zero (p : DCMotorParams) (hvdz : 0 ≤ p.vdz) :
    dcMotorVectorField p 0 0 0 = 0 := by
  ext i
  fin_cases i <;>
    simp [dcMotorVectorField, deadZoneVoltage_zero hvdz, coulombFriction]

end DCMotorModel

/-! ### Leaky-ReLU and Single-Hidden-Layer Neural Network Scaffoldings -/

section LeakyReluScaffolds

/-- Scalar leaky-ReLU activation $\phi_\alpha(x) = \max(\alpha x, x)$ with slope $\alpha$. -/
noncomputable def leakyRelu (α x : ℝ) : ℝ :=
  if x < 0 then α * x else x

/-- Componentwise leaky-ReLU activation on `EuclideanSpace ℝ ι`. -/
noncomputable def leakyReluVec {ι : Type*} (α : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ leakyRelu α (x.ofLp i))

/-- Scalar leaky ReLU vanishes at `0`. -/
@[simp, grind =]
theorem leakyRelu_zero (α : ℝ) : leakyRelu α 0 = 0 := by
  simp [leakyRelu]

/-- Vector leaky ReLU vanishes at `0`. -/
@[simp, grind =]
theorem leakyReluVec_zero {ι : Type*} (α : ℝ) :
    leakyReluVec α (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i
  simp [leakyReluVec]

private lemma leakyRelu_disk_scalar {α : ℝ} (x y : ℝ) :
    (leakyRelu α x - leakyRelu α y - ((1 + α) / 2) * (x - y)) ^ 2 ≤
      (((1 - α) / 2) * (x - y)) ^ 2 := by
  dsimp only [leakyRelu]
  split_ifs with hx hy hy
  · have hdiff : α * x - α * y - (1 + α) / 2 * (x - y) = -((1 - α) / 2 * (x - y)) := by ring
    rw [hdiff, neg_sq]
  · have h1 : (α * x - y - (1 + α) / 2 * (x - y)) ^ 2 =
        ((1 - α) / 2 * (x + y)) ^ 2 := by ring
    rw [h1]
    have hxy : (x + y) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    have hb2 : 0 ≤ ((1 - α) / 2) ^ 2 := sq_nonneg _
    calc
      ((1 - α) / 2 * (x + y)) ^ 2 = ((1 - α) / 2) ^ 2 * (x + y) ^ 2 := by ring
      _ ≤ ((1 - α) / 2) ^ 2 * (x - y) ^ 2 := mul_le_mul_of_nonneg_left hxy hb2
      _ = ((1 - α) / 2 * (x - y)) ^ 2 := by ring
  · have h1 : (x - α * y - (1 + α) / 2 * (x - y)) ^ 2 =
        ((1 - α) / 2 * (x + y)) ^ 2 := by ring
    rw [h1]
    have hxy : (x + y) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
    have hb2 : 0 ≤ ((1 - α) / 2) ^ 2 := sq_nonneg _
    calc
      ((1 - α) / 2 * (x + y)) ^ 2 = ((1 - α) / 2) ^ 2 * (x + y) ^ 2 := by ring
      _ ≤ ((1 - α) / 2) ^ 2 * (x - y) ^ 2 := mul_le_mul_of_nonneg_left hxy hb2
      _ = ((1 - α) / 2 * (x - y)) ^ 2 := by ring
  · have hdiff : x - y - (1 + α) / 2 * (x - y) = (1 - α) / 2 * (x - y) := by ring
    rw [hdiff]

/-- Componentwise leaky ReLU with slope $\alpha \in (0, 1]$ satisfies `IncrementalDiskBound`
centered at $(1 + \alpha)/2$ with radius $(1 - \alpha)/2$, yielding bi-Lipschitz constants
$(\mu, \nu) = (\alpha, 1)$ (`content/example.tex:104`). -/
theorem incrementalDiskBound_leakyReluVec {ι : Type*} [Fintype ι] {α : ℝ}
    (_hα_pos : 0 < α) (hα_le : α ≤ 1) :
    IncrementalDiskBound ((1 + α) / 2) ((1 - α) / 2) (leakyReluVec (ι := ι) α) := by
  rw [incrementalDiskBound_iff]
  intro x y
  have hsq : ‖leakyReluVec α x - leakyReluVec α y - ((1 + α) / 2) • (x - y)‖ ^ 2 ≤
      ((1 - α) / 2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, leakyReluVec,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      (leakyRelu α (x.ofLp i) - leakyRelu α (y.ofLp i) -
          (1 + α) / 2 * (x.ofLp i - y.ofLp i)) ^ 2
        ≤ ((1 - α) / 2 * (x.ofLp i - y.ofLp i)) ^ 2 :=
          leakyRelu_disk_scalar (x.ofLp i) (y.ofLp i)
      _ = ((1 - α) / 2) ^ 2 * (x.ofLp i - y.ofLp i) ^ 2 := by ring
  have hβ_nn : 0 ≤ (1 - α) / 2 := by linarith
  have hrhs_nn : 0 ≤ (1 - α) / 2 * ‖x - y‖ := mul_nonneg hβ_nn (norm_nonneg _)
  nlinarith [norm_nonneg (leakyReluVec α x - leakyReluVec α y - ((1 + α) / 2) • (x - y))]

/-- Specialization of `incrementalDiskBound_leakyReluVec` to the Section IV leaky-ReLU slope
interval $\alpha \in [0.01, 1]$ (`content/example.tex:104`). -/
theorem incrementalDiskBound_paperLeakyRelu {ι : Type*} [Fintype ι] {α : ℝ}
    (hα : α ∈ Set.Icc (0.01 : ℝ) 1) :
    IncrementalDiskBound ((1 + α) / 2) ((1 - α) / 2) (leakyReluVec (ι := ι) α) :=
  incrementalDiskBound_leakyReluVec (by linarith [hα.1]) hα.2

/-- Single-hidden-layer leaky-ReLU neural network scaffolding
$u \mapsto W_2 \phi_\alpha(W_1 u + b_1) + b_2$ (`content/example.tex:104`). -/
noncomputable def singleLayerNNScaffolding {ιin ιh ιout : Type*}
    [Fintype ιin] [Fintype ιh] [DecidableEq ιin] [DecidableEq ιh]
    (W₁ : Matrix ιh ιin ℝ) (b₁ : EuclideanSpace ℝ ιh)
    (W₂ : Matrix ιout ιh ℝ) (b₂ : EuclideanSpace ℝ ιout)
    (α : ℝ) (u : EuclideanSpace ℝ ιin) : EuclideanSpace ℝ ιout :=
  W₂.toEuclideanLin (leakyReluVec α (W₁.toEuclideanLin u + b₁)) + b₂

/-- Spectral-norm Lipschitz bound $\|W_2\|_2 \|W_1\|_2$ for `singleLayerNNScaffolding` when
$\alpha \in (0, 1]$ (`content/example.tex:104-105`). -/
theorem singleLayerNNScaffolding_lipschitz {ιin ιh ιout : Type*}
    [Fintype ιin] [Fintype ιh] [Fintype ιout]
    [DecidableEq ιin] [DecidableEq ιh]
    (W₁ : Matrix ιh ιin ℝ) (b₁ : EuclideanSpace ℝ ιh)
    (W₂ : Matrix ιout ιh ℝ) (b₂ : EuclideanSpace ℝ ιout)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (u₁ u₂ : EuclideanSpace ℝ ιin) :
    ‖singleLayerNNScaffolding W₁ b₁ W₂ b₂ α u₁ -
        singleLayerNNScaffolding W₁ b₁ W₂ b₂ α u₂‖ ≤
      ‖W₂‖ * ‖W₁‖ * ‖u₁ - u₂‖ := by
  have hdisk := incrementalDiskBound_leakyReluVec (ι := ιh) hα_pos hα_le
  have hβα : (1 - α) / 2 < (1 + α) / 2 := by linarith
  have hβ_nn : 0 ≤ (1 - α) / 2 := by linarith
  have hbl := biLipschitzWith_of_incrementalDiskBound hβα hβ_nn hdisk
  have hsub1 : (1 + α) / 2 - (1 - α) / 2 = α := by ring
  have hadd1 : (1 + α) / 2 + (1 - α) / 2 = 1 := by ring
  rw [hsub1, hadd1] at hbl
  have hLip := ((biLipschitzWith_iff_mul_norm_le hα_pos zero_le_one).mp hbl
    (W₁.toEuclideanLin u₁ + b₁) (W₁.toEuclideanLin u₂ + b₁)).2
  rw [one_mul, add_sub_add_right_eq_sub, ← map_sub] at hLip
  have hsub_nn : singleLayerNNScaffolding W₁ b₁ W₂ b₂ α u₁ -
      singleLayerNNScaffolding W₁ b₁ W₂ b₂ α u₂ =
      W₂.toEuclideanLin.toContinuousLinearMap
        (leakyReluVec α (W₁.toEuclideanLin u₁ + b₁) -
          leakyReluVec α (W₁.toEuclideanLin u₂ + b₁)) := by
    dsimp only [singleLayerNNScaffolding]
    rw [add_sub_add_right_eq_sub, ← map_sub]
    rfl
  rw [hsub_nn, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  calc
    ‖W₂.toEuclideanLin.toContinuousLinearMap
        (leakyReluVec α (W₁.toEuclideanLin u₁ + b₁) -
          leakyReluVec α (W₁.toEuclideanLin u₂ + b₁))‖
      ≤ ‖W₂.toEuclideanLin.toContinuousLinearMap‖ *
          ‖leakyReluVec α (W₁.toEuclideanLin u₁ + b₁) -
            leakyReluVec α (W₁.toEuclideanLin u₂ + b₁)‖ :=
        W₂.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖W₂.toEuclideanLin.toContinuousLinearMap‖ *
          ‖W₁.toEuclideanLin.toContinuousLinearMap (u₁ - u₂)‖ :=
        mul_le_mul_of_nonneg_left hLip (norm_nonneg _)
    _ ≤ ‖W₂.toEuclideanLin.toContinuousLinearMap‖ *
          (‖W₁.toEuclideanLin.toContinuousLinearMap‖ * ‖u₁ - u₂‖) :=
        mul_le_mul_of_nonneg_left
          (W₁.toEuclideanLin.toContinuousLinearMap.le_opNorm (u₁ - u₂)) (norm_nonneg _)
    _ = ‖W₂.toEuclideanLin.toContinuousLinearMap‖ *
          ‖W₁.toEuclideanLin.toContinuousLinearMap‖ * ‖u₁ - u₂‖ := by ring

/-- Componentwise leaky ReLU is Fréchet differentiable at every point whose coordinates are all
nonzero. -/
theorem differentiableAt_leakyReluVec {ι : Type*} [Finite ι] (α : ℝ)
    {z : EuclideanSpace ℝ ι} (hz : ∀ i, z.ofLp i ≠ 0) :
    DifferentiableAt ℝ (leakyReluVec α) z := by
  let _instFintype : Fintype ι := Fintype.ofFinite ι
  let toLpCLM : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ofLpCLM : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord :
      DifferentiableAt ℝ (fun w : EuclideanSpace ℝ ι ↦ fun i ↦ leakyRelu α (w.ofLp i)) z := by
    rw [differentiableAt_pi]
    intro i
    have hproj : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp ofLpCLM).differentiableAt
    rcases lt_or_gt_of_ne (hz i) with hneg | hpos
    · have hev : (fun w : EuclideanSpace ℝ ι ↦ leakyRelu α (w.ofLp i)) =ᶠ[nhds z]
          fun w ↦ α * w.ofLp i := by
        have hopen : IsOpen {w : EuclideanSpace ℝ ι | w.ofLp i < 0} :=
          isOpen_lt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
            ofLpCLM).continuous continuous_const
        filter_upwards [hopen.mem_nhds hneg] with w hw
        simp [leakyRelu, hw]
      exact (hproj.const_mul α).congr_of_eventuallyEq hev
    · have hev : (fun w : EuclideanSpace ℝ ι ↦ leakyRelu α (w.ofLp i)) =ᶠ[nhds z]
          fun w ↦ w.ofLp i := by
        have hopen : IsOpen {w : EuclideanSpace ℝ ι | (0 : ℝ) < w.ofLp i} :=
          isOpen_lt continuous_const
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp ofLpCLM).continuous
        filter_upwards [hopen.mem_nhds hpos] with w hw
        simp [leakyRelu, not_lt.mpr hw.le]
      exact hproj.congr_of_eventuallyEq hev
  exact toLpCLM.differentiableAt.comp z hcoord

end LeakyReluScaffolds

/-! ### Non-Degenerate Coupled 2D SSM Joint Witness for Theorems 0–3 -/

section JointNonDegenerateWitness

/-- Non-diagonal coupled 2D state matrix
$A = \begin{pmatrix} 1/2 & 1/4 \\ 0 & 1/2 \end{pmatrix}$. -/
noncomputable def coupled2DA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2]

/-- Input matrix $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ for `coupled2DSSM`. -/
noncomputable def coupled2DB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![(0 : ℝ); 1]

/-- Output matrix $C = \begin{pmatrix} 1 & 0 \end{pmatrix}$ for `coupled2DSSM`. -/
noncomputable def coupled2DC : Matrix (Fin 1) (Fin 2) ℝ :=
  !![(1 : ℝ), 0]

/-- Non-diagonal 2D coupled structured state-space model with leaky-ReLU scaffoldings
$\mathcal{S}_u = \mathcal{S}_y = \phi_{1/2}$ ($\mu = 1/2$, $\nu = 1$, $\alpha = 3/4$,
$\beta = 1/4$). -/
noncomputable def coupled2DSSM :
    StructuredStateSpace (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  A := coupled2DA
  B := coupled2DB
  C := coupled2DC
  D := 0
  Su := leakyReluVec (1 / 2)
  Sy := leakyReluVec (1 / 2)

/-- The pair `(coupled2DSSM.A, coupled2DSSM.B)` is Kalman controllable: every $x \in \mathbb{R}^2$
is spanned by $B e_0 = (0, 1)^\top$ and $A B (4 e_0) = (1, 2)^\top$. -/
theorem coupled2DSSM_controllable :
    Matrix.IsControllable coupled2DSSM.A coupled2DSSM.B := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hb0 : (coupled2DA ^ 0 * coupled2DB) *ᵥ (![(1 : ℝ)]) ∈
      Matrix.reachableSubmodule coupled2DA coupled2DB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule coupled2DA coupled2DB 0 (![(1 : ℝ)])
  have hb1 : (coupled2DA ^ 1 * coupled2DB) *ᵥ (![(4 : ℝ)]) ∈
      Matrix.reachableSubmodule coupled2DA coupled2DB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule coupled2DA coupled2DB 1 (![(4 : ℝ)])
  have hx_eq : x = x 0 • ((coupled2DA ^ 1 * coupled2DB) *ᵥ (![(4 : ℝ)])) +
      (x 1 - 2 * x 0) • ((coupled2DA ^ 0 * coupled2DB) *ᵥ (![(1 : ℝ)])) := by
    ext i
    fin_cases i
    · simp [coupled2DA, coupled2DB]
    · simp [coupled2DA, coupled2DB]; ring
  change x ∈ Matrix.reachableSubmodule coupled2DA coupled2DB
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb1) (Submodule.smul_mem _ _ hb0)

/-- The pair `(coupled2DSSM.A, coupled2DSSM.C)` is Kalman observable: $C x = 0$ and $C A x = 0$
force $x_0 = 0$ and $(1/2) x_0 + (1/4) x_1 = 0$, hence $x = 0$. -/
theorem coupled2DSSM_observable :
    Matrix.IsObservable coupled2DSSM.A coupled2DSSM.C := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hx0 : x 0 = 0 := by
    have h0 := congrFun (hx 0) 0
    simpa [coupled2DSSM, coupled2DA, coupled2DC, mulVec, dotProduct] using h0
  have hx1 : 2⁻¹ * x 0 + 4⁻¹ * x 1 = 0 := by
    have h1 := congrFun (hx 1) 0
    simpa [coupled2DSSM, coupled2DA, coupled2DC, mulVec, dotProduct] using h1
  ext i
  fin_cases i
  · exact hx0
  · dsimp; linarith

/-- Explicit feasible solution $(P, Y, X, \sigma, \rho_c) = (I_2, I_2, [0 \;\; -2/3], 1/2, 1/16)$
to the state-feedback LMI (`eq:state_fbk_LMI`) for `coupled2DSSM`. -/
theorem coupled2DSSM_stateFeedback_feasible :
    StateFeedbackLMIFeasible coupled2DSSM.A coupled2DSSM.B
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      !![(0 : ℝ), -2 / 3] (1 / 2) 1 (1 / 2) (1 / 16) := by
  rw [stateFeedbackLMIFeasible_iff]
  refine ⟨Matrix.PosDef.one, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  set M := stateFeedbackLMIMatrix coupled2DSSM.A coupled2DSSM.B
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    !![(0 : ℝ), -2 / 3] (1 / 2) 1 (1 / 2) (1 / 16)
  have hsymm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [M, stateFeedbackLMIMatrix_def, coupled2DSSM, coupled2DA, coupled2DB,
        Matrix.vecHead, Function.swap]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  set a : ℝ := v (Sum.inl (Sum.inl 0))
  set b : ℝ := v (Sum.inl (Sum.inl 1))
  set c : ℝ := v (Sum.inl (Sum.inr 0))
  set d : ℝ := v (Sum.inl (Sum.inr 1))
  set e : ℝ := v (Sum.inr 0)
  have hquad : star v ⬝ᵥ M *ᵥ v =
      (1 / 8 : ℝ) * a ^ 2 + (7 / 16 : ℝ) * b ^ 2 +
        (c + (1 / 2 : ℝ) * a) ^ 2 + (1 / 9 : ℝ) * (d + (9 / 4 : ℝ) * a) ^ 2 +
        (8 / 9 : ℝ) * (d - (3 / 16 : ℝ) * e) ^ 2 + (15 / 32 : ℝ) * e ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [M, stateFeedbackLMIMatrix_def, coupled2DSSM, coupled2DA, coupled2DB,
      Matrix.vecHead, Function.swap, a, b, c, d, e]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hnn_a := sq_nonneg a
  have hnn_b := sq_nonneg b
  have hnn_c := sq_nonneg (c + (1 / 2 : ℝ) * a)
  have hnn_d1 := sq_nonneg (d + (9 / 4 : ℝ) * a)
  have hnn_d2 := sq_nonneg (d - (3 / 16 : ℝ) * e)
  have hnn_e := sq_nonneg e
  have ha2 : a ^ 2 = 0 := by linarith
  have hb2 : b ^ 2 = 0 := by linarith
  have he2 : e ^ 2 = 0 := by linarith
  have hc2 : (c + (1 / 2 : ℝ) * a) ^ 2 = 0 := by linarith
  have hd2 : (d + (9 / 4 : ℝ) * a) ^ 2 = 0 := by linarith
  have ha : a = 0 := sq_eq_zero_iff.mp ha2
  have hb : b = 0 := sq_eq_zero_iff.mp hb2
  have he : e = 0 := sq_eq_zero_iff.mp he2
  have hc0 : c + (1 / 2 : ℝ) * a = 0 := sq_eq_zero_iff.mp hc2
  have hd0 : d + (9 / 4 : ℝ) * a = 0 := sq_eq_zero_iff.mp hd2
  have hc : c = 0 := by linarith
  have hd : d = 0 := by linarith
  apply hv
  ext i
  rcases i with (i | i) | i
  · fin_cases i
    · exact ha
    · exact hb
  · fin_cases i
    · exact hc
    · exact hd
  · fin_cases i
    exact he

/-- Explicit feasible solution
$(Q, U, V, \eta, \rho_o) = (I_2, I_2, \binom{-2/3}{0}, 1/2, 1/16)$
to the state-observer LMI (`eq:state_obs_LMI`) for `coupled2DSSM`. -/
theorem coupled2DSSM_stateObserver_feasible :
    StateObserverLMIFeasible coupled2DSSM.A coupled2DSSM.C
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      !![(-2 / 3 : ℝ); 0] (1 / 2) 1 (1 / 2) (1 / 16) := by
  rw [stateObserverLMIFeasible_iff]
  refine ⟨Matrix.PosDef.one, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  set M := stateObserverLMIMatrix coupled2DSSM.A coupled2DSSM.C
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    !![(-2 / 3 : ℝ); 0] (1 / 2) 1 (1 / 2) (1 / 16)
  have hsymm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [M, stateObserverLMIMatrix_def, coupled2DSSM, coupled2DA, coupled2DC,
        Matrix.mul_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  set a : ℝ := v (Sum.inl (Sum.inl 0))
  set b : ℝ := v (Sum.inl (Sum.inl 1))
  set c : ℝ := v (Sum.inl (Sum.inr 0))
  set d : ℝ := v (Sum.inl (Sum.inr 1))
  set e : ℝ := v (Sum.inr 0)
  have hquad : star v ⬝ᵥ M *ᵥ v =
      (7 / 16 : ℝ) * a ^ 2 + (1 / 8 : ℝ) * b ^ 2 +
        (d + (1 / 2 : ℝ) * b) ^ 2 + (1 / 9 : ℝ) * (c + (9 / 4 : ℝ) * b) ^ 2 +
        (8 / 9 : ℝ) * (c - (3 / 16 : ℝ) * e) ^ 2 + (15 / 32 : ℝ) * e ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [M, stateObserverLMIMatrix_def, coupled2DSSM, coupled2DA, coupled2DC,
      Matrix.mul_apply, a, b, c, d, e]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hnn_a := sq_nonneg a
  have hnn_b := sq_nonneg b
  have hnn_d := sq_nonneg (d + (1 / 2 : ℝ) * b)
  have hnn_c1 := sq_nonneg (c + (9 / 4 : ℝ) * b)
  have hnn_c2 := sq_nonneg (c - (3 / 16 : ℝ) * e)
  have hnn_e := sq_nonneg e
  have ha2 : a ^ 2 = 0 := by linarith
  have hb2 : b ^ 2 = 0 := by linarith
  have he2 : e ^ 2 = 0 := by linarith
  have hd2 : (d + (1 / 2 : ℝ) * b) ^ 2 = 0 := by linarith
  have hc2 : (c + (9 / 4 : ℝ) * b) ^ 2 = 0 := by linarith
  have ha : a = 0 := sq_eq_zero_iff.mp ha2
  have hb : b = 0 := sq_eq_zero_iff.mp hb2
  have he : e = 0 := sq_eq_zero_iff.mp he2
  have hd0 : d + (1 / 2 : ℝ) * b = 0 := sq_eq_zero_iff.mp hd2
  have hc0 : c + (9 / 4 : ℝ) * b = 0 := sq_eq_zero_iff.mp hc2
  have hd : d = 0 := by linarith
  have hc : c = 0 := by linarith
  apply hv
  ext i
  rcases i with (i | i) | i
  · fin_cases i
    · exact ha
    · exact hb
  · fin_cases i
    · exact hc
    · exact hd
  · fin_cases i
    exact he

/-- Joint non-vacuity witness on `coupled2DSSM`: on a single non-diagonal, nonlinear, coupled 2D
structured state-space model with leaky-ReLU scaffoldings ($\alpha = 1/2$), local controllability
and local observability hold along all regular trajectories (Theorems 0a and 0b), both synthesis
LMIs are feasible (Theorems 1 and 2), and the output-feedback closed-loop trajectories
$(x_k, \hat{x}_k)$ converge exponentially to the origin for all initial states (Theorem 3,
`separation_principle_origin`). -/
theorem coupled2DSSM_joint_separation_witness :
    (∀ (u : ℕ → EuclideanSpace ℝ (Fin 1)),
      (∀ k, (u k).ofLp 0 ≠ 0) → coupled2DSSM.IsLocallyControllableAlong u) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 1)),
        (∀ k, (coupled2DSSM.preOutputAt (coupled2DSSM.stateTraj x₀ u k) (u k)).ofLp 0 ≠ 0) →
        coupled2DSSM.IsLocallyObservableAlong x₀ u) ∧
      let K := stateFeedbackGain (1 : Matrix (Fin 2) (Fin 2) ℝ) !![(0 : ℝ), -2 / 3]
      let L := stateObserverGain (1 : Matrix (Fin 2) (Fin 2) ℝ) !![(-2 / 3 : ℝ); 0]
      let γ := (max (Real.sqrt (1 - (1 / 16 : ℝ))) (Real.sqrt (1 - (1 / 16 : ℝ))) + 1) / 2
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ C_x C_hat : ℝ, 0 < C_x ∧ 0 < C_hat ∧
          ∀ (x₀ xHat₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
            ‖outputFeedbackStateTraj coupled2DSSM K L x₀ xHat₀ k‖ ≤
                C_x * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k ∧
              ‖outputFeedbackEstTraj coupled2DSSM K L x₀ xHat₀ k‖ ≤
                C_hat * (‖x₀‖ + ‖xHat₀ - x₀‖) * γ ^ k := by
  have hSu : IncrementalDiskBound (((1 : ℝ) + 1 / 2) / 2) ((1 - 1 / 2) / 2) coupled2DSSM.Su :=
    incrementalDiskBound_leakyReluVec (by norm_num) (by norm_num)
  have hSy : IncrementalDiskBound (((1 : ℝ) + 1 / 2) / 2) ((1 - 1 / 2) / 2) coupled2DSSM.Sy :=
    incrementalDiskBound_leakyReluVec (by norm_num) (by norm_num)
  have hSu_bl :
      BiLipschitzWith (Real.toNNReal (1 / 2 : ℝ)⁻¹) (Real.toNNReal 1) coupled2DSSM.Su := by
    have hbl := biLipschitzWith_of_incrementalDiskBound (by norm_num) (by norm_num) hSu
    have h1 : Real.toNNReal (((1 : ℝ) + 1 / 2) / 2 - (1 - 1 / 2) / 2)⁻¹ =
        Real.toNNReal (1 / 2 : ℝ)⁻¹ := by congr 1; norm_num
    have h2 : Real.toNNReal (((1 : ℝ) + 1 / 2) / 2 + (1 - 1 / 2) / 2) =
        Real.toNNReal 1 := by congr 1; norm_num
    rwa [h1, h2] at hbl
  have hSy_bl :
      BiLipschitzWith (Real.toNNReal (1 / 2 : ℝ)⁻¹) (Real.toNNReal 1) coupled2DSSM.Sy := by
    have hbl := biLipschitzWith_of_incrementalDiskBound (by norm_num) (by norm_num) hSy
    have h1 : Real.toNNReal (((1 : ℝ) + 1 / 2) / 2 - (1 - 1 / 2) / 2)⁻¹ =
        Real.toNNReal (1 / 2 : ℝ)⁻¹ := by congr 1; norm_num
    have h2 : Real.toNNReal (((1 : ℝ) + 1 / 2) / 2 + (1 - 1 / 2) / 2) =
        Real.toNNReal 1 := by congr 1; norm_num
    rwa [h1, h2] at hbl
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    refine coupled2DSSM.isLocallyControllableAlong_of_isControllable_sameDim
      coupled2DSSM_controllable (by norm_num) (by norm_num) hSu_bl fun k ↦ ?_
    exact differentiableAt_leakyReluVec (1 / 2) fun i ↦ by
      fin_cases i
      exact hu k
  · intro x₀ u hy
    refine coupled2DSSM.isLocallyObservableAlong_of_isObservable
      coupled2DSSM_observable (by norm_num) (by norm_num) hSy_bl fun k ↦ ?_
    exact differentiableAt_leakyReluVec (1 / 2) fun i ↦ by
      fin_cases i
      exact hy k
  · exact separation_principle_origin
      coupled2DSSM_stateFeedback_feasible (by norm_num) (by norm_num) hSu
      (leakyReluVec_zero (1 / 2))
      coupled2DSSM_stateObserver_feasible (by norm_num) hSy

end JointNonDegenerateWitness

end Papers.arxiv_2604_07069

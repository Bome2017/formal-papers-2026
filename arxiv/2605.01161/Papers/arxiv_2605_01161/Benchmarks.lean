module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanta Ban, Seddik M. Djouadi, Kevin
   Tomsovic, "Distributed Attraction-Repulsion Potential for Multi-Agent Formation Control",
   arXiv:2605.01161 (v1), https://arxiv.org/abs/2605.01161v1, DOI:
   https://doi.org/10.1109/ACC62118.2026.11615769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01161.Convergence
public import Papers.arxiv_2605_01161.Formations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Section IV Numerical Benchmarks, Linearized Exponential Decay, and Non-Vacuity Witnesses

This module formalizes the analytical benchmark predictions of Section IV ("Implementation and
Numerical Experiments") of Hemanta Ban, Seddik M. Djouadi, and Kevin Tomsovic, *"Distributed
Attraction-Repulsion Potential for Multi-Agent Formation Control"* (`arXiv:2605.01161v1`), under
standard Lean axioms:

1. **Table I simulation parameters and decimal brackets**: agent mass $m = 1$, potential depth
   $a = 1$, damping coefficient $\gamma = 4/5$, bubble radius $q = 1/4$, collision distance
   $\sigma = 1/2 = 2q$, and equilibrium separation $r^* = 2^{1/6}\sigma \in (0.5612, 0.5613)$.
2. **Two-agent, three-agent, and eight-agent benchmark bounds** (Sections IV-A through IV-D):
   Section IV-A initial energy bracket $\phi(1/2, 0.7296) \in (-0.3715, -0.3714)$ and exact-$E_0$
   collision lower bound $r_{\min}^{\mathrm{theory}} \in (0.5086, 0.5087)$, equilibrium energies
   ($E_\infty = -1$ for $N = 2$, $E_\infty = -3$ for the equilateral triangle,
   $E_\infty = -5547/2731 \in (-2.0312, -2.0311)$ for the collinear formation), collinear
   equilibrium separation brackets ($r_{12} = r_{23} \in (0.5605, 0.5606)$ and
   $r_{13} \in (1.1210, 1.1211)$), interaction count $\binom{8}{2} = 28$, and theoretical minimum
   collision bounds for $N = 2$ and $N = 8$ ($E_0 = -7.4258$).
3. **Linearized state-space dynamics and damped harmonic oscillator decay** (Section IV-E): exact
   Fréchet derivative `twoAgentEquilibriumLinearization` of `ljStateVectorField` at any two-agent
   equilibrium $(\mathbf{x}^\star, 0) \in \Omega_e$
   (`hasFDerivAt_ljStateVectorField_two_equilibrium`), pair-distance differential
   (`hasFDerivAt_pairDist_two`), derivation of the scalar damped oscillator ODE
   $m\ddot{\eta} + \gamma\dot{\eta} + \lambda_{\min}(H)\eta = 0$ along the equilibrium separation
   axis (`hasDerivAt_separationProj_of_linearized_twoAgent`), exact underdamped decay envelope
   $|\eta(t)| \le C_0 e^{-(\gamma/(2m)) t}$ (`abs_le_exp_neg_decay_of_damped_oscillator`,
   `linearized_twoAgent_separation_mode_decay`), all-regimes (underdamped, critically damped, and
   overdamped) exponential decay at rate $\alpha = \min\{\gamma/(2m),\, \lambda/\gamma\}$
   (`abs_le_exp_neg_min_decay_of_damped_oscillator`,
   `linearized_twoAgent_separation_mode_decay_all_regimes`), and verification that the Table I
   two-agent Hessian eigenvalue $\lambda_{\min}(H) = 2\phi''(\sigma, r^*) \in (457.17, 457.18)$
   satisfies $\lambda_{\min}(H)/\gamma \in (571.46, 571.47)$ and yields
   $\alpha^{\mathrm{theory}} = \min\{\gamma/(2m),\, \lambda_{\min}(H)/\gamma\} = 2/5 = 0.4000$.
4. **Intended-domain non-vacuity witnesses**: joint instantiations of Lemma II.1
   (`lemma_gwp_global_well_posedness`) and Theorem III.1 (`theorem_Th1_convergence_to_equilibrium`),
   including both stationary equilibria and a **genuinely non-stationary** two-agent trajectory
   initialized at the Section IV-A separation $r_{12}(0) = 0.7296$ whose boundedness is proved from
   center-of-mass conservation and negative initial energy $E_0 < 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_01161

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Table I Simulation Parameters and Benchmark Bounds -/

section NumericalBenchmarks

/-- Table I simulation parameter: agent mass $m = 1.0$. -/
def benchmarkMass : ℝ := 1

/-- Table I simulation parameter: potential depth $a = 1.0$. -/
def benchmarkDepth : ℝ := 1

/-- Table I simulation parameter: damping coefficient $\gamma = 0.8 = 4 / 5$. -/
def benchmarkDamping : ℝ := 4 / 5

/-- Table I simulation parameter: bubble radius $q = 0.25 = 1 / 4$. -/
def benchmarkBubbleRadius : ℝ := 1 / 4

/-- Table I simulation parameter: collision distance $\sigma = 0.50 = 1 / 2$. -/
def benchmarkSigma : ℝ := 1 / 2

/-- Table I simulation parameter: equilibrium distance $r^* = 2^{1/6}\sigma$ for $\sigma = 1 / 2$.
-/
def benchmarkEquilibriumDist : ℝ := ljEquilibriumDist benchmarkSigma

/-- Positivity of `benchmarkMass`. -/
lemma benchmarkMass_pos : 0 < benchmarkMass := by unfold benchmarkMass; norm_num

/-- Positivity of `benchmarkDepth`. -/
lemma benchmarkDepth_pos : 0 < benchmarkDepth := by unfold benchmarkDepth; norm_num

/-- Positivity of `benchmarkDamping`. -/
lemma benchmarkDamping_pos : 0 < benchmarkDamping := by unfold benchmarkDamping; norm_num

/-- Positivity of `benchmarkBubbleRadius`. -/
lemma benchmarkBubbleRadius_pos : 0 < benchmarkBubbleRadius := by
  unfold benchmarkBubbleRadius; norm_num

/-- Positivity of `benchmarkSigma`. -/
lemma benchmarkSigma_pos : 0 < benchmarkSigma := by unfold benchmarkSigma; norm_num

/-- Positivity of `benchmarkEquilibriumDist`. -/
lemma benchmarkEquilibriumDist_pos : 0 < benchmarkEquilibriumDist :=
  ljEquilibriumDist_pos benchmarkSigma_pos

/-- Consistency between the Table I bubble radius $q = 0.25$ and contact distance
$\sigma = 2 q = 0.50$. -/
theorem benchmarkSigma_eq_two_mul_bubbleRadius :
    benchmarkSigma = 2 * benchmarkBubbleRadius := by
  unfold benchmarkSigma benchmarkBubbleRadius; norm_num

/-- Decimal bracket $0.5612 < r^* < 0.5613$ for the Table I equilibrium distance
$r^* = 2^{1/6} \cdot (1/2) \approx 0.56123$. -/
theorem benchmarkEquilibriumDist_bounds :
    (5612 / 10000 : ℝ) < benchmarkEquilibriumDist ∧
      benchmarkEquilibriumDist < (5613 / 10000 : ℝ) := by
  have hpos := benchmarkEquilibriumDist_pos
  have h6 : benchmarkEquilibriumDist ^ 6 = 1 / 32 := by
    rw [benchmarkEquilibriumDist, ljEquilibriumDist_pow_six, benchmarkSigma]
    norm_num
  constructor
  · rw [← pow_lt_pow_iff_left₀ (by norm_num) hpos.le (by norm_num : 6 ≠ 0), h6]
    norm_num
  · rw [← pow_lt_pow_iff_left₀ hpos.le (by norm_num) (by norm_num : 6 ≠ 0), h6]
    norm_num

/-- In the Table I benchmark ($a = 1$, $\sigma = 1/2$), the two-agent ($N = 2$) asymptotic
equilibrium potential energy is $E_\infty = -1$. -/
theorem benchmark_twoAgent_equilibrium_potential {d : ℕ} {x : Config 2 d}
    (hx : (x, (0 : Config 2 d)) ∈ equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma)) :
    totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma) x = -1 := by
  rw [totalPotential_two_equilibrium benchmarkDepth_pos benchmarkSigma_pos rfl hx, benchmarkDepth]

/-- Section IV-A initial energy bracket for two agents initialized at rest with separation
$r_{12}(0) = 0.7296 > \sigma = 1/2$ and $a = 1$:
$\phi(1/2, 0.7296) \in (-0.3715, -0.3714)$ (consistent with the printed value $E_0 = -0.3714$ to
four decimal places, exact value $\approx -0.37143133$). -/
theorem benchmark_twoAgent_initial_energy_bounds :
    -(3715 / 10000 : ℝ) < ljPairPotential benchmarkDepth benchmarkSigma (7296 / 10000) ∧
      ljPairPotential benchmarkDepth benchmarkSigma (7296 / 10000) < -(3714 / 10000 : ℝ) := by
  rw [ljPairPotential_def, benchmarkDepth, benchmarkSigma]
  norm_num

/-- For any two-agent rest state $(\mathbf{x}_0, 0)$ at separation $r_{01} = 0.7296$ under Table I
parameters ($a = 1, \sigma = 1/2$), the initial total mechanical energy $E_0$ equals
`ljPairPotential benchmarkDepth benchmarkSigma (7296 / 10000) ∈ (-0.3715, -0.3714)`. -/
theorem benchmark_twoAgent_initial_totalEnergy_bounds {d : ℕ} {x₀ : Config 2 d}
    (hr : pairDist x₀ 0 1 = 7296 / 10000) :
    let E₀ := totalEnergy (fun _ ↦ benchmarkMass) benchmarkDepth (fun _ _ ↦ benchmarkSigma)
      (x₀, (0 : Config 2 d));
    -(3715 / 10000 : ℝ) < E₀ ∧ E₀ < -(3714 / 10000 : ℝ) := by
  intro E₀
  have hE₀ : E₀ = ljPairPotential benchmarkDepth benchmarkSigma (7296 / 10000) := by
    dsimp only [E₀]
    rw [totalEnergy_def, kineticEnergy_zero, zero_add, totalPotential_two_eq, hr]
  rw [hE₀]
  exact benchmark_twoAgent_initial_energy_bounds

/-- Section IV-A theoretical collision lower bound for $N = 2$ with $a = 1$, $\sigma = 1/2$, and
$E_0 = -0.3714$: $r_{\min}^{\mathrm{theory}} \in (0.5085, 0.5088)$, strictly exceeding $\sigma$. -/
theorem benchmark_twoAgent_collisionLowerBound_bounds :
    benchmarkSigma < collisionLowerBound 2 benchmarkDepth benchmarkSigma (-3714 / 10000) ∧
      (5085 / 10000 : ℝ) < collisionLowerBound 2 benchmarkDepth benchmarkSigma (-3714 / 10000) ∧
      collisionLowerBound 2 benchmarkDepth benchmarkSigma (-3714 / 10000) < (5088 / 10000 : ℝ) := by
  set r := collisionLowerBound 2 benchmarkDepth benchmarkSigma (-3714 / 10000)
  have hbase_pos : (0 : ℝ) < (2 * benchmarkDepth * benchmarkSigma ^ 12) /
      (-3714 / 10000 + 2 * benchmarkDepth * (Nat.choose 2 2 : ℝ)) := by
    have hch : Nat.choose 2 2 = 1 := by decide
    rw [hch, benchmarkDepth, benchmarkSigma]; norm_num
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hbase_pos _
  have hr12 : r ^ 12 = (2 * (1 / 2 : ℝ) ^ 12) / (-3714 / 10000 + 2) := by
    have hch : Nat.choose 2 2 = 1 := by decide
    dsimp only [r]
    rw [collisionLowerBound_def, ← Real.rpow_natCast _ 12, ← Real.rpow_mul hbase_pos.le]
    rw [hch, benchmarkDepth, benchmarkSigma]
    norm_num
  have hgt : (5085 / 10000 : ℝ) < r := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) hr_pos.le (by norm_num : 12 ≠ 0), hr12]
    norm_num
  have hlt : r < (5088 / 10000 : ℝ) := by
    rw [← pow_lt_pow_iff_left₀ hr_pos.le (by norm_num) (by norm_num : 12 ≠ 0), hr12]
    norm_num
  refine ⟨?_, hgt, hlt⟩
  unfold benchmarkSigma
  linarith

/-- Section IV-A theoretical collision lower bound evaluated at the exact initial energy
$E_0 = \phi(1/2, 0.7296) \approx -0.37143133$ for $N = 2$ with $a = 1$ and $\sigma = 1/2$:
$r_{\min}^{\mathrm{theory}}(E_0) \in (0.5086, 0.5087)$, strictly exceeding $\sigma = 0.50$ (exact
value $\approx 0.5086339$, rounding in the fourth decimal place to $0.5086$ rather than the
printed $0.5085$ on line 589). -/
theorem benchmark_twoAgent_collisionLowerBound_exact_bounds :
    let E₀ := ljPairPotential benchmarkDepth benchmarkSigma (7296 / 10000)
    benchmarkSigma < collisionLowerBound 2 benchmarkDepth benchmarkSigma E₀ ∧
      (5086 / 10000 : ℝ) < collisionLowerBound 2 benchmarkDepth benchmarkSigma E₀ ∧
      collisionLowerBound 2 benchmarkDepth benchmarkSigma E₀ < (5087 / 10000 : ℝ) := by
  intro E₀
  set r := collisionLowerBound 2 benchmarkDepth benchmarkSigma E₀
  obtain ⟨hE_lo, hE_hi⟩ := benchmark_twoAgent_initial_energy_bounds
  change -(3715 / 10000 : ℝ) < E₀ at hE_lo
  change E₀ < -(3714 / 10000 : ℝ) at hE_hi
  have hch : Nat.choose 2 2 = 1 := by decide
  have hden_eq : E₀ + 2 * benchmarkDepth * (Nat.choose 2 2 : ℝ) = E₀ + 2 := by
    rw [hch, benchmarkDepth]; ring
  have hnum_eq : 2 * benchmarkDepth * benchmarkSigma ^ 12 = 2 * (1 / 2 : ℝ) ^ 12 := by
    rw [benchmarkDepth, benchmarkSigma, mul_one]
  have hden_lo : (16285 / 10000 : ℝ) < E₀ + 2 := by linarith
  have hden_hi : E₀ + 2 < (16286 / 10000 : ℝ) := by linarith
  have hden_pos : 0 < E₀ + 2 := by linarith
  have hbase_pos : 0 < (2 * benchmarkDepth * benchmarkSigma ^ 12) /
      (E₀ + 2 * benchmarkDepth * (Nat.choose 2 2 : ℝ)) := by
    rw [hden_eq, hnum_eq]
    exact div_pos (by norm_num) hden_pos
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hbase_pos _
  have hr12 : r ^ 12 = (2 * (1 / 2 : ℝ) ^ 12) / (E₀ + 2) := by
    dsimp only [r]
    rw [collisionLowerBound_def, ← Real.rpow_natCast _ 12, ← Real.rpow_mul hbase_pos.le,
      show ((1 : ℝ) / 12) * ((12 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, hden_eq, hnum_eq]
  have hinv_lo : (2 * (1 / 2 : ℝ) ^ 12) / (16286 / 10000 : ℝ) < r ^ 12 := by
    rw [hr12]
    exact div_lt_div_of_pos_left (by norm_num) hden_pos hden_hi
  have hinv_hi : r ^ 12 < (2 * (1 / 2 : ℝ) ^ 12) / (16285 / 10000 : ℝ) := by
    rw [hr12]
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_lo
  have hgt : (5086 / 10000 : ℝ) < r := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) hr_pos.le (by norm_num : 12 ≠ 0)]
    exact lt_trans (by norm_num) hinv_lo
  have hlt : r < (5087 / 10000 : ℝ) := by
    rw [← pow_lt_pow_iff_left₀ hr_pos.le (by norm_num) (by norm_num : 12 ≠ 0)]
    exact lt_trans hinv_hi (by norm_num)
  refine ⟨?_, hgt, hlt⟩
  unfold benchmarkSigma
  linarith

/-- In the Table I benchmark ($a = 1$, $\sigma = 1/2$), the three-agent ($N = 3$) equilateral
triangle equilibrium potential energy is $E_\infty = -3$. -/
theorem benchmark_threeAgent_equilateral_potential :
    totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
      (equilateralTriangleConfig benchmarkEquilibriumDist) = -3 := by
  rw [benchmarkEquilibriumDist,
    totalPotential_equilateralTriangleConfig_equilibrium benchmarkDepth benchmarkSigma_pos,
    benchmarkDepth]
  ring

/-- In the Table I benchmark ($a = 1$, $\sigma = 1/2$), the three-agent ($N = 3$) collinear
equilibrium potential energy equals the exact rational $-5547 / 2731 \in (-2.0312, -2.0311)$. -/
theorem benchmark_threeAgent_collinear_potential_eq :
    totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
        (collinearThreeConfig (collinearEquilibriumSpacing benchmarkSigma)) = -(5547 / 2731) ∧
      -(20312 / 10000 : ℝ) < totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
        (collinearThreeConfig (collinearEquilibriumSpacing benchmarkSigma)) ∧
      totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
        (collinearThreeConfig (collinearEquilibriumSpacing benchmarkSigma)) <
        -(20311 / 10000 : ℝ) := by
  have heq : totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
      (collinearThreeConfig (collinearEquilibriumSpacing benchmarkSigma)) = -(5547 / 2731) := by
    rw [totalPotential_collinearThreeConfig_equilibrium benchmarkDepth benchmarkSigma_pos,
      benchmarkDepth]
    ring
  rw [heq]
  norm_num

/-- In the Table I benchmark ($a = 1$, $\sigma = 1/2$), the three-agent ($N = 3$) collinear
equilibrium potential energy satisfies $-3 < U(\mathbf{x}_{\mathrm{col}}) < 0$. -/
theorem benchmark_threeAgent_collinear_potential_bounds :
    -3 < totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
        (collinearThreeConfig (collinearEquilibriumSpacing benchmarkSigma)) ∧
      totalPotential benchmarkDepth (fun _ _ ↦ benchmarkSigma)
        (collinearThreeConfig (collinearEquilibriumSpacing benchmarkSigma)) < 0 := by
  rw [benchmark_threeAgent_collinear_potential_eq.1]
  norm_num

/-- In the Table I benchmark ($\sigma = 1/2$), the three-agent collinear equilibrium distances
satisfy $r_{12} = r_{23} \in (0.5605, 0.5606)$ and $r_{13} \in (1.1210, 1.1211)$. -/
theorem benchmark_threeAgent_collinear_dist_bounds :
    (5605 / 10000 : ℝ) < collinearEquilibriumSpacing benchmarkSigma ∧
      collinearEquilibriumSpacing benchmarkSigma < (5606 / 10000 : ℝ) ∧
      (11210 / 10000 : ℝ) < 2 * collinearEquilibriumSpacing benchmarkSigma ∧
      2 * collinearEquilibriumSpacing benchmarkSigma < (11211 / 10000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := collinearEquilibriumSpacing_bounds benchmarkSigma_pos
  unfold benchmarkSigma at hlo hhi ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For the Section IV-D scalability benchmark with $N = 8$ agents, the number of unordered
pairwise interactions is $\binom{8}{2} = 28$. -/
theorem card_upperPairs_eight : (upperPairs 8).card = 28 := by
  rw [card_upperPairs]
  decide

/-- For $N = 8$ agents, the theoretical minimum distance bound takes the form
$((2a\sigma^{12}) / (E_0 + 2a \cdot 28))^{1/12}$. -/
theorem collisionLowerBound_eight_eq (a σ E0 : ℝ) :
    collisionLowerBound 8 a σ E0 = (2 * a * σ ^ 12 / (E0 + 2 * a * 28)) ^ ((1 : ℝ) / 12) := by
  rw [collisionLowerBound_def]
  have h28 : Nat.choose 8 2 = 28 := by decide
  rw [h28]
  norm_num

/-- Section IV-D decimal bracket for the $N = 8$ theoretical collision lower bound at
$E_0 = -7.4258$: $r_{\min}^{\mathrm{theory}} \in (0.3832, 0.3834)$. -/
theorem benchmark_eightAgent_collisionLowerBound_bounds :
    (3832 / 10000 : ℝ) <
        collisionLowerBound 8 benchmarkDepth benchmarkSigma (-74258 / 10000) ∧
      collisionLowerBound 8 benchmarkDepth benchmarkSigma (-74258 / 10000) <
        (3834 / 10000 : ℝ) := by
  set r := collisionLowerBound 8 benchmarkDepth benchmarkSigma (-74258 / 10000)
  have hbase_pos : (0 : ℝ) <
      2 * benchmarkDepth * benchmarkSigma ^ 12 / (-74258 / 10000 + 2 * benchmarkDepth * 28) := by
    rw [benchmarkDepth, benchmarkSigma]; norm_num
  have hr_eq : r = (2 * benchmarkDepth * benchmarkSigma ^ 12 /
      (-74258 / 10000 + 2 * benchmarkDepth * 28)) ^ ((1 : ℝ) / 12) :=
    collisionLowerBound_eight_eq benchmarkDepth benchmarkSigma (-74258 / 10000)
  have hr_pos : 0 < r := hr_eq ▸ Real.rpow_pos_of_pos hbase_pos _
  have hr12 : r ^ 12 = 2 * (1 / 2 : ℝ) ^ 12 / (-74258 / 10000 + 56) := by
    rw [hr_eq, ← Real.rpow_natCast _ 12, ← Real.rpow_mul hbase_pos.le, benchmarkDepth,
      benchmarkSigma]
    norm_num
  constructor
  · rw [← pow_lt_pow_iff_left₀ (by norm_num) hr_pos.le (by norm_num : 12 ≠ 0), hr12]
    norm_num
  · rw [← pow_lt_pow_iff_left₀ hr_pos.le (by norm_num) (by norm_num : 12 ≠ 0), hr12]
    norm_num

/-- For $N = 8$ agents under the Table I benchmark parameters ($m_i = 1, a = 1, \sigma = 1/2$), the
total mechanical energy at every phase-space state is bounded below by $-28$. -/
theorem benchmark_eightAgent_totalEnergy_ge_neg_twenty_eight {d : ℕ} (z : PhaseState 8 d) :
    -28 ≤ totalEnergy (fun _ ↦ benchmarkMass) benchmarkDepth (fun _ _ ↦ benchmarkSigma) z := by
  have h := totalEnergy_ge_neg_mul_choose
    (m := fun _ : Fin 8 ↦ benchmarkMass)
    (fun _ ↦ benchmarkMass_pos.le) benchmarkDepth_pos.le (fun _ _ ↦ benchmarkSigma) z
  have h28 : Nat.choose 8 2 = 28 := by decide
  rw [h28, benchmarkDepth] at h
  norm_num at h
  rw [benchmarkDepth]
  exact h

/-! ### 2. Section IV-E Linearized Damped Harmonic Oscillator Exponential Decay -/

/-- Predicted local exponential convergence rate
$\alpha^{\mathrm{theory}} = \min\{\gamma / (2m),\, \lambda_{\min}(H) / \gamma\}$ from the damped
harmonic oscillator linearization around equilibrium. -/
def predictedExponentialDecayRate (m γ a σ : ℝ) : ℝ :=
  min (γ / (2 * m)) (twoAgentHessianEigenvalue a σ / γ)

/-- Definitional equality for `predictedExponentialDecayRate`. -/
lemma predictedExponentialDecayRate_def (m γ a σ : ℝ) :
    predictedExponentialDecayRate m γ a σ =
      min (γ / (2 * m)) (twoAgentHessianEigenvalue a σ / γ) := rfl

/-- Decimal bracket $457.17 < \lambda_{\min}(H) < 457.18$ for the Table I two-agent Hessian
eigenvalue $\lambda_{\min}(H) = 2\phi''(1/2, r^*) = 576 / 2^{1/3}$. -/
theorem benchmark_twoAgentHessianEigenvalue_bounds :
    (45717 / 100 : ℝ) < twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma ∧
      twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma < (45718 / 100 : ℝ) := by
  rw [twoAgentHessianEigenvalue_eq benchmarkDepth benchmarkSigma_pos, benchmarkDepth,
    benchmarkSigma]
  have h2pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos zero_lt_two _
  have h2cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul zero_le_two]
    norm_num
  have hval : 144 * 1 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2 : ℝ) ^ 2) =
      576 / (2 : ℝ) ^ ((1 : ℝ) / 3) := by ring
  rw [hval]
  constructor
  · rw [lt_div_iff₀ h2pos]
    have hpow : ((45717 / 100 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (576 : ℝ) ^ 3 := by
      rw [mul_pow, h2cube]; norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
  · rw [div_lt_iff₀ h2pos]
    have hpow : (576 : ℝ) ^ 3 < ((45718 / 100 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, h2cube]; norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow

/-- Decimal bracket $571.46 < \lambda_{\min}(H) / \gamma < 571.47$ for the Table I benchmark
($\lambda_{\min}(H) = 576 / 2^{1/3} \approx 457.1715$, $\gamma = 0.8 = 4/5$; exact ratio
$\approx 571.4644$, compared with the rounded display $457.18 / 0.8 = 571.47$). -/
theorem benchmark_twoAgentHessianEigenvalue_div_damping_bounds :
    (57146 / 100 : ℝ) <
        twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma / benchmarkDamping ∧
      twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma / benchmarkDamping <
        (57147 / 100 : ℝ) := by
  rw [twoAgentHessianEigenvalue_eq benchmarkDepth benchmarkSigma_pos, benchmarkDepth,
    benchmarkSigma, benchmarkDamping]
  have h2pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos zero_lt_two _
  have h2cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul zero_le_two]
    norm_num
  have hval : 144 * 1 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2 : ℝ) ^ 2) / (4 / 5) =
      720 / (2 : ℝ) ^ ((1 : ℝ) / 3) := by ring
  rw [hval]
  constructor
  · rw [lt_div_iff₀ h2pos]
    have hpow : ((57146 / 100 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (720 : ℝ) ^ 3 := by
      rw [mul_pow, h2cube]; norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
  · rw [div_lt_iff₀ h2pos]
    have hpow : (720 : ℝ) ^ 3 < ((57147 / 100 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, h2cube]; norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow

/-- Under the Table I benchmark parameters ($m = 1.0$, $\gamma = 0.8 = 4/5$, $a = 1.0$,
$\sigma = 0.5 = 1/2$), the damping-limited branch $\gamma / (2m) = 2 / 5 = 0.4000$ determines the
theoretical exponential decay rate $\alpha^{\mathrm{theory}} = 2 / 5$. -/
theorem predictedExponentialDecayRate_benchmark :
    predictedExponentialDecayRate benchmarkMass benchmarkDamping benchmarkDepth benchmarkSigma =
      2 / 5 := by
  rw [predictedExponentialDecayRate]
  have h_left : benchmarkDamping / (2 * benchmarkMass) = 2 / 5 := by
    unfold benchmarkDamping benchmarkMass; norm_num
  rw [h_left, min_eq_left_iff]
  have hlo := benchmark_twoAgentHessianEigenvalue_bounds.1
  unfold benchmarkDamping
  linarith

/-- **Exact exponential decay envelope for an underdamped linearized harmonic oscillator**:
if $m > 0$, $\gamma > 0$, and $4 m \lambda > \gamma^2$ (underdamped regime), then any $C^2$
solution $\eta : \mathbb{R} \to \mathbb{R}$ of $m \ddot{\eta} + \gamma \dot{\eta} + \lambda \eta =
0$ satisfies the exact rescaled-energy conservation law and the sharp exponential envelope
$$|\eta(t)| \le C_0\, e^{-(\gamma / (2m)) t} \qquad (\forall t \ge 0)$$
with explicit constant
$C_0 = \sqrt{\eta(0)^2 + \omega^{-2}(\dot{\eta}(0) + \frac{\gamma}{2m}\eta(0))^2}$, where
$\omega^2 = \frac{\lambda}{m} - \left(\frac{\gamma}{2m}\right)^2 > 0$. -/
theorem abs_le_exp_neg_decay_of_damped_oscillator {m γ lam : ℝ} (hm : 0 < m)
    (hunder : γ ^ 2 < 4 * m * lam) {η η' : ℝ → ℝ}
    (hη : ∀ t ≥ 0, HasDerivAt η (η' t) t)
    (hη' : ∀ t ≥ 0, HasDerivAt η' (-(γ / m) * η' t - (lam / m) * η t) t) :
    let α : ℝ := γ / (2 * m)
    let ωSq : ℝ := lam / m - α ^ 2
    0 < ωSq ∧
      ∀ t ≥ 0,
        |η t| ≤ Real.sqrt (η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq) * Real.exp (-α * t) := by
  intro α ωSq
  have hωSq_pos : 0 < ωSq := by
    have h4m2 : 0 < 4 * m ^ 2 := by positivity
    have heq : ωSq = (4 * m * lam - γ ^ 2) / (4 * m ^ 2) := by
      dsimp only [ωSq, α]
      field_simp [hm.ne']
      ring
    rw [heq]
    exact div_pos (sub_pos.mpr hunder) h4m2
  refine ⟨hωSq_pos, fun t ht ↦ ?_⟩
  let y : ℝ → ℝ := fun s ↦ Real.exp (α * s) * η s
  let y' : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (η' s + α * η s)
  let V : ℝ → ℝ := fun s ↦ y' s ^ 2 + ωSq * y s ^ 2
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s :=
    fun s ↦ by
      refine (((hasDerivAt_id' s).const_mul α).exp).congr_deriv ?_
      ring
  have hy_d : ∀ s ≥ 0, HasDerivAt y (y' s) s := fun s hs ↦ by
    refine ((hexp_d s).mul (hη s hs)).congr_deriv ?_
    dsimp only [y']; ring
  have hy'_d : ∀ s ≥ 0, HasDerivAt y' (-ωSq * y s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r ↦ η' r + α * η r)
        ((-(γ / m) * η' s - (lam / m) * η s) + α * η' s) s :=
      (hη' s hs).add ((hη s hs).const_mul α)
    refine ((hexp_d s).mul hlin).congr_deriv ?_
    dsimp only [y, ωSq, α]
    field_simp [hm.ne']
    ring
  have hV_d : ∀ s ≥ 0, HasDerivAt V 0 s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r ↦ y' r ^ 2) (2 * y' s * (-ωSq * y s)) s := by
      have hsq := (hasDerivAt_pow 2 (y' s)).comp s (hy'_d s hs)
      refine hsq.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun r ↦ ωSq * y r ^ 2) (ωSq * (2 * y s * y' s)) s := by
      have hsq := ((hasDerivAt_pow 2 (y s)).comp s (hy_d s hs)).const_mul ωSq
      refine hsq.congr_deriv ?_; ring
    refine (h1.add h2).congr_deriv ?_; ring
  have hV_const : V t = V 0 := by
    have hbd := ODE.abs_sub_le_integral_of_hasDerivAt_le (w := fun _ ↦ 0) ht continuousOn_const
      (fun s hs ↦ hV_d s hs.1) (fun _ _ ↦ by simp)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hbd
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _)))
  have hy_sq_le : y t ^ 2 ≤ V 0 / ωSq := by
    have h1 : ωSq * y t ^ 2 ≤ V t := le_add_of_nonneg_left (sq_nonneg _)
    rw [hV_const] at h1
    exact (le_div_iff₀' hωSq_pos).mpr h1
  have hV0_div : V 0 / ωSq = η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq := by
    dsimp only [V, y, y']
    simp only [mul_zero, Real.exp_zero, one_mul]
    field_simp [hωSq_pos.ne']
    ring
  rw [hV0_div] at hy_sq_le
  have hy_abs : |y t| ≤ Real.sqrt (η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq) := by
    have hnn : 0 ≤ η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq := by positivity
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hy_sq_le
  have hyt_abs : |y t| = Real.exp (α * t) * |η t| := by
    dsimp only [y]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hyt_abs] at hy_abs
  have hexp_inv : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero]
  calc |η t| = Real.exp (-α * t) * (Real.exp (α * t) * |η t|) := by
        rw [← mul_assoc, hexp_inv, one_mul]
    _ ≤ Real.exp (-α * t) * Real.sqrt (η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq) :=
        mul_le_mul_of_nonneg_left hy_abs (Real.exp_pos _).le
    _ = Real.sqrt (η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq) * Real.exp (-α * t) := mul_comm _ _

private lemma eq_zero_apply_of_hasDerivAt_zero {g : ℝ → ℝ}
    (hg : ∀ s ≥ 0, HasDerivAt g 0 s) {t : ℝ} (ht : 0 ≤ t) : g t = g 0 := by
  have hbd := ODE.abs_sub_le_integral_of_hasDerivAt_le (w := fun _ ↦ 0) ht continuousOn_const
    (fun s hs ↦ hg s hs.1) (fun _ _ ↦ by simp)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hbd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _)))

/-- **All-regimes exponential decay envelope for a damped harmonic oscillator**: for any $m > 0$,
$\gamma > 0$, and $\lambda > 0$ (covering underdamped $\gamma^2 < 4m\lambda$, critically damped
$\gamma^2 = 4m\lambda$, and overdamped $\gamma^2 > 4m\lambda$ regimes), any $C^2$ solution
$\eta : \mathbb{R} \to \mathbb{R}$ of $m\ddot{\eta} + \gamma\dot{\eta} + \lambda\eta = 0$ on
$[0, \infty)$ satisfies $|\eta(t)| \le C_0 e^{-\alpha t}$ for all $t \ge 0$ with
$\alpha = \min\{\gamma/(2m),\, \lambda/\gamma\}$. -/
theorem abs_le_exp_neg_min_decay_of_damped_oscillator {m γ lam : ℝ} (hm : 0 < m)
    (hγ : 0 < γ) (hlam : 0 < lam) {η η' : ℝ → ℝ}
    (hη : ∀ t ≥ 0, HasDerivAt η (η' t) t)
    (hη' : ∀ t ≥ 0, HasDerivAt η' (-(γ / m) * η' t - (lam / m) * η t) t) :
    ∃ C₀ ≥ 0, ∀ t ≥ 0, |η t| ≤ C₀ * Real.exp (-min (γ / (2 * m)) (lam / γ) * t) := by
  have hexp_d : ∀ (r s : ℝ),
      HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (r * Real.exp (r * s)) s := fun r s ↦ by
    refine (((hasDerivAt_id' s).const_mul r).exp).congr_deriv ?_
    ring
  rcases lt_trichotomy (γ ^ 2) (4 * m * lam) with hunder | hcrit | hover
  · obtain ⟨_, hdecay⟩ := abs_le_exp_neg_decay_of_damped_oscillator hm hunder hη hη'
    set β : ℝ := γ / (2 * m)
    set ωSq : ℝ := lam / m - β ^ 2
    refine ⟨Real.sqrt (η 0 ^ 2 + (η' 0 + β * η 0) ^ 2 / ωSq), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
    have hmin_le : min (γ / (2 * m)) (lam / γ) ≤ β := min_le_left _ _
    have hexp_le : Real.exp (-β * t) ≤ Real.exp (-min (γ / (2 * m)) (lam / γ) * t) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hmin_le) ht
    calc |η t|
        ≤ Real.sqrt (η 0 ^ 2 + (η' 0 + β * η 0) ^ 2 / ωSq) * Real.exp (-β * t) :=
          hdecay t ht
      _ ≤ Real.sqrt (η 0 ^ 2 + (η' 0 + β * η 0) ^ 2 / ωSq) *
            Real.exp (-min (γ / (2 * m)) (lam / γ) * t) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
  · set μ : ℝ := γ / (2 * m)
    have hμ_pos : 0 < μ := by positivity
    have hγ_m : γ / m = 2 * μ := by
      dsimp only [μ]
      field_simp [hm.ne']
    have hlam_m : lam / m = μ ^ 2 := by
      dsimp only [μ]
      rw [div_pow, hcrit]
      field_simp [hm.ne']
      ring
    have hlam_γ : lam / γ = μ / 2 := by
      dsimp only [μ]
      rw [div_div, div_eq_div_iff hγ.ne' (by positivity)]
      linarith [hcrit]
    have hmin_eq : min (γ / (2 * m)) (lam / γ) = μ / 2 := by
      change min μ (lam / γ) = μ / 2
      rw [hlam_γ]
      exact min_eq_right (by linarith)
    let z₁ : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * (η' s + μ * η s)
    have hz₁_d : ∀ s ≥ 0, HasDerivAt z₁ 0 s := fun s hs ↦ by
      have hlin : HasDerivAt (fun r ↦ η' r + μ * η r)
          ((-(γ / m) * η' s - (lam / m) * η s) + μ * η' s) s :=
        (hη' s hs).add ((hη s hs).const_mul μ)
      refine ((hexp_d μ s).mul hlin).congr_deriv ?_
      rw [hγ_m, hlam_m]
      ring
    have hz₁_const : ∀ s ≥ 0, z₁ s = z₁ 0 := fun s hs ↦
      eq_zero_apply_of_hasDerivAt_zero hz₁_d hs
    let g : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * η s - z₁ 0 * s
    have hg_d : ∀ s ≥ 0, HasDerivAt g 0 s := fun s hs ↦ by
      have hy_d : HasDerivAt (fun r ↦ Real.exp (μ * r) * η r) (z₁ s) s := by
        refine ((hexp_d μ s).mul (hη s hs)).congr_deriv ?_
        dsimp only [z₁]
        ring
      have hlin_d : HasDerivAt (fun r : ℝ ↦ z₁ 0 * r) (z₁ 0) s := by
        simpa using (hasDerivAt_id' s).const_mul (z₁ 0)
      refine (hy_d.sub hlin_d).congr_deriv ?_
      rw [hz₁_const s hs, sub_self]
    refine ⟨|η 0| + (2 / μ) * |z₁ 0|, by positivity, fun t ht ↦ ?_⟩
    have hg_eq : g t = g 0 := eq_zero_apply_of_hasDerivAt_zero hg_d ht
    have hη_eq : η t = (η 0 + z₁ 0 * t) * Real.exp (-μ * t) := by
      have hmul : Real.exp (μ * t) * η t = η 0 + z₁ 0 * t := by
        dsimp only [g] at hg_eq
        simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at hg_eq
        linarith
      have hexp_inv : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
        rw [← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero]
      calc η t = Real.exp (-μ * t) * (Real.exp (μ * t) * η t) := by
            rw [← mul_assoc, hexp_inv, one_mul]
        _ = (η 0 + z₁ 0 * t) * Real.exp (-μ * t) := by
            rw [hmul, mul_comm]
    have hexp_le1 : Real.exp (-μ * t) ≤ Real.exp (-(μ / 2) * t) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) ht
    have ht_exp_le : t * Real.exp (-μ * t) ≤ (2 / μ) * Real.exp (-(μ / 2) * t) := by
      have h1 : (μ / 2) * t ≤ Real.exp ((μ / 2) * t) := by
        linarith [Real.add_one_le_exp ((μ / 2) * t)]
      have h2 : t ≤ (2 / μ) * Real.exp ((μ / 2) * t) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / μ)
        have hcancel : (2 / μ) * ((μ / 2) * t) = t := by
          field_simp [hμ_pos.ne']
        rwa [hcancel] at hmul
      have hexp_prod : Real.exp ((μ / 2) * t) * Real.exp (-μ * t) = Real.exp (-(μ / 2) * t) := by
        rw [← Real.exp_add, show (μ / 2) * t + -μ * t = -(μ / 2) * t by ring]
      calc t * Real.exp (-μ * t)
          ≤ ((2 / μ) * Real.exp ((μ / 2) * t)) * Real.exp (-μ * t) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (2 / μ) * Real.exp (-(μ / 2) * t) := by
            rw [mul_assoc, hexp_prod]
    rw [hmin_eq]
    calc |η t|
        = |η 0 + z₁ 0 * t| * Real.exp (-μ * t) := by
          rw [hη_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (|η 0| + |z₁ 0| * t) * Real.exp (-μ * t) := by
          have habs : |η 0 + z₁ 0 * t| ≤ |η 0| + |z₁ 0| * t := by
            calc |η 0 + z₁ 0 * t| ≤ |η 0| + |z₁ 0 * t| := abs_add_le _ _
              _ = |η 0| + |z₁ 0| * t := by rw [abs_mul, abs_of_nonneg ht]
          exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = |η 0| * Real.exp (-μ * t) + |z₁ 0| * (t * Real.exp (-μ * t)) := by
          ring
      _ ≤ |η 0| * Real.exp (-(μ / 2) * t) + |z₁ 0| * ((2 / μ) * Real.exp (-(μ / 2) * t)) := by
          gcongr
      _ = (|η 0| + (2 / μ) * |z₁ 0|) * Real.exp (-(μ / 2) * t) := by
          ring
  · set Δ : ℝ := Real.sqrt (γ ^ 2 - 4 * m * lam)
    have hdisc_pos : 0 < γ ^ 2 - 4 * m * lam := sub_pos.mpr hover
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
    have hΔ_sq : Δ ^ 2 = γ ^ 2 - 4 * m * lam := Real.sq_sqrt hdisc_pos.le
    have hΔ_lt_γ : Δ < γ := by
      have hsq_lt : Δ ^ 2 < γ ^ 2 := by
        rw [hΔ_sq]
        linarith [mul_pos hm hlam]
      exact lt_of_pow_lt_pow_left₀ 2 hγ.le hsq_lt
    set μ₁ : ℝ := (γ - Δ) / (2 * m)
    set μ₂ : ℝ := (γ + Δ) / (2 * m)
    have hμ₁_lt_μ₂ : μ₁ < μ₂ :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have hμ_sub_ne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ₁_lt_μ₂.ne'
    have hμ_sum : μ₁ + μ₂ = γ / m := by
      dsimp only [μ₁, μ₂]
      field_simp [hm.ne']
      ring
    have hnum : (γ - Δ) * (γ + Δ) = 4 * m * lam := by
      linear_combination -hΔ_sq
    have hμ_prod : μ₁ * μ₂ = lam / m := by
      dsimp only [μ₁, μ₂]
      rw [div_mul_div_comm, hnum]
      field_simp [hm.ne']
      ring
    have hmin_le_μ₁ : min (γ / (2 * m)) (lam / γ) ≤ μ₁ := by
      have hγΔ_pos : 0 < γ + Δ := by linarith
      have hμ₁_eq : μ₁ = (2 * lam) / (γ + Δ) := by
        dsimp only [μ₁]
        rw [div_eq_div_iff (by positivity) hγΔ_pos.ne']
        linear_combination hnum
      have hlam_γ_lt : lam / γ < μ₁ := by
        rw [show lam / γ = (2 * lam) / (2 * γ) by field_simp [hγ.ne'], hμ₁_eq]
        exact div_lt_div_of_pos_left (by positivity) hγΔ_pos (by linarith)
      exact min_le_of_right_le hlam_γ_lt.le
    let z₁ : ℝ → ℝ := fun s ↦ Real.exp (μ₁ * s) * (η' s + μ₂ * η s)
    have hz₁_d : ∀ s ≥ 0, HasDerivAt z₁ 0 s := fun s hs ↦ by
      have hlin : HasDerivAt (fun r ↦ η' r + μ₂ * η r)
          ((-(γ / m) * η' s - (lam / m) * η s) + μ₂ * η' s) s :=
        (hη' s hs).add ((hη s hs).const_mul μ₂)
      refine ((hexp_d μ₁ s).mul hlin).congr_deriv ?_
      have hring : (μ₁ * Real.exp (μ₁ * s)) * (η' s + μ₂ * η s) +
          Real.exp (μ₁ * s) * ((-(γ / m) * η' s - (lam / m) * η s) + μ₂ * η' s) =
          Real.exp (μ₁ * s) *
            (((μ₁ + μ₂) - γ / m) * η' s + (μ₁ * μ₂ - lam / m) * η s) := by ring
      rw [hring, hμ_sum, hμ_prod, sub_self, sub_self, zero_mul, zero_mul, add_zero, mul_zero]
    have hz₁_const : ∀ s ≥ 0, z₁ s = z₁ 0 := fun s hs ↦
      eq_zero_apply_of_hasDerivAt_zero hz₁_d hs
    let c : ℝ := z₁ 0 / (μ₂ - μ₁)
    let g : ℝ → ℝ := fun s ↦ Real.exp (μ₂ * s) * η s - c * Real.exp ((μ₂ - μ₁) * s)
    have hg_d : ∀ s ≥ 0, HasDerivAt g 0 s := fun s hs ↦ by
      have hy_d : HasDerivAt (fun r ↦ Real.exp (μ₂ * r) * η r)
          (Real.exp ((μ₂ - μ₁) * s) * z₁ s) s := by
        refine ((hexp_d μ₂ s).mul (hη s hs)).congr_deriv ?_
        dsimp only [z₁]
        rw [← mul_assoc, ← Real.exp_add, show (μ₂ - μ₁) * s + μ₁ * s = μ₂ * s by ring]
        ring
      have hc_d : HasDerivAt (fun r ↦ c * Real.exp ((μ₂ - μ₁) * r))
          (z₁ 0 * Real.exp ((μ₂ - μ₁) * s)) s := by
        refine ((hexp_d (μ₂ - μ₁) s).const_mul c).congr_deriv ?_
        dsimp only [c]
        have hc_mul : z₁ 0 / (μ₂ - μ₁) * (μ₂ - μ₁) = z₁ 0 :=
          div_mul_cancel₀ (z₁ 0) hμ_sub_ne
        rw [← mul_assoc, hc_mul]
      refine (hy_d.sub hc_d).congr_deriv ?_
      rw [hz₁_const s hs, mul_comm (Real.exp ((μ₂ - μ₁) * s)) (z₁ 0), sub_self]
    refine ⟨|η 0 - c| + |c|, by positivity, fun t ht ↦ ?_⟩
    have hg_eq : g t = g 0 := eq_zero_apply_of_hasDerivAt_zero hg_d ht
    have hη_eq : η t = (η 0 - c) * Real.exp (-μ₂ * t) + c * Real.exp (-μ₁ * t) := by
      have hmul : Real.exp (μ₂ * t) * η t = (η 0 - c) + c * Real.exp ((μ₂ - μ₁) * t) := by
        dsimp only [g] at hg_eq
        simp only [mul_zero, Real.exp_zero, mul_one, one_mul] at hg_eq
        linarith
      have hexp2 : Real.exp (-μ₂ * t) * Real.exp (μ₂ * t) = 1 := by
        rw [← Real.exp_add, show -μ₂ * t + μ₂ * t = 0 by ring, Real.exp_zero]
      have hexp1 : Real.exp (-μ₂ * t) * Real.exp ((μ₂ - μ₁) * t) = Real.exp (-μ₁ * t) := by
        rw [← Real.exp_add, show -μ₂ * t + (μ₂ - μ₁) * t = -μ₁ * t by ring]
      calc η t = Real.exp (-μ₂ * t) * (Real.exp (μ₂ * t) * η t) := by
            rw [← mul_assoc, hexp2, one_mul]
        _ = Real.exp (-μ₂ * t) * ((η 0 - c) + c * Real.exp ((μ₂ - μ₁) * t)) := by
            rw [hmul]
        _ = (η 0 - c) * (Real.exp (-μ₂ * t) * 1) +
              c * (Real.exp (-μ₂ * t) * Real.exp ((μ₂ - μ₁) * t)) := by
            ring
        _ = (η 0 - c) * Real.exp (-μ₂ * t) + c * Real.exp (-μ₁ * t) := by
            rw [mul_one, hexp1]
    have hexp21 : Real.exp (-μ₂ * t) ≤ Real.exp (-μ₁ * t) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) ht
    have hexp1_min : Real.exp (-μ₁ * t) ≤ Real.exp (-min (γ / (2 * m)) (lam / γ) * t) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hmin_le_μ₁) ht
    calc |η t|
        = |(η 0 - c) * Real.exp (-μ₂ * t) + c * Real.exp (-μ₁ * t)| := by
          rw [hη_eq]
      _ ≤ |(η 0 - c) * Real.exp (-μ₂ * t)| + |c * Real.exp (-μ₁ * t)| :=
          abs_add_le _ _
      _ = |η 0 - c| * Real.exp (-μ₂ * t) + |c| * Real.exp (-μ₁ * t) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ |η 0 - c| * Real.exp (-μ₁ * t) + |c| * Real.exp (-μ₁ * t) := by
          gcongr
      _ = (|η 0 - c| + |c|) * Real.exp (-μ₁ * t) := by
          ring
      _ ≤ (|η 0 - c| + |c|) * Real.exp (-min (γ / (2 * m)) (lam / γ) * t) :=
          mul_le_mul_of_nonneg_left hexp1_min (by positivity)

/-- **Section IV-E benchmark instantiation**: under Table I parameters ($m = 1$, $\gamma = 4/5$,
$a = 1$, $\sigma = 1/2$), the two-agent linearized separation mode with Hessian eigenvalue
$\lambda_{\min}(H) = 2\phi''(\sigma, r^*)$ is strictly underdamped ($\gamma^2 < 4 m
\lambda_{\min}(H)$), so every solution of the linearized mode ODE decays exponentially at the exact
predicted rate $\alpha^{\mathrm{theory}} = 2 / 5$. -/
theorem benchmark_linearized_twoAgent_exponential_decay {η η' : ℝ → ℝ}
    (hη : ∀ t ≥ 0, HasDerivAt η (η' t) t)
    (hη' : ∀ t ≥ 0, HasDerivAt η'
      (-(benchmarkDamping / benchmarkMass) * η' t -
        (twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma / benchmarkMass) * η t) t) :
    ∃ C₀ ≥ 0, ∀ t ≥ 0,
      |η t| ≤ C₀ * Real.exp (-(predictedExponentialDecayRate benchmarkMass benchmarkDamping
        benchmarkDepth benchmarkSigma) * t) := by
  have hunder : benchmarkDamping ^ 2 <
      4 * benchmarkMass * twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma := by
    have hlo := benchmark_twoAgentHessianEigenvalue_bounds.1
    unfold benchmarkDamping benchmarkMass
    linarith
  obtain ⟨_, hdecay⟩ := abs_le_exp_neg_decay_of_damped_oscillator benchmarkMass_pos hunder hη hη'
  refine ⟨Real.sqrt (η 0 ^ 2 +
    (η' 0 + benchmarkDamping / (2 * benchmarkMass) * η 0) ^ 2 /
      (twoAgentHessianEigenvalue benchmarkDepth benchmarkSigma / benchmarkMass -
        (benchmarkDamping / (2 * benchmarkMass)) ^ 2)), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  rw [predictedExponentialDecayRate_benchmark]
  have hα : benchmarkDamping / (2 * benchmarkMass) = 2 / 5 := by
    unfold benchmarkDamping benchmarkMass; norm_num
  simpa only [hα] using hdecay t ht

/-- Linearized state-space operator $A = D\,\mathbf{f}(\mathbf{x}^\star, 0)$ of the uniform
two-agent Lennard-Jones dynamics `ljStateVectorField (fun _ ↦ m) (fun _ ↦ γ) a (fun _ _ ↦ σ)`
at an equilibrium $(\mathbf{x}^\star, 0) \in \Omega_e$, mapping a phase-space perturbation
$(\delta\mathbf{x}, \delta\mathbf{v})$ to
$(\delta\mathbf{v},\, m^{-1}(-\gamma\,\delta\mathbf{v} - H\,\delta\mathbf{x}))$, where
$H = \nabla^2_{\mathbf{x}} U(\mathbf{x}^\star)$ is `twoAgentEquilibriumHessian a σ x_star`. -/
def twoAgentEquilibriumLinearization {d : ℕ} (m γ a σ : ℝ) (x_star : Config 2 d) :
    PhaseState 2 d →L[ℝ] PhaseState 2 d :=
  let fst := ContinuousLinearMap.fst ℝ (Config 2 d) (Config 2 d)
  let snd := ContinuousLinearMap.snd ℝ (Config 2 d) (Config 2 d)
  snd.prod (m⁻¹ • (-γ • snd - (twoAgentEquilibriumHessian a σ x_star).comp fst))

/-- Definitional equality for `twoAgentEquilibriumLinearization`. -/
lemma twoAgentEquilibriumLinearization_def {d : ℕ} (m γ a σ : ℝ) (x_star : Config 2 d) :
    twoAgentEquilibriumLinearization m γ a σ x_star =
      (ContinuousLinearMap.snd ℝ (Config 2 d) (Config 2 d)).prod
        (m⁻¹ • (-γ • ContinuousLinearMap.snd ℝ (Config 2 d) (Config 2 d) -
          (twoAgentEquilibriumHessian a σ x_star).comp
            (ContinuousLinearMap.fst ℝ (Config 2 d) (Config 2 d)))) := rfl

/-- Position component of `twoAgentEquilibriumLinearization`. -/
@[simp, grind =]
lemma twoAgentEquilibriumLinearization_apply_fst {d : ℕ} (m γ a σ : ℝ)
    (x_star : Config 2 d) (δz : PhaseState 2 d) :
    (twoAgentEquilibriumLinearization m γ a σ x_star δz).1 = δz.2 := rfl

/-- Velocity component of `twoAgentEquilibriumLinearization`. -/
@[simp, grind =]
lemma twoAgentEquilibriumLinearization_apply_snd {d : ℕ} (m γ a σ : ℝ)
    (x_star : Config 2 d) (δz : PhaseState 2 d) (i : Fin 2) :
    (twoAgentEquilibriumLinearization m γ a σ x_star δz).2 i =
      m⁻¹ • (-γ • δz.2 i - twoAgentEquilibriumHessian a σ x_star δz.1 i) := rfl

/-- **Local linearization of the state-space system at any two-agent equilibrium**:
for uniform mass $m$, uniform damping $\gamma$, potential depth $a > 0$, and uniform contact
distance $\sigma > 0$, at every equilibrium $(\mathbf{x}^\star, 0) \in \Omega_e$, the Fréchet
derivative of `ljStateVectorField (fun _ ↦ m) (fun _ ↦ γ) a (fun _ _ ↦ σ)` is
`twoAgentEquilibriumLinearization m γ a σ x_star`. -/
theorem hasFDerivAt_ljStateVectorField_two_equilibrium {d : ℕ} (m γ : ℝ) {a σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) {x_star : Config 2 d}
    (hx : (x_star, (0 : Config 2 d)) ∈ equilibriumSet a (fun _ _ ↦ σ)) :
    HasFDerivAt (ljStateVectorField (fun _ ↦ m) (fun _ ↦ γ) a (fun _ _ ↦ σ))
      (twoAgentEquilibriumLinearization m γ a σ x_star) (x_star, 0) := by
  let fst := ContinuousLinearMap.fst ℝ (Config 2 d) (Config 2 d)
  let snd := ContinuousLinearMap.snd ℝ (Config 2 d) (Config 2 d)
  have h1 : HasFDerivAt (fun z : PhaseState 2 d ↦ z.2) snd (x_star, 0) := hasFDerivAt_snd
  have hfst : HasFDerivAt (fun z : PhaseState 2 d ↦ z.1) fst (x_star, 0) := hasFDerivAt_fst
  have hpot : HasFDerivAt (potentialGrad a (fun _ _ ↦ σ))
      (twoAgentEquilibriumHessian a σ x_star) x_star :=
    hasFDerivAt_potentialGrad_two_equilibrium ha rfl hσ hx
  have hgrad :
      HasFDerivAt (fun z : PhaseState 2 d ↦ potentialGrad a (fun _ _ ↦ σ) z.1)
        ((twoAgentEquilibriumHessian a σ x_star).comp fst) (x_star, 0) := by
    exact hpot.comp (x_star, 0) hfst
  have h2 :
      HasFDerivAt
        (fun z : PhaseState 2 d ↦ m⁻¹ • (-γ • z.2 - potentialGrad a (fun _ _ ↦ σ) z.1))
        (m⁻¹ • (-γ • snd - (twoAgentEquilibriumHessian a σ x_star).comp fst))
        (x_star, 0) :=
    ((h1.const_smul (-γ)).sub hgrad).const_smul m⁻¹
  exact h1.prodMk h2

/-- A differentiable perturbation $(\delta\mathbf{x}, \delta\mathbf{v})$ solves the linearized
state-space ODE $\dot{\delta\mathbf{z}} =
\mathrm{twoAgentEquilibriumLinearization}\, m\, \gamma\, a\, \sigma\, \mathbf{x}^\star\,
\delta\mathbf{z}$ if and only if $\dot{\delta\mathbf{x}} = \delta\mathbf{v}$ and
$\dot{\delta\mathbf{v}}_i = m^{-1}(-\gamma\,\delta\mathbf{v}_i -
(H\,\delta\mathbf{x})_i)$. -/
theorem hasDerivAt_twoAgentEquilibriumLinearization_iff {d : ℕ} {m γ a σ : ℝ}
    {x_star : Config 2 d} {δx δv : ℝ → Config 2 d} {t : ℝ} :
    HasDerivAt (fun s ↦ (δx s, δv s))
        (twoAgentEquilibriumLinearization m γ a σ x_star (δx t, δv t)) t ↔
      HasDerivAt δx (δv t) t ∧
      HasDerivAt δv
        (fun i ↦ m⁻¹ • (-γ • δv t i - twoAgentEquilibriumHessian a σ x_star (δx t) i)) t :=
  ⟨fun h ↦
      ⟨(ContinuousLinearMap.fst ℝ (Config 2 d) (Config 2 d)).hasFDerivAt.comp_hasDerivAt t h,
       (ContinuousLinearMap.snd ℝ (Config 2 d) (Config 2 d)).hasFDerivAt.comp_hasDerivAt t h⟩,
    fun ⟨hx, hv⟩ ↦ hx.prodMk hv⟩

/-- At any collision-free two-agent configuration $\mathbf{x}^\star$ ($\mathbf{x}_0^\star \ne
\mathbf{x}_1^\star$), the Fréchet derivative of the inter-agent separation
$r_{01}(\mathbf{x}) = \|\mathbf{x}_0 - \mathbf{x}_1\|$ sends a displacement $\delta\mathbf{x}$ to
the axial separation mode
$\langle \mathbf{r}_{01}^\star, \delta\mathbf{x}_0 - \delta\mathbf{x}_1 \rangle$. -/
theorem hasFDerivAt_pairDist_two {d : ℕ} {x_star : Config 2 d} (h01 : x_star 0 ≠ x_star 1) :
    HasFDerivAt (fun x : Config 2 d ↦ pairDist x 0 1)
      ((innerSL ℝ (unitDir x_star 0 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos d) 0 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos d) 1))
      x_star := by
  let proj := fun i : Fin 2 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos d) i
  have hsub : x_star 0 - x_star 1 ≠ 0 := sub_ne_zero.mpr h01
  have hproj : HasFDerivAt (fun y : Config 2 d ↦ y 0 - y 1) (proj 0 - proj 1) x_star :=
    (proj 0 - proj 1).hasFDerivAt
  have hdist : HasFDerivAt (fun y : Config 2 d ↦ pairDist y 0 1)
      ((‖x_star 0 - x_star 1‖⁻¹ • innerSL ℝ (x_star 0 - x_star 1)).comp (proj 0 - proj 1))
      x_star :=
    (TauCeti.hasFDerivAt_norm_of_ne hsub).comp x_star hproj
  refine hdist.congr_fderiv ?_
  ext h
  simp only [proj, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, unitDir_def,
    real_inner_smul_left]

/-- **Derivation of the 1D damped harmonic oscillator from the linearized two-agent system**:
projecting any solution $\delta\mathbf{z}(t) = (\delta\mathbf{x}(t), \delta\mathbf{v}(t))$ of
the linearized state-space ODE $\dot{\delta\mathbf{z}} =
\mathrm{twoAgentEquilibriumLinearization}\, m\, \gamma\, a\, \sigma\, \mathbf{x}^\star\,
\delta\mathbf{z}$ onto the equilibrium separation axis
$\eta(t) = \langle \mathbf{r}_{01}^\star, \delta\mathbf{x}_0(t) - \delta\mathbf{x}_1(t) \rangle$
yields the scalar damped harmonic oscillator ODE
$m\ddot{\eta} + \gamma\dot{\eta} + \lambda_{\min}(H)\eta = 0$ with
$\lambda_{\min}(H) = 2\phi''(\sigma, r^*)$. -/
theorem hasDerivAt_separationProj_of_linearized_twoAgent {d : ℕ} {m γ a σ : ℝ}
    {x_star : Config 2 d} (h01 : x_star 0 ≠ x_star 1) {δz : ℝ → PhaseState 2 d}
    (hδz : ∀ t ≥ 0, HasDerivAt δz
      (twoAgentEquilibriumLinearization m γ a σ x_star (δz t)) t) :
    let η : ℝ → ℝ := fun t ↦ ⟪unitDir x_star 0 1, (δz t).1 0 - (δz t).1 1⟫_ℝ
    let η' : ℝ → ℝ := fun t ↦ ⟪unitDir x_star 0 1, (δz t).2 0 - (δz t).2 1⟫_ℝ
    (∀ t ≥ 0, HasDerivAt η (η' t) t) ∧
      (∀ t ≥ 0, HasDerivAt η'
        (-(γ / m) * η' t - (twoAgentHessianEigenvalue a σ / m) * η t) t) := by
  intro η η'
  let proj := fun i : Fin 2 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ AgentPos d) i
  let L : Config 2 d →L[ℝ] ℝ := (innerSL ℝ (unitDir x_star 0 1)).comp (proj 0 - proj 1)
  have hL_apply : ∀ u : Config 2 d, L u = ⟪unitDir x_star 0 1, u 0 - u 1⟫_ℝ := fun u ↦ by
    simp only [L, proj, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.proj_apply,
      innerSL_apply_apply]
  have hδx : ∀ t ≥ 0, HasDerivAt (fun s ↦ (δz s).1) (δz t).2 t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ (Config 2 d) (Config 2 d)).hasFDerivAt.comp_hasDerivAt t
      (hδz t ht)
  have hδv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (δz s).2)
      (fun i ↦ m⁻¹ • (-γ • (δz t).2 i - twoAgentEquilibriumHessian a σ x_star (δz t).1 i)) t :=
    fun t ht ↦
      (ContinuousLinearMap.snd ℝ (Config 2 d) (Config 2 d)).hasFDerivAt.comp_hasDerivAt t
        (hδz t ht)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((L.hasFDerivAt.comp_hasDerivAt t (hδx t ht)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hL_apply (δz s).1).symm)).congr_deriv (hL_apply (δz t).2)
  · refine ((L.hasFDerivAt.comp_hasDerivAt t (hδv t ht)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hL_apply (δz s).2).symm)).congr_deriv ?_
    rw [hL_apply]
    simp only [twoAgentEquilibriumHessian_apply_zero, twoAgentEquilibriumHessian_apply_one,
      inner_sub_right, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_unitDir h01]
    dsimp only [η, η']
    simp only [inner_sub_right, twoAgentHessianEigenvalue_def, div_eq_mul_inv]
    ring

/-- **Exponential decay of the linearized two-agent separation mode**: for any two-agent
equilibrium $(\mathbf{x}^\star, 0) \in \Omega_e$ and any solution $(\delta\mathbf{x},
\delta\mathbf{v})$ of the linearized system around $(\mathbf{x}^\star, 0)$ (with $m > 0$ and
underdamped condition $\gamma^2 < 4 m \lambda_{\min}(H)$), the separation projection
$\eta(t) = \langle \mathbf{r}_{01}^\star, \delta\mathbf{x}_0(t) - \delta\mathbf{x}_1(t) \rangle$
satisfies the exact damped harmonic oscillator exponential decay envelope with rate
$\alpha = \gamma / (2m)$. -/
theorem linearized_twoAgent_separation_mode_decay {d : ℕ} {m γ a σ : ℝ} (hm : 0 < m)
    (hunder : γ ^ 2 < 4 * m * twoAgentHessianEigenvalue a σ) {x_star : Config 2 d}
    (hx_star : (x_star, (0 : Config 2 d)) ∈ equilibriumSet a (fun _ _ ↦ σ))
    {δx δv : ℝ → Config 2 d}
    (hδx : ∀ t ≥ 0, HasDerivAt δx (δv t) t)
    (hδv : ∀ t ≥ 0, HasDerivAt δv
      (fun i ↦ m⁻¹ • (-γ • δv t i - twoAgentEquilibriumHessian a σ x_star (δx t) i)) t) :
    let η : ℝ → ℝ := fun t ↦ ⟪unitDir x_star 0 1, δx t 0 - δx t 1⟫_ℝ
    let η' : ℝ → ℝ := fun t ↦ ⟪unitDir x_star 0 1, δv t 0 - δv t 1⟫_ℝ
    let α : ℝ := γ / (2 * m)
    let ωSq : ℝ := twoAgentHessianEigenvalue a σ / m - α ^ 2
    0 < ωSq ∧
      ∀ t ≥ 0,
        |η t| ≤ Real.sqrt (η 0 ^ 2 + (η' 0 + α * η 0) ^ 2 / ωSq) * Real.exp (-α * t) := by
  intro η η' α ωSq
  have h01 : x_star 0 ≠ x_star 1 := hx_star.1 0 1 (by decide)
  have hδz : ∀ t ≥ 0, HasDerivAt (fun s ↦ (δx s, δv s))
      (twoAgentEquilibriumLinearization m γ a σ x_star (δx t, δv t)) t := fun t ht ↦
    hasDerivAt_twoAgentEquilibriumLinearization_iff.mpr ⟨hδx t ht, hδv t ht⟩
  obtain ⟨hη, hη'⟩ := hasDerivAt_separationProj_of_linearized_twoAgent h01 hδz
  exact abs_le_exp_neg_decay_of_damped_oscillator hm hunder hη hη'

/-- **All-regimes exponential decay of the linearized two-agent separation mode**: for any
$m > 0$, $\gamma > 0$, $a > 0$, $\sigma > 0$, any two-agent equilibrium
$(\mathbf{x}^\star, 0) \in \Omega_e$ in $\mathbb{R}^d$, and any solution $\delta\mathbf{z}(t)$
of the linearized state-space ODE $\dot{\delta\mathbf{z}} =
\mathrm{twoAgentEquilibriumLinearization}\, m\, \gamma\, a\, \sigma\, \mathbf{x}^\star\,
\delta\mathbf{z}$ on $[0, \infty)$, the separation-mode projection
$\eta(t) = \langle \mathbf{r}_{01}^\star, \delta\mathbf{x}_0(t) - \delta\mathbf{x}_1(t) \rangle$
decays exponentially at the Section IV-E rate
$\alpha^{\mathrm{theory}} = \min\{\gamma/(2m),\, \lambda_{\min}(H)/\gamma\}$ across all damping
regimes (underdamped, critically damped, and overdamped). -/
theorem linearized_twoAgent_separation_mode_decay_all_regimes {d : ℕ} {m γ a σ : ℝ}
    (hm : 0 < m) (hγ : 0 < γ) (ha : 0 < a) (hσ : 0 < σ) {x_star : Config 2 d}
    (hx_star : (x_star, (0 : Config 2 d)) ∈ equilibriumSet a (fun _ _ ↦ σ))
    {δz : ℝ → PhaseState 2 d}
    (hδz : ∀ t ≥ 0, HasDerivAt δz
      (twoAgentEquilibriumLinearization m γ a σ x_star (δz t)) t) :
    ∃ C₀ ≥ 0, ∀ t ≥ 0,
      |⟪unitDir x_star 0 1, (δz t).1 0 - (δz t).1 1⟫_ℝ| ≤
        C₀ * Real.exp (-(predictedExponentialDecayRate m γ a σ) * t) := by
  have h01 : x_star 0 ≠ x_star 1 := hx_star.1 0 1 (by decide)
  have hlam : 0 < twoAgentHessianEigenvalue a σ := by
    rw [twoAgentHessianEigenvalue_eq a hσ]
    positivity
  obtain ⟨hη, hη'⟩ := hasDerivAt_separationProj_of_linearized_twoAgent h01 hδz
  rw [predictedExponentialDecayRate_def]
  exact abs_le_exp_neg_min_decay_of_damped_oscillator hm hγ hlam hη hη'

/-- **Section IV-E full-system benchmark instantiation**: under Table I parameters ($m = 1$,
$\gamma = 4/5$, $a = 1$, $\sigma = 1/2$), for any two-agent equilibrium $(\mathbf{x}^\star, 0) \in
\Omega_e$ in $\mathbb{R}^d$, every solution $\delta\mathbf{z}$ of the linearized state-space
system around $(\mathbf{x}^\star, 0)$ (whose generator is the Fréchet derivative
`hasFDerivAt_ljStateVectorField_two_equilibrium`) exhibits exponential decay of its separation-mode
projection $\eta(t) = \langle \mathbf{r}_{01}^\star, \delta\mathbf{x}_0(t) -
\delta\mathbf{x}_1(t) \rangle$ at the exact theoretical rate
$\alpha^{\mathrm{theory}} = \min\{\gamma/(2m),\, \lambda_{\min}(H)/\gamma\} = 2 / 5 = 0.4000$.
-/
theorem benchmark_linearized_twoAgent_system_decay {d : ℕ} {x_star : Config 2 d}
    (hx_star :
      (x_star, (0 : Config 2 d)) ∈ equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma))
    {δz : ℝ → PhaseState 2 d}
    (hδz : ∀ t ≥ 0, HasDerivAt δz
      (twoAgentEquilibriumLinearization benchmarkMass benchmarkDamping benchmarkDepth benchmarkSigma
        x_star (δz t)) t) :
    ∃ C₀ ≥ 0, ∀ t ≥ 0,
      |⟪unitDir x_star 0 1, (δz t).1 0 - (δz t).1 1⟫_ℝ| ≤
        C₀ * Real.exp (-(predictedExponentialDecayRate benchmarkMass benchmarkDamping
          benchmarkDepth benchmarkSigma) * t) := by
  have h01 : x_star 0 ≠ x_star 1 := hx_star.1 0 1 (by decide)
  obtain ⟨hη, hη'⟩ := hasDerivAt_separationProj_of_linearized_twoAgent h01 hδz
  exact benchmark_linearized_twoAgent_exponential_decay hη hη'

/-! ### 3. Intended-Domain Non-Vacuity Witnesses (Stationary and Non-Stationary) -/

/-- Any collision-free equilibrium state $z_e \in \Omega_e$ defines a stationary global trajectory
`fun _ ↦ z_e` of the multi-agent Lennard-Jones system on $[0, \infty)$. -/
theorem isLJGlobalTrajectory_const_of_mem_equilibriumSet {N d : ℕ} (m c : Fin N → ℝ)
    {a : ℝ} {σ : Fin N → Fin N → ℝ} {z_e : PhaseState N d} (hz_e : z_e ∈ equilibriumSet a σ) :
    IsLJGlobalTrajectory m c a σ z_e (fun _ : ℝ ↦ z_e) := by
  refine ⟨rfl, fun _ _ ↦ hz_e.1, fun t _ ↦ ?_⟩
  rw [ljStateVectorField_eq_zero_of_mem_equilibriumSet m c hz_e]
  exact hasDerivAt_const t z_e

/-- Concrete instantiation of Lemma II.1 (`lemma_gwp_global_well_posedness`) under the Table I
benchmark parameters ($m_i = 1$, $c_i = 4/5$, $a = 1$, $\sigma_{ij} = 1/2$): every collision-free
initial phase state $z_0$ of an $N$-agent system ($N \ge 2$) in $\mathbb{R}^d$ admits a unique
global collision-free trajectory on $[0, \infty)$ with uniform positive pairwise distance lower
bound `collisionLowerBound N 1 (1 / 2) (totalEnergy ... z0)`. -/
theorem benchmark_global_well_posedness {N d : ℕ} (hN : 2 ≤ N) {z0 : PhaseState N d}
    (hz0 : IsCollisionFreeConfig z0.1) :
    ∃ z : ℝ → PhaseState N d,
      IsLJGlobalTrajectory (fun _ ↦ benchmarkMass) (fun _ ↦ benchmarkDamping)
        benchmarkDepth (fun _ _ ↦ benchmarkSigma) z0 z ∧
      (∀ t ≥ 0, ∀ i j : Fin N, i ≠ j →
        collisionLowerBound N benchmarkDepth benchmarkSigma
          (totalEnergy (fun _ ↦ benchmarkMass) benchmarkDepth
            (fun _ _ ↦ benchmarkSigma) z0) ≤ pairDist (z t).1 i j) := by
  obtain ⟨_, z, hz, _, _, hdist, _⟩ :=
    lemma_gwp_global_well_posedness hN
      (m := fun _ : Fin N ↦ benchmarkMass) (c := fun _ : Fin N ↦ benchmarkDamping)
      (a := benchmarkDepth) (σ := fun _ _ : Fin N ↦ benchmarkSigma)
      (σ_min := benchmarkSigma)
      (fun _ ↦ benchmarkMass_pos) (fun _ ↦ benchmarkDamping_pos.le)
      benchmarkDepth_pos benchmarkSigma_pos (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ le_rfl) hz0
  exact ⟨z, hz, hdist⟩

/-- **Non-stationary Section IV-A convergence witness**: for two planar agents under Table I
parameters ($m = 1, \gamma = 4/5, a = 1, \sigma = 1/2$) initialized at rest at the non-equilibrium
separation $r_{01}(0) = 0.7296 > \sigma$, the unique global trajectory from Lemma II.1 is genuinely
non-stationary (`z ≠ fun _ ↦ z0`), remains bounded by center-of-mass conservation and negative
initial energy $E_0 < 0$, and by Theorem III.1 converges to a two-agent equilibrium $(x_e, 0)$ with
exact inter-agent separation `pairDist x_e 0 1 = benchmarkEquilibriumDist`. -/
theorem benchmark_twoAgent_nonstationary_convergence_witness :
    let x₀ : Config 2 2 := ![planarVec 0 0, planarVec (7296 / 10000) 0]
    let z₀ : PhaseState 2 2 := (x₀, 0)
    ∃ z : ℝ → PhaseState 2 2,
      IsLJGlobalTrajectory (fun _ ↦ benchmarkMass) (fun _ ↦ benchmarkDamping)
        benchmarkDepth (fun _ _ ↦ benchmarkSigma) z₀ z ∧
      z₀ ∉ equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma) ∧
      z ≠ (fun _ ↦ z₀) ∧
      ∃ x_e : Config 2 2,
        (x_e, (0 : Config 2 2)) ∈
          equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma) ∧
        pairDist x_e 0 1 = benchmarkEquilibriumDist ∧
        Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
        Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  intro x₀ z₀
  have hr0_val : pairDist x₀ 0 1 = 7296 / 10000 := by
    rw [pairDist_def]
    change ‖planarVec 0 0 - planarVec (7296 / 10000) 0‖ = 7296 / 10000
    rw [planarVec_sub, norm_planarVec]
    have hsq : ((0 : ℝ) - 7296 / 10000) ^ 2 + (0 - 0) ^ 2 = (7296 / 10000 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hz0_cf : IsCollisionFreeConfig z₀.1 := by
    rw [isCollisionFreeConfig_two_iff]
    change 0 < pairDist x₀ 0 1
    rw [hr0_val]; norm_num
  have hz0_not_eq : z₀ ∉ equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma) := by
    rw [mem_equilibriumSet_two_iff benchmarkDepth_pos benchmarkSigma_pos rfl x₀, hr0_val]
    have hhi := benchmarkEquilibriumDist_bounds.2
    rw [benchmarkEquilibriumDist] at hhi
    linarith
  obtain ⟨_, z, hz, _, _, _, _⟩ :=
    lemma_gwp_global_well_posedness (by decide : 2 ≤ 2)
      (m := fun _ : Fin 2 ↦ benchmarkMass) (c := fun _ : Fin 2 ↦ benchmarkDamping)
      (a := benchmarkDepth) (σ := fun _ _ : Fin 2 ↦ benchmarkSigma)
      (σ_min := benchmarkSigma)
      (fun _ ↦ benchmarkMass_pos) (fun _ ↦ benchmarkDamping_pos.le)
      benchmarkDepth_pos benchmarkSigma_pos (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ le_rfl) hz0_cf
  have hz_ne_const : z ≠ (fun _ ↦ z₀) := by
    intro hconst
    have hderiv0 : HasDerivAt z 0 0 := hconst ▸ hasDerivAt_const (0 : ℝ) z₀
    have hvf0 : ljStateVectorField (fun _ ↦ benchmarkMass) (fun _ ↦ benchmarkDamping)
        benchmarkDepth (fun _ _ ↦ benchmarkSigma) z₀ = 0 := by
      have hd := hz.hasDerivAt le_rfl
      rw [hz.apply_zero] at hd
      exact hd.unique hderiv0
    have hmem : z₀ ∈ equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma) := by
      rw [equilibriumSet_eq_zeroDissipationSet_inter_ker
        (fun _ ↦ benchmarkMass_pos) (fun _ ↦ benchmarkDamping)]
      exact ⟨⟨hz0_cf, rfl⟩, hvf0⟩
    exact hz0_not_eq hmem
  set E₀ : ℝ := totalEnergy (fun _ ↦ benchmarkMass) benchmarkDepth (fun _ _ ↦ benchmarkSigma) z₀
  have hE₀_neg : E₀ < 0 := by
    dsimp only [E₀, z₀]
    rw [totalEnergy_def, kineticEnergy_zero, zero_add, totalPotential_two_eq, hr0_val]
    exact ljPairPotential_neg_of_gt benchmarkDepth_pos benchmarkSigma_pos (by
      unfold benchmarkSigma; norm_num)
  have hE₀_pos_neg : 0 < -E₀ := neg_pos.mpr hE₀_neg
  let R_rel : ℝ := (4 * benchmarkDepth * benchmarkSigma ^ 6 / (-E₀)) ^ ((1 : ℝ) / 6)
  have hR_rel_pos : 0 < R_rel :=
    Real.rpow_pos_of_pos (div_pos (mul_pos (by linarith [benchmarkDepth_pos])
      (pow_pos benchmarkSigma_pos 6)) hE₀_pos_neg) _
  have hR_rel_pow6 : R_rel ^ 6 = 4 * benchmarkDepth * benchmarkSigma ^ 6 / (-E₀) := by
    dsimp only [R_rel]
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by
      have := benchmarkDepth_pos; have := benchmarkSigma_pos; positivity)]
    norm_num
  have hdist_le : ∀ t ≥ 0, pairDist (z t).1 0 1 ≤ R_rel := fun t ht ↦ by
    have hEt : totalEnergy (fun _ ↦ benchmarkMass) benchmarkDepth
        (fun _ _ ↦ benchmarkSigma) (z t) ≤ E₀ :=
      hz.totalEnergy_le_initial (fun _ ↦ benchmarkMass_pos.ne') (fun _ ↦ benchmarkDamping_pos.le)
        (fun _ _ ↦ rfl) ht
    have hUt : ljPairPotential benchmarkDepth benchmarkSigma (pairDist (z t).1 0 1) ≤ E₀ := by
      have htot := (totalPotential_le_totalEnergy (fun _ ↦ benchmarkMass_pos.le)
        benchmarkDepth (fun _ _ ↦ benchmarkSigma) (z t)).trans hEt
      rwa [totalPotential_two_eq] at htot
    have hr_pos : 0 < pairDist (z t).1 0 1 := (hz.isCollisionFreeConfig ht).pairDist_pos (by decide)
    have hpow_le : -4 * benchmarkDepth * (benchmarkSigma / pairDist (z t).1 0 1) ^ 6 ≤ E₀ := by
      rw [ljPairPotential_def] at hUt
      have h12 : 0 ≤ 4 * benchmarkDepth * (benchmarkSigma / pairDist (z t).1 0 1) ^ 12 := by
        have := benchmarkDepth_pos; positivity
      linarith
    have hpow6 : (pairDist (z t).1 0 1) ^ 6 ≤ R_rel ^ 6 := by
      rw [hR_rel_pow6, le_div_iff₀ hE₀_pos_neg]
      have hdiv : (-E₀) ≤
          (4 * benchmarkDepth * benchmarkSigma ^ 6) / (pairDist (z t).1 0 1) ^ 6 := by
        rw [div_pow] at hpow_le
        have heq : 4 * benchmarkDepth * (benchmarkSigma ^ 6 / (pairDist (z t).1 0 1) ^ 6) =
            (4 * benchmarkDepth * benchmarkSigma ^ 6) / (pairDist (z t).1 0 1) ^ 6 := by ring
        linarith
      have hr6 : 0 < (pairDist (z t).1 0 1) ^ 6 := pow_pos hr_pos 6
      have hmul := (le_div_iff₀ hr6).mp hdiv
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hR_rel_pos.le hpow6
  have hsum_pos : ∀ t ≥ 0, (z t).1 0 + (z t).1 1 = x₀ 0 + x₀ 1 := fun t ht ↦ by
    have hs := hz.sum_pos_eq_of_sum_vel_zero benchmarkMass_pos (fun _ _ ↦ rfl) (by simp [z₀]) ht
    simpa only [Fin.sum_univ_two] using hs
  let R_x : ℝ := (‖x₀ 0 + x₀ 1‖ + R_rel) / 2
  have hRx : ∀ t ≥ 0, ‖(z t).1‖ ≤ R_x := fun t ht ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hdiff : ‖(z t).1 0 - (z t).1 1‖ ≤ R_rel := hdist_le t ht
    have hsum := hsum_pos t ht
    fin_cases i
    · change ‖(z t).1 0‖ ≤ R_x
      have h2x : (2 : ℝ) • (z t).1 0 = (x₀ 0 + x₀ 1) + ((z t).1 0 - (z t).1 1) := by
        rw [← hsum, two_smul]; abel
      have hnorm := congr_arg norm h2x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two] at hnorm
      have htri := norm_add_le (x₀ 0 + x₀ 1) ((z t).1 0 - (z t).1 1)
      dsimp only [R_x]; linarith
    · change ‖(z t).1 1‖ ≤ R_x
      have h2x : (2 : ℝ) • (z t).1 1 = (x₀ 0 + x₀ 1) - ((z t).1 0 - (z t).1 1) := by
        rw [← hsum, two_smul]; abel
      have hnorm := congr_arg norm h2x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two] at hnorm
      have htri := norm_sub_le (x₀ 0 + x₀ 1) ((z t).1 0 - (z t).1 1)
      dsimp only [R_x]; linarith
  obtain ⟨x_e, hx_e, hx_lim, hv_lim, _, _, _, _, _⟩ :=
    theorem_Th1_convergence_to_equilibrium (by decide : 2 ≤ 2)
      (m := fun _ : Fin 2 ↦ benchmarkMass) (c := fun _ : Fin 2 ↦ benchmarkDamping)
      (a := benchmarkDepth) (σ := fun _ _ : Fin 2 ↦ benchmarkSigma)
      (σ_min := benchmarkSigma)
      (fun _ ↦ benchmarkMass_pos) (fun _ ↦ benchmarkDamping_pos)
      benchmarkDepth_pos benchmarkSigma_pos (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ le_rfl) hz hRx
  have hdist_eq : pairDist x_e 0 1 = benchmarkEquilibriumDist :=
    (mem_equilibriumSet_two_iff benchmarkDepth_pos benchmarkSigma_pos rfl x_e).mp hx_e
  exact ⟨z, hz, hz0_not_eq, hz_ne_const, x_e, hx_e, hdist_eq, hx_lim, hv_lim⟩

/-- Concrete joint instantiation of Theorem III.1 (`theorem_Th1_convergence_to_equilibrium`) on the
three-agent planar benchmark system ($N = 3, d = 2$) initialized at the equilateral triangle
formation of side $r^* = 2^{1/6}\sigma$. -/
theorem benchmark_equilateral_convergence_witness :
    ∃ z : ℝ → PhaseState 3 2,
      IsLJGlobalTrajectory (fun _ ↦ benchmarkMass) (fun _ ↦ benchmarkDamping)
        benchmarkDepth (fun _ _ ↦ benchmarkSigma)
        (equilateralTriangleConfig benchmarkEquilibriumDist, 0) z ∧
      ∃ x_e : Config 3 2,
        (x_e, (0 : Config 3 2)) ∈
          equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma) ∧
        Tendsto (fun t ↦ (z t).1) atTop (𝓝 x_e) ∧
        Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  set z0 : PhaseState 3 2 := (equilateralTriangleConfig benchmarkEquilibriumDist, 0)
  have hz0_eq : z0 ∈ equilibriumSet benchmarkDepth (fun _ _ ↦ benchmarkSigma) :=
    equilateralTriangleConfig_mem_equilibriumSet benchmarkDepth benchmarkSigma_pos
  have hz : IsLJGlobalTrajectory (fun _ ↦ benchmarkMass) (fun _ ↦ benchmarkDamping)
      benchmarkDepth (fun _ _ ↦ benchmarkSigma) z0 (fun _ ↦ z0) :=
    isLJGlobalTrajectory_const_of_mem_equilibriumSet _ _ hz0_eq
  obtain ⟨x_e, hx_e, hx_lim, hv_lim, _, _, _, _, _⟩ :=
    theorem_Th1_convergence_to_equilibrium (by decide : 2 ≤ 3)
      (m := fun _ : Fin 3 ↦ benchmarkMass) (c := fun _ : Fin 3 ↦ benchmarkDamping)
      (a := benchmarkDepth) (σ := fun _ _ : Fin 3 ↦ benchmarkSigma)
      (σ_min := benchmarkSigma)
      (fun _ ↦ benchmarkMass_pos) (fun _ ↦ benchmarkDamping_pos)
      benchmarkDepth_pos benchmarkSigma_pos (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ le_rfl) hz (R_x := ‖z0.1‖) (fun _ _ ↦ le_rfl)
  exact ⟨fun _ ↦ z0, hz, x_e, hx_e, hx_lim, hv_lim⟩

end NumericalBenchmarks

end Papers.arxiv_2605_01161

end

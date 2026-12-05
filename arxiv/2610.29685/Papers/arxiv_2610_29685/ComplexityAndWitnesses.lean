module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.PolynomialChaos.MultiIndex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2610_29685.AccuracyAndPriors
public import Papers.arxiv_2610_29685.FourthMomentsAndKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Papers.arxiv_2610_29685.ExactPriorIntegrals

/-!
# Combinatorial Counts, Sphere-to-Cube Volume Ratio, Test Models, and Concrete Witnesses

Formalization of Sections 3.3–3.5 (`smooth_optimize.tex`) and Section 4 (`smooth_tests.tex`) of
Pratt, Savchuk, Erdogan, Kataria, Martin, Jahan, and Viens, *Optimally Emulating Smooth Functions
for Bayesian Analyses* (`arXiv:2610.29685`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `numCoeffsExactOrder`, `numCoeffsLeOrder`, `numCoeffsExactOrder_eq_choose`,
  `numCoeffsLeOrder_eq_choose`, `numCoeffsLeOrder_eq_card_polyMultiIndices`,
  `succ_mul_numCoeffsExactOrder_succ`, `succ_mul_numCoeffsLeOrder_succ`, `numCoeffs_benchmarks` —
  exact and cumulative monomial expansion counts (`eq:NcCounta`, `eq:NcCountb`), degree-ratio
  identities, and benchmark counts for $N = 6, 12, 20$.
* `solidAngle`, `intervalIntegral_pow_pred_eq`, `volume_ball_toReal_eq_solidAngle_mul`,
  `unitBallToCubeVolRatio`, `volume_unitBall_div_cube_even`, `volume_unitBall_div_cube_odd`,
  `unitBallToCubeVolRatio_even`, `unitBallToCubeVolRatio_odd`, `unitBallToCubeVolRatio_two`,
  `unitBallToCubeVolRatio_three`, `unitBallToCubeVolRatio_ten_lt`,
  `unitBallToCubeVolRatio_ten_gt` — $N$-dimensional solid angle, radial ball volume formula, and
  sphere-to-cube volume ratio in arbitrary dimension $N$.
* `typeAModel`, `typeAModel_eq_polyEmulator`, `typeBArg`, `typeBS5`, `typeBModel`,
  `abs_typeBS5_lt_one`, `continuous_typeAModel`, `continuous_typeBModel` — Type-$A$ and Type-$B$
  test model families (`smooth_tests.tex:25-38`, `eq:randomeqs`).
* `witnessTrainPts2D`, `witnessTrainPts2D_injective`, `exists_accuracyMetric_witness_zero_nugget`,
  `exists_accuracyMetric_witness_nugget` — concrete 2D 3-point intended-domain inhabitation
  witnesses for Section 3 joint hypotheses under Gaussian ($\beta = 3$) and uniform ($[-1, 1]^2$)
  product priors with zero nugget and diagonal nugget $\Delta = 10^{-4} I$.

## Source correspondence

* `smooth_optimize.tex`:
  - , , and parameter-count benchmarks
    (`smooth_optimize.tex:206-231`) — `numCoeffsExactOrder`, `numCoeffsLeOrder`,
    `numCoeffsExactOrder_eq_choose`, `numCoeffsLeOrder_eq_choose`,
    `succ_mul_numCoeffsExactOrder_succ`, `numCoeffs_benchmarks`.
  - Solid angle, hyper-sphere volume, and sphere-to-cube volume ratio
    (`smooth_optimize.tex:299-316`) — `solidAngle`, `intervalIntegral_pow_pred_eq`,
    `volume_ball_toReal_eq_solidAngle_mul`, `unitBallToCubeVolRatio`,
    `unitBallToCubeVolRatio_even`, `unitBallToCubeVolRatio_odd`, `unitBallToCubeVolRatio_two`,
    `unitBallToCubeVolRatio_three`, `unitBallToCubeVolRatio_ten`, `unitBallToCubeVolRatio_ten_lt`,
    `unitBallToCubeVolRatio_ten_gt`.
* `smooth_tests.tex`:
  - Type-$A$ polynomial test model (`smooth_tests.tex:25-28`) — `typeAModel`,
    `typeAModel_zero`, `continuous_typeAModel`, `typeAModel_eq_polyEmulator`.
  - Type-$B$ randomized test model (, `smooth_tests.tex:32-38`) —
    `typeBArg`, `typeBS5`, `typeBModel`, `abs_typeBS5_lt_one`, `continuous_typeBModel`.

## Formalization Notes

* `smooth_optimize.tex:230` states the degree-$(K + 1)$ to degree-$K$ monomial ratio as
  $(N_{\mathrm{pars}} + K) / K$; the true factor is $(N_{\mathrm{pars}} + K) / (K + 1)$
  (`succ_mul_numCoeffsExactOrder_succ`).
* `smooth_tests.tex:34` literally writes `D_4 \sinh(t_3 / \Lambda_4)` reusing index `t_3` instead
  of `t_4` (preserved literally in `typeBModel`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter PaperLib
open scoped Matrix Nat Topology

namespace Papers.arxiv_2610_29685

/-! ### 4. Combinatorial Monomial Counts -/

section MonomialCounts

/-- Number of expansion coefficients of exact total degree $K$ in $N$ parameters (`eq:NcCounta`). -/
def numCoeffsExactOrder (N K : ℕ) : ℕ := ((Finset.univ : Finset (Fin N)).finsuppAntidiag K).card

/-- Definitional unfolding of `numCoeffsExactOrder`. -/
theorem numCoeffsExactOrder_def (N K : ℕ) :
    numCoeffsExactOrder N K = ((Finset.univ : Finset (Fin N)).finsuppAntidiag K).card := rfl

/-- Number of expansion coefficients of total degree at most $K$ in $N$ parameters
(`eq:NcCountb`). -/
def numCoeffsLeOrder (N K : ℕ) : ℕ := (Finsupp.totalDegFinset (Fin N) K).card

/-- Definitional unfolding of `numCoeffsLeOrder`. -/
theorem numCoeffsLeOrder_def (N K : ℕ) :
    numCoeffsLeOrder N K = (Finsupp.totalDegFinset (Fin N) K).card := rfl

/-- Closed-form binomial identity for exact-degree monomial counts (`eq:NcCounta`). -/
theorem numCoeffsExactOrder_eq_choose (N K : ℕ) :
    numCoeffsExactOrder N K = (N + K - 1).choose K := by
  rw [numCoeffsExactOrder_def, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin]

/-- Closed-form binomial identity for cumulative monomial counts (`eq:NcCountb`). -/
theorem numCoeffsLeOrder_eq_choose (N K : ℕ) : numCoeffsLeOrder N K = (N + K).choose K :=
  Finsupp.card_totalDegFinset_fin N K

private lemma finsupp_degree_eq_sum_univ {N : ℕ} (α : Fin N →₀ ℕ) :
    α.degree = ∑ i : Fin N, α i := by
  rw [_root_.Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ α.support)
    fun i _ hi ↦ _root_.Finsupp.notMem_support_iff.mp hi

/-- Equivalence between `numCoeffsLeOrder N Kmax` and `(polyMultiIndices N Kmax).card`. -/
theorem numCoeffsLeOrder_eq_card_polyMultiIndices (N Kmax : ℕ) :
    numCoeffsLeOrder N Kmax = (polyMultiIndices N Kmax).card := by
  rw [numCoeffsLeOrder_def]
  refine Finset.card_bij (fun α _ ↦ (α : Fin N → ℕ)) (fun α hα ↦ ?_)
    (fun _ _ _ _ h ↦ DFunLike.coe_injective h) (fun n hn ↦ ?_)
  · rw [mem_polyMultiIndices, ← finsupp_degree_eq_sum_univ]
    exact Finsupp.mem_totalDegFinset_iff.mp hα
  · refine ⟨_root_.Finsupp.equivFunOnFinite.symm n, Finsupp.mem_totalDegFinset_iff.mpr ?_, rfl⟩
    rw [finsupp_degree_eq_sum_univ]
    exact mem_polyMultiIndices.mp hn

/-- Degree-0 exact monomial count equals `1` (`eq:NcCounta`). -/
theorem numCoeffsExactOrder_zero (N : ℕ) : numCoeffsExactOrder N 0 = 1 := by
  simp [numCoeffsExactOrder_eq_choose]

/-- Degree-1 exact monomial count equals `N` (`eq:NcCounta`). -/
theorem numCoeffsExactOrder_one (N : ℕ) : numCoeffsExactOrder N 1 = N := by
  rw [numCoeffsExactOrder_eq_choose]; cases N <;> simp

/-- Degree-2 exact monomial count formula `2 * N_coeffs(K = 2) = N * (N + 1)` (`eq:NcCounta`). -/
theorem two_mul_numCoeffsExactOrder_two (N : ℕ) : 2 * numCoeffsExactOrder N 2 = N * (N + 1) := by
  rw [numCoeffsExactOrder_eq_choose]; cases N with
  | zero => simp
  | succ n => rw [show n + 1 + 2 - 1 = n + 2 by omega, Nat.choose_two_right,
      show n + 2 - 1 = n + 1 by omega, mul_comm (n + 2) (n + 1),
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd]

/-- Degree-3 exact monomial count formula `6 * N_coeffs(K = 3) = N * (N + 1) * (N + 2)`
(`eq:NcCounta`). -/
theorem six_mul_numCoeffsExactOrder_three (N : ℕ) :
    6 * numCoeffsExactOrder N 3 = N * (N + 1) * (N + 2) := by
  rw [numCoeffsExactOrder_eq_choose]; cases N with
  | zero => simp
  | succ n =>
    rw [show n + 1 + 3 - 1 = n + 3 by omega]
    have h3 := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
    rw [show 3 ! = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 2 = n + 1 by omega] at h3; linarith

/-- Degree-`≤ 0` cumulative monomial count equals `1` (`eq:NcCountb`). -/
theorem numCoeffsLeOrder_zero (N : ℕ) : numCoeffsLeOrder N 0 = 1 := by
  simp [numCoeffsLeOrder_eq_choose]

/-- Degree-`≤ 1` cumulative monomial count equals `N + 1` (`eq:NcCountb`). -/
theorem numCoeffsLeOrder_one (N : ℕ) : numCoeffsLeOrder N 1 = N + 1 := by
  simp [numCoeffsLeOrder_eq_choose]

/-- Degree-`≤ 2` cumulative monomial count `2 * N_coeffs(≤ 2) = (N + 1) * (N + 2)` (`eq:NcCountb`).
-/
theorem two_mul_numCoeffsLeOrder_two (N : ℕ) : 2 * numCoeffsLeOrder N 2 = (N + 1) * (N + 2) := by
  rw [numCoeffsLeOrder_eq_choose, Nat.choose_two_right, show N + 2 - 1 = N + 1 by omega,
    mul_comm (N + 2) (N + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self (N + 1)).two_dvd]

/-- Degree-`≤ 3` cumulative monomial count `6 * N_coeffs(≤ 3) = (N + 1) * (N + 2) * (N + 3)`
(`eq:NcCountb`). -/
theorem six_mul_numCoeffsLeOrder_three (N : ℕ) :
    6 * numCoeffsLeOrder N 3 = (N + 1) * (N + 2) * (N + 3) := by
  rw [numCoeffsLeOrder_eq_choose]; have h3 := Nat.descFactorial_eq_factorial_mul_choose (N + 3) 3
  rw [show 3 ! = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one, show N + 3 - 1 = N + 2 by omega,
    show N + 3 - 2 = N + 1 by omega] at h3; linarith

/-- Degree-to-next-degree ratio identity (`smooth_optimize.tex:230`, repaired denominator
$K + 1$). -/
theorem succ_mul_numCoeffsExactOrder_succ {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (K + 1) * numCoeffsExactOrder N (K + 1) = (N + K) * numCoeffsExactOrder N K := by
  rw [numCoeffsExactOrder_eq_choose, numCoeffsExactOrder_eq_choose,
    show N + (K + 1) - 1 = N + K by omega]
  have hrec := Nat.add_one_mul_choose_eq (N + K - 1) K
  rw [show N + K - 1 + 1 = N + K by omega] at hrec; linarith

/-- Cumulative degree-to-next-degree ratio identity `(K + 1) * N(≤ K+1) = (N + K + 1) * N(≤ K)`.
-/
theorem succ_mul_numCoeffsLeOrder_succ (N K : ℕ) :
    (K + 1) * numCoeffsLeOrder N (K + 1) = (N + K + 1) * numCoeffsLeOrder N K := by
  rw [numCoeffsLeOrder_eq_choose, numCoeffsLeOrder_eq_choose, show N + (K + 1) = N + K + 1 by omega]
  linarith [Nat.add_one_mul_choose_eq (N + K) K]

/-- Benchmark monomial counts for $N = 6, 12, 20$ (`smooth_optimize.tex:230,250`,
`smooth_tests.tex:49`). -/
theorem numCoeffs_benchmarks :
    numCoeffsLeOrder 6 1 = 7 ∧ numCoeffsLeOrder 6 2 = 28 ∧ numCoeffsLeOrder 6 3 = 84 ∧
      numCoeffsExactOrder 12 3 = 364 ∧ numCoeffsLeOrder 12 2 = 91 ∧
      numCoeffsExactOrder 20 3 = 1540 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [numCoeffsLeOrder_eq_choose, numCoeffsExactOrder_eq_choose] <;> decide

end MonomialCounts

/-! ### 5. Sphere-to-Cube Volume Ratio -/

section SphereToCubeRatio

/-- Total solid angle `Ω_N = 2 π^(N/2) / Γ(N/2)` in `N` dimensions. -/
def solidAngle (N : ℕ) : ℝ := 2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2)

/-- Definitional unfolding of `solidAngle`. -/
theorem solidAngle_def (N : ℕ) :
    solidAngle N = 2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) := rfl

/-- Radial volume integral `∫_{0}^{R} r^(N - 1) dr = R^N / N` for `1 ≤ N`. -/
theorem intervalIntegral_pow_pred_eq {N : ℕ} (hN : 1 ≤ N) (R : ℝ) :
    ∫ r in (0 : ℝ)..R, r ^ (N - 1) = R ^ N / (N : ℝ) := by
  rw [integral_pow, Nat.sub_add_cancel hN, zero_pow (by omega), sub_zero]
  congr 1; exact_mod_cast Nat.sub_add_cancel hN

/-- Volume of the `N`-dimensional Euclidean ball of radius `R ≥ 0` in terms of `solidAngle N`:
`V_sphere(N, R) = Ω_N (R^N / N)` for `1 ≤ N`. -/
theorem volume_ball_toReal_eq_solidAngle_mul {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)).toReal =
      solidAngle N * (R ^ N / (N : ℝ)) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [Metric.ball_zero, zero_pow (by omega : N ≠ 0)]
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
    have hball := InnerProductSpace.volume_ball (0 : EuclideanSpace ℝ (Fin N)) R
    rw [hfin] at hball
    have hG1 : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [hball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hRpos.le,
      ENNReal.toReal_ofReal (by positivity), solidAngle_def,
      Real.Gamma_add_one (by positivity : (N : ℝ) / 2 ≠ 0)]
    have hpi : √Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1; ring
    rw [hpi]
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hGne : Real.Gamma ((N : ℝ) / 2) ≠ 0 := hG.ne'
    field_simp [hNne, hGne]

/-- Volume ratio $V_{\mathrm{sphere}}(N, R = 1) / V_{\mathrm{cube}}(N)$
(`smooth_optimize.tex:301-315`). -/
def unitBallToCubeVolRatio (N : ℕ) : ℝ :=
  (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal / (2 : ℝ) ^ N

/-- Definitional unfolding of `unitBallToCubeVolRatio`. -/
theorem unitBallToCubeVolRatio_def (N : ℕ) :
    unitBallToCubeVolRatio N =
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal /
        (2 : ℝ) ^ N := rfl

private lemma doubleFactorial_pos : ∀ n : ℕ, 0 < n‼
  | 0 => by decide | 1 => by decide
  | n + 2 => by rw [Nat.doubleFactorial_add_two]; exact mul_pos (by omega) (doubleFactorial_pos n)

/-- Even-dimension unit-ball-to-cube extended volume ratio (`smooth_optimize.tex:309-315`). -/
theorem volume_unitBall_div_cube_even {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k))) 1) /
        ENNReal.ofReal ((2 : ℝ) ^ (2 * k)) =
      ENNReal.ofReal ((Real.pi / 2) ^ k / ((2 * k)‼ : ℝ)) := by
  have hne : Nonempty (Fin (2 * k)) := Fin.pos_iff_nonempty.mp (by omega)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k))) = 2 * k := by simp
  have hball := InnerProductSpace.volume_ball_of_dim_even hfin
    (0 : EuclideanSpace ℝ (Fin (2 * k))) 1
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at hball
  rw [hball, ← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1
  rw [Nat.doubleFactorial_two_mul]; push_cast
  have hk0 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_pow, show (2 : ℝ) ^ (2 * k) = 2 ^ k * 2 ^ k by rw [two_mul, pow_add]]; field_simp [hk0]

/-- Odd-dimension unit-ball-to-cube extended volume ratio (`smooth_optimize.tex:309-315`). -/
theorem volume_unitBall_div_cube_odd (k : ℕ) :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) /
        ENNReal.ofReal ((2 : ℝ) ^ (2 * k + 1)) =
      ENNReal.ofReal ((Real.pi / 2) ^ k / ((2 * k + 1)‼ : ℝ)) := by
  have hne : Nonempty (Fin (2 * k + 1)) := ⟨0⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k + 1))) = 2 * k + 1 := by simp
  have hball := InnerProductSpace.volume_ball_of_dim_odd hfin
    (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1
  simp only [ENNReal.ofReal_one, one_pow, one_mul, hfin] at hball
  rw [hball, ← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1
  have hdf : ((2 * k + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_pos _).ne'
  rw [div_pow, pow_succ, show (2 : ℝ) ^ (2 * k + 1) = 2 ^ k * 2 ^ k * 2 by
    rw [pow_succ, two_mul, pow_add]]; field_simp [hdf]

/-- Closed-form sphere-to-cube volume ratio in even dimension `2 * k` for `1 ≤ k`. -/
theorem unitBallToCubeVolRatio_even {k : ℕ} (hk : 1 ≤ k) :
    unitBallToCubeVolRatio (2 * k) = (Real.pi / 2) ^ k / ((2 * k)‼ : ℝ) := by
  rw [unitBallToCubeVolRatio_def]
  have h := congrArg ENNReal.toReal (volume_unitBall_div_cube_even hk)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h

/-- Closed-form sphere-to-cube volume ratio in odd dimension `2 * k + 1`. -/
theorem unitBallToCubeVolRatio_odd (k : ℕ) :
    unitBallToCubeVolRatio (2 * k + 1) = (Real.pi / 2) ^ k / ((2 * k + 1)‼ : ℝ) := by
  rw [unitBallToCubeVolRatio_def]
  have h := congrArg ENNReal.toReal (volume_unitBall_div_cube_odd k)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h

/-- Two-dimensional sphere-to-cube volume ratio equals `π / 4` (`smooth_optimize.tex:316`). -/
theorem unitBallToCubeVolRatio_two : unitBallToCubeVolRatio 2 = Real.pi / 4 := by
  have h := unitBallToCubeVolRatio_even (k := 1) le_rfl
  norm_num [Nat.doubleFactorial] at h ⊢; linarith

/-- Three-dimensional sphere-to-cube volume ratio equals `π / 6` (`smooth_optimize.tex:316`). -/
theorem unitBallToCubeVolRatio_three : unitBallToCubeVolRatio 3 = Real.pi / 6 := by
  have h := unitBallToCubeVolRatio_odd 1; norm_num [Nat.doubleFactorial] at h ⊢; linarith

/-- Ten-dimensional sphere-to-cube volume ratio equals `π ^ 5 / 122880`. -/
theorem unitBallToCubeVolRatio_ten : unitBallToCubeVolRatio 10 = Real.pi ^ 5 / 122880 := by
  have h := unitBallToCubeVolRatio_even (k := 5) (by omega); have hdf : (2 * 5)‼ = 3840 := by decide
  rw [show 2 * 5 = 10 by norm_num] at h hdf; rw [h, hdf]; norm_num; ring

/-- Strict upper bound `unitBallToCubeVolRatio 10 < 3 / 1000` (`smooth_optimize.tex:316`). -/
theorem unitBallToCubeVolRatio_ten_lt : unitBallToCubeVolRatio 10 < 3 / 1000 := by
  rw [unitBallToCubeVolRatio_ten]; linarith [pow_lt_pow_left₀
    (by linarith [Real.pi_lt_d4] : Real.pi < 315 / 100) Real.pi_pos.le (by norm_num : 5 ≠ 0)]

/-- Strict lower bound `2 / 1000 < unitBallToCubeVolRatio 10` (`smooth_optimize.tex:316`). -/
theorem unitBallToCubeVolRatio_ten_gt : (2 / 1000 : ℝ) < unitBallToCubeVolRatio 10 := by
  rw [unitBallToCubeVolRatio_ten]; linarith [pow_lt_pow_left₀
    (by linarith [Real.pi_gt_d2] : (31 / 10 : ℝ) < Real.pi) (by norm_num) (by norm_num : 5 ≠ 0)]

end SphereToCubeRatio

/-! ### 6. Test Models (Type-A and Type-B) and Non-Degenerate Intended-Domain Witnesses -/

section TestModelsAndWitnesses

/-- Type-$A$ polynomial test model (`smooth_tests.tex:25-27`). -/
def typeAModel (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) * ∑ α ∈ Finsupp.totalDegFinset (Fin N) Kmax,
    (A (α : Fin N → ℕ) / √(∏ i : Fin N, ((α i)! : ℝ))) * ∏ i : Fin N, (θ i / Λ) ^ (α i)

/-- Definitional unfolding of `typeAModel`. -/
theorem typeAModel_def (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    typeAModel N Kmax Λ A θ = Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) *
      ∑ α ∈ Finsupp.totalDegFinset (Fin N) Kmax,
        (A (α : Fin N → ℕ) / √(∏ i : Fin N, ((α i)! : ℝ))) *
          ∏ i : Fin N, (θ i / Λ) ^ (α i) := rfl

/-- Evaluation of `typeAModel` at the origin returns the constant coefficient `A 0`. -/
theorem typeAModel_zero (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ) :
    typeAModel N Kmax Λ A 0 = A 0 := by
  rw [typeAModel_def]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, one_mul, PiLp.zero_apply]
  rw [Finset.sum_eq_single (0 : Fin N →₀ ℕ)]
  · simp [Pi.zero_def]
  · intro α _ hα; obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hα (_root_.Finsupp.ext hnone)
    have hprod : (∏ j : Fin N, (0 : ℝ) ^ (α j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hprod]
  · exact fun h0 ↦ absurd (Finsupp.zero_mem_totalDegFinset Kmax) h0

/-- Continuity of `typeAModel N Kmax Λ A` on `EuclideanSpace ℝ (Fin N)`. -/
theorem continuous_typeAModel (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ) :
    Continuous (typeAModel N Kmax Λ A) := by
  rw [show typeAModel N Kmax Λ A = fun θ ↦ Real.exp (-‖θ‖ ^ 2 / (2 * Λ ^ 2)) *
      ∑ α ∈ Finsupp.totalDegFinset (Fin N) Kmax,
        (A (α : Fin N → ℕ) / √(∏ i : Fin N, ((α i)! : ℝ))) * ∏ i : Fin N, (θ i / Λ) ^ (α i)
      from funext (typeAModel_def N Kmax Λ A)]
  fun_prop

/-- Exact equivalence between the Type-$A$ finite-order expansion `typeAModel` and
`polyEmulator`. -/
theorem typeAModel_eq_polyEmulator (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    typeAModel N Kmax Λ A θ = polyEmulator N Kmax Λ A θ := by
  rw [typeAModel_def, polyEmulator_def, Finset.mul_sum]
  refine Finset.sum_bij (fun α _ ↦ (α : Fin N → ℕ)) (fun α hα ↦ ?_)
    (fun _ _ _ _ h ↦ DFunLike.coe_injective h) (fun n hn ↦ ?_) (fun α _ ↦ ?_)
  · rw [mem_polyMultiIndices, ← finsupp_degree_eq_sum_univ]
    exact Finsupp.mem_totalDegFinset_iff.mp hα
  · refine ⟨_root_.Finsupp.equivFunOnFinite.symm n, Finsupp.mem_totalDegFinset_iff.mpr ?_, rfl⟩
    rw [finsupp_degree_eq_sum_univ]
    exact mem_polyMultiIndices.mp hn
  · rw [mathcalT_eq_inv_sqrt_prod_factorial_mul]
    simp only [div_eq_mul_inv]; ring

/-- Auxiliary quadratic argument $t_i(\theta)$ for Type-$B$ test models (`eq:randomeqs`). -/
def typeBArg (r₁ : Fin 6 → Fin 6 → ℝ) (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (lams : Fin 6 → Fin 6 → ℝ) (θ : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) : ℝ :=
  ∑ j : Fin 6, r₁ i j * θ j / √6 + ∑ j : Fin 6, ∑ k : Fin 6, r₂ i j k * θ j * θ k / lams j k

/-- Definitional unfolding of `typeBArg`. -/
theorem typeBArg_def (r₁ : Fin 6 → Fin 6 → ℝ) (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (lams : Fin 6 → Fin 6 → ℝ) (θ : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    typeBArg r₁ r₂ lams θ i = ∑ j : Fin 6, r₁ i j * θ j / √6 +
      ∑ j : Fin 6, ∑ k : Fin 6, r₂ i j k * θ j * θ k / lams j k := rfl

/-- Normalized argument $s_5(\theta) = t_5(\theta) / \sqrt{\Lambda_5^2 + t_5(\theta)^2}$ for the
inverse hyperbolic tangent term in Type-$B$ test models (`eq:randomeqs`). -/
def typeBS5 (Λs : Fin 6 → ℝ) (r₁ : Fin 6 → Fin 6 → ℝ) (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (lams : Fin 6 → Fin 6 → ℝ) (θ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  let t₅ := typeBArg r₁ r₂ lams θ 5; t₅ / √(Λs 5 ^ 2 + t₅ ^ 2)

/-- Definitional unfolding of `typeBS5`. -/
theorem typeBS5_def (Λs : Fin 6 → ℝ) (r₁ : Fin 6 → Fin 6 → ℝ) (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (lams : Fin 6 → Fin 6 → ℝ) (θ : EuclideanSpace ℝ (Fin 6)) :
    typeBS5 Λs r₁ r₂ lams θ =
      let t₅ := typeBArg r₁ r₂ lams θ 5; t₅ / √(Λs 5 ^ 2 + t₅ ^ 2) := rfl

/-- Type-$B$ randomized test model (`eq:randomeqs`). -/
def typeBModel (D Λs : Fin 6 → ℝ) (r₁ : Fin 6 → Fin 6 → ℝ) (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (lams : Fin 6 → Fin 6 → ℝ) (θ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  let t := typeBArg r₁ r₂ lams θ
  D 0 * Real.cos (t 0 / Λs 0) + D 1 * Real.sin (t 1 / Λs 1) +
    D 2 * Real.arctan (t 2 / Λs 2) + D 3 * Real.cosh (t 3 / Λs 3) +
    D 4 * Real.sinh (t 3 / Λs 4) + D 5 * Real.artanh (typeBS5 Λs r₁ r₂ lams θ)

/-- Definitional unfolding of `typeBModel`. -/
theorem typeBModel_def (D Λs : Fin 6 → ℝ) (r₁ : Fin 6 → Fin 6 → ℝ)
    (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ) (lams : Fin 6 → Fin 6 → ℝ)
    (θ : EuclideanSpace ℝ (Fin 6)) :
    typeBModel D Λs r₁ r₂ lams θ =
      let t := typeBArg r₁ r₂ lams θ
      D 0 * Real.cos (t 0 / Λs 0) + D 1 * Real.sin (t 1 / Λs 1) +
        D 2 * Real.arctan (t 2 / Λs 2) + D 3 * Real.cosh (t 3 / Λs 3) +
        D 4 * Real.sinh (t 3 / Λs 4) + D 5 * Real.artanh (typeBS5 Λs r₁ r₂ lams θ) := rfl

/-- Strict bound `|s₅(θ)| < 1` ensuring `artanh (s₅(θ))` stays within its analytic domain
(`eq:randomeqs`). -/
theorem abs_typeBS5_lt_one {Λs : Fin 6 → ℝ} (h5 : Λs 5 ≠ 0) (r₁ : Fin 6 → Fin 6 → ℝ)
    (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ) (lams : Fin 6 → Fin 6 → ℝ)
    (θ : EuclideanSpace ℝ (Fin 6)) :
    |typeBS5 Λs r₁ r₂ lams θ| < 1 := by
  rw [typeBS5_def]; set t₅ := typeBArg r₁ r₂ lams θ 5
  have hden : 0 < √(Λs 5 ^ 2 + t₅ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hden, div_lt_one hden, ← abs_of_pos hden]
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by
    rw [sq_abs, sq_abs, Real.sq_sqrt (by positivity)]; linarith [sq_pos_of_ne_zero h5])

/-- Continuity of the Type-$B$ model family whenever `Λs 5 ≠ 0`. -/
theorem continuous_typeBModel (D : Fin 6 → ℝ) {Λs : Fin 6 → ℝ} (h5 : Λs 5 ≠ 0)
    (r₁ : Fin 6 → Fin 6 → ℝ) (r₂ : Fin 6 → Fin 6 → Fin 6 → ℝ) (lams : Fin 6 → Fin 6 → ℝ) :
    Continuous (typeBModel D Λs r₁ r₂ lams) := by
  have ht : ∀ i, Continuous fun θ ↦ typeBArg r₁ r₂ lams θ i := fun i ↦ by
    rw [show (fun θ ↦ typeBArg r₁ r₂ lams θ i) = fun θ ↦ ∑ j : Fin 6, r₁ i j * θ j / √6 +
        ∑ j : Fin 6, ∑ k : Fin 6, r₂ i j k * θ j * θ k / lams j k from
      funext fun θ ↦ typeBArg_def r₁ r₂ lams θ i]
    fun_prop
  have hs5 : Continuous (typeBS5 Λs r₁ r₂ lams) := by
    rw [show typeBS5 Λs r₁ r₂ lams = fun θ ↦ typeBArg r₁ r₂ lams θ 5 /
        √(Λs 5 ^ 2 + typeBArg r₁ r₂ lams θ 5 ^ 2) from
      funext (typeBS5_def Λs r₁ r₂ lams)]
    exact (ht 5).div (Real.continuous_sqrt.comp (continuous_const.add
      ((ht 5).pow 2))) fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hartanh : Continuous fun θ ↦ Real.artanh (typeBS5 Λs r₁ r₂ lams θ) := by
    rw [show (fun θ ↦ Real.artanh (typeBS5 Λs r₁ r₂ lams θ)) =
      fun θ ↦ Real.log √((1 + typeBS5 Λs r₁ r₂ lams θ) / (1 - typeBS5 Λs r₁ r₂ lams θ)) from rfl]
    refine Continuous.log (Real.continuous_sqrt.comp ((continuous_const.add hs5).div
      (continuous_const.sub hs5) fun θ ↦ ?_)) fun θ ↦ ?_
    · linarith [(abs_lt.mp (abs_typeBS5_lt_one h5 r₁ r₂ lams θ)).2]
    · have hm := abs_lt.mp (abs_typeBS5_lt_one h5 r₁ r₂ lams θ)
      exact (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))).ne'
  rw [show typeBModel D Λs r₁ r₂ lams = fun θ ↦
      D 0 * Real.cos (typeBArg r₁ r₂ lams θ 0 / Λs 0) +
        D 1 * Real.sin (typeBArg r₁ r₂ lams θ 1 / Λs 1) +
        D 2 * Real.arctan (typeBArg r₁ r₂ lams θ 2 / Λs 2) +
        D 3 * Real.cosh (typeBArg r₁ r₂ lams θ 3 / Λs 3) +
        D 4 * Real.sinh (typeBArg r₁ r₂ lams θ 3 / Λs 4) +
        D 5 * Real.artanh (typeBS5 Λs r₁ r₂ lams θ) from
    funext (typeBModel_def D Λs r₁ r₂ lams)]
  exact ((((((continuous_const.mul (Real.continuous_cos.comp ((ht 0).div_const _))).add
    (continuous_const.mul (Real.continuous_sin.comp ((ht 1).div_const _)))).add
    (continuous_const.mul (Real.continuous_arctan.comp ((ht 2).div_const _)))).add
    (continuous_const.mul (Real.continuous_cosh.comp ((ht 3).div_const _)))).add
    (continuous_const.mul (Real.continuous_sinh.comp ((ht 3).div_const _)))).add
    (continuous_const.mul hartanh))

/-- Non-degenerate 2D 3-point training configuration `![(0, 0), (1, 0), (0, 1)]`. -/
def witnessTrainPts2D : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `witnessTrainPts2D`. -/
theorem witnessTrainPts2D_def :
    witnessTrainPts2D = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] :=
  rfl

/-- Distinctness (injectivity) of the 2D 3-point training configuration `witnessTrainPts2D`. -/
theorem witnessTrainPts2D_injective : Function.Injective witnessTrainPts2D := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [witnessTrainPts2D_def] at hij ⊢

private lemma witness2D_core (Δ : Matrix (Fin 3) (Fin 3) ℝ) (hΔ : Δ.PosSemidef)
    (P₁ : ℝ → ℝ) (hP1_one : ∫ t, P₁ t = 1) (hP1_int : Integrable P₁)
    (hI_int : ∀ a b, prior1DIIntegrable (fun _ ↦ P₁) witnessTrainPts2D 3 a b)
    (hJa_int : ∀ a b, prior1DJaIntegrable (fun _ ↦ P₁) witnessTrainPts2D 3 a b)
    (hJb_int : ∀ a b, prior1DJbIntegrable (fun _ ↦ P₁) witnessTrainPts2D 3 a b)
    (hK_int : ∀ a b, prior1DKIntegrable (fun _ ↦ P₁) witnessTrainPts2D 3 a b)
    (hI_pos : ∀ a b i, 0 < prior1DI P₁ (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3) :
    let θ_pts := witnessTrainPts2D; let Λ : ℝ := 3; let σ_A : ℝ := 100
    let B := covMatrixB θ_pts Λ Δ; let B' := covMatrixBDeriv θ_pts Λ
    let t := (B' * B⁻¹).trace; let s := (B' * B⁻¹ * B' * B⁻¹).trace
    let W_ΛΛ := priorWLambdaLambda 3 Λ t s
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ∏ i : Fin 2, P₁ (θ i)
    B.PosDef ∧ 0 < B.det ∧ 0 < W_ΛΛ ∧ (priorExpectedWInv 3 σ_A Λ t s).PosDef ∧
      (∀ a b, 0 < priorMatrixI P θ_pts Λ a b) ∧
      accuracyMetric P θ_pts Λ W_ΛΛ B B' = accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' := by
  intro θ_pts Λ σ_A B B' t s W_ΛΛ P
  have hB : B.PosDef := posDef_covMatrixB witnessTrainPts2D_injective (by norm_num) hΔ
  obtain ⟨_, hWpos, hWpd⟩ := priorWLambdaLambda_pos_of_injective (N := 2) (M := 3) (by omega)
    witnessTrainPts2D_injective (Λ := Λ) (σ_A := σ_A) (by norm_num) (by norm_num) hΔ
  refine ⟨hB, hB.det_pos, hWpos, hWpd,
    priorMatrixI_pos_of_prod (fun _ ↦ rfl) θ_pts Λ hI_pos,
    accuracyMetric_eq_accuracyMetricTrace_of_prod (fun _ ↦ rfl) θ_pts Λ W_ΛΛ hB.isHermitian
      (isSymm_covMatrixBDeriv θ_pts Λ) (fun _ ↦ hP1_one) (fun _ ↦ hP1_int)
      hI_int hJa_int hJb_int hK_int⟩

/-- Intended-domain inhabitation witness with zero nugget ($\Delta = 0$) for $N = 2$, $M = 3$,
$\Lambda = 3$, and variance-matched product Gaussian prior ($\beta = 3$). -/
theorem exists_accuracyMetric_witness_zero_nugget :
    let θ_pts := witnessTrainPts2D; let Λ : ℝ := 3; let σ_A : ℝ := 100
    let Δ : Matrix (Fin 3) (Fin 3) ℝ := 0
    let B := covMatrixB θ_pts Λ Δ; let B' := covMatrixBDeriv θ_pts Λ
    let t := (B' * B⁻¹).trace; let s := (B' * B⁻¹ * B' * B⁻¹).trace
    let W_ΛΛ := priorWLambdaLambda 3 Λ t s
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ∏ i : Fin 2, gaussianPriorPDF 3 (θ i)
    B.PosDef ∧ 0 < B.det ∧ 0 < W_ΛΛ ∧ (priorExpectedWInv 3 σ_A Λ t s).PosDef ∧
      (∀ a b, 0 < priorMatrixI P θ_pts Λ a b) ∧
      accuracyMetric P θ_pts Λ W_ΛΛ B B' = accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' :=
  witness2D_core 0 Matrix.PosSemidef.zero (gaussianPriorPDF 3)
    (integral_gaussianPriorPDF (by norm_num)) (integrable_gaussianPriorPDF (by norm_num))
    (fun _ _ _ ↦ integrable_gaussianPriorPDF_I (by norm_num) (by norm_num))
    (fun _ _ _ ↦ integrable_gaussianPriorPDF_Ja (by norm_num) (by norm_num))
    (fun _ _ _ ↦ integrable_gaussianPriorPDF_Jb (by norm_num) (by norm_num))
    (fun _ _ _ ↦ integrable_gaussianPriorPDF_K (by norm_num) (by norm_num))
    fun _ _ _ ↦ by rw [prior1DI_gaussianPriorPDF (by norm_num) (by norm_num)]
                   exact gaussianPriorI_pos (by norm_num) _ _ (by norm_num)

/-- Intended-domain inhabitation witness with diagonal nugget $\Delta = 10^{-4} I$ for $N = 2$,
$M = 3$, $\Lambda = 3$, and uniform product prior on $[-1, 1]^2$. -/
theorem exists_accuracyMetric_witness_nugget :
    let θ_pts := witnessTrainPts2D; let Λ : ℝ := 3; let σ_A : ℝ := 100
    let Δ : Matrix (Fin 3) (Fin 3) ℝ := ((0.01 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let B := covMatrixB θ_pts Λ Δ; let B' := covMatrixBDeriv θ_pts Λ
    let t := (B' * B⁻¹).trace; let s := (B' * B⁻¹ * B' * B⁻¹).trace
    let W_ΛΛ := priorWLambdaLambda 3 Λ t s
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ∏ i : Fin 2, uniformPriorPDF 1 (θ i)
    B.PosDef ∧ 0 < B.det ∧ 0 < W_ΛΛ ∧ (priorExpectedWInv 3 σ_A Λ t s).PosDef ∧
      (∀ a b, 0 < priorMatrixI P θ_pts Λ a b) ∧
      accuracyMetric P θ_pts Λ W_ΛΛ B B' = accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' := by
  let Δ : Matrix (Fin 3) (Fin 3) ℝ := ((0.01 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  refine witness2D_core Δ (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Δ], fun x ↦ by
      simp only [star_trivial, Δ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul]; exact Finset.sum_nonneg fun i _ ↦ by nlinarith [sq_nonneg (x i)]⟩)
    (uniformPriorPDF 1) (integral_uniformPriorPDF (by norm_num)) (integrable_uniformPriorPDF 1)
    (fun _ _ _ ↦ integrable_uniformPriorPDF_mul_continuous _ (by fun_prop))
    (fun _ _ _ ↦ by simpa only [mul_assoc] using
      integrable_uniformPriorPDF_mul_continuous (tmax := 1) _ (by fun_prop))
    (fun _ _ _ ↦ by simpa only [mul_assoc] using
      integrable_uniformPriorPDF_mul_continuous (tmax := 1) _ (by fun_prop))
    (fun _ _ _ ↦ by simpa only [mul_assoc] using
      integrable_uniformPriorPDF_mul_continuous (tmax := 1) _ (by fun_prop))
    fun _ _ _ ↦ by rw [prior1DI_uniformPriorPDF (by norm_num) _ _ (by norm_num)]
                   exact uniformPriorI_pos (by norm_num) _ _ (by norm_num)

end TestModelsAndWitnesses

end Papers.arxiv_2610_29685

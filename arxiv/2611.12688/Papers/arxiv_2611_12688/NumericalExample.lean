module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.NumericalExampleCoeffBounds
public import Papers.arxiv_2611_12688.NumericalExampleIntegrals

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2611_12688.Differences
import Papers.arxiv_2611_12688.ExactDiscreteSolutions
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.RemainderAndStokes
import Papers.arxiv_2611_12688.ThetaIdentities

/-!
# Non-Rational Numerical Example and Joint Non-Vacuity Witness (§11)

This module formalizes §11 of `arXiv:2611.12688v1` ("Second-Order Linear
$q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis), studying the non-rational
equation
$$z\, y(zq^{-2}) + (1 - z)^{1/2} y(zq^{-1}) - (1 - z/2)^{1/3} y(z) = 0$$
at $q = 1/2$, $z = 1/1000$, and $\lambda = 6/5$:

1. **Binomial coefficient sequences (`exampleACoeff`, `exampleBCoeff`)**: power-series identities
   for $(1 - z)^{1/2}$ and $(1 - z/2)^{1/3}$, sharp coefficient bounds ($\|a_m\| \le 1$,
   $\|b_m\| \le 2^{-m}$), and verification that `uSol` satisfies `\eqref{exampleUeq}`.
2. **Singularity at $z = q^{-2} = 4$ and Darboux decay $d_n = \mathcal{O}(q^{2n} n^{-3/2})$**:
   analyticity of `uSol` on `Metric.ball 0 (q ^ (-2 : ℤ))`, proof that $u(2) \ne 0$ at $q = 1/2$
   and hence no extension of `uSol` is differentiable at $z = 4$, and rigorous
   $\mathcal{O}(q^{2n} n^{-3/2})$ asymptotics for $d_n$.
3. **Joint non-vacuity witness**: explicit bounds $\|d_m\| \le 4^{-m}$, $\|\beta_m\| \le 2^{-m}$,
   $\|\alpha_m\| \le 1$, and $\sum_{m=0}^\ell \|d_m \alpha_{\ell-m}\| \le 4/3$, showing all
   hypotheses of the main $q$-difference, exact resummation, Theorem 6.1 remainder, and
   difference theorems hold simultaneously at $(q, z, \lambda) = (1/2, 1/1000, 6/5)$.
4. **$\tau$-integral representation and quantitative bounds**: $\tau$-change of variables for
   $v_{n,e}$, rigorous 8-digit bounds for $\hat{q}$, $K(q)$, $P_q^{(c)}(z)$,
   $P_q^{(d)}(z; \lambda)$, $y_E(z)$, $y_\theta(z) - y_E(z)$, $y_\theta(z) - y_\lambda(z)$, and
   Level 0 / Level 1 bounds.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

section JointNonVacuity

/-- Joint non-vacuity witness: all standing hypotheses of the main theorems hold simultaneously at
$q = 1/2$, $z = 1/1000$, $\lambda = 6/5$, $M = 4/3$, $D = 1$. -/
theorem example_joint_hypotheses :
    let q : ℝ := 1 / 2
    let z : ℂ := 1 / 1000
    let lam : ℝ := 6 / 5
    let M : ℝ := 4 / 3
    let D : ℝ := 1
    (0 < q ∧ q < 1 ∧ 0 < lam ∧ 0 < M ∧ 0 < D) ∧
      (z ∈ Complex.slitPlane ∧ |z.arg| ≤ Real.pi / 2 ∧ (∀ k : ℤ, z ≠ (q : ℂ) ^ k)) ∧
      (‖z‖ < q / D) ∧
      (∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) exampleACoeff exampleBCoeff m *
          alphaCoeff (q : ℂ) exampleACoeff exampleBCoeff (l - m)‖ ≤ M * D ^ l) := by
  intro q z lam M D
  have hz_slit : z ∈ Complex.slitPlane := Or.inl (by norm_num [z])
  have hz_arg : |z.arg| ≤ Real.pi / 2 := by
    have hnn : (0 : ℝ) ≤ 1 / 1000 := by norm_num
    rw [show z = (((1 / 1000 : ℝ) : ℂ)) by push_cast; rfl, Complex.arg_ofReal_of_nonneg hnn,
      abs_zero]
    positivity
  have hz_neq : ∀ k : ℤ, z ≠ (q : ℂ) ^ k := fun k hk ↦ by
    have hre : (1 / 1000 : ℝ) = (1 / 2 : ℝ) ^ k := by
      rw [show z = ((1 / 1000 : ℝ) : ℂ) by push_cast; rfl,
        show (q : ℂ) ^ k = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) by dsimp [q]; push_cast; rfl] at hk
      exact Complex.ofReal_injective hk
    have hinv : (1000 : ℝ) = (2 : ℝ) ^ k := by
      have h1 : ((1 / 1000 : ℝ))⁻¹ = ((1 / 2 : ℝ) ^ k)⁻¹ := congrArg Inv.inv hre
      rw [← inv_zpow, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at h1
      linarith [show ((1 / 1000 : ℝ))⁻¹ = 1000 by norm_num]
    rcases le_or_gt 0 k with hk0 | hk0
    · lift k to ℕ using hk0 with m hm
      rw [zpow_natCast] at hinv
      have hnat : (1000 : ℕ) = 2 ^ m := by exact_mod_cast hinv
      have h9 : 2 ^ 9 < 2 ^ m := by rw [← hnat]; norm_num
      have h10 : 2 ^ m < 2 ^ 10 := by rw [← hnat]; norm_num
      have hlt1 : 9 < m := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h9
      have hlt2 : m < 10 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h10
      omega
    · have hle : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨hz_slit, hz_arg, hz_neq⟩, by norm_num [z, q, D], ?_⟩
  simpa [q, M, D] using sum_dCoeff_mul_alphaCoeff_example_half_le

/-- All three resummations `ySolE`, `ySolTheta`, `ySolDiscrete` satisfy the non-rational
$q$-difference equation (11.1) on `Complex.slitPlane ∩ Metric.ball 0 R` for $0 < q < 1$,
$\lambda > 0$. -/
theorem example_ySol_satisfies_q_difference {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) :
    ∃ R > (0 : ℝ), ∀ z ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      (z * ySolE q exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹ ^ 2) +
          (1 - z) ^ (1 / 2 : ℂ) * ySolE q exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹) -
          (1 - z / 2) ^ (1 / 3 : ℂ) * ySolE q exampleACoeff exampleBCoeff z = 0) ∧
      (z * ySolTheta q exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹ ^ 2) +
          (1 - z) ^ (1 / 2 : ℂ) * ySolTheta q exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹) -
          (1 - z / 2) ^ (1 / 3 : ℂ) * ySolTheta q exampleACoeff exampleBCoeff z = 0) ∧
      (z * ySolDiscrete q (lam : ℂ) exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹ ^ 2) +
          (1 - z) ^ (1 / 2 : ℂ) *
            ySolDiscrete q (lam : ℂ) exampleACoeff exampleBCoeff (z * (q : ℂ)⁻¹) -
          (1 - z / 2) ^ (1 / 3 : ℂ) *
            ySolDiscrete q (lam : ℂ) exampleACoeff exampleBCoeff z = 0) := by
  obtain ⟨RE, hRE, hE⟩ := ySolE_satisfies_q_difference hq0 hq1 one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) exampleACoeff_zero exampleBCoeff_zero norm_exampleACoeff_le
    norm_exampleBCoeff_le
  obtain ⟨RT, hRT, hT⟩ := ySolTheta_satisfies_q_difference hq0 hq1 one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) exampleACoeff_zero exampleBCoeff_zero norm_exampleACoeff_le
    norm_exampleBCoeff_le
  obtain ⟨RD, hRD, hD⟩ := ySolDiscrete_satisfies_q_difference hq0 hq1 hlam one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) exampleACoeff_zero exampleBCoeff_zero norm_exampleACoeff_le
    norm_exampleBCoeff_le
  refine ⟨min 1 (min RE (min RT RD)), lt_min one_pos (lt_min hRE (lt_min hRT hRD)),
    fun z ⟨hz_slit, hz_ball⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have hz1 : ‖z‖ < 1 := hz_ball.trans_le (min_le_left _ _)
  have hz2 : ‖z‖ < 2 := hz1.trans (by norm_num)
  have h1 := hE z ⟨hz_slit, Metric.mem_ball.mpr <| (dist_zero_right z).symm ▸
    hz_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h2 := hT z ⟨hz_slit, Metric.mem_ball.mpr <| (dist_zero_right z).symm ▸
    hz_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have h3 := hD z ⟨hz_slit, Metric.mem_ball.mpr <| (dist_zero_right z).symm ▸
    hz_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  dsimp only at h1 h2 h3
  rw [tsum_exampleACoeff_eq hz1, tsum_exampleBCoeff_eq hz2] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Joint exact resummation identities at $(q, z, \lambda) = (1/2, 1/1000, 6/5)$. -/
theorem example_exact_resummations :
    let q : ℝ := 1 / 2
    let z : ℂ := 1 / 1000
    let lam : ℂ := 6 / 5
    ySolE q exampleACoeff exampleBCoeff z =
        uSol (q : ℂ) exampleACoeff exampleBCoeff z *
          ∑' n : ℕ, alphaCoeff (q : ℂ) exampleACoeff exampleBCoeff n * vHyperE q n z ∧
      ySolTheta q exampleACoeff exampleBCoeff z =
        uSol (q : ℂ) exampleACoeff exampleBCoeff z *
          ∑' n : ℕ, alphaCoeff (q : ℂ) exampleACoeff exampleBCoeff n * vHyperTheta q n z ∧
      ySolDiscrete q lam exampleACoeff exampleBCoeff z =
        uSol (q : ℂ) exampleACoeff exampleBCoeff z *
          ∑' n : ℕ, alphaCoeff (q : ℂ) exampleACoeff exampleBCoeff n *
            vHyperDiscrete q lam n z := by
  intro q z lam
  obtain ⟨⟨hq0, hq1, hlam, hM, hD⟩, ⟨hz_slit, _, _⟩, hz_rad, hsum⟩ := example_joint_hypotheses
  dsimp only [q, z, lam]
  have hD' :=
    ySolDiscrete_eq_uSol_mul_tsum_vHyperDiscrete hq0 hq1 hlam hM.le hD hsum hz_slit hz_rad
  rw [show ((6 / 5 : ℝ) : ℂ) = (6 / 5 : ℂ) by push_cast; rfl] at hD'
  exact ⟨ySolE_eq_uSol_mul_tsum_vHyperE hq0 hq1 hM.le hD hsum hz_slit hz_rad,
    ySolTheta_eq_uSol_mul_tsum_vHyperTheta hq0 hq1 hM.le hD hsum hz_slit hz_rad, hD'⟩

/-- Joint exact solution difference formulas at $(q, z, \lambda) = (1/2, 1/1000, 6/5)$. -/
theorem example_differences_joint :
    let q : ℝ := 1 / 2
    let z : ℂ := 1 / 1000
    let lam : ℂ := 6 / 5
    ySolTheta q exampleACoeff exampleBCoeff z - ySolE q exampleACoeff exampleBCoeff z =
        stokesMult (q : ℂ) exampleACoeff exampleBCoeff *
          (uSol (q : ℂ) exampleACoeff exampleBCoeff z /
            qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) * pUniversalC q z ∧
      ySolTheta q exampleACoeff exampleBCoeff z -
          ySolDiscrete q lam exampleACoeff exampleBCoeff z =
        stokesMult (q : ℂ) exampleACoeff exampleBCoeff *
          (uSol (q : ℂ) exampleACoeff exampleBCoeff z /
            qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * z)) * pUniversalD q z lam := by
  intro q z lam
  obtain ⟨⟨hq0, hq1, hlam, hM, hD⟩, ⟨hz_slit, _, hz_neq⟩, hz_rad, hsum⟩ :=
    example_joint_hypotheses
  dsimp only [q, z, lam]
  have hlam0 : (6 / 5 : ℂ) ≠ 0 := by norm_num
  have hlam_pole : ∀ k : ℤ, (6 / 5 : ℂ) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    rw [Complex.neg_re, ← Complex.ofReal_zpow, Complex.ofReal_re] at hre
    have hp : (0 : ℝ) < q ^ k := zpow_pos hq0 k
    norm_num at hre
    linarith
  have hlamz_pole : ∀ k : ℤ, (6 / 5 : ℂ) / (1 / 1000 : ℂ) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    rw [Complex.neg_re, ← Complex.ofReal_zpow, Complex.ofReal_re] at hre
    have hp : (0 : ℝ) < q ^ k := zpow_pos hq0 k
    norm_num at hre
    linarith
  have hD' := ySolTheta_sub_ySolDiscrete hq0 hq1 hlam0 hlam_pole hM.le hD hsum hz_slit hz_neq
    hlamz_pole hz_rad
  exact ⟨ySolTheta_sub_ySolE hq0 hq1 hM.le hD hsum hz_slit hz_neq hz_rad, hD'⟩

/-- Joint Theorem 6.1 remainder bounds at $(q, z, \lambda) = (1/2, 1/1000, 6/5)$ for all $N$. -/
theorem example_remainder_bounds_joint (N : ℕ) :
    let q : ℝ := 1 / 2
    let z : ℂ := 1 / 1000
    let lam : ℂ := 6 / 5
    let M : ℝ := 4 / 3
    let D : ℝ := 1
    let B : ℝ := M * ‖z‖ ^ N *
      (q ^ (-(((N : ℤ) * ((N : ℤ) - 3)) / 2)) *
          TauCeti.qPochhammerInf (-D * q ^ (-2 : ℤ)) q +
        (D / q) ^ N / (1 - ‖z‖ * D / q))
    ‖remainderE q exampleACoeff exampleBCoeff N z‖ ≤ B ∧
      ‖remainderTheta q exampleACoeff exampleBCoeff N z‖ ≤ B ∧
      ‖remainderDiscrete q lam exampleACoeff exampleBCoeff N z‖ ≤ B := by
  intro q z lam M D B
  obtain ⟨⟨hq0, hq1, hlam, hM, hD⟩, ⟨_, hz_arg, _⟩, hz_rad, hsum⟩ := example_joint_hypotheses
  have hz0 : z ≠ 0 := by norm_num [z]
  dsimp only [q, z, lam, M, D, B]
  have hD' := remainderDiscrete_bound_halfplane hq0 hq1 hlam hM.le hD
    exampleACoeff_zero exampleBCoeff_zero hsum hz0 hz_arg hz_rad N
  rw [show ((6 / 5 : ℝ) : ℂ) = (6 / 5 : ℂ) by push_cast; rfl] at hD'
  exact ⟨remainderE_bound_halfplane hq0 hq1 hM.le hD exampleACoeff_zero exampleBCoeff_zero
      hsum hz0 hz_arg hz_rad N,
    remainderTheta_bound_halfplane hq0 hq1 hM.le hD exampleACoeff_zero exampleBCoeff_zero
      hsum hz0 hz_arg hz_rad N, hD'⟩

end JointNonVacuity

/-! ### §11.4 Integral Representations, Numerical Values, and Level-1 Hyperasymptotics -/

section NumericalValuesAndLevel1

private def aHalfQ : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 2
  | 2 => -1 / 8
  | 3 => -1 / 16
  | 4 => -5 / 128
  | 5 => -7 / 256
  | 6 => -21 / 1024
  | 7 => -33 / 2048
  | 8 => -429 / 32768
  | 9 => -715 / 65536
  | _ => 0

private def bHalfQ : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 6
  | 2 => -1 / 36
  | 3 => -5 / 648
  | 4 => -5 / 1944
  | 5 => -11 / 11664
  | 6 => -77 / 209952
  | 7 => -187 / 1259712
  | 8 => -935 / 15116544
  | 9 => -21505 / 816293376
  | _ => 0

private def dHalfQ : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | 2 => -5 / 288
  | 3 => -29 / 32256
  | 4 => -2459 / 19906560
  | 5 => -1234489 / 55292461056
  | 6 => -183366965 / 43149523156992
  | 7 => -26257327262449 / 31063711573774172160
  | 8 => -116346573209132731 / 670623951531583261900800
  | 9 => -261777860653358963497 / 7182272065193592709479137280
  | _ => 0

private def betaHalfQ : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 6
  | 2 => 0
  | 3 => -1 / 2268
  | 4 => -11 / 136080
  | 5 => -19 / 1205280
  | 6 => -1019 / 318917088
  | 7 => -6527 / 9798984720
  | 8 => -4185239 / 29508942556800
  | 9 => -4134310837 / 134643031331961600
  | _ => 0

private def alphaHalfQ : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 12
  | 2 => 25 / 1152
  | 3 => -1979 / 2322432
  | 4 => 975437 / 2229534720
  | 5 => 136928797 / 8846793768960
  | 6 => 1019561495147 / 85608653943472128
  | 7 => 127323286789761989 / 83499256710304974766080
  | 8 => 3274965713252309635991 / 7267775304064945003639603200
  | 9 => 52676708720597053060427656391 / 616080358626410779946284679272857600
  | _ => 0

private lemma aHalfQ_eq (m : ℕ) (hm : m < 10) :
    exampleACoeff m = (aHalfQ m : ℂ) := by
  induction m with
  | zero => rw [exampleACoeff_zero]; norm_num [aHalfQ]
  | succ m ih =>
    rw [exampleACoeff_succ, ih (by omega)]
    have hm9 : m < 9 := by omega
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
      first | omega | norm_num [aHalfQ]

private lemma bHalfQ_eq (m : ℕ) (hm : m < 10) :
    exampleBCoeff m = (bHalfQ m : ℂ) := by
  induction m with
  | zero => rw [exampleBCoeff_zero]; norm_num [bHalfQ]
  | succ m ih =>
    rw [exampleBCoeff_succ, ih (by omega)]
    have hm9 : m < 9 := by omega
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
      first | omega | norm_num [bHalfQ]

private lemma dHalfQ_eq (n : ℕ) (hn : n < 10) :
    dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n = (dHalfQ n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [dCoeff_zero]; norm_num [dHalfQ]
    · rw [dCoeff_succ]
      have hs : ∑ k ∈ Finset.range (m + 1),
          (1 / 2 : ℂ) ^ (-(k : ℤ)) * dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
            (exampleACoeff (m + 1 - k) + (1 / 2 : ℂ) ^ (k + 1) * exampleBCoeff (m - k)) =
          ∑ k ∈ Finset.range (m + 1), ((2 : ℂ) ^ k * (dHalfQ k : ℂ) *
            ((aHalfQ (m + 1 - k) : ℂ) + (1 / 2 : ℂ) ^ (k + 1) * (bHalfQ (m - k) : ℂ))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < m + 1 := Finset.mem_range.mp hk
        rw [ih k hk_lt (by omega), aHalfQ_eq _ (by omega), bHalfQ_eq _ (by omega),
          show (1 / 2 : ℂ) ^ (-(k : ℤ)) = (2 : ℂ) ^ k by
            rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num]
      rw [hs]
      have hm9 : m < 9 := by omega
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
        first
        | omega
        | · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num [dHalfQ, aHalfQ, bHalfQ]

private lemma betaHalfQ_eq (n : ℕ) (hn : n < 10) :
    betaCoeff (1 / 2 : ℂ) exampleBCoeff n = (betaHalfQ n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [betaCoeff_zero]; norm_num [betaHalfQ]
    · rw [betaCoeff_succ]
      have hs : ∑ k ∈ Finset.range (m + 1),
          betaCoeff (1 / 2 : ℂ) exampleBCoeff k * exampleBCoeff (m + 1 - k) =
          ∑ k ∈ Finset.range (m + 1), (betaHalfQ k : ℂ) * (bHalfQ (m + 1 - k) : ℂ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < m + 1 := Finset.mem_range.mp hk
        rw [ih k hk_lt (by omega), bHalfQ_eq _ (by omega)]
      rw [hs]
      have hm9 : m < 9 := by omega
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
        first
        | omega
        | · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num [betaHalfQ, bHalfQ]

private lemma alphaHalfQ_eq (n : ℕ) (hn : n < 10) :
    alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n = (alphaHalfQ n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [alphaCoeff_zero]; norm_num [alphaHalfQ]
    · rw [alphaCoeff_succ, betaHalfQ_eq (m + 1) (by omega)]
      have hs : ∑ m' ∈ Finset.range (m + 1),
          alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff m' *
            ∑ k ∈ Finset.range (m + 2 - m'),
              dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k *
                dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff (m + 1 - m' - k) *
                (1 / 2 : ℂ) ^ k =
          ∑ m' ∈ Finset.range (m + 1),
            (alphaHalfQ m' : ℂ) * ∑ k ∈ Finset.range (m + 2 - m'),
              (dHalfQ k : ℂ) * (dHalfQ (m + 1 - m' - k) : ℂ) * (1 / 2 : ℂ) ^ k := by
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_
        have hm_lt : m' < m + 1 := Finset.mem_range.mp hm'
        rw [ih m' hm_lt (by omega)]
        refine congr_arg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
        have hk_lt : k < m + 2 - m' := Finset.mem_range.mp hk
        rw [dHalfQ_eq k (by omega), dHalfQ_eq (m + 1 - m' - k) (by omega)]
      rw [hs]
      have hm9 : m < 9 := by omega
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
        first
        | omega
        | · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
            norm_num [alphaHalfQ, betaHalfQ, dHalfQ]

/-- Sharp 8-digit bound on the Stokes multiplier $K(1/2) = 1.5154975 \pm 10^{-7}$. -/
theorem stokesMult_example_half_bounds :
    ‖stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff - (15154975 / 10 ^ 7 : ℂ)‖ <
      1 / 10 ^ 7 := by
  let f : ℕ → ℂ := fun n ↦ alphaCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n *
    (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)
  have hterm_bd : ∀ n : ℕ, ‖f (n + 10)‖ ≤ (1 / 2 : ℝ) ^ 25 * (1 / 16 : ℝ) ^ n := fun n ↦ by
    dsimp [f]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_zpow,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hpow_le : (1 / 2 : ℝ) ^ (((((n + 10 : ℕ) : ℤ) * (((n + 10 : ℕ) : ℤ) - 5)) / 2)) ≤
        (1 / 2 : ℝ) ^ ((25 + 4 * n : ℕ) : ℤ) := by
      refine zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) ?_
      have : (2 : ℤ) * ((25 + 4 * n : ℕ) : ℤ) ≤
          ((n + 10 : ℕ) : ℤ) * (((n + 10 : ℕ) : ℤ) - 5) := by push_cast; nlinarith
      omega
    exact (mul_le_mul (norm_alphaCoeff_example_half_le (n + 10)) hpow_le (by positivity)
      zero_le_one).trans_eq (by rw [one_mul, zpow_natCast, pow_add, pow_mul]; norm_num)
  have hs_shift : Summable fun n : ℕ ↦ f (n + 10) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
      ((summable_geometric_of_lt_one (by positivity)
        (by norm_num : (1 / 16 : ℝ) < 1)).mul_left _)).of_norm
  have hsplit : stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff =
      (∑ n ∈ Finset.range 10, f n) + ∑' n : ℕ, f (n + 10) := by
    rw [stokesMult_def]
    exact (((summable_nat_add_iff 10).mp hs_shift).sum_add_tsum_nat_add 10).symm
  have hsum_q : (∑ n ∈ Finset.range 10, f n) =
      ((∑ n ∈ Finset.range 10, alphaHalfQ n * (-1 : ℚ) ^ n *
        (1 / 2 : ℚ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) : ℚ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp [f]; rw [alphaHalfQ_eq n (Finset.mem_range.mp hn)]
  have hq_err : ‖(∑ n ∈ Finset.range 10, f n) - (15154975 / 10 ^ 7 : ℂ)‖ < 4 / 10 ^ 8 := by
    rw [hsum_q, show (15154975 / 10 ^ 7 : ℂ) = ((15154975 / 10 ^ 7 : ℚ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hd : |((∑ n ∈ Finset.range 10, alphaHalfQ n * (-1 : ℚ) ^ n *
        (1 / 2 : ℚ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)) - 15154975 / 10 ^ 7)| < 4 / 10 ^ 8 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, alphaHalfQ]
      norm_num
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_zpow, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hd
  have htail : ‖∑' n : ℕ, f (n + 10)‖ ≤ 4 / 10 ^ 8 := by
    have hts := (norm_tsum_le_tsum_norm hs_shift.norm).trans
      ((hs_shift.norm).tsum_le_tsum hterm_bd
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (1 / 16 : ℝ) < 1)).mul_left _))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hts
    exact hts.trans (by norm_num)
  calc ‖stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff - (15154975 / 10 ^ 7 : ℂ)‖
      = ‖((∑ n ∈ Finset.range 10, f n) - (15154975 / 10 ^ 7 : ℂ)) + ∑' n : ℕ, f (n + 10)‖ := by
        rw [hsplit]; ring_nf
    _ ≤ ‖(∑ n ∈ Finset.range 10, f n) - (15154975 / 10 ^ 7 : ℂ)‖ + ‖∑' n : ℕ, f (n + 10)‖ :=
        norm_add_le _ _
    _ < 1 / 10 ^ 7 := by linarith

private def cHalfQ : ℕ → ℚ
  | 0 => 1
  | 1 => 4 / 3
  | 2 => 53 / 36
  | 3 => 487 / 324
  | 4 => 313603 / 207360
  | 5 => 233680691 / 154275840
  | 6 => 628382681893 / 414693457920
  | 7 => 1077470164264631 / 710991933603840
  | 8 => 12004527462649877017631 / 7921246451312413900800
  | 9 => 9085852225619002259085810197 / 5995306274126118834615091200
  | _ => 0

private lemma cHalfQ_eq (n : ℕ) (hn : n < 10) :
    cCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n = (cHalfQ n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cCoeff_zero]; norm_num [cHalfQ]
    · rw [cCoeff_succ]
      have hs : ∑ k ∈ Finset.range (m + 1),
          cCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff k * (-1 : ℂ) ^ (m + 1 - k) *
            (1 / 2 : ℂ) ^ ((m + 1).choose 2 - k.choose 2) *
            (exampleACoeff (m + 1 - k) - exampleBCoeff (m + 1 - k) * (1 / 2 : ℂ) ^ k) =
          ∑ k ∈ Finset.range (m + 1),
            (cHalfQ k : ℂ) * (-1 : ℂ) ^ (m + 1 - k) *
              (1 / 2 : ℂ) ^ ((m + 1).choose 2 - k.choose 2) *
              ((aHalfQ (m + 1 - k) : ℂ) - (bHalfQ (m + 1 - k) : ℂ) * (1 / 2 : ℂ) ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < m + 1 := Finset.mem_range.mp hk
        rw [ih k hk_lt (by omega), aHalfQ_eq _ (by omega), bHalfQ_eq _ (by omega)]
      rw [ih m (Nat.lt_succ_self m) (by omega), hs]
      have hm9 : m < 9 := by omega
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
        first
        | omega
        | · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
            norm_num [cHalfQ, aHalfQ, bHalfQ]

private lemma qPochhammerInf_neg_four_half_le :
    TauCeti.qPochhammerInf (-4 : ℝ) (1 / 2 : ℝ) ≤ 275 := by
  rw [TauCeti.qPochhammerInf_def]
  have hmul : Multipliable fun k : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (k + 1) * (-4 : ℝ) :=
    TauCeti.multipliable_one_sub_pow_mul (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) (-4 : ℝ)
  have htp : ∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (k + 1) * (-4 : ℝ)) ≤ Real.exp 4 := by
    refine le_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
    have hprod_le : ∏ k ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (k + 1) * (-4 : ℝ)) ≤
        ∏ k ∈ Finset.range N, Real.exp (4 * (1 / 2 : ℝ) ^ (k + 1)) := by
      induction N with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ihn ?_
          (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)])
          (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
        rw [show 1 - (1 / 2 : ℝ) ^ (n + 1) * (-4 : ℝ) = 4 * (1 / 2 : ℝ) ^ (n + 1) + 1 by ring]
        exact Real.add_one_le_exp _
    calc ∏ k ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (k + 1) * (-4 : ℝ))
        ≤ ∏ k ∈ Finset.range N, Real.exp (4 * (1 / 2 : ℝ) ^ (k + 1)) := hprod_le
      _ = Real.exp (∑ k ∈ Finset.range N, 4 * (1 / 2 : ℝ) ^ (k + 1)) := by rw [← Real.exp_sum]
      _ ≤ Real.exp 4 := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_le : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
            have hm : (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) * (1 - 1 / 2 : ℝ) =
                1 - (1 / 2 : ℝ) ^ N := by linear_combination -mul_geom_sum (1 / 2 : ℝ) N
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
          calc ∑ k ∈ Finset.range N, 4 * (1 / 2 : ℝ) ^ (k + 1)
              = 2 * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [pow_succ']; ring
            _ ≤ 2 * 2 := by linarith
            _ = 4 := by norm_num
  have hexp4 : Real.exp 4 ≤ 55 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he := Real.exp_one_lt_d9.le
    have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he 4
    linarith [show (2.7182818286 : ℝ) ^ 4 ≤ 55 by norm_num]
  linarith

/-- Sharp 8-digit bound $y_E(1/1000) = 0.99933407 \pm 10^{-8}$. -/
theorem ySolE_example_bounds :
    ‖ySolE (1 / 2) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) - (99933407 / 10 ^ 8 : ℂ)‖ <
      1 / 10 ^ 8 := by
  let S : ℂ := ∑ n ∈ Finset.range 10,
    cCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n * (1 / 2 : ℂ) ^ (-(n.choose 2 : ℤ)) *
      (-(1 / 2 : ℂ) * (1 / 1000 : ℂ)) ^ n
  have hsplit : ySolE (1 / 2) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) =
      S + remainderE (1 / 2) exampleACoeff exampleBCoeff 10 (1 / 1000 : ℂ) := by
    dsimp [S]; rw [remainderE_def]; push_cast
    have hsum2 : ∑ n ∈ Finset.range 10,
        cCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n * (1 / 2 : ℂ) ^ (-(n.choose 2 : ℤ)) *
          (-(1 / 2 : ℂ) * (1 / 1000 : ℂ)) ^ n =
        ∑ n ∈ Finset.range 10,
          cCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n * (1 / 2 : ℂ) ^ (-(n.choose 2 : ℤ)) *
            ((1 / 2 : ℂ) ^ n * (-1 / 1000 : ℂ) ^ n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_pow]; congr 2; ring
    rw [hsum2]; simp only [mul_assoc]; ring
  have hS_q : S = ((∑ n ∈ Finset.range 10,
      cHalfQ n * (1 / 2 : ℚ) ^ (-(n.choose 2 : ℤ)) * (-1 / 2000 : ℚ) ^ n : ℚ) : ℂ) := by
    dsimp [S]; push_cast; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [cHalfQ_eq n (Finset.mem_range.mp hn)]; norm_num
  have hS_bd : ‖S - (99933407 / 10 ^ 8 : ℂ)‖ < 3 / 10 ^ 9 := by
    rw [hS_q, show (99933407 / 10 ^ 8 : ℂ) = ((99933407 / 10 ^ 8 : ℚ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hd : |((∑ n ∈ Finset.range 10,
        cHalfQ n * (1 / 2 : ℚ) ^ (-(n.choose 2 : ℤ)) * (-1 / 2000 : ℚ) ^ n) -
        99933407 / 10 ^ 8)| < 3 / 10 ^ 9 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
      norm_num [cHalfQ]
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_zpow, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hd
  have hrem := (example_remainder_bounds_joint 10).1
  rw [show ‖(1 / 1000 : ℂ)‖ = 1 / 1000 by norm_num,
    show (-1 : ℝ) * (1 / 2 : ℝ) ^ (-2 : ℤ) = -4 by norm_num] at hrem
  have hrem_bd : ‖remainderE (1 / 2) exampleACoeff exampleBCoeff 10 (1 / 1000 : ℂ)‖ ≤
      1 / 10 ^ 15 := by
    refine hrem.trans ?_
    have hqp := qPochhammerInf_neg_four_half_le
    norm_num at hqp ⊢; linarith
  calc ‖ySolE (1 / 2) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) - (99933407 / 10 ^ 8 : ℂ)‖
      = ‖(S - (99933407 / 10 ^ 8 : ℂ)) +
          remainderE (1 / 2) exampleACoeff exampleBCoeff 10 (1 / 1000 : ℂ)‖ := by
        rw [hsplit]; ring_nf
    _ ≤ ‖S - (99933407 / 10 ^ 8 : ℂ)‖ +
          ‖remainderE (1 / 2) exampleACoeff exampleBCoeff 10 (1 / 1000 : ℂ)‖ :=
        norm_add_le _ _
    _ < 1 / 10 ^ 8 := by linarith

/-- Sharp 11-digit bound on $u(1/1000) = 0.999999982638 \pm 10^{-11}$ at $q = 1/2$. -/
theorem uSol_example_half_milli_bounds :
    ‖uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) -
        (999999982638 / 10 ^ 12 : ℂ)‖ < 1 / 10 ^ 11 := by
  let f : ℕ → ℂ := fun n ↦
    dCoeff (1 / 2 : ℂ) exampleACoeff exampleBCoeff n * (1 / 1000 : ℂ) ^ n
  have hterm_bd : ∀ n : ℕ, ‖f (n + 4)‖ ≤ (1 / 4000 : ℝ) ^ 4 * (1 / 4000 : ℝ) ^ n := fun n ↦ by
    dsimp [f]
    rw [norm_mul, norm_pow, show ‖(1 / 1000 : ℂ)‖ = 1 / 1000 by norm_num]
    exact (mul_le_mul_of_nonneg_right (norm_dCoeff_example_half_le (n + 4))
      (by positivity)).trans_eq (by
        rw [← mul_pow, show (1 / 4 : ℝ) * (1 / 1000 : ℝ) = 1 / 4000 by norm_num,
          pow_add, mul_comm])
  have hs_shift : Summable fun n : ℕ ↦ f (n + 4) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
      ((summable_geometric_of_lt_one (by positivity)
        (by norm_num : (1 / 4000 : ℝ) < 1)).mul_left _)).of_norm
  have hsplit : uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) =
      (∑ n ∈ Finset.range 4, f n) + ∑' n : ℕ, f (n + 4) := by
    rw [uSol_def]
    exact (((summable_nat_add_iff 4).mp hs_shift).sum_add_tsum_nat_add 4).symm
  have hsum_q : (∑ n ∈ Finset.range 4, f n) =
      ((∑ n ∈ Finset.range 4, dHalfQ n * (1 / 1000 : ℚ) ^ n : ℚ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun n hn ↦ ?_
    dsimp [f]; rw [dHalfQ_eq n (by have := Finset.mem_range.mp hn; omega)]
  have hq_err : ‖(∑ n ∈ Finset.range 4, f n) - (999999982638 / 10 ^ 12 : ℂ)‖ < 5 / 10 ^ 13 := by
    rw [hsum_q, show (999999982638 / 10 ^ 12 : ℂ) = ((999999982638 / 10 ^ 12 : ℚ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hd : |((∑ n ∈ Finset.range 4, dHalfQ n * (1 / 1000 : ℚ) ^ n) -
        999999982638 / 10 ^ 12)| < 5 / 10 ^ 13 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, dHalfQ]
      norm_num
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hd
  have htail : ‖∑' n : ℕ, f (n + 4)‖ ≤ 1 / 10 ^ 14 := by
    have hts := (norm_tsum_le_tsum_norm hs_shift.norm).trans
      ((hs_shift.norm).tsum_le_tsum hterm_bd
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (1 / 4000 : ℝ) < 1)).mul_left _))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hts
    exact hts.trans (by norm_num)
  calc ‖uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) -
          (999999982638 / 10 ^ 12 : ℂ)‖
      = ‖((∑ n ∈ Finset.range 4, f n) - (999999982638 / 10 ^ 12 : ℂ)) +
          ∑' n : ℕ, f (n + 4)‖ := by rw [hsplit]; ring_nf
    _ ≤ ‖(∑ n ∈ Finset.range 4, f n) - (999999982638 / 10 ^ 12 : ℂ)‖ +
          ‖∑' n : ℕ, f (n + 4)‖ := norm_add_le _ _
    _ < 1 / 10 ^ 11 := by linarith

private def intSumEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | .inl n => (n : ℤ)
    | .inr n => -((n + 1 : ℕ) : ℤ)
  invFun
    | .ofNat n => .inl n
    | .negSucc n => .inr n
  left_inv x := by rcases x with n | n <;> rfl
  right_inv k := by rcases k with n | n <;> rfl

private def thetaNegTermQ (m : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ ((m + 1) * (m + 2) / 2) * (-4000 : ℚ) ^ (m + 1)

private def thetaNegSumQ : ℕ → ℚ
  | 0 => 0
  | n + 1 => thetaNegSumQ n + thetaNegTermQ n

private lemma thetaNegSum_eq (N : ℕ) :
    ∑ m ∈ Finset.range N,
        (1 / 2 : ℂ) ^ ((-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) / 2) *
          (-1 / 4000 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) =
      (thetaNegSumQ N : ℂ) := by
  induction N with
  | zero => simp [thetaNegSumQ]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, thetaNegSumQ, Rat.cast_add]
    congr 1
    have hexp : (-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) / 2 =
        (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
      have h1 : (-((m + 1 : ℕ) : ℤ)) * (-((m + 1 : ℕ) : ℤ) - 1) =
          (((m + 1) * (m + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.natCast_ediv]; norm_num
    have hneg_pow : (-1 / 4000 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) = (-4000 : ℂ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
    rw [hexp, zpow_natCast, hneg_pow]
    dsimp [thetaNegTermQ]; push_cast; rfl

private lemma thetaNegSumQ_22_eq :
    thetaNegSumQ 22 =
      -357230129674055751434939228805371044943515362022340742150375 /
        11150372599265311570767859136324180752990208 := by
  simp only [thetaNegSumQ, thetaNegTermQ]; norm_num

private lemma qTheta_pos_bd (n : ℕ) :
    ‖(1 / 2 : ℂ) ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) * (-1 / 4000 : ℂ) ^ (n : ℤ)‖ ≤
      (1 / 4000 : ℝ) ^ n := by
  have hnn : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 := Int.ediv_nonneg (by
    rcases n with _ | m
    · norm_num
    · exact mul_nonneg (by positivity) (by omega)) (by norm_num)
  rw [norm_mul, norm_zpow, norm_zpow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
    show ‖(-1 / 4000 : ℂ)‖ = 1 / 4000 by norm_num, zpow_natCast]
  exact mul_le_of_le_one_left (by positivity) (zpow_le_one₀ (by norm_num) (by norm_num) hnn)

private lemma qTheta_neg_bd (m : ℕ) (hm : 22 ≤ m) :
    ‖(1 / 2 : ℂ) ^ ((-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) / 2) *
        (-1 / 4000 : ℂ) ^ (-((m + 1 : ℕ) : ℤ))‖ ≤ (125 / 128 : ℝ) ^ (m + 1) := by
  have hexp : (-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) / 2 =
      (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
    have h1 : (-((m + 1 : ℕ) : ℤ)) * (-((m + 1 : ℕ) : ℤ) - 1) =
        (((m + 1) * (m + 2) : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.natCast_ediv]; norm_num
  have hneg_pow : (-1 / 4000 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) = (-4000 : ℂ) ^ (m + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  rw [hexp, zpow_natCast, hneg_pow, norm_mul, norm_pow, norm_pow,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, show ‖(-4000 : ℂ)‖ = 4000 by norm_num]
  have hmul_div : 12 * (m + 1) ≤ (m + 1) * (m + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
  have hpow2 : (1 / 2 : ℝ) ^ ((m + 1) * (m + 2) / 2) ≤ (1 / 2 : ℝ) ^ (12 * (m + 1)) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hmul_div
  calc (1 / 2 : ℝ) ^ ((m + 1) * (m + 2) / 2) * (4000 : ℝ) ^ (m + 1)
      ≤ (1 / 2 : ℝ) ^ (12 * (m + 1)) * (4000 : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hpow2 (by positivity)
    _ = ((1 / 2 : ℝ) ^ 12 * 4000) ^ (m + 1) := by rw [pow_mul, ← mul_pow]
    _ = (125 / 128 : ℝ) ^ (m + 1) := by norm_num

private lemma qTheta_hd_rat :
    |((∑ n ∈ Finset.range 6, (1 / 2 : ℚ) ^ (n * (n - 1) / 2) * (-1 / 4000 : ℚ) ^ n +
        (-357230129674055751434939228805371044943515362022340742150375 /
          11150372599265311570767859136324180752990208 : ℚ)) -
        (-3203750605586 / 10 ^ 12 * 10 ^ 16))| < (6 * 10 ^ 5 : ℚ) := by
  have hs6 : ∑ n ∈ Finset.range 6, (1 / 2 : ℚ) ^ (n * (n - 1) / 2) * (-1 / 4000 : ℚ) ^ n =
      1048313888765952063999 / 1048576000000000000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [hs6]; norm_num

private noncomputable def qThetaExTerm (k : ℤ) : ℂ :=
  (1 / 2 : ℂ) ^ (k * (k - 1) / 2) * (-1 / 4000 : ℂ) ^ k

private lemma qTheta_split_and_tails :
    ∃ R : ℂ, qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ) =
      ((∑ n ∈ Finset.range 6, qThetaExTerm (n : ℤ)) +
        ∑ m ∈ Finset.range 22, qThetaExTerm (-((m + 1 : ℕ) : ℤ))) + R ∧ ‖R‖ ≤ 101 := by
  have hs_pos : Summable fun n : ℕ ↦ qThetaExTerm (n : ℤ) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) qTheta_pos_bd
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4000 : ℝ) < 1))).of_norm
  have hs_neg_shift : Summable fun k : ℕ ↦ qThetaExTerm (-((k + 22 + 1 : ℕ) : ℤ)) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        refine (qTheta_neg_bd (k + 22) (by omega)).trans_eq ?_
        rw [show k + 22 + 1 = 23 + k by omega, pow_add])
      ((summable_geometric_of_lt_one (by positivity)
        (by norm_num : (125 / 128 : ℝ) < 1)).mul_left _)).of_norm
  have hs_neg : Summable fun m : ℕ ↦ qThetaExTerm (-((m + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 22).mp hs_neg_shift
  have hsplit_int : ∑' k : ℤ, qThetaExTerm k =
      (∑' n : ℕ, qThetaExTerm (n : ℤ)) + ∑' m : ℕ, qThetaExTerm (-((m + 1 : ℕ) : ℤ)) := by
    rw [← intSumEquiv.tsum_eq qThetaExTerm]
    exact hs_pos.tsum_sum hs_neg
  have hpos_split := (hs_pos.sum_add_tsum_nat_add 6).symm
  have hneg_split := (hs_neg.sum_add_tsum_nat_add 22).symm
  have hpos_tail : ‖∑' k : ℕ, qThetaExTerm ((k + 6 : ℕ) : ℤ)‖ ≤ 1 := by
    have hsn := ((summable_nat_add_iff 6).mpr hs_pos).norm
    have hts := (norm_tsum_le_tsum_norm hsn).trans
      (hsn.tsum_le_tsum (fun k ↦ (qTheta_pos_bd (k + 6)).trans_eq (pow_add _ k 6))
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (1 / 4000 : ℝ) < 1)).mul_right _))
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hts
    exact hts.trans (by norm_num)
  have hneg_tail : ‖∑' k : ℕ, qThetaExTerm (-((k + 22 + 1 : ℕ) : ℤ))‖ ≤ 100 := by
    have hts := (norm_tsum_le_tsum_norm hs_neg_shift.norm).trans
      (hs_neg_shift.norm.tsum_le_tsum (fun k ↦ (qTheta_neg_bd (k + 22) (by omega)).trans_eq (by
          rw [show k + 22 + 1 = 23 + k by omega, pow_add]))
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (125 / 128 : ℝ) < 1)).mul_left _))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hts
    exact hts.trans (by norm_num)
  refine ⟨(∑' k : ℕ, qThetaExTerm ((k + 6 : ℕ) : ℤ)) +
      ∑' k : ℕ, qThetaExTerm (-((k + 22 + 1 : ℕ) : ℤ)), ?_,
    (norm_add_le _ _).trans (by linarith)⟩
  rw [qThetaFn_eq_tsum (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) (by norm_num : (-1 / 4000 : ℂ) ≠ 0)]
  change (∑' k : ℤ, qThetaExTerm k) = _
  rw [hsplit_int, hpos_split, hneg_split]
  ring

private lemma qTheta_main_bd :
    ‖(∑ n ∈ Finset.range 6, qThetaExTerm (n : ℤ)) +
        (∑ m ∈ Finset.range 22, qThetaExTerm (-((m + 1 : ℕ) : ℤ))) -
        (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ)‖ < 6 * 10 ^ 5 := by
  have hpos_q : (∑ n ∈ Finset.range 6, qThetaExTerm (n : ℤ)) =
      ((∑ n ∈ Finset.range 6,
        (1 / 2 : ℚ) ^ (n * (n - 1) / 2) * (-1 / 4000 : ℚ) ^ n : ℚ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [qThetaExTerm]
    have h1 : ((n : ℤ) * ((n : ℤ) - 1)) / 2 = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
      cases n with
      | zero => norm_num
      | succ m =>
        have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = (((m + 1) * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2, Int.natCast_ediv, Nat.add_sub_cancel]; norm_num
    rw [h1, zpow_natCast, zpow_natCast]
  have hneg_q : (∑ m ∈ Finset.range 22, qThetaExTerm (-((m + 1 : ℕ) : ℤ))) =
      (thetaNegSumQ 22 : ℂ) := thetaNegSum_eq 22
  rw [hpos_q, hneg_q, thetaNegSumQ_22_eq, ← Rat.cast_add,
    show (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ) =
      ((-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℚ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← Rat.cast_sub, ← Rat.cast_abs]
  exact_mod_cast (Rat.cast_lt (K := ℝ)).mpr qTheta_hd_rat

/-- Sharp bound $\theta_{1/2}(-1/4000) = -3.203750605586 \times 10^{16} \pm 10^{6}$. -/
theorem qThetaFn_example_half_bounds :
    ‖qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ) - (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ)‖ <
      (10 ^ 6 : ℝ) := by
  obtain ⟨R, hR, hRbd⟩ := qTheta_split_and_tails
  rw [hR, add_sub_right_comm]
  exact (norm_add_le _ R).trans_lt (by linarith [qTheta_main_bd])

private lemma prod_div_approx_err {K K₀ u u₀ θ θ₀ P P₀ : ℂ} {εK εu εθ εP δ : ℝ}
    (hK : ‖K - K₀‖ < εK) (hu : ‖u - u₀‖ < εu) (hθ : ‖θ - θ₀‖ < εθ) (hP : ‖P - P₀‖ < εP)
    {K0b u0b thb th0b Pb : ℝ}
    (hK0 : ‖K₀‖ ≤ K0b) (hu0 : ‖u₀‖ ≤ u0b) (hθlb : 0 < thb) (hθb : thb ≤ ‖θ‖)
    (hθ0 : 0 < th0b) (hθ0b : th0b ≤ ‖θ₀‖) (hPb_pos : 0 < Pb) (hPb : ‖P‖ ≤ Pb)
    (hδ : εK * ((u0b + εu) / thb) * Pb + K0b * (εu / thb) * Pb +
      K0b * (u0b * εθ / (thb * th0b)) * Pb + K0b * (u0b / th0b) * εP ≤ δ) :
    ‖K * (u / θ) * P - K₀ * (u₀ / θ₀) * P₀‖ < δ := by
  have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (hθlb.trans_le hθb)
  have hθ0_ne : θ₀ ≠ 0 := norm_pos_iff.mp (hθ0.trans_le hθ0b)
  have hK0b_nn : 0 ≤ K0b := (norm_nonneg K₀).trans hK0
  have hu0b_nn : 0 ≤ u0b := (norm_nonneg u₀).trans hu0
  have hεu_pos : 0 < εu := (norm_nonneg _).trans_lt hu
  have hεθ_pos : 0 < εθ := (norm_nonneg _).trans_lt hθ
  have hεP_pos : 0 < εP := (norm_nonneg _).trans_lt hP
  have hθn_pos : 0 < ‖θ‖ := hθlb.trans_le hθb
  have hθ0n_pos : 0 < ‖θ₀‖ := hθ0.trans_le hθ0b
  have hu_le : ‖u‖ ≤ u0b + εu :=
    (norm_le_norm_sub_add u u₀).trans ((add_le_add hu.le hu0).trans_eq (add_comm εu u0b))
  have hid : K * (u / θ) * P - K₀ * (u₀ / θ₀) * P₀ =
      (K - K₀) * (u / θ) * P + K₀ * ((u - u₀) / θ) * P +
        K₀ * (u₀ * (θ₀ - θ) / (θ * θ₀)) * P + K₀ * (u₀ / θ₀) * (P - P₀) := by
    field_simp [hθ_ne, hθ0_ne]; ring
  rw [hid]
  have hpos_coef : 0 < (u0b + εu) / thb * Pb :=
    mul_pos (div_pos (by linarith) hθlb) hPb_pos
  have h1 : ‖(K - K₀) * (u / θ) * P‖ < εK * ((u0b + εu) / thb) * Pb := by
    rw [norm_mul, norm_mul, norm_div]
    have hdiv : ‖u‖ / ‖θ‖ ≤ (u0b + εu) / thb :=
      div_le_div₀ (by positivity) hu_le hθlb hθb
    calc ‖K - K₀‖ * (‖u‖ / ‖θ‖) * ‖P‖
        ≤ ‖K - K₀‖ * ((u0b + εu) / thb) * Pb :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)) hPb (norm_nonneg _)
            (by positivity)
      _ = ‖K - K₀‖ * ((u0b + εu) / thb * Pb) := by ring
      _ < εK * ((u0b + εu) / thb * Pb) := mul_lt_mul_of_pos_right hK hpos_coef
      _ = εK * ((u0b + εu) / thb) * Pb := by ring
  have h2 : ‖K₀ * ((u - u₀) / θ) * P‖ ≤ K0b * (εu / thb) * Pb := by
    rw [norm_mul, norm_mul, norm_div]
    have hdiv : ‖u - u₀‖ / ‖θ‖ ≤ εu / thb := div_le_div₀ hεu_pos.le hu.le hθlb hθb
    exact mul_le_mul (mul_le_mul hK0 hdiv (div_nonneg (norm_nonneg _) (norm_nonneg _)) hK0b_nn)
      hPb (norm_nonneg _) (mul_nonneg hK0b_nn (div_nonneg hεu_pos.le hθlb.le))
  have h3 : ‖K₀ * (u₀ * (θ₀ - θ) / (θ * θ₀)) * P‖ ≤ K0b * (u0b * εθ / (thb * th0b)) * Pb := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_sub_rev]
    have hdiv : ‖u₀‖ * ‖θ - θ₀‖ / (‖θ‖ * ‖θ₀‖) ≤ u0b * εθ / (thb * th0b) :=
      div_le_div₀ (mul_nonneg hu0b_nn hεθ_pos.le)
        (mul_le_mul hu0 hθ.le (norm_nonneg _) hu0b_nn)
        (mul_pos hθlb hθ0) (mul_le_mul hθb hθ0b hθ0.le hθn_pos.le)
    exact mul_le_mul (mul_le_mul hK0 hdiv (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hK0b_nn)
      hPb (norm_nonneg _) (mul_nonneg hK0b_nn (div_nonneg (mul_nonneg hu0b_nn hεθ_pos.le)
        (mul_nonneg hθlb.le hθ0.le)))
  have h4 : ‖K₀ * (u₀ / θ₀) * (P - P₀)‖ ≤ K0b * (u0b / th0b) * εP := by
    rw [norm_mul, norm_mul, norm_div]
    have hdiv : ‖u₀‖ / ‖θ₀‖ ≤ u0b / th0b := div_le_div₀ hu0b_nn hu0 hθ0 hθ0b
    exact mul_le_mul (mul_le_mul hK0 hdiv (div_nonneg (norm_nonneg _) (norm_nonneg _)) hK0b_nn)
      hP.le (norm_nonneg _) (mul_nonneg hK0b_nn (div_nonneg hu0b_nn hθ0.le))
  have htri1 := norm_add_le
    ((K - K₀) * (u / θ) * P + K₀ * ((u - u₀) / θ) * P + K₀ * (u₀ * (θ₀ - θ) / (θ * θ₀)) * P)
    (K₀ * (u₀ / θ₀) * (P - P₀))
  have htri2 := norm_add_le ((K - K₀) * (u / θ) * P + K₀ * ((u - u₀) / θ) * P)
    (K₀ * (u₀ * (θ₀ - θ) / (θ * θ₀)) * P)
  have htri3 := norm_add_le ((K - K₀) * (u / θ) * P) (K₀ * ((u - u₀) / θ) * P)
  linarith

/-- Sharp 8-digit bound
$y_\theta(1/1000) - y_E(1/1000) = 3.3647736 \times 10^{-41} \pm 6 \times 10^{-47}$. -/
theorem ySolTheta_sub_ySolE_example_bounds :
    ‖ySolTheta (1 / 2) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) -
        ySolE (1 / 2) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) - (33647736 / 10 ^ 48 : ℂ)‖ <
      6 / 10 ^ 47 := by
  rw [(example_differences_joint).1]
  have hK := stokesMult_example_half_bounds
  have hu := uSol_example_half_milli_bounds
  have hθ := qThetaFn_example_half_bounds
  have hP := pUniversalC_example_bounds
  rw [show -((1 / 2 : ℝ) : ℂ) ^ 2 * (1 / 1000 : ℂ) = (-1 / 4000 : ℂ) by norm_num]
  let K₀ : ℂ := 15154975 / 10 ^ 7
  let u₀ : ℂ := 999999982638 / 10 ^ 12
  let θ₀ : ℂ := -3203750605586 / 10 ^ 12 * 10 ^ 16
  let P₀ : ℂ := -7113107 / 10 ^ 31
  have hθ0_n : ‖θ₀‖ = 3203750605586 / 10 ^ 12 * 10 ^ 16 := by
    dsimp [θ₀]; rw [show (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ) =
      ((-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hθ_lb : (3.2e16 : ℝ) ≤ ‖qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)‖ := by
    have h1 := norm_sub_norm_le θ₀ (qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ))
    rw [norm_sub_rev] at h1
    linarith
  have hP_le : ‖pUniversalC (1 / 2) (1 / 1000 : ℂ)‖ ≤ 8e-25 := by
    have hP0_n : ‖P₀‖ = 7113107 / 10 ^ 31 := by
      dsimp [P₀]; rw [show (-7113107 / 10 ^ 31 : ℂ) = ((-7113107 / 10 ^ 31 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have := norm_sub_norm_le (pUniversalC (1 / 2) (1 / 1000 : ℂ)) P₀
    linarith
  have hmain := prod_div_approx_err (K₀ := K₀) (u₀ := u₀) (θ₀ := θ₀) (P₀ := P₀)
    (εK := 1 / 10 ^ 7) (εu := 1 / 10 ^ 11) (εθ := 10 ^ 6) (εP := 1 / 10 ^ 30)
    (δ := 5.5e-47) hK hu hθ hP
    (K0b := 1.52) (u0b := 1.0) (thb := 3.2e16) (th0b := 3.2e16) (Pb := 8e-25)
    (by dsimp [K₀]; norm_num) (by dsimp [u₀]; norm_num) (by norm_num) hθ_lb (by norm_num)
    (by linarith [hθ0_n]) (by norm_num) hP_le (by norm_num)
  have hrat : ‖K₀ * (u₀ / θ₀) * P₀ - (33647736 / 10 ^ 48 : ℂ)‖ < 8 / 10 ^ 49 := by
    dsimp [K₀, u₀, θ₀, P₀]
    rw [show (15154975 / 10 ^ 7 : ℂ) * ((999999982638 / 10 ^ 12 : ℂ) /
          (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ)) * (-7113107 / 10 ^ 31 : ℂ) -
          (33647736 / 10 ^ 48 : ℂ) =
        ((15154975 / 10 ^ 7 * (999999982638 / 10 ^ 12 / (-3203750605586 / 10 ^ 12 * 10 ^ 16)) *
          (-7113107 / 10 ^ 31) - 33647736 / 10 ^ 48 : ℚ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    have hd : |(15154975 / 10 ^ 7 * (999999982638 / 10 ^ 12 /
        (-3203750605586 / 10 ^ 12 * 10 ^ 16)) * (-7113107 / 10 ^ 31) - 33647736 / 10 ^ 48 : ℚ)| <
        8 / 10 ^ 49 := by norm_num
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hd
  have htri := norm_add_le
    (stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff *
      (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) /
        qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)) * pUniversalC (1 / 2) (1 / 1000 : ℂ) -
      K₀ * (u₀ / θ₀) * P₀)
    (K₀ * (u₀ / θ₀) * P₀ - (33647736 / 10 ^ 48 : ℂ))
  rw [show stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff *
        (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) /
          qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)) * pUniversalC (1 / 2) (1 / 1000 : ℂ) -
        K₀ * (u₀ / θ₀) * P₀ + (K₀ * (u₀ / θ₀) * P₀ - (33647736 / 10 ^ 48 : ℂ)) =
      stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff *
        (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) /
          qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)) * pUniversalC (1 / 2) (1 / 1000 : ℂ) -
        (33647736 / 10 ^ 48 : ℂ) by ring] at htri
  push_cast at htri ⊢
  linarith

/-- Sharp 8-digit bound
$y_\theta(1/1000) - y_{6/5}(1/1000) = -2.0195507 \times 10^{-30} \pm 10^{-36}$. -/
theorem ySolTheta_sub_ySolDiscrete_example_bounds :
    ‖ySolTheta (1 / 2) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) -
        ySolDiscrete (1 / 2) (6 / 5 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) -
        (-20195507 / 10 ^ 37 : ℂ)‖ < 1 / 10 ^ 36 := by
  rw [(example_differences_joint).2]
  have hK := stokesMult_example_half_bounds
  have hu := uSol_example_half_milli_bounds
  have hθ := qThetaFn_example_half_bounds
  have hP := pUniversalD_example_bounds
  rw [show -((1 / 2 : ℝ) : ℂ) ^ 2 * (1 / 1000 : ℂ) = (-1 / 4000 : ℂ) by norm_num]
  let K₀ : ℂ := 15154975 / 10 ^ 7
  let u₀ : ℂ := 999999982638 / 10 ^ 12
  let θ₀ : ℂ := -3203750605586 / 10 ^ 12 * 10 ^ 16
  let P₀ : ℂ := 42693156 / 10 ^ 21
  have hθ0_n : ‖θ₀‖ = 3203750605586 / 10 ^ 12 * 10 ^ 16 := by
    dsimp [θ₀]; rw [show (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ) =
      ((-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hθ_lb : (3.2e16 : ℝ) ≤ ‖qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)‖ := by
    have h1 := norm_sub_norm_le θ₀ (qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ))
    rw [norm_sub_rev] at h1
    linarith
  have hP_le : ‖pUniversalD (1 / 2) (1 / 1000 : ℂ) (6 / 5 : ℂ)‖ ≤ 5e-14 := by
    have hP0_n : ‖P₀‖ = 42693156 / 10 ^ 21 := by
      dsimp [P₀]; rw [show (42693156 / 10 ^ 21 : ℂ) = ((42693156 / 10 ^ 21 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have := norm_sub_norm_le (pUniversalD (1 / 2) (1 / 1000 : ℂ) (6 / 5 : ℂ)) P₀
    linarith
  have hmain := prod_div_approx_err (K₀ := K₀) (u₀ := u₀) (θ₀ := θ₀) (P₀ := P₀)
    (εK := 1 / 10 ^ 7) (εu := 1 / 10 ^ 11) (εθ := 10 ^ 6) (εP := 1 / 10 ^ 20)
    (δ := 8e-37) hK hu hθ hP
    (K0b := 1.52) (u0b := 1.0) (thb := 3.2e16) (th0b := 3.2e16) (Pb := 5e-14)
    (by dsimp [K₀]; norm_num) (by dsimp [u₀]; norm_num) (by norm_num) hθ_lb (by norm_num)
    (by linarith [hθ0_n]) (by norm_num) hP_le (by norm_num)
  have hrat : ‖K₀ * (u₀ / θ₀) * P₀ - (-20195507 / 10 ^ 37 : ℂ)‖ < 8 / 10 ^ 38 := by
    dsimp [K₀, u₀, θ₀, P₀]
    rw [show (15154975 / 10 ^ 7 : ℂ) * ((999999982638 / 10 ^ 12 : ℂ) /
          (-3203750605586 / 10 ^ 12 * 10 ^ 16 : ℂ)) * (42693156 / 10 ^ 21 : ℂ) -
          (-20195507 / 10 ^ 37 : ℂ) =
        ((15154975 / 10 ^ 7 * (999999982638 / 10 ^ 12 / (-3203750605586 / 10 ^ 12 * 10 ^ 16)) *
          (42693156 / 10 ^ 21) - (-20195507 / 10 ^ 37) : ℚ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    have hd : |(15154975 / 10 ^ 7 * (999999982638 / 10 ^ 12 /
        (-3203750605586 / 10 ^ 12 * 10 ^ 16)) * (42693156 / 10 ^ 21) -
        (-20195507 / 10 ^ 37) : ℚ)| < 8 / 10 ^ 38 := by norm_num
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hd
  have htri := norm_add_le
    (stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff *
      (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) /
        qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)) * pUniversalD (1 / 2) (1 / 1000 : ℂ) (6 / 5 : ℂ) -
      K₀ * (u₀ / θ₀) * P₀)
    (K₀ * (u₀ / θ₀) * P₀ - (-20195507 / 10 ^ 37 : ℂ))
  rw [show stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff *
        (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) /
          qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)) * pUniversalD (1 / 2) (1 / 1000 : ℂ) (6 / 5 : ℂ) -
        K₀ * (u₀ / θ₀) * P₀ + (K₀ * (u₀ / θ₀) * P₀ - (-20195507 / 10 ^ 37 : ℂ)) =
      stokesMult (1 / 2 : ℂ) exampleACoeff exampleBCoeff *
        (uSol (1 / 2 : ℂ) exampleACoeff exampleBCoeff (1 / 1000 : ℂ) /
          qThetaFn (1 / 2 : ℂ) (-1 / 4000 : ℂ)) * pUniversalD (1 / 2) (1 / 1000 : ℂ) (6 / 5 : ℂ) -
        (-20195507 / 10 ^ 37 : ℂ) by ring] at htri
  push_cast at htri ⊢
  linarith

/-- Level-1 smallest-term magnitude at $N_o = 25$, $q = 1/2$, $z = 1/1000$ (L1141–1143):
$q^{2 N_o} N_o^{-3/2} z^{N_o} \approx 7.1 \times 10^{-93} = 71 / 100^{47}$. -/
theorem example_level1_smallest_term_bounds :
    |(1 / 2 : ℝ) ^ (2 * 25) * (25 : ℝ) ^ (-3 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 25 -
        71 / (100 : ℝ) ^ 47| <
      1 / (100 : ℝ) ^ 47 := by
  have hr : (25 : ℝ) ^ (-3 / 2 : ℝ) = 1 / 125 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (5 : ℝ) 2,
      ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [hr]; norm_num

end NumericalValuesAndLevel1

end Papers.arxiv_2611_12688

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2609_35631.VRAFStream

import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise Failure of VRAF Under a State-Independent Gaussian Oracle

This module formalizes in Lean with standard axioms the pointwise non-convergence counterexample
for VRAF (`arXiv:2609.35631`, Appendix F.2):

1. **Counterexample problem and oracle assumptions**: on $H = \mathbb{R}$ with $A = 0$, $F = 0$,
   $z_0 = z_\star = 0$, $L = 1$, $L_\Delta = 0$, and the state-independent Gaussian oracle
   $F_\xi(z) = \xi \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$), all problem and stochastic
   oracle assumptions hold, every sampled operator $F_\xi$ is monotone, and $\mathcal{R}(z_k) = 0$
   at every iteration $k$. Both an arbitrary i.i.d. sample sequence and a concrete product-space
   realization via `Measure.infinitePi` are verified.
2. **Scalar recursion and explicit linear expansion**: exact scalar recurrences for $(z_k, v_k)$,
   explicit linear coefficients $r_{j, i}$ (`pointwiseRCoeff`) and $q_{n, i}$ (`pointwiseQCoeff`)
   expressing $z_n = \sum_{i=0}^{n-1} q_{n, i} \xi_i$, the Wallis-based coefficient lower bound
   $|q_{2k, i}| \ge \sqrt{75\pi/768} / (192 \sqrt{k})$ on $k \le i \le \lfloor 5k/4 \rfloor$,
   and the uniform tail variance lower bound on $z_{2k} - z_k$.
3. **Anti-concentration and non-convergence**: decomposition $z_{2k} - z_k = U_k + V_k$ into
   independent sums over $[0, k)$ and $[k, 2k)$, Gaussian density anti-concentration via
   `gaussianPDFReal`, uniform lower bound $\mathbb{P}(|z_{2k} - z_k| > \nu/2) \ge 1/2$, and
   consequent failure of convergence in probability and strong almost-sure convergence.

## Main declarations

- `Papers.arxiv_2609_35631.effectiveLip_one_zero`,
  `Papers.arxiv_2609_35631.isMonotoneLipschitzInclusion_zero_real`,
  `Papers.arxiv_2609_35631.isUnbiasedBoundedOracle_gaussianScalar`,
  `Papers.arxiv_2609_35631.isMeanSquareLipschitzNoise_gaussianScalar`,
  `Papers.arxiv_2609_35631.isMonotoneOperator_const`,
  `Papers.arxiv_2609_35631.residual_ofFun_zero_real`,
  `Papers.arxiv_2609_35631.isVRAFSampleSeq_infinitePi`.
- `Papers.arxiv_2609_35631.vrafPointwiseZ_succ`,
  `Papers.arxiv_2609_35631.vrafPointwiseV_zero`,
  `Papers.arxiv_2609_35631.vrafPointwiseV_succ`,
  `Papers.arxiv_2609_35631.vrafPointwiseZ_eq_neg_sum`,
  `Papers.arxiv_2609_35631.pointwiseRCoeff`,
  `Papers.arxiv_2609_35631.vrafPointwiseV_eq_sum`,
  `Papers.arxiv_2609_35631.pointwiseRCoeff_ge`,
  `Papers.arxiv_2609_35631.pointwiseQCoeff`,
  `Papers.arxiv_2609_35631.vrafPointwiseZ_eq_sum`,
  `Papers.arxiv_2609_35631.abs_pointwiseQCoeff_two_mul_ge`,
  `Papers.arxiv_2609_35631.sum_sq_pointwiseQCoeff_Ico_ge`.
- `Papers.arxiv_2609_35631.vrafPointwise_sub_measure_gt_ge_half`,
  `Papers.arxiv_2609_35631.not_tendstoInMeasure_vrafPointwiseZ_sub`,
  `Papers.arxiv_2609_35631.vraf_pointwise_failure`,
  `Papers.arxiv_2609_35631.vraf_pointwise_failure_infinitePi`.

## Source correspondence

- `appendices/discussion_full.tex` (Appendix F.2, lines 39–146):
  - `\label{prop:vraf-pointwise-failure}`: `vraf_pointwise_failure`,
    `vraf_pointwise_failure_infinitePi`.
  - `\label{eq:vraf-pointwise-scalar}`: `vrafPointwiseZ_succ`, `vrafPointwiseV_zero`,
    `vrafPointwiseV_succ`.
  - `\label{eq:vraf-pointwise-X-expansion}`: `vrafPointwiseZ_eq_neg_sum`.
  - `\label{eq:vraf-pointwise-r-lower}`: `pointwiseRCoeff`, `pointwiseRCoeff_ge`.
  - `\label{eq:vraf-pointwise-q}`: `pointwiseQCoeff`, `abs_pointwiseQCoeff_eq`,
    `vrafPointwiseZ_eq_sum`.
  - `\label{eq:vraf-pointwise-q-lower}`: `abs_pointwiseQCoeff_two_mul_ge`,
    `sum_sq_pointwiseQCoeff_Ico_ge`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Real

namespace Papers.arxiv_2609_35631

/-! ### 1. Counterexample Setup, Standing Assumptions, and Concrete Product Space -/

section Setup

/-- Effective Lipschitz constant $\overline{L} = \sqrt{1^2 + 0^2} = 1$. -/
@[simp]
theorem effectiveLip_one_zero : effectiveLip 1 0 = 1 := by
  rw [effectiveLip_def]; norm_num

/-- On $H = \mathbb{R}$, the zero inclusion problem $F \equiv 0$, $A = 0$, $z_0 = z_\star = 0$
satisfies `IsMonotoneLipschitzInclusion` with $L = 1$ and any $D > 0$. -/
theorem isMonotoneLipschitzInclusion_zero_real {D : ℝ} (hD : 0 < D) :
    IsMonotoneLipschitzInclusion (0 : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 0 0 1 D := by
  rw [isMonotoneLipschitzInclusion_iff]
  refine ⟨zero_lt_one, hD, fun _ _ ↦ by simp,
    (LipschitzWith.const (0 : ℝ)).weaken (by simp),
    MonotoneOperator.isMaximalMonotone_zero, ?_, by simpa using hD.le⟩
  rw [mem_zeroSet_inclusionOp_ofFun_zero_iff]
  rfl

/-- The state-independent Gaussian oracle $F_\xi(z) = \xi$ with
$\xi \sim \mathcal{N}(0, \sigma^2)$ ($\sigma \ge 0$) satisfies `IsUnbiasedBoundedOracle` against
$F \equiv 0$. -/
theorem isUnbiasedBoundedOracle_gaussianScalar {σ : ℝ} (hσ : 0 ≤ σ) :
    IsUnbiasedBoundedOracle (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (0 : ℝ → ℝ) (fun ξ _ ↦ ξ) σ := by
  rw [isUnbiasedBoundedOracle_iff]
  refine ⟨hσ, stronglyMeasurable_uncurry_on_separable_of_secondCountable measurable_fst,
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [oracleNoise_apply, Pi.zero_apply, sub_zero]
    change MemLp id 2 (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
    exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  · simp only [oracleNoise_apply, Pi.zero_apply, sub_zero]
    change ∫ ξ : ℝ, id ξ ∂gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) = 0
    exact integral_id_gaussianReal
  · simp only [oracleNoise_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
    change ∫ ξ : ℝ, (id ξ) ^ 2 ∂gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) ≤ σ ^ 2
    rw [← variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal,
      variance_id_gaussianReal]
    rfl

/-- Since the Gaussian oracle $F_\xi(z) = \xi$ is independent of $z$, the noise $\delta_\xi$ is
$0$-mean-square Lipschitz. -/
theorem isMeanSquareLipschitzNoise_gaussianScalar (σ : ℝ) :
    IsMeanSquareLipschitzNoise (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (0 : ℝ → ℝ) (fun ξ _ ↦ ξ) 0 := by
  rw [isMeanSquareLipschitzNoise_iff]
  exact ⟨le_rfl, fun x y ↦ by simp [oracleNoise_apply]⟩

/-- Every constant operator $z \mapsto \xi$ on $\mathbb{R}$ is monotone. -/
theorem isMonotoneOperator_const (ξ : ℝ) : IsMonotoneOperator (fun _ : ℝ ↦ ξ) :=
  fun _ _ ↦ by simp

/-- On $H = \mathbb{R}$ with $F \equiv 0$ and $A = 0$, the inclusion residual vanishes at every
point. -/
theorem residual_ofFun_zero_real (z : ℝ) :
    residual (0 : ℝ → ℝ) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) z = 0 := by
  rw [residual_ofFun_zero, Pi.zero_apply, norm_zero]

/-- On the canonical infinite product space $(\mathbb{R}^{\mathbb{N}}, \bigotimes_k \mathcal{N}(0,
\sigma^2))$, the coordinate projections form an i.i.d. VRAF sample sequence. -/
theorem isVRAFSampleSeq_infinitePi (σ : ℝ) :
    IsVRAFSampleSeq
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) (fun k ω ↦ ω k) := by
  rw [isVRAFSampleSeq_iff]
  refine ⟨fun k ↦ measurable_pi_apply k,
    fun k ↦ (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) k).map_eq, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k), Measure.map_id']
  congr 1
  funext k
  exact ((measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) k).map_eq).symm

end Setup

/-! ### 2. Scalar Recursion, Explicit Coefficients, and Coefficient Lower Bounds -/

section ScalarExpansion

/-- Scalar recurrence for the primal VRAF iterate $z_{k+1}$ in the zero-operator Gaussian example.
-/
theorem vrafPointwiseZ_succ (ξ : ℕ → ℝ) (k : ℕ) :
    vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ (k + 1) =
      ((k : ℝ) / (k + 3 : ℝ)) *
          vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ k -
        vrafAlpha 1 k *
          vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ k := by
  rw [vrafZ_succ, MonotoneOperator.resolvent_ofFun_zero, effectiveLip_one_zero, vrafBeta_def]
  simp only [smul_eq_mul, mul_zero, add_zero]
  have h1 : (1 : ℝ) - 3 / (k + 3 : ℝ) = (k : ℝ) / (k + 3 : ℝ) := by
    field_simp [show (k : ℝ) + 3 ≠ 0 by positivity]; ring
  rw [h1]

/-- Initial value $v_0 = \xi_0$ of the momentum estimator in the Gaussian counterexample. -/
@[simp]
theorem vrafPointwiseV_zero (ξ : ℕ → ℝ) :
    vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ 0 = ξ 0 := rfl

/-- Scalar recurrence $v_{k+1} = (1 - \gamma_{k+1}) v_k + \gamma_{k+1} \xi_{k+1}$ in the
Gaussian counterexample. -/
theorem vrafPointwiseV_succ (ξ : ℕ → ℝ) (k : ℕ) :
    vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ (k + 1) =
      (1 - vrafGamma (k + 1)) *
          vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ k +
        vrafGamma (k + 1) * ξ (k + 1) := by
  rw [vrafV_succ, smul_eq_mul]; ring

private lemma mul_vrafPointwiseZ_eq_neg_sum (ξ : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ) *
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ n =
      -∑ j ∈ Finset.range n,
        (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
          vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, neg_add, ← ih, vrafPointwiseZ_succ]
    push_cast
    have hne : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring

/-- Explicit expansion of $z_n$ ($n \ge 1$) in terms of the momentum estimators
$v_0, \ldots, v_{n-1}$. -/
theorem vrafPointwiseZ_eq_neg_sum (ξ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ n =
      -(1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) *
        ∑ j ∈ Finset.range n,
          (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
            vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
              (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  have h := mul_vrafPointwiseZ_eq_neg_sum ξ n
  calc
    vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ n
        = (1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) *
            ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ) *
              vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
                (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ n) := by
          field_simp [hn_pos.ne']
    _ = -(1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) *
          ∑ j ∈ Finset.range n,
            (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
              vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
                (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ j := by
          rw [h]; ring

/-- Linear expansion coefficient $r_{j, i}$ of $\xi_i$ in $v_j$: equal to
$\prod_{m=1}^j (1 - \gamma_m)$ for $i = 0 \le j$, $\gamma_i \prod_{m=i+1}^j (1 - \gamma_m)$ for
$1 \le i \le j$, and $0$ for $j < i$. -/
noncomputable def pointwiseRCoeff (j i : ℕ) : ℝ :=
  if j < i then 0
  else if i = 0 then ∏ m ∈ Finset.Ico 1 (j + 1), (1 - vrafGamma m)
  else vrafGamma i * ∏ m ∈ Finset.Ico (i + 1) (j + 1), (1 - vrafGamma m)

/-- Definitional unfolding of `pointwiseRCoeff`. -/
theorem pointwiseRCoeff_def (j i : ℕ) :
    pointwiseRCoeff j i =
      if j < i then 0
      else if i = 0 then ∏ m ∈ Finset.Ico 1 (j + 1), (1 - vrafGamma m)
      else vrafGamma i * ∏ m ∈ Finset.Ico (i + 1) (j + 1), (1 - vrafGamma m) :=
  rfl

/-- `pointwiseRCoeff j i = 0` when `j < i`. -/
@[simp]
theorem pointwiseRCoeff_of_lt {j i : ℕ} (h : j < i) : pointwiseRCoeff j i = 0 := by
  rw [pointwiseRCoeff_def, ite_eq_left h]

/-- Formula for `pointwiseRCoeff j 0`. -/
theorem pointwiseRCoeff_zero_right (j : ℕ) :
    pointwiseRCoeff j 0 = ∏ m ∈ Finset.Ico 1 (j + 1), (1 - vrafGamma m) := by
  rw [pointwiseRCoeff_def, ite_eq_right (Nat.not_lt_zero j), ite_eq_left rfl]

/-- Formula for `pointwiseRCoeff j i` when `1 ≤ i` and `i ≤ j`. -/
theorem pointwiseRCoeff_of_pos_le {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    pointwiseRCoeff j i =
      vrafGamma i * ∏ m ∈ Finset.Ico (i + 1) (j + 1), (1 - vrafGamma m) := by
  rw [pointwiseRCoeff_def, ite_eq_right (not_lt_of_ge hij), ite_eq_right (by omega)]

/-- Diagonal entry `pointwiseRCoeff (j + 1) (j + 1) = vrafGamma (j + 1)`. -/
@[simp]
theorem pointwiseRCoeff_self_succ (j : ℕ) :
    pointwiseRCoeff (j + 1) (j + 1) = vrafGamma (j + 1) := by
  rw [pointwiseRCoeff_of_pos_le (Nat.le_add_left 1 j) le_rfl, Finset.Ico_self,
    Finset.prod_empty, mul_one]

/-- One-step scaling `pointwiseRCoeff (j + 1) i = (1 - vrafGamma (j + 1)) * pointwiseRCoeff j i`
for `i ≤ j`. -/
theorem pointwiseRCoeff_succ_left {j i : ℕ} (hij : i ≤ j) :
    pointwiseRCoeff (j + 1) i = (1 - vrafGamma (j + 1)) * pointwiseRCoeff j i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pointwiseRCoeff_zero_right, pointwiseRCoeff_zero_right,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ j + 1)]
    ring
  · rw [pointwiseRCoeff_of_pos_le hi (by omega), pointwiseRCoeff_of_pos_le hi hij,
      Finset.prod_Ico_succ_top (by omega : i + 1 ≤ j + 1)]
    ring

/-- Nonnegativity of `pointwiseRCoeff j i` for all `j` and `i`. -/
theorem pointwiseRCoeff_nonneg (j i : ℕ) : 0 ≤ pointwiseRCoeff j i := by
  rw [pointwiseRCoeff_def]
  split_ifs with hlt hi0
  · exact le_rfl
  · exact Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (vrafGamma_lt_one m).le
  · refine mul_nonneg (vrafGamma_pos i).le ?_
    exact Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (vrafGamma_lt_one m).le

/-- Linear expansion $v_j = \sum_{i=0}^j r_{j, i} \xi_i$ of the VRAF momentum estimator. -/
theorem vrafPointwiseV_eq_sum (ξ : ℕ → ℝ) (j : ℕ) :
    vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ j =
      ∑ i ∈ Finset.range (j + 1), pointwiseRCoeff j i * ξ i := by
  induction j with
  | zero =>
    rw [Finset.sum_range_one, pointwiseRCoeff_zero_right, Finset.Ico_eq_empty (by omega),
      Finset.prod_empty, one_mul, vrafPointwiseV_zero]
  | succ k ih =>
    rw [vrafPointwiseV_succ, ih, Finset.mul_sum, Finset.sum_range_succ (n := k + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [pointwiseRCoeff_succ_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      ring
    · rw [pointwiseRCoeff_self_succ]

private lemma prod_Ico_nat_div_succ {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ m ∈ Finset.Ico a b, ((m : ℝ) / (m + 1 : ℝ)) = (a : ℝ) / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty, div_self (Nat.cast_ne_zero.mpr (by omega))]
  | succ b hab ih =>
    rw [Finset.prod_Ico_succ_top hab, ih]
    have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- Lower bound $r_{j, i} \ge \frac{i+1}{2(i+3)(j+1)}$ for $1 \le i \le j$. -/
theorem pointwiseRCoeff_ge {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (i + 1 : ℝ) / (2 * (i + 3 : ℝ) * (j + 1 : ℝ)) ≤ pointwiseRCoeff j i := by
  rw [pointwiseRCoeff_of_pos_le hi hij]
  have h1 : 1 / (2 * (i + 3 : ℝ)) ≤ vrafGamma i := one_div_two_mul_le_vrafGamma i
  have h2 : (i + 1 : ℝ) / (j + 1 : ℝ) ≤
      ∏ m ∈ Finset.Ico (i + 1) (j + 1), (1 - vrafGamma m) := by
    have htele := prod_Ico_nat_div_succ (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ j + 1)
    push_cast at htele
    rw [← htele]
    refine Finset.prod_le_prod₀ (fun m _ ↦ by positivity) fun m _ ↦ ?_
    exact nat_div_succ_le_one_sub_vrafGamma m
  have hmul := mul_le_mul h1 h2 (by positivity) (vrafGamma_pos i).le
  refine le_trans (le_of_eq ?_) hmul
  have hi3 : (i : ℝ) + 3 ≠ 0 := by positivity
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Linear expansion coefficient $q_{n, i}$ of $\xi_i$ in the primal iterate $z_n$. -/
noncomputable def pointwiseQCoeff (n i : ℕ) : ℝ :=
  -(1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) *
    ∑ j ∈ Finset.Ico i n,
      (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i

/-- Definitional unfolding of `pointwiseQCoeff`. -/
theorem pointwiseQCoeff_def (n i : ℕ) :
    pointwiseQCoeff n i =
      -(1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) *
        ∑ j ∈ Finset.Ico i n,
          (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i :=
  rfl

/-- Nonpositivity of `pointwiseQCoeff n i` for all `n` and `i`. -/
theorem pointwiseQCoeff_nonpos (n i : ℕ) : pointwiseQCoeff n i ≤ 0 := by
  rw [pointwiseQCoeff_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.Ico i n,
      (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i :=
    Finset.sum_nonneg fun j _ ↦ by
      refine mul_nonneg ?_ (pointwiseRCoeff_nonneg j i)
      exact mul_nonneg (by positivity) (vrafAlpha_pos zero_lt_one j).le
  have hpref : -(1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) ≤ 0 := by
    rw [neg_nonpos]; positivity
  exact mul_nonpos_of_nonpos_of_nonneg hpref hsum

/-- Magnitude formula $|q_{n, i}| = -q_{n, i}$. -/
theorem abs_pointwiseQCoeff_eq (n i : ℕ) :
    |pointwiseQCoeff n i| =
      (1 / ((n : ℝ) * (n + 1 : ℝ) * (n + 2 : ℝ))) *
        ∑ j ∈ Finset.Ico i n,
          (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i := by
  rw [abs_of_nonpos (pointwiseQCoeff_nonpos n i), pointwiseQCoeff_def, neg_mul, neg_neg]

/-- Explicit linear expansion $z_n = \sum_{i=0}^{n-1} q_{n, i} \xi_i$ for all $n \ge 0$. -/
theorem vrafPointwiseZ_eq_sum (ξ : ℕ → ℝ) (n : ℕ) :
    vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
        (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ n =
      ∑ i ∈ Finset.range n, pointwiseQCoeff n i * ξ i := by
  cases n with
  | zero => simp [vrafZ_zero]
  | succ m =>
    set N := m + 1
    rw [vrafPointwiseZ_eq_neg_sum ξ (Nat.le_add_left 1 m)]
    have hV : ∀ j ∈ Finset.range N,
        (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
            vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
              (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ j =
          ∑ i ∈ Finset.range N,
            if i ≤ j then
              (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
                pointwiseRCoeff j i * ξ i
            else 0 := fun j hj ↦ by
      rw [vrafPointwiseV_eq_sum, Finset.mul_sum]
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hsub : Finset.range (j + 1) ⊆ Finset.range N :=
        Finset.range_mono (Nat.succ_le_of_lt hj_lt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ite_eq_left hij]; ring
      · intro i _ hnot
        have hgt : ¬ i ≤ j := fun hij ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hij))
        rw [ite_eq_right hgt]
    calc
      -(1 / ((N : ℝ) * (N + 1 : ℝ) * (N + 2 : ℝ))) *
          ∑ j ∈ Finset.range N,
            (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
              vrafV (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
                (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ j
          = -(1 / ((N : ℝ) * (N + 1 : ℝ) * (N + 2 : ℝ))) *
              ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
                if i ≤ j then
                  (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
                    pointwiseRCoeff j i * ξ i
                else 0 := by
            congr 1; exact Finset.sum_congr rfl hV
      _ = -(1 / ((N : ℝ) * (N + 1 : ℝ) * (N + 2 : ℝ))) *
              ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
                if i ≤ j then
                  (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
                    pointwiseRCoeff j i * ξ i
                else 0 := by
            congr 1; exact Finset.sum_comm
      _ = ∑ i ∈ Finset.range N,
              (-(1 / ((N : ℝ) * (N + 1 : ℝ) * (N + 2 : ℝ))) *
                ∑ j ∈ Finset.Ico i N,
                  (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
                    pointwiseRCoeff j i) * ξ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hfilt : (Finset.range N).filter (fun j ↦ i ≤ j) = Finset.Ico i N := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
            have hinner : ∑ j ∈ Finset.range N,
                (if i ≤ j then
                  (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
                    pointwiseRCoeff j i * ξ i
                else 0) =
                (∑ j ∈ Finset.Ico i N,
                  (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j *
                    pointwiseRCoeff j i) * ξ i := by
              rw [← Finset.sum_filter, hfilt, Finset.sum_mul]
            rw [hinner]; ring
      _ = ∑ i ∈ Finset.range N, pointwiseQCoeff N i * ξ i := rfl

/-- Coefficient lower bound $|q_{2k, i}| \ge \frac{\sqrt{75\pi / 768}}{192 \sqrt{k}}$ for
$k \ge 6$ and $k \le i \le \lfloor 5k / 4 \rfloor$. -/
theorem abs_pointwiseQCoeff_two_mul_ge {k i : ℕ} (hk : 6 ≤ k) (hik : k ≤ i)
    (hi5 : i ≤ (5 * k) / 4) :
    Real.sqrt (75 * π / 768) / (192 * Real.sqrt k) ≤ |pointwiseQCoeff (2 * k) i| := by
  rw [abs_pointwiseQCoeff_eq]
  set J : Finset ℕ := Finset.Ico ((3 * k + 1) / 2) (2 * k)
  have hJ_sub : J ⊆ Finset.Ico i (2 * k) := Finset.Ico_subset_Ico (by omega) le_rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hden_pos : 0 < ((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ) := by
    positivity
  have hterm : ∀ j ∈ J,
      Real.sqrt (75 * π / 768) / (64 * (k : ℝ) * Real.sqrt k) ≤
        (1 / (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ))) *
          ((j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i) := by
    intro j hj
    have hj_mem : (3 * k + 1) / 2 ≤ j ∧ j < 2 * k := Finset.mem_Ico.mp hj
    have hij : i ≤ j := by omega
    have hi1 : 1 ≤ i := by omega
    have hkj : k ≤ j := by omega
    have hr_le : 1 / (8 * (k : ℝ)) ≤ pointwiseRCoeff j i := by
      refine le_trans ?_ (pointwiseRCoeff_ge hi1 hij)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hj1 : (j : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * k)
      have hi1_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      nlinarith
    have hα_le : Real.sqrt (75 * π / 768) / Real.sqrt k ≤ vrafAlpha 1 j := by
      have hsq := vrafAlpha_one_sq_ge_pi j
      have hj3 : (j : ℝ) + 3 ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : j + 3 ≤ 3 * k)
      have hfrac : 75 * π / (768 * (k : ℝ)) ≤ 225 * π / (768 * (j + 3 : ℝ)) := by
        have hpi : 0 < π := Real.pi_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hsq' : (Real.sqrt (75 * π / 768) / Real.sqrt k) ^ 2 ≤ vrafAlpha 1 j ^ 2 := by
        calc
          (Real.sqrt (75 * π / 768) / Real.sqrt k) ^ 2
              = 75 * π / (768 * (k : ℝ)) := by
                rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]; ring
          _ ≤ 225 * π / (768 * (j + 3 : ℝ)) := hfrac
          _ ≤ vrafAlpha 1 j ^ 2 := hsq
      nlinarith [vrafAlpha_pos zero_lt_one j, Real.sqrt_nonneg (75 * π / 768), hsqrtk_pos]
    have hpoly : (1 / 8 : ℝ) ≤
        ((j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ)) /
          (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have h1 : 2 * (k : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
        exact_mod_cast (by omega : 2 * k ≤ 2 * (j + 1))
      have h2 : 2 * (k : ℝ) + 1 ≤ 2 * ((j : ℝ) + 2) := by
        exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * (j + 2))
      have h3 : 2 * (k : ℝ) + 2 ≤ 2 * ((j : ℝ) + 3) := by
        exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (j + 3))
      have hp1 : (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) ≤
          (2 * ((j : ℝ) + 1)) * (2 * ((j : ℝ) + 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h0_nn : 0 ≤ (2 * ((j : ℝ) + 1)) * (2 * ((j : ℝ) + 2)) := by positivity
      have hp2 : (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) ≤
          (2 * ((j : ℝ) + 1)) * (2 * ((j : ℝ) + 2)) * (2 * ((j : ℝ) + 3)) :=
        mul_le_mul hp1 h3 (by positivity) h0_nn
      push_cast
      linarith
    have hm1 := mul_le_mul hpoly hα_le (by positivity) (by positivity)
    have hα_pos : 0 ≤ (((j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ)) /
        (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ))) *
          vrafAlpha 1 j :=
      mul_nonneg (by positivity) (vrafAlpha_pos zero_lt_one j).le
    have hm2 := mul_le_mul hm1 hr_le (by positivity) hα_pos
    refine le_trans (le_of_eq ?_) (hm2.trans_eq ?_)
    · field_simp [hk_pos.ne', hsqrtk_pos.ne']; norm_num
    · field_simp [hden_pos.ne']
  have hsum_nonneg : ∀ j ∈ Finset.Ico i (2 * k), j ∉ J →
      0 ≤ (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i :=
    fun j _ _ ↦ mul_nonneg (mul_nonneg (by positivity) (vrafAlpha_pos zero_lt_one j).le)
      (pointwiseRCoeff_nonneg j i)
  have hsum_le :
      ∑ j ∈ J, (1 / (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ))) *
          ((j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i) ≤
        (1 / (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ))) *
          ∑ j ∈ Finset.Ico i (2 * k),
            (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hJ_sub hsum_nonneg)
      (by positivity)
  have hJ_card : (k : ℝ) / 3 ≤ (J.card : ℝ) := by
    have hnat : k ≤ 3 * J.card := by
      dsimp only [J]
      rw [Nat.card_Ico]
      omega
    have hreal : (k : ℝ) ≤ 3 * (J.card : ℝ) := by exact_mod_cast hnat
    linarith
  calc
    Real.sqrt (75 * π / 768) / (192 * Real.sqrt k)
        = ((k : ℝ) / 3) * (Real.sqrt (75 * π / 768) / (64 * (k : ℝ) * Real.sqrt k)) := by
          field_simp [hk_pos.ne', hsqrtk_pos.ne']; ring
    _ ≤ (J.card : ℝ) * (Real.sqrt (75 * π / 768) / (64 * (k : ℝ) * Real.sqrt k)) :=
          mul_le_mul_of_nonneg_right hJ_card (by positivity)
    _ = ∑ _j ∈ J, (Real.sqrt (75 * π / 768) / (64 * (k : ℝ) * Real.sqrt k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, (1 / (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ))) *
          ((j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i) :=
          Finset.sum_le_sum hterm
    _ ≤ (1 / (((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 2 : ℝ))) *
          ∑ j ∈ Finset.Ico i (2 * k),
            (j + 1 : ℝ) * (j + 2 : ℝ) * (j + 3 : ℝ) * vrafAlpha 1 j * pointwiseRCoeff j i :=
          hsum_le

/-- Uniform sum-of-squares lower bound on the tail coefficients
$\sum_{i=k}^{2k-1} q_{2k, i}^2 \ge \frac{75\pi / 768}{4 \cdot 192^2}$ for all $k \ge 6$. -/
theorem sum_sq_pointwiseQCoeff_Ico_ge {k : ℕ} (hk : 6 ≤ k) :
    (75 * π / 768) / (4 * 192 ^ 2) ≤
      ∑ i ∈ Finset.Ico k (2 * k), pointwiseQCoeff (2 * k) i ^ 2 := by
  set I : Finset ℕ := Finset.Icc k ((5 * k) / 4)
  have hI_sub : I ⊆ Finset.Ico k (2 * k) := fun i hi ↦ by
    have him := Finset.mem_Icc.mp hi
    exact Finset.mem_Ico.mpr ⟨him.1, by omega⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hterm : ∀ i ∈ I,
      (75 * π / 768) / (192 ^ 2 * (k : ℝ)) ≤ pointwiseQCoeff (2 * k) i ^ 2 := fun i hi ↦ by
    have him := Finset.mem_Icc.mp hi
    have hq := abs_pointwiseQCoeff_two_mul_ge hk him.1 him.2
    have hnn : 0 ≤ Real.sqrt (75 * π / 768) / (192 * Real.sqrt k) := by positivity
    have hsq := sq_le_sq' (by linarith [hq, hnn]) hq
    rw [sq_abs] at hsq
    refine le_trans (le_of_eq ?_) hsq
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]
  have hI_card : (k : ℝ) / 4 ≤ (I.card : ℝ) := by
    have hnat : k ≤ 4 * I.card := by
      dsimp only [I]
      rw [Nat.card_Icc]
      omega
    have hreal : (k : ℝ) ≤ 4 * (I.card : ℝ) := by exact_mod_cast hnat
    linarith
  calc
    (75 * π / 768) / (4 * 192 ^ 2)
        = ((k : ℝ) / 4) * ((75 * π / 768) / (192 ^ 2 * (k : ℝ))) := by
          field_simp [hk_pos.ne']
    _ ≤ (I.card : ℝ) * ((75 * π / 768) / (192 ^ 2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
    _ = ∑ _i ∈ I, ((75 * π / 768) / (192 ^ 2 * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ I, pointwiseQCoeff (2 * k) i ^ 2 := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.Ico k (2 * k), pointwiseQCoeff (2 * k) i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun _ _ _ ↦ sq_nonneg _

/-- Decomposition of $z_{2k} - z_k$ into the sum over $\xi_0, \ldots, \xi_{k-1}$ and the
independent sum over $\xi_k, \ldots, \xi_{2k-1}$. -/
theorem vrafPointwiseZ_two_mul_sub_eq (ξ : ℕ → ℝ) (k : ℕ) :
    vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ (2 * k) -
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 ξ k =
      (∑ i ∈ Finset.range k, (pointwiseQCoeff (2 * k) i - pointwiseQCoeff k i) * ξ i) +
        (∑ i ∈ Finset.Ico k (2 * k), pointwiseQCoeff (2 * k) i * ξ i) := by
  rw [vrafPointwiseZ_eq_sum ξ (2 * k), vrafPointwiseZ_eq_sum ξ k,
    ← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ 2 * k)]
  have hsub :
      (∑ i ∈ Finset.range k, pointwiseQCoeff (2 * k) i * ξ i) -
          ∑ i ∈ Finset.range k, pointwiseQCoeff k i * ξ i =
        ∑ i ∈ Finset.range k, (pointwiseQCoeff (2 * k) i - pointwiseQCoeff k i) * ξ i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

end ScalarExpansion

/-! ### 3. Gaussian Anti-Concentration and Failure of Pointwise / In-Probability Convergence -/

section AntiConcentration

private lemma hasLaw_sum_const_mul_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (ξ k) = gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
    (hξ_indep : iIndepFun ξ P) (c : ℕ → ℝ) (S : Finset ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ S, c i * ξ i ω)
      (gaussianReal 0 (NNReal.mk (∑ i ∈ S, c i ^ 2 * σ ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp only [Finset.sum_empty, Measure.map_const, measure_univ, one_smul]
    rw [← gaussianReal_zero_var 0]
    congr 1
  | insert a s ha ih =>
    have h1 : HasLaw (fun ω ↦ c a * ξ a ω)
        (gaussianReal (c a * 0)
          (NNReal.mk (c a ^ 2) (sq_nonneg _) * NNReal.mk (σ ^ 2) (sq_nonneg σ))) P :=
      gaussianReal_const_mul ⟨(hξ_meas a).aemeasurable, hξ_law a⟩ (c a)
    have hind : IndepFun (fun ω ↦ c a * ξ a ω) (fun ω ↦ ∑ i ∈ s, c i * ξ i ω) P := by
      let S₀ : Finset ℕ := {a}
      have hdisj : Disjoint S₀ s := Finset.disjoint_singleton_left.mpr ha
      let f (g : S₀ → ℝ) : ℝ := c a * g ⟨a, Finset.mem_singleton_self a⟩
      let g (h : s → ℝ) : ℝ := ∑ i : s, c i.1 * h i
      have hf_meas : Measurable f :=
        measurable_const.mul (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : S₀))
      have hg_meas : Measurable g :=
        Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
      have hcomp := (hξ_indep.indepFun_finset S₀ s hdisj hξ_meas).comp hf_meas hg_meas
      have hf_eq : f ∘ (fun ω (i : S₀) ↦ ξ i.1 ω) = fun ω ↦ c a * ξ a ω := rfl
      have hg_eq : g ∘ (fun ω (i : s) ↦ ξ i.1 ω) = fun ω ↦ ∑ i ∈ s, c i * ξ i ω :=
        funext fun ω ↦ Finset.sum_coe_sort s (fun i ↦ c i * ξ i ω)
      rwa [hf_eq, hg_eq] at hcomp
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind h1 ih
    have hsum_eq : ((fun ω ↦ c a * ξ a ω) + (fun ω ↦ ∑ i ∈ s, c i * ξ i ω)) =
        fun ω ↦ ∑ i ∈ insert a s, c i * ξ i ω := by
      ext ω
      exact (Finset.sum_insert (f := fun i ↦ c i * ξ i ω) ha).symm
    have hmean : c a * 0 + 0 = 0 := by ring
    have hvar : NNReal.mk (c a ^ 2) (sq_nonneg _) * NNReal.mk (σ ^ 2) (sq_nonneg σ) +
        NNReal.mk (∑ i ∈ s, c i ^ 2 * σ ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) =
        NNReal.mk (∑ i ∈ insert a s, c i ^ 2 * σ ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) := by
      ext
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
      exact (Finset.sum_insert (f := fun i ↦ c i ^ 2 * σ ^ 2) ha).symm
    have hmeas : Measurable (fun ω ↦ ∑ i ∈ insert a s, c i * ξ i ω) :=
      Finset.measurable_sum (insert a s) fun i _ ↦ (hξ_meas i).const_mul (c i)
    refine ⟨hmeas.aemeasurable, ?_⟩
    rw [← hsum_eq, hmap, hmean, hvar]

private lemma gaussianReal_Icc_le_half {v : ℝ≥0} {ν : ℝ} (hν : 0 < ν) (hv : ν ^ 2 ≤ (v : ℝ))
    (u : ℝ) :
    gaussianReal 0 v (Set.Icc (-u - ν / 2) (-u + ν / 2)) ≤ (2⁻¹ : ℝ≥0∞) := by
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero] at hv
    nlinarith
  rw [gaussianReal_apply_eq_integral 0 hv_ne,
    show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  set s : Set ℝ := Set.Icc (-u - ν / 2) (-u + ν / 2)
  have hpi : (4 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hsqrt_gt : 2 * ν < Real.sqrt (2 * π * (v : ℝ)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [sq_pos_of_pos hν]
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ (2 * ν)⁻¹ := fun x ↦ by
    rw [gaussianPDFReal_def]
    have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hinv_le : (Real.sqrt (2 * π * (v : ℝ)))⁻¹ ≤ (2 * ν)⁻¹ :=
      inv_anti₀ (by positivity) hsqrt_gt.le
    calc
      (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
          ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (Real.sqrt (2 * π * (v : ℝ)))⁻¹ := mul_one _
      _ ≤ (2 * ν)⁻¹ := hinv_le
  have hvol : volume s = ENNReal.ofReal ν := by
    rw [Real.volume_Icc]; congr 1; ring
  have hvol_real : volume.real s = ν := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hν.le]
  have hvol_ne_top : volume s ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 v) s volume :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (2 * ν)⁻¹) s volume :=
    integrableOn_const hvol_ne_top
  calc
    ∫ x in s, gaussianPDFReal 0 v x
        ≤ ∫ _ in s, (2 * ν)⁻¹ :=
          setIntegral_mono_on hint_pdf hint_const measurableSet_Icc fun x _ ↦ hpdf_le x
    _ = volume.real s • (2 * ν)⁻¹ := setIntegral_const _
    _ = ν * (2 * ν)⁻¹ := by rw [hvol_real, smul_eq_mul]
    _ = 1 / 2 := by field_simp [hν.ne']

private lemma half_le_measure_lt_abs_add_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} {v : ℝ≥0} {ν : ℝ}
    (hU : Measurable U) (hV : Measurable V) (hUV : IndepFun U V P)
    (hV_law : P.map V = gaussianReal 0 v) (hν : 0 < ν) (hv : ν ^ 2 ≤ (v : ℝ)) :
    (2⁻¹ : ℝ≥0∞) ≤ P {ω | ν / 2 < |U ω + V ω|} := by
  let E : Set (ℝ × ℝ) := {p | |p.1 + p.2| ≤ ν / 2}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_fst.add measurable_snd))
      measurable_const
  have hprobU : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hle_half : P {ω | |U ω + V ω| ≤ ν / 2} ≤ (2⁻¹ : ℝ≥0∞) := by
    have hpre : {ω | |U ω + V ω| ≤ ν / 2} = (fun ω ↦ (U ω, V ω)) ⁻¹' E := rfl
    rw [hpre, ← Measure.map_apply (hU.prodMk hV) hE_meas,
      hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, hV_law,
      Measure.prod_apply hE_meas]
    have hslice : ∀ u : ℝ, gaussianReal 0 v (Prod.mk u ⁻¹' E) ≤ (2⁻¹ : ℝ≥0∞) := fun u ↦ by
      have hset : Prod.mk u ⁻¹' E = Set.Icc (-u - ν / 2) (-u + ν / 2) := by
        ext x
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
        constructor <;> intro h <;> constructor <;> linarith
      rw [hset]
      exact gaussianReal_Icc_le_half hν hv u
    calc
      ∫⁻ u, gaussianReal 0 v (Prod.mk u ⁻¹' E) ∂(P.map U)
          ≤ ∫⁻ _ : ℝ, (2⁻¹ : ℝ≥0∞) ∂(P.map U) := lintegral_mono hslice
      _ = (2⁻¹ : ℝ≥0∞) * (P.map U) Set.univ := lintegral_const _
      _ = 2⁻¹ := by rw [measure_univ, mul_one]
  have hcompl : {ω | ν / 2 < |U ω + V ω|} = {ω | |U ω + V ω| ≤ ν / 2}ᶜ := by
    ext ω; simp [not_le]
  have hset_meas : MeasurableSet {ω | |U ω + V ω| ≤ ν / 2} :=
    measurableSet_le (continuous_abs.measurable.comp (hU.add hV)) measurable_const
  rw [hcompl, measure_compl hset_meas (measure_ne_top P _), measure_univ, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left hle_half 1

/-- Uniform anti-concentration lower bound: for any i.i.d. $\mathcal{N}(0, \sigma^2)$ sample
sequence ($\sigma > 0$) and every $k \ge 6$,
$\mathbb{P}(|z_{2k} - z_k| > \nu / 2) \ge 1 / 2$ where $\nu = \frac{\sqrt{75\pi/768}}{384} \sigma$.
-/
theorem vrafPointwise_sub_measure_gt_ge_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {ξ : ℕ → Ω → ℝ}
    (hsamp : IsVRAFSampleSeq P (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ξ)
    {k : ℕ} (hk : 6 ≤ k) :
    let ν := Real.sqrt (75 * π / 768) / 384 * σ
    (2⁻¹ : ℝ≥0∞) ≤
      P {ω | ν / 2 <
        |vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) (2 * k) -
          vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k|} := by
  intro ν
  obtain ⟨hξ_meas, hξ_law, hξ_indep⟩ := isVRAFSampleSeq_iff.mp hsamp
  let S : Finset ℕ := Finset.range k
  let T : Finset ℕ := Finset.Ico k (2 * k)
  let U : Ω → ℝ := fun ω ↦
    ∑ i ∈ S, (pointwiseQCoeff (2 * k) i - pointwiseQCoeff k i) * ξ i ω
  let V : Ω → ℝ := fun ω ↦
    ∑ i ∈ T, pointwiseQCoeff (2 * k) i * ξ i ω
  have hsplit : ∀ ω,
      vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) (2 * k) -
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k =
        U ω + V ω :=
    fun ω ↦ vrafPointwiseZ_two_mul_sub_eq (fun n ↦ ξ n ω) k
  simp_rw [hsplit]
  have hU_meas : Measurable U :=
    Finset.measurable_sum S fun i _ ↦ (hξ_meas i).const_mul _
  have hV_meas : Measurable V :=
    Finset.measurable_sum T fun i _ ↦ (hξ_meas i).const_mul _
  have hUV : IndepFun U V P := by
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [S, T, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    let f (x : S → ℝ) : ℝ :=
      ∑ i : S, (pointwiseQCoeff (2 * k) i.1 - pointwiseQCoeff k i.1) * x i
    let g (x : T → ℝ) : ℝ := ∑ i : T, pointwiseQCoeff (2 * k) i.1 * x i
    have hf_meas : Measurable f :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
    have hg_meas : Measurable g :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_mul _
    have hcomp := (hξ_indep.indepFun_finset S T hdisj hξ_meas).comp hf_meas hg_meas
    convert hcomp using 1 <;> ext ω <;> dsimp only [Function.comp_apply, U, V, f, g]
    · exact (Finset.sum_coe_sort S
        (fun i ↦ (pointwiseQCoeff (2 * k) i - pointwiseQCoeff k i) * ξ i ω)).symm
    · exact (Finset.sum_coe_sort T (fun i ↦ pointwiseQCoeff (2 * k) i * ξ i ω)).symm
  have hV_law := hasLaw_sum_const_mul_of_iIndepFun hξ_meas hξ_law hξ_indep
    (pointwiseQCoeff (2 * k)) T
  have hν_pos : 0 < ν := by
    have hpi : 0 < π := Real.pi_pos
    have hsq_pos : 0 < Real.sqrt (75 * π / 768) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hvar_ge : ν ^ 2 ≤
      ((NNReal.mk (∑ i ∈ T, pointwiseQCoeff (2 * k) i ^ 2 * σ ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))) : ℝ) := by
    change ν ^ 2 ≤ ∑ i ∈ T, pointwiseQCoeff (2 * k) i ^ 2 * σ ^ 2
    rw [← Finset.sum_mul]
    have hν_sq : ν ^ 2 = ((75 * π / 768) / (4 * 192 ^ 2)) * σ ^ 2 := by
      dsimp only [ν]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hν_sq]
    exact mul_le_mul_of_nonneg_right (sum_sq_pointwiseQCoeff_Ico_ge hk) (sq_nonneg σ)
  exact half_le_measure_lt_abs_add_of_gaussian hU_meas hV_meas hUV hV_law.map_eq hν_pos hvar_ge

/-- The differences $z_{2k} - z_k$ do not converge in measure to $0$ when $\sigma > 0$. -/
theorem not_tendstoInMeasure_vrafPointwiseZ_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {ξ : ℕ → Ω → ℝ}
    (hsamp : IsVRAFSampleSeq P (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ξ) :
    ¬ TendstoInMeasure P (fun k ω ↦
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) (2 * k) -
          vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
            (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k)
      atTop (0 : Ω → ℝ) := by
  intro hlim
  set ν := Real.sqrt (75 * π / 768) / 384 * σ
  have hν_pos : 0 < ν := by
    have hpi : 0 < π := Real.pi_pos
    have hsq_pos : 0 < Real.sqrt (75 * π / 768) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hlim_eps := tendstoInMeasure_iff_dist.mp hlim (ν / 2) (half_pos hν_pos)
  rw [ENNReal.tendsto_atTop_zero] at hlim_eps
  obtain ⟨N, hN⟩ := hlim_eps (4⁻¹ : ℝ≥0∞) (by norm_num)
  let k := max N 6
  have hle : P {ω | ν / 2 ≤ dist
      (vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) (2 * k) -
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k) 0} ≤
      (4⁻¹ : ℝ≥0∞) :=
    hN k (le_max_left N 6)
  have hge := vrafPointwise_sub_measure_gt_ge_half hσ hsamp (le_max_right N 6 : 6 ≤ k)
  have hsub :
      {ω | ν / 2 < |vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) (2 * k) -
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k|} ⊆
      {ω | ν / 2 ≤ dist (vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) (2 * k) -
        vrafZ (MonotoneOperator.ofFun (0 : ℝ → ℝ)) (fun r _ ↦ r)
          (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k) 0} := by
    intro ω hω
    simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using le_of_lt hω
  have hcontra : (2⁻¹ : ℝ≥0∞) ≤ (4⁻¹ : ℝ≥0∞) := hge.trans ((measure_mono hsub).trans hle)
  norm_num at hcontra

/-- Pointwise failure of VRAF (universal over any i.i.d. sample space): on $H = \mathbb{R}$,
$A = 0$, $F \equiv 0$, $z_0 = 0$, $L = 1$, $L_\Delta = 0$, and the state-independent Gaussian oracle
$F_\xi(z) = \xi \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$), all problem and stochastic oracle
assumptions hold, every sampled operator $F_\xi$ is monotone, and $\mathcal{R}(z_k) = 0$ at every
step, yet $(z_k)$ neither converges in probability nor converges strongly almost surely. -/
theorem vraf_pointwise_failure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) {ξ : ℕ → Ω → ℝ}
    (hsamp : IsVRAFSampleSeq P (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ξ) :
    let F : ℝ → ℝ := 0
    let A : ℝ → Set ℝ := MonotoneOperator.ofFun 0
    let Fξ : ℝ → ℝ → ℝ := fun r _ ↦ r
    let z_k : ℕ → Ω → ℝ := fun k ω ↦
      vrafZ A Fξ (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k
    IsMonotoneLipschitzInclusion F A 0 0 1 D ∧
      IsUnbiasedBoundedOracle (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) F Fξ σ ∧
      IsMeanSquareLipschitzNoise (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) F Fξ 0 ∧
      (∀ r : ℝ, IsMonotoneOperator (Fξ r)) ∧
      (∀ (k : ℕ) (ω : Ω), residual F A (z_k k ω) = 0) ∧
      (¬ ∃ zLim : Ω → ℝ, TendstoInMeasure P z_k atTop zLim) ∧
      (¬ ∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun k ↦ z_k k ω) atTop (𝓝 c)) := by
  intro F A Fξ z_k
  refine ⟨isMonotoneLipschitzInclusion_zero_real hD,
    isUnbiasedBoundedOracle_gaussianScalar hσ.le,
    isMeanSquareLipschitzNoise_gaussianScalar σ,
    isMonotoneOperator_const,
    fun k ω ↦ residual_ofFun_zero_real (z_k k ω),
    ?_, ?_⟩
  · rintro ⟨zLim, hz⟩
    apply not_tendstoInMeasure_vrafPointwiseZ_sub hσ hsamp
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h2 : Tendsto (fun k ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have h1 := tendstoInMeasure_iff_dist.mp hz (ε / 2) (half_pos hε)
    have h12 := tendstoInMeasure_iff_dist.mp (hz.comp h2) (ε / 2) (half_pos hε)
    have hsum : Tendsto (fun k ↦
        P {ω | ε / 2 ≤ dist (z_k (2 * k) ω) (zLim ω)} +
          P {ω | ε / 2 ≤ dist (z_k k ω) (zLim ω)}) atTop (𝓝 (0 + 0)) := h12.add h1
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) fun k ↦ ?_
    have hinc : {ω | ε ≤ dist (z_k (2 * k) ω - z_k k ω) 0} ⊆
        {ω | ε / 2 ≤ dist (z_k (2 * k) ω) (zLim ω)} ∪ {ω | ε / 2 ≤ dist (z_k k ω) (zLim ω)} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      by_contra hnot
      push Not at hnot
      have htri : |z_k (2 * k) ω - z_k k ω| ≤ |z_k (2 * k) ω - zLim ω| + |z_k k ω - zLim ω| := by
        have h := abs_add_le (z_k (2 * k) ω - zLim ω) (zLim ω - z_k k ω)
        rw [abs_sub_comm (zLim ω) (z_k k ω)] at h
        simpa [sub_add_sub_cancel] using h
      linarith [hnot.1, hnot.2]
    exact (measure_mono hinc).trans (measure_union_le _ _)
  · intro hae
    apply not_tendstoInMeasure_vrafPointwiseZ_sub hσ hsamp
    obtain ⟨hξ_meas, -, -⟩ := isVRAFSampleSeq_iff.mp hsamp
    have hae_diff : ∀ᵐ ω ∂P, Tendsto (fun k ↦ z_k (2 * k) ω - z_k k ω) atTop (𝓝 0) := by
      filter_upwards [hae] with ω ⟨c, hc⟩
      have h2 : Tendsto (fun k ↦ 2 * k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
      simpa only [Function.comp_apply, sub_self] using (hc.comp h2).sub hc
    have hmeas_z : ∀ m : ℕ, Measurable (z_k m) := fun m ↦ by
      have heq : z_k m = fun ω ↦ ∑ i ∈ Finset.range m, pointwiseQCoeff m i * ξ i ω :=
        funext fun ω ↦ vrafPointwiseZ_eq_sum (fun n ↦ ξ n ω) m
      rw [heq]
      exact Finset.measurable_sum (Finset.range m) fun i _ ↦ (hξ_meas i).const_mul _
    have hsm : ∀ k : ℕ, AEStronglyMeasurable (fun ω ↦ z_k (2 * k) ω - z_k k ω) P :=
      fun k ↦ ((hmeas_z (2 * k)).sub (hmeas_z k)).aestronglyMeasurable
    exact tendstoInMeasure_of_tendsto_ae hsm hae_diff

/-- Concrete inhabited realization of the pointwise failure counterexample on the infinite
product space $\mathbb{R}^{\mathbb{N}}$ with coordinate i.i.d. $\mathcal{N}(0, \sigma^2)$
oracles. -/
theorem vraf_pointwise_failure_infinitePi {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) :
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    let F : ℝ → ℝ := 0
    let A : ℝ → Set ℝ := MonotoneOperator.ofFun 0
    let Fξ : ℝ → ℝ → ℝ := fun r _ ↦ r
    let z_k : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
      vrafZ A Fξ (vrafAlpha (effectiveLip 1 0)) vrafBeta vrafGamma 0 (fun n ↦ ξ n ω) k
    IsProbabilityMeasure
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ∧
      IsVRAFSampleSeq
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ξ ∧
      IsMonotoneLipschitzInclusion F A 0 0 1 D ∧
      IsUnbiasedBoundedOracle (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) F Fξ σ ∧
      IsMeanSquareLipschitzNoise (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) F Fξ 0 ∧
      (∀ r : ℝ, IsMonotoneOperator (Fξ r)) ∧
      (∀ (k : ℕ) (ω : ℕ → ℝ), residual F A (z_k k ω) = 0) ∧
      (¬ ∃ zLim : (ℕ → ℝ) → ℝ, TendstoInMeasure
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        z_k atTop zLim) ∧
      (¬ ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))),
        ∃ c : ℝ, Tendsto (fun k ↦ z_k k ω) atTop (𝓝 c)) := by
  intro ξ F A Fξ z_k
  have hsamp := isVRAFSampleSeq_infinitePi σ
  exact ⟨inferInstance, hsamp, vraf_pointwise_failure hσ hD hsamp⟩

end AntiConcentration

end Papers.arxiv_2609_35631

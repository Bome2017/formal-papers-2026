module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19648.Assumptions
public import PaperLib.Statistics.TimeSeries.GaussianLinearProcess

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries

/-!
# Long-Range Dependent Stochastic Approximation (Lemma 4 and Theorem 3)

Finite-time second-moment bounds for stochastic approximation under long-range dependent (LRD)
noise, together with a stationary Gaussian linear process
LRD witness (`gaussianLRDNoise`) and formal refutations of the unconditioned lemma and uniform
quantifier readings.

## Main declarations

* `Papers.arxiv_2603_19648.avgNoise_sq_le_lrd`,
  `Papers.arxiv_2603_19648.avgNoise_sq_le_lrd_rpow`: Lemma 4(a) second-moment bounds on the
  averaged LRD noise sequence `U_k`.
* `Papers.arxiv_2603_19648.auxIter_sq_le_lrd`: Lemma 4(b) second-moment bound on the auxiliary
  iterate error `‖z_k - xStar‖^2`.
* `Papers.arxiv_2603_19648.sa_lrd_mse_bound`,
  `Papers.arxiv_2603_19648.sa_lrd_converges`: Theorem 3 finite-time mean
  square error bound `O((k + K₀)^(-δ))` and sequential quantifier statement matching Appendix B.
* `Papers.arxiv_2603_19648.gaussianLRDNoise`,
  `Papers.arxiv_2603_19648.isLRDNoise_gaussianLinear`,
  `Papers.arxiv_2603_19648.IsLRDNoise.smul`: concrete stationary Gaussian LRD noise process at
  `δ = 1 / 2`, `σ = √7` and scaling closure.
* `Papers.arxiv_2603_19648.lemma_LRD_unconditioned_false`,
  `Papers.arxiv_2603_19648.thm_LRD_uniform_quantifier_false`: standard-axiom counterexamples to
  unconditioned Lemma 4 and uniform-quantifier Theorem 3.

## Source correspondence

* `\label{lemma:LRD}` (`main.tex:291-302, 593-690`, `arXiv:2603.19648v1`):
  `avgNoise_sq_le_lrd`, `avgNoise_sq_le_lrd_rpow`, `auxIter_sq_le_lrd`.
* `\label{thm:LRD}` (`main.tex:206-209, 766-785`, `arXiv:2603.19648v1`):
  `sa_lrd_mse_bound`, `sa_lrd_converges`.

## Formalization Notes

* In `\label{lemma:LRD}` (`main.tex:291-302`), the lemma omits the step-size conditions
  `constC7 δ μ L ≤ β` and `constC8 β μ L ≤ K₀` used in its proof (`main.tex:629-680`), and the
  intermediate inequality `2 + 4 k^(1 - δ) / (1 - δ) ≤ 6 k^(1 - δ) / (1 - δ)` (`main.tex:646`)
  fails at `k = 0`; the final bound still holds at `k = 0` since `U_0 = 0`, while the
  unconditioned lemma is false (`lemma_LRD_unconditioned_false`).
* In `\label{thm:LRD}` (`main.tex:206-209`), the literal uniform quantifier order fails because
  `C_8` depends on `β` and `C_9` depends on both `β` and `K_0`
  (`thm_LRD_uniform_quantifier_false`).
-/

public section

namespace Papers.arxiv_2603_19648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

/-! ### Averaged Noise Second-Moment Bound (Lemma 4(a)) -/

section AveragedNoiseLRD

private lemma integrable_sq_of_memLp_two {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_inner_of_memLp_two {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω}
    {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have haesm := hf.aestronglyMeasurable.inner (𝕜 := ℝ) hg.aestronglyMeasurable
  refine ((integrable_sq_of_memLp_two hf).add (integrable_sq_of_memLp_two hg)).mono' haesm
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have hcs := abs_real_inner_le_norm (f ω) (g ω)
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma sum_Ico_one_eq_sum_range (g : ℕ → ℝ) (k : ℕ) :
    ∑ h ∈ Finset.Ico 1 k, g h = ∑ m ∈ Finset.range (k - 1), g (m + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]

private lemma double_sum_symm_eq (w c : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, w i * w j * c (Nat.dist i j) =
      (∑ i ∈ Finset.range k, w i ^ 2) * c 0 +
        2 * ∑ h ∈ Finset.Ico 1 k, c h * ∑ i ∈ Finset.range (k - h), w i * w (i + h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), w i * w j * c (Nat.dist i j) =
          (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, w i * w j * c (Nat.dist i j)) +
            w k ^ 2 * c 0 + 2 * ∑ i ∈ Finset.range k, c (k - i) * (w i * w k) := by
      rw [Finset.sum_range_succ]; simp_rw [Finset.sum_range_succ]; rw [Finset.sum_add_distrib]
      have h1 : ∑ i ∈ Finset.range k, w i * w k * c (Nat.dist i k) =
          ∑ i ∈ Finset.range k, c (k - i) * (w i * w k) := Finset.sum_congr rfl fun i hi ↦ by
        rw [Nat.dist_eq_sub_of_le (Finset.mem_range.mp hi).le]; ring
      have h2 : ∑ j ∈ Finset.range k, w k * w j * c (Nat.dist k j) =
          ∑ i ∈ Finset.range k, c (k - i) * (w i * w k) := Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Finset.mem_range.mp hj).le]; ring
      rw [h1, h2, Nat.dist_self]; ring
    have hrhs_tail :
        ∑ h ∈ Finset.Ico 1 (k + 1), c h * ∑ i ∈ Finset.range (k + 1 - h), w i * w (i + h) =
          (∑ h ∈ Finset.Ico 1 k, c h * ∑ i ∈ Finset.range (k - h), w i * w (i + h)) +
            ∑ i ∈ Finset.range k, c (k - i) * (w i * w k) := by
      rw [sum_Ico_one_eq_sum_range, Nat.add_sub_cancel, sum_Ico_one_eq_sum_range]
      have hterm : ∀ m ∈ Finset.range k,
          c (m + 1) * ∑ i ∈ Finset.range (k + 1 - (m + 1)), w i * w (i + (m + 1)) =
            c (m + 1) * (∑ i ∈ Finset.range (k - (m + 1)), w i * w (i + (m + 1))) +
              c (m + 1) * (w (k - (m + 1)) * w k) := fun m hm ↦ by
        have := Finset.mem_range.mp hm
        rw [show k + 1 - (m + 1) = (k - (m + 1)) + 1 by omega, Finset.sum_range_succ, mul_add,
          show k - (m + 1) + (m + 1) = k by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hprev :
          ∑ m ∈ Finset.range k, c (m + 1) * ∑ i ∈ Finset.range (k - (m + 1)),
              w i * w (i + (m + 1)) =
            ∑ m ∈ Finset.range (k - 1), c (m + 1) * ∑ i ∈ Finset.range (k - (m + 1)),
              w i * w (i + (m + 1)) := by
        cases k with
        | zero => simp
        | succ m => rw [Nat.add_sub_cancel, Finset.sum_range_succ]; simp
      have hrefl : ∑ m ∈ Finset.range k, c (m + 1) * (w (k - (m + 1)) * w k) =
          ∑ i ∈ Finset.range k, c (k - i) * (w i * w k) := by
        rw [← Finset.sum_range_reflect (fun i ↦ c (k - i) * (w i * w k)) k]
        exact Finset.sum_congr rfl fun m hm ↦ by
          have := Finset.mem_range.mp hm
          rw [show k - (k - 1 - m) = m + 1 by omega, show k - 1 - m = k - (m + 1) by omega]
      rw [hprev, hrefl]
    rw [hsplit, ih, Finset.sum_range_succ, hrhs_tail]; ring

private lemma abs_sum_shift_mul_le (w : ℕ → ℝ) (k h : ℕ) :
    |∑ i ∈ Finset.range (k - h), w i * w (i + h)| ≤ ∑ i ∈ Finset.range k, w i ^ 2 := by
  have h1 : ∑ i ∈ Finset.range (k - h), w i ^ 2 ≤ ∑ i ∈ Finset.range k, w i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le k h))
      fun _ _ _ ↦ sq_nonneg _
  have h2 : ∑ i ∈ Finset.range (k - h), w (i + h) ^ 2 ≤ ∑ i ∈ Finset.range k, w i ^ 2 := by
    rcases le_or_gt h k with hk | hk
    · have heq : ∑ i ∈ Finset.range (k - h), w (i + h) ^ 2 = ∑ j ∈ Finset.Ico h k, w j ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
      exact heq ▸ Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ sq_nonneg _
    · rw [Nat.sub_eq_zero_of_le hk.le, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (∑ i ∈ Finset.range (k - h), w i * w (i + h)) ^ 2 ≤
      (∑ i ∈ Finset.range k, w i ^ 2) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k - h)) w (fun i ↦ w (i + h))).trans
      ((mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (sq _).symm)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma prod_sq_le_prod (s : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    ∏ j ∈ s, f j ^ 2 ≤ ∏ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (by nlinarith only [hf a]) ih
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (hf a).1

/-- Lemma 4(a), averaged-stepsize form: under `constC7 δ μ L ≤ β` and
`constC8 β μ L ≤ K₀`, the second moment of `U_k` satisfies
`𝔼[‖U_k‖^2] ≤ (6 ζ^2 σ^2 / (1 - δ)) * k^(1 - δ) * β̃_k` for all `k : ℕ`. -/
theorem avgNoise_sq_le_lrd {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    {β K₀ : ℝ} (hβ : constC7 δ μ L ≤ β) (hK₀ : constC8 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖avgNoise (tildeStepSize β μ L K₀)
        (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ 2 ∂P ≤
      (6 * contractionStep μ L ^ 2 * σ ^ 2 / (1 - δ)) *
        (k : ℝ) ^ (1 - δ) * tildeStepSize β μ L K₀ k := by
  obtain ⟨hσ, hδ₀, hδ₁, hη_mem, -, -, -, hγ_bd⟩ := isLRDNoise_iff.mp hη
  have hζ := contractionStep_pos hF.mu_pos hF.L_pos
  have htb := tildeBeta_bounds_of_constC7 hδ₀ hF.mu_pos hF.mu_le_L hβ
  have hstep := tildeStepSize_le_one_of_constC8 hδ₀ hF.mu_pos hF.mu_le_L hβ hK₀
  have hK₀_pos : 0 < K₀ := lt_trans zero_lt_two hstep.1
  rcases eq_or_ne k 0 with rfl | hk_ne
  · simp [Real.zero_rpow (by linarith : (1 : ℝ) - δ ≠ 0)]
  have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
  let b : ℕ → ℝ := tildeStepSize β μ L K₀
  let w : ℕ → ℝ := fun i ↦ b i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - b j)
  let ζ : ℝ := contractionStep μ L
  have hpt : ∀ ω, ‖avgNoise b (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ 2 =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, (w i * w j * ζ ^ 2) * ⟪η i ω, η j ω⟫_ℝ := by
    intro ω
    have hsum : avgNoise b (tildeNoise μ L (fun j ↦ η j ω)) k =
        ∑ i ∈ Finset.range k, (w i * (-ζ)) • η i ω := by
      rw [avgNoise_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [tildeNoise_apply, smul_smul, w, ζ]
    rw [hsum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hint_ij : ∀ i j, Integrable (fun ω ↦ (w i * w j * ζ ^ 2) * ⟪η i ω, η j ω⟫_ℝ) P :=
    fun i j ↦ (integrable_inner_of_memLp_two (hη_mem i) (hη_mem j)).const_mul _
  have hint_eq :
      ∫ ω, ‖avgNoise b (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ 2 ∂P =
        ζ ^ 2 * ((∑ i ∈ Finset.range k, w i ^ 2) * innerAutocov η P 0 +
          2 * ∑ h ∈ Finset.Ico 1 k, innerAutocov η P h *
            ∑ i ∈ Finset.range (k - h), w i * w (i + h)) := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j,
      ← double_sum_symm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, hη.integral_inner_eq i j]; ring
  have hsum_w_sq : ∑ i ∈ Finset.range k, w i ^ 2 ≤ 2 * b k := by
    have hlam' : 0 < 1 - contractionFactor μ L :=
      sub_pos.mpr (contractionFactor_lt_one hF.mu_pos hF.mu_le_L)
    have hlam'_le : 1 - contractionFactor μ L ≤ 1 := by linarith [contractionFactor_nonneg μ L]
    have htb_ge2 : 2 ≤ tildeBeta β μ L :=
      ((le_div_self (by linarith) hlam' hlam'_le).trans' (by linarith)).trans htb.2
    have htb_pos : 0 < tildeBeta β μ L := lt_of_lt_of_le zero_lt_two htb_ge2
    have hprod_le : ∀ i, w i ^ 2 ≤
        (tildeBeta β μ L ^ 2 / ((i : ℝ) + K₀) ^ (2 : ℝ)) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (tildeBeta β μ L / ((j : ℝ) + K₀)) * 1) := by
      intro i; dsimp only [w, b]
      rw [mul_pow, ← Finset.prod_pow]; simp_rw [tildeStepSize_apply, mul_one]
      rw [div_pow, Real.rpow_two]
      refine mul_le_mul_of_nonneg_left (prod_sq_le_prod _ fun j ↦ ?_) (by positivity)
      have h1 := tildeStepSize_pos htb.1 hF.mu_pos hF.L_pos hK₀_pos j
      have h2 := hstep.2 j
      rw [tildeStepSize_apply] at h1 h2; constructor <;> linarith
    have haux := aux_sum_prod_le' htb_pos hK₀_pos (sq_pos_of_pos htb_pos) one_lt_two
      zero_lt_one (by linarith)
      (fun i ↦ by rw [one_mul, ← tildeStepSize_apply]; exact hstep.2 i) k
    have haux_simp : (2 * tildeBeta β μ L ^ 2 / (1 * tildeBeta β μ L)) /
        ((k : ℝ) + K₀) ^ ((2 : ℝ) - 1) = 2 * b k := by
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
      dsimp only [b]; rw [tildeStepSize_apply]; field_simp [htb_pos.ne']
    exact (Finset.sum_le_sum fun i _ ↦ hprod_le i).trans (haux.trans_eq haux_simp)
  have hW_nn : 0 ≤ ∑ i ∈ Finset.range k, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_abs_le :
      (∑ i ∈ Finset.range k, w i ^ 2) * innerAutocov η P 0 +
          2 * ∑ h ∈ Finset.Ico 1 k,
            innerAutocov η P h * ∑ i ∈ Finset.range (k - h), w i * w (i + h) ≤
        (σ ^ 2 + 2 * σ ^ 2 * ∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ)) *
          ∑ i ∈ Finset.range k, w i ^ 2 := by
    have hg0 : innerAutocov η P 0 ≤ σ ^ 2 := by simpa using (le_abs_self _).trans (hγ_bd 0)
    have h0 : (∑ i ∈ Finset.range k, w i ^ 2) * innerAutocov η P 0 ≤
        σ ^ 2 * ∑ i ∈ Finset.range k, w i ^ 2 :=
      mul_comm _ (innerAutocov η P 0) ▸ mul_le_mul_of_nonneg_right hg0 hW_nn
    have htail :
        ∑ h ∈ Finset.Ico 1 k, innerAutocov η P h * ∑ i ∈ Finset.range (k - h), w i * w (i + h) ≤
          (σ ^ 2 * ∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ)) *
            ∑ i ∈ Finset.range k, w i ^ 2 := by
      rw [Finset.mul_sum (a := σ ^ 2), Finset.sum_mul]
      refine Finset.sum_le_sum fun h _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul (hγ_bd h) (abs_sum_shift_mul_le w k h) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    linarith
  have hk_rpow_ge : 1 ≤ (k : ℝ) ^ (1 - δ) / (1 - δ) := by
    rw [one_le_div (by linarith)]
    have hr :=
      Real.one_le_rpow (by exact_mod_cast hk_ge : (1 : ℝ) ≤ k) (by linarith : (0 : ℝ) ≤ 1 - δ)
    linarith
  have hcoeff_le : σ ^ 2 + 2 * σ ^ 2 * ∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ) ≤
      (3 * σ ^ 2 / (1 - δ)) * (k : ℝ) ^ (1 - δ) := by
    have hsum_bd := mul_le_mul_of_nonneg_left (sum_one_add_rpow_neg_le hδ₀ hδ₁ hk_ge)
      (by positivity : 0 ≤ 2 * σ ^ 2)
    have h1_bd := le_mul_of_one_le_right (sq_nonneg σ) hk_rpow_ge
    linarith [show σ ^ 2 * ((k : ℝ) ^ (1 - δ) / (1 - δ)) +
      2 * σ ^ 2 * ((k : ℝ) ^ (1 - δ) / (1 - δ)) = (3 * σ ^ 2 / (1 - δ)) * (k : ℝ) ^ (1 - δ)
      by ring]
  have hfin := hint_eq.le.trans (mul_le_mul_of_nonneg_left hsum_abs_le (sq_nonneg ζ))
  have hfin2 : ζ ^ 2 * ((σ ^ 2 + 2 * σ ^ 2 * ∑ h ∈ Finset.Ico 1 k, (1 + (h : ℝ)) ^ (-δ)) *
      ∑ i ∈ Finset.range k, w i ^ 2) ≤
      ζ ^ 2 * (((3 * σ ^ 2 / (1 - δ)) * (k : ℝ) ^ (1 - δ)) * (2 * b k)) := by gcongr
  exact (hfin.trans hfin2).trans_eq (by ring)

/-- Lemma 4(a), polynomial-decay form:
`𝔼[‖U_k‖^2] ≤ (6 ζ σ^2 / (1 - δ)) * (β / (k + K₀)^δ)` for all `k : ℕ`. -/
theorem avgNoise_sq_le_lrd_rpow {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] {P : Measure Ω}
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    {β K₀ : ℝ} (hβ : constC7 δ μ L ≤ β) (hK₀ : constC8 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖avgNoise (tildeStepSize β μ L K₀)
        (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ 2 ∂P ≤
      (6 * contractionStep μ L * σ ^ 2 / (1 - δ)) * (β / ((k : ℝ) + K₀) ^ δ) := by
  obtain ⟨hσ, hδ₀, hδ₁, -, -, -, -, -⟩ := isLRDNoise_iff.mp hη
  have hζ := contractionStep_pos hF.mu_pos hF.L_pos
  have htb := tildeBeta_bounds_of_constC7 hδ₀ hF.mu_pos hF.mu_le_L hβ
  have hstep := tildeStepSize_le_one_of_constC8 hδ₀ hF.mu_pos hF.mu_le_L hβ hK₀
  have hkK_pos : 0 < (k : ℝ) + K₀ := by linarith [hstep.1, Nat.cast_nonneg (α := ℝ) k]
  have hrpow_le : (k : ℝ) ^ (1 - δ) ≤ ((k : ℝ) + K₀) ^ (1 - δ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith [hstep.1]) (by linarith)
  have hrpow_div : ((k : ℝ) + K₀) ^ (1 - δ) / ((k : ℝ) + K₀) = 1 / ((k : ℝ) + K₀) ^ δ := by
    have hmul : ((k : ℝ) + K₀) ^ (1 - δ) * ((k : ℝ) + K₀) ^ δ = (k : ℝ) + K₀ := by
      rw [← Real.rpow_add hkK_pos, show (1 - δ) + δ = 1 by ring, Real.rpow_one]
    rw [div_eq_div_iff hkK_pos.ne' (Real.rpow_pos_of_pos hkK_pos δ).ne', one_mul, hmul]
  refine (avgNoise_sq_le_lrd hF hη hβ hK₀ k).trans ?_
  rw [tildeStepSize_apply, tildeBeta_def]
  have hβ_nn := htb.1.le
  calc
    (6 * contractionStep μ L ^ 2 * σ ^ 2 / (1 - δ)) *
        (k : ℝ) ^ (1 - δ) * ((β / contractionStep μ L) / ((k : ℝ) + K₀))
      = (6 * contractionStep μ L * σ ^ 2 / (1 - δ) * β) *
          ((k : ℝ) ^ (1 - δ) / ((k : ℝ) + K₀)) := by field_simp [hζ.ne']
    _ ≤ (6 * contractionStep μ L * σ ^ 2 / (1 - δ) * β) *
          (((k : ℝ) + K₀) ^ (1 - δ) / ((k : ℝ) + K₀)) := by gcongr
    _ = (6 * contractionStep μ L * σ ^ 2 / (1 - δ)) * (β / ((k : ℝ) + K₀) ^ δ) := by
          rw [hrpow_div]; ring

end AveragedNoiseLRD

/-! ### Auxiliary Iterate Bound (Lemma 4(b)) and Theorem 3 -/

section MainLRDTheorem

private lemma unroll_linear_rec {u c d : ℕ → ℝ} (hc : ∀ i, 0 ≤ 1 - c i)
    (hstep : ∀ i, u (i + 1) ≤ (1 - c i) * u i + d i) (k : ℕ) :
    u k ≤ u 0 * ∏ i ∈ Finset.range k, (1 - c i) +
      ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((hstep k).trans (add_le_add (mul_le_mul_of_nonneg_left ih (hc k)) le_rfl)).trans_eq ?_
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one, mul_add, Finset.mul_sum]
    have hprod_sum :
        ∑ i ∈ Finset.range k, (1 - c k) * (d i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - c j)) =
          ∑ i ∈ Finset.range k, d i * ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 - c j) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi; rw [Finset.prod_Ico_succ_top (by omega)]; ring
    rw [hprod_sum]; ring

private lemma auxIter_sq_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {β K₀ : ℝ} (hβ : 0 < β) (hK₀ : 0 < K₀) (hle : ∀ i, tildeStepSize β μ L K₀ i ≤ 1)
    (η : ℕ → H) (x₀ : H) {xStar : H} (hroot : F xStar = 0) (i : ℕ) :
    ‖auxIter F β μ L K₀ η x₀ (i + 1) - xStar‖ ^ 2 ≤
      (1 - ((1 - contractionFactor μ L) / 2) * tildeStepSize β μ L K₀ i) *
        ‖auxIter F β μ L K₀ η x₀ i - xStar‖ ^ 2 +
        (3 / (1 - contractionFactor μ L)) * tildeStepSize β μ L K₀ i *
          ‖avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) i‖ ^ 2 := by
  let lam := contractionFactor μ L; let lam' := 1 - lam; let b := tildeStepSize β μ L K₀ i
  let z := auxIter F β μ L K₀ η x₀ i; let d := auxDelta F β μ L K₀ η x₀ i
  let U := avgNoise (tildeStepSize β μ L K₀) (tildeNoise μ L η) i
  have hlam' : 0 < lam' := sub_pos.mpr (contractionFactor_lt_one hF.mu_pos hF.mu_le_L)
  have hlam'_le : lam' ≤ 1 := by dsimp only [lam']; linarith [contractionFactor_nonneg μ L]
  have hb_pos : 0 < b := tildeStepSize_pos hβ hF.mu_pos hF.L_pos hK₀ i
  have hb_le : b ≤ 1 := hle i
  have hfix := (contractionMap_fixedPoint_iff hF.mu_pos hF.L_pos xStar).mpr hroot
  have hdiff : auxIter F β μ L K₀ η x₀ (i + 1) - xStar = (1 - b) • (z - xStar) +
      b • ((contractionMap F μ L z - contractionMap F μ L xStar) + d) := by
    rw [auxIter_succ F β hF.mu_pos hF.L_pos K₀ η x₀ i, hfix]
    simp only [z, d, b, sub_smul, one_smul, smul_add, smul_sub]; abel
  have hnorm1 : ‖auxIter F β μ L K₀ η x₀ (i + 1) - xStar‖ ≤
      (1 - lam' * b) * ‖z - xStar‖ + b * ‖d‖ := calc
    ‖auxIter F β μ L K₀ η x₀ (i + 1) - xStar‖
      ≤ ‖(1 - b) • (z - xStar)‖ +
          ‖b • ((contractionMap F μ L z - contractionMap F μ L xStar) + d)‖ :=
          hdiff ▸ norm_add_le _ _
    _ = (1 - b) * ‖z - xStar‖ +
          b * ‖(contractionMap F μ L z - contractionMap F μ L xStar) + d‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hb_le),
            Real.norm_of_nonneg hb_pos.le]
    _ ≤ (1 - b) * ‖z - xStar‖ + b * (lam * ‖z - xStar‖ + ‖d‖) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add
            (norm_contractionMap_sub_le hF z xStar) le_rfl)
    _ = (1 - lam' * b) * ‖z - xStar‖ + b * ‖d‖ := by dsimp only [lam']; ring
  have h1l_nn : 0 ≤ 1 - lam' * b := by nlinarith only [hlam', hlam'_le, hb_pos, hb_le]
  have h1l_le : 1 - lam' * b ≤ 1 := by nlinarith only [hlam', hb_pos]
  have hsq : ‖auxIter F β μ L K₀ η x₀ (i + 1) - xStar‖ ^ 2 ≤
      ((1 - lam' * b) * ‖z - xStar‖ + b * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
  have hsq_le := mul_le_mul_of_nonneg_right
    (by nlinarith only [h1l_nn, h1l_le] : (1 - lam' * b) ^ 2 ≤ 1 - lam' * b)
    (sq_nonneg ‖z - xStar‖)
  have hcross : 2 * ((1 - lam' * b) * ‖z - xStar‖) * (b * ‖d‖) ≤ b * (2 * ‖z - xStar‖ * ‖d‖) := by
    have hnn : 0 ≤ b * (2 * ‖z - xStar‖ * ‖d‖) := by positivity
    nlinarith only [h1l_le, hnn]
  have hamgm : 2 * ‖z - xStar‖ * ‖d‖ ≤ (lam' / 2) * ‖z - xStar‖ ^ 2 + (2 / lam') * ‖d‖ ^ 2 := by
    have hdiv : (lam' / 2) * ‖z - xStar‖ ^ 2 + (2 / lam') * ‖d‖ ^ 2 - 2 * ‖z - xStar‖ * ‖d‖ =
        (lam' * ‖z - xStar‖ - 2 * ‖d‖) ^ 2 / (2 * lam') := by field_simp [hlam'.ne']; ring
    linarith [show 0 ≤ (lam' * ‖z - xStar‖ - 2 * ‖d‖) ^ 2 / (2 * lam') by positivity]
  have hbi_sq : b ^ 2 ≤ (1 / lam') * b := by
    have h1 := hb_le.trans ((one_le_div hlam').mpr hlam'_le); nlinarith only [hb_pos, h1]
  have hcoeff_d : b ^ 2 + (2 / lam') * b ≤ (3 / lam') * b := by
    linarith [hbi_sq, show (1 / lam') * b + (2 / lam') * b = (3 / lam') * b by ring]
  have hd_bd : (b ^ 2 + (2 / lam') * b) * ‖d‖ ^ 2 ≤ (3 / lam') * b * ‖U‖ ^ 2 :=
    mul_le_mul hcoeff_d (pow_le_pow_left₀ (norm_nonneg d) (norm_auxDelta_le hF β K₀ η x₀ i) 2)
      (sq_nonneg _) (by positivity)
  have hamgm_b := mul_le_mul_of_nonneg_left hamgm hb_pos.le
  have hexp : ((1 - lam' * b) * ‖z - xStar‖ + b * ‖d‖) ^ 2 =
      (1 - lam' * b) ^ 2 * ‖z - xStar‖ ^ 2 + b ^ 2 * ‖d‖ ^ 2 +
        2 * ((1 - lam' * b) * ‖z - xStar‖) * (b * ‖d‖) := by ring
  linarith [show b * ((lam' / 2) * ‖z - xStar‖ ^ 2 + (2 / lam') * ‖d‖ ^ 2) =
    (lam' / 2) * b * ‖z - xStar‖ ^ 2 + ((2 / lam') * b) * ‖d‖ ^ 2 by ring]

/-- Lemma 4(b): finite-time second-moment bound on the auxiliary iterates
`z_k = x_k - U_k`. -/
theorem auxIter_sq_le_lrd {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    {β K₀ : ℝ} (hβ : constC7 δ μ L ≤ β) (hK₀ : constC8 β μ L ≤ K₀)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) (k : ℕ) :
    ∫ ω, ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      ‖x₀ - xStar‖ ^ 2 * (K₀ / ((k : ℝ) + K₀)) +
        72 * contractionStep μ L * σ ^ 2 /
          ((1 - contractionFactor μ L) ^ 2 * (1 - δ)) * (β / ((k : ℝ) + K₀) ^ δ) := by
  obtain ⟨hσ, hδ₀, hδ₁, hη_mem, -, -, -, -⟩ := isLRDNoise_iff.mp hη
  have hζ := contractionStep_pos hF.mu_pos hF.L_pos
  have htb := tildeBeta_bounds_of_constC7 hδ₀ hF.mu_pos hF.mu_le_L hβ
  have hstep := tildeStepSize_le_one_of_constC8 hδ₀ hF.mu_pos hF.mu_le_L hβ hK₀
  have hK₀_pos : 0 < K₀ := lt_trans zero_lt_two hstep.1
  let lam' : ℝ := 1 - contractionFactor μ L
  have hlam' : 0 < lam' := sub_pos.mpr (contractionFactor_lt_one hF.mu_pos hF.mu_le_L)
  have hlam'_le : lam' ≤ 1 := by dsimp only [lam']; linarith [contractionFactor_nonneg μ L]
  let b : ℕ → ℝ := tildeStepSize β μ L K₀
  have hb_pos : ∀ i, 0 < b i := fun i ↦ tildeStepSize_pos htb.1 hF.mu_pos hF.L_pos hK₀_pos i
  let Ez : ℕ → ℝ := fun i ↦ ∫ ω, ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ i - xStar‖ ^ 2 ∂P
  have hrec : ∀ i, Ez (i + 1) ≤ (1 - (lam' / 2) * b i) * Ez i +
      (18 * contractionStep μ L ^ 2 * σ ^ 2 / (lam' * (1 - δ))) *
        ((i : ℝ) ^ (1 - δ) * b i ^ 2) := by
    intro i
    have hint_z : ∀ m, Integrable (fun ω ↦
        ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ m - xStar‖ ^ 2) P :=
      fun m ↦ integrable_sq_of_memLp_two (memLp_two_auxIter_sub hF β K₀ hη_mem x₀ hroot m)
    have hint_U := integrable_sq_of_memLp_two (memLp_two_avgNoise b μ L hη_mem i)
    have hsum_int : Integrable (fun ω ↦
        (1 - (lam' / 2) * b i) * ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ i - xStar‖ ^ 2 +
          (3 / lam') * b i * ‖avgNoise b (tildeNoise μ L (fun j ↦ η j ω)) i‖ ^ 2) P :=
      ((hint_z i).const_mul _).add (hint_U.const_mul _)
    have hmono := integral_mono (hint_z (i + 1)) hsum_int
      fun ω ↦ auxIter_sq_step hF htb.1 hK₀_pos hstep.2 (fun j ↦ η j ω) x₀ hroot i
    rw [integral_add ((hint_z i).const_mul _) (hint_U.const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    have hEU := mul_le_mul_of_nonneg_left (avgNoise_sq_le_lrd hF hη hβ hK₀ i)
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlam'.le) (hb_pos i).le)
    dsimp only [b] at hmono hEU ⊢
    have hcoeff : (3 / lam') * tildeStepSize β μ L K₀ i *
        ((6 * contractionStep μ L ^ 2 * σ ^ 2 / (1 - δ)) *
          (i : ℝ) ^ (1 - δ) * tildeStepSize β μ L K₀ i) =
        (18 * contractionStep μ L ^ 2 * σ ^ 2 / (lam' * (1 - δ))) *
          ((i : ℝ) ^ (1 - δ) * tildeStepSize β μ L K₀ i ^ 2) := by
      field_simp [hlam'.ne', (by linarith : (1 : ℝ) - δ ≠ 0)]; ring
    linarith
  have hc_nn : ∀ i, 0 ≤ 1 - (lam' / 2) * b i :=
    fun i ↦ by nlinarith only [hb_pos i, hstep.2 i, hlam', hlam'_le]
  have hprod_le : ∏ i ∈ Finset.range k, (1 - (lam' / 2) * b i) ≤ K₀ / ((k : ℝ) + K₀) := by
    have haphi : 1 / (lam' / 2) < tildeBeta β μ L := by
      have h1 : 1 / (lam' / 2) = 2 / lam' := by rw [one_div_div]
      exact h1 ▸ (div_lt_div_of_pos_right (by linarith) hlam').trans_le htb.2
    simp_rw [b, tildeStepSize_apply]
    exact aux_prod_le (half_pos hlam') hK₀_pos haphi (fun i ↦ by
      rw [← tildeStepSize_apply]; nlinarith only [hb_pos i, hstep.2 i, hlam', hlam'_le]) k
  have htb_pos : 0 < tildeBeta β μ L := (by positivity : 0 < (2 + 4 * δ) / lam').trans_le htb.2
  have hterm_le : ∀ i : ℕ, (i : ℝ) ^ (1 - δ) * b i ^ 2 ≤
      tildeBeta β μ L ^ 2 / ((i : ℝ) + K₀) ^ (1 + δ) := by
    intro i; have hiK_pos : 0 < (i : ℝ) + K₀ := by positivity
    have hpow_i : (i : ℝ) ^ (1 - δ) ≤ ((i : ℝ) + K₀) ^ (1 - δ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg i) (by linarith) (by linarith)
    have hmul : ((i : ℝ) + K₀) ^ (1 - δ) * b i ^ 2 =
        tildeBeta β μ L ^ 2 / ((i : ℝ) + K₀) ^ (1 + δ) := by
      dsimp only [b]; rw [tildeStepSize_apply, div_pow, ← Real.rpow_two ((i : ℝ) + K₀)]
      have hexp : ((i : ℝ) + K₀) ^ (1 - δ) * ((i : ℝ) + K₀) ^ (1 + δ) =
          ((i : ℝ) + K₀) ^ (2 : ℝ) := by rw [← Real.rpow_add hiK_pos]; congr 1; ring
      rw [mul_div_assoc', div_eq_div_iff (Real.rpow_pos_of_pos hiK_pos 2).ne'
        (Real.rpow_pos_of_pos hiK_pos (1 + δ)).ne', mul_right_comm, hexp, mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow_i (sq_nonneg _)).trans_eq hmul
  have hsum_le :
      ∑ i ∈ Finset.range k, ((18 * contractionStep μ L ^ 2 * σ ^ 2 / (lam' * (1 - δ))) *
            ((i : ℝ) ^ (1 - δ) * b i ^ 2)) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' / 2) * b j) ≤
        72 * contractionStep μ L * σ ^ 2 / (lam' ^ 2 * (1 - δ)) *
          (β / ((k : ℝ) + K₀) ^ δ) := by
    have hpull :
        ∑ i ∈ Finset.range k, ((18 * contractionStep μ L ^ 2 * σ ^ 2 / (lam' * (1 - δ))) *
              ((i : ℝ) ^ (1 - δ) * b i ^ 2)) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' / 2) * b j) =
          (18 * contractionStep μ L ^ 2 * σ ^ 2 / (lam' * (1 - δ))) *
            ∑ i ∈ Finset.range k, ((i : ℝ) ^ (1 - δ) * b i ^ 2) *
              ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' / 2) * b j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_mono :
        ∑ i ∈ Finset.range k, ((i : ℝ) ^ (1 - δ) * b i ^ 2) *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' / 2) * b j) ≤
          ∑ i ∈ Finset.range k, (tildeBeta β μ L ^ 2 / ((i : ℝ) + K₀) ^ (1 + δ)) *
            ∏ j ∈ Finset.Ico (i + 1) k,
              (1 - (tildeBeta β μ L / ((j : ℝ) + K₀)) * (lam' / 2)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hprod_eq : ∏ j ∈ Finset.Ico (i + 1) k, (1 - (lam' / 2) * b j) =
          ∏ j ∈ Finset.Ico (i + 1) k,
            (1 - (tildeBeta β μ L / ((j : ℝ) + K₀)) * (lam' / 2)) :=
        Finset.prod_congr rfl fun j _ ↦ by dsimp only [b]; rw [tildeStepSize_apply, mul_comm]
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_right (hterm_le i) (Finset.prod_nonneg fun j _ ↦ hc_nn j)
    have hcond : 2 * ((1 + δ) - 1) / (lam' / 2) ≤ tildeBeta β μ L := by
      have h1 : 2 * ((1 + δ) - 1) / (lam' / 2) = 4 * δ / lam' := by field_simp [hlam'.ne']; ring
      exact h1 ▸ (div_le_div_of_nonneg_right (by linarith) hlam'.le).trans htb.2
    have haux := aux_sum_prod_le' htb_pos hK₀_pos (sq_pos_of_pos htb_pos) (by linarith)
      (half_pos hlam') hcond (fun i ↦ by
        rw [← tildeStepSize_apply]; nlinarith only [hb_pos i, hstep.2 i, hlam', hlam'_le]) k
    have hmul := hpull.symm ▸ mul_le_mul_of_nonneg_left (hsum_mono.trans haux)
      (by positivity : 0 ≤ 18 * contractionStep μ L ^ 2 * σ ^ 2 / (lam' * (1 - δ)))
    refine hmul.trans_eq ?_
    rw [show (1 + δ) - 1 = δ by ring, tildeBeta_def]
    have hkK_pow_ne : ((k : ℝ) + K₀) ^ δ ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity : 0 < (k : ℝ) + K₀) δ).ne'
    field_simp [hζ.ne', hlam'.ne', htb.1.ne', (by linarith : (1 : ℝ) - δ ≠ 0), hkK_pow_ne]
    ring
  have h0_mul : Ez 0 * ∏ i ∈ Finset.range k, (1 - (lam' / 2) * b i) ≤
      ‖x₀ - xStar‖ ^ 2 * (K₀ / ((k : ℝ) + K₀)) := by
    simpa [Ez] using mul_le_mul_of_nonneg_left hprod_le (sq_nonneg ‖x₀ - xStar‖)
  exact (unroll_linear_rec hc_nn hrec k).trans (add_le_add h0_mul hsum_le)

/-- Theorem 3: explicit finite-time mean square error bound
`𝔼[‖x_k - xStar‖^2] ≤ constC9 / (k + K₀)^δ` for all `k : ℕ`. -/
theorem sa_lrd_mse_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    {β K₀ : ℝ} (hβ : constC7 δ μ L ≤ β) (hK₀ : constC8 β μ L ≤ K₀)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) (k : ℕ) :
    ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      constC9 x₀ xStar δ β K₀ μ L σ / ((k : ℝ) + K₀) ^ δ := by
  obtain ⟨hσ, hδ₀, hδ₁, hη_mem, -, -, -, -⟩ := isLRDNoise_iff.mp hη
  have hint2 {f : Ω → H} (hf : MemLp f 2 P) : Integrable (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two] using integrable_sq_of_memLp_two hf
  have hsplit := integral_norm_saIter_sub_rpow_le F β μ L K₀ η x₀ xStar k one_le_two le_rfl
    (hint2 (memLp_two_saIter_sub hF β K₀ hη_mem x₀ hroot k))
    (hint2 (memLp_two_auxIter_sub hF β K₀ hη_mem x₀ hroot k))
    (hint2 (memLp_two_avgNoise (tildeStepSize β μ L K₀) μ L hη_mem k))
  simp only [Real.rpow_two] at hsplit
  have htb := tildeBeta_bounds_of_constC7 hδ₀ hF.mu_pos hF.mu_le_L hβ
  have hstep := tildeStepSize_le_one_of_constC8 hδ₀ hF.mu_pos hF.mu_le_L hβ hK₀
  have hβ_pos := htb.1; have hK₀_gt2 := hstep.1
  have hlam' : 0 < 1 - contractionFactor μ L :=
    sub_pos.mpr (contractionFactor_lt_one hF.mu_pos hF.mu_le_L)
  have hlam'_le : 1 - contractionFactor μ L ≤ 1 := by linarith [contractionFactor_nonneg μ L]
  have hrpow_le : ((k : ℝ) + K₀) ^ δ ≤ (k : ℝ) + K₀ :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      hδ₁.le).trans_eq (Real.rpow_one _)
  have hinit_le : 2 * (‖x₀ - xStar‖ ^ 2 * (K₀ / ((k : ℝ) + K₀))) ≤
      2 * K₀ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + K₀) ^ δ := by
    have hdiv_le := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) δ) hrpow_le
    have hm := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 * K₀ * ‖x₀ - xStar‖ ^ 2)
    linarith [show 2 * (‖x₀ - xStar‖ ^ 2 * (K₀ / ((k : ℝ) + K₀))) =
      2 * K₀ * ‖x₀ - xStar‖ ^ 2 * (1 / ((k : ℝ) + K₀)) by ring,
      show 2 * K₀ * ‖x₀ - xStar‖ ^ 2 * (1 / ((k : ℝ) + K₀) ^ δ) =
        2 * K₀ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + K₀) ^ δ by ring]
  have hlam'_sq_le : (1 - contractionFactor μ L) ^ 2 ≤ 1 := by nlinarith only [hlam', hlam'_le]
  have h12_le : 12 * contractionStep μ L * σ ^ 2 / (1 - δ) * (β / ((k : ℝ) + K₀) ^ δ) ≤
      12 * contractionStep μ L * σ ^ 2 / ((1 - contractionFactor μ L) ^ 2 * (1 - δ)) *
        (β / ((k : ℝ) + K₀) ^ δ) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have hnn : 0 ≤ 12 * contractionStep μ L * σ ^ 2 * (1 - δ) := by
      have := contractionStep_pos hF.mu_pos hF.L_pos; positivity
    nlinarith only [hnn, hlam'_sq_le]
  have h2z : 2 * ∫ ω, ‖auxIter F β μ L K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      2 * K₀ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + K₀) ^ δ +
        144 * contractionStep μ L * σ ^ 2 / ((1 - contractionFactor μ L) ^ 2 * (1 - δ)) *
          (β / ((k : ℝ) + K₀) ^ δ) := by
    have h0 := mul_le_mul_of_nonneg_left (auxIter_sq_le_lrd hF hη hβ hK₀ x₀ hroot k) zero_le_two
    rw [mul_add] at h0; exact h0.trans (add_le_add hinit_le (le_of_eq (by ring)))
  have h2U : 2 * ∫ ω, ‖avgNoise (tildeStepSize β μ L K₀)
        (tildeNoise μ L (fun j ↦ η j ω)) k‖ ^ 2 ∂P ≤
      12 * contractionStep μ L * σ ^ 2 / ((1 - contractionFactor μ L) ^ 2 * (1 - δ)) *
        (β / ((k : ℝ) + K₀) ^ δ) :=
    (mul_le_mul_of_nonneg_left (avgNoise_sq_le_lrd_rpow hF hη hβ hK₀ k) zero_le_two).trans
      ((le_of_eq (by ring)).trans h12_le)
  refine hsplit.trans ((add_le_add h2z h2U).trans_eq ?_)
  rw [constC9_def, ← contractionStep_def]; ring

/-- Theorem 3, sequential quantifier form matching Appendix B (`C_7` depends
on `δ, μ, L`; `C_8` depends on `β, μ, L`; `C_9` depends on `x₀, xStar, δ, β, K₀, μ, L, σ`). -/
theorem sa_lrd_converges {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {μ L : ℝ} (hF : IsStronglyMonotoneLipschitz F μ L)
    {η : ℕ → Ω → H} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    (x₀ : H) {xStar : H} (hroot : F xStar = 0) :
    ∃ C7 : ℝ, ∀ β : ℝ, C7 < β →
      ∃ C8 : ℝ, ∀ K₀ : ℝ, C8 ≤ K₀ →
        ∃ C9 : ℝ, ∀ k : ℕ,
          ∫ ω, ‖saIter F β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
            C9 / ((k : ℝ) + K₀) ^ δ :=
  ⟨constC7 δ μ L, fun β hβ ↦ ⟨constC8 β μ L, fun K₀ hK₀ ↦
    ⟨constC9 x₀ xStar δ β K₀ μ L σ, fun k ↦ sa_lrd_mse_bound hF hη hβ.le hK₀ x₀ hroot k⟩⟩⟩

end MainLRDTheorem

/-! ### Gaussian LRD Noise Witness and Disproofs -/

section GaussianLRDWitness

/-- Stationary causal Gaussian LRD noise built from `longMemoryFilter` (`a_j = (j + 1)^(-3/4)`)
on `stdGaussianSeqMeasure`. -/
noncomputable def gaussianLRDNoise : ℕ → (ℤ → ℝ) → ℝ :=
  fun (k : ℕ) (ω : ℤ → ℝ) ↦ ProbabilityTheory.gaussianLinearProcess
    ProbabilityTheory.longMemoryFilter (k : ℤ) ω

/-- Definitional equality for `gaussianLRDNoise`. -/
theorem gaussianLRDNoise_def :
    gaussianLRDNoise = fun (k : ℕ) (ω : ℤ → ℝ) ↦ ProbabilityTheory.gaussianLinearProcess
      ProbabilityTheory.longMemoryFilter (k : ℤ) ω := by rfl

/-- Pointwise evaluation of `gaussianLRDNoise`. -/
@[simp, grind =]
theorem gaussianLRDNoise_apply (k : ℕ) (ω : ℤ → ℝ) :
    gaussianLRDNoise k ω = ProbabilityTheory.gaussianLinearProcess
      ProbabilityTheory.longMemoryFilter (k : ℤ) ω := by rfl

private lemma summable_longMemoryFilter_mul (h : ℕ) :
    Summable (fun j : ℕ ↦ longMemoryFilter j * longMemoryFilter (j + h)) := by
  have ha := summable_sq_longMemoryFilter
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦ (longMemoryFilter j) ^ 2 +
      (longMemoryFilter (j + h)) ^ 2) (ha.add ((summable_nat_add_iff h).mpr ha)) fun j ↦ ?_
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|longMemoryFilter j| - |longMemoryFilter (j + h)|),
    sq_abs (longMemoryFilter j), sq_abs (longMemoryFilter (j + h)),
    abs_mul (longMemoryFilter j) (longMemoryFilter (j + h))]

private lemma integral_inner_gaussianLRDNoise {i j : ℕ} (hij : i ≤ j) :
    ∫ ω, ⟪gaussianLRDNoise i ω, gaussianLRDNoise j ω⟫_ℝ ∂stdGaussianSeqMeasure =
      ∑' n : ℕ, longMemoryFilter n * longMemoryFilter (n + (j - i)) := by
  have ha := summable_sq_longMemoryFilter
  have hcov := covariance_gaussianLinearProcess_eq_of_le ha (s := (i : ℤ)) (t := (j : ℤ))
    (by exact_mod_cast hij)
  have hcov_eq :
      cov[gaussianLinearProcess longMemoryFilter (i : ℤ),
          gaussianLinearProcess longMemoryFilter (j : ℤ); stdGaussianSeqMeasure] =
        ∫ ω, ⟪gaussianLRDNoise i ω, gaussianLRDNoise j ω⟫_ℝ ∂stdGaussianSeqMeasure := by
    rw [covariance_eq_sub (memLp_two_gaussianLinearProcess ha (i : ℤ))
      (memLp_two_gaussianLinearProcess ha (j : ℤ)),
      integral_gaussianLinearProcess_eq_zero ha (i : ℤ), zero_mul, sub_zero]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [gaussianLRDNoise_apply, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  rw [← hcov_eq, hcov, show ((j : ℤ) - (i : ℤ)).toNat = j - i by omega]

/-- Exact inner-product autocovariance formula for `gaussianLRDNoise`. -/
theorem innerAutocov_gaussianLRDNoise_eq (h : ℕ) :
    innerAutocov gaussianLRDNoise stdGaussianSeqMeasure h =
      ∑' j : ℕ, longMemoryFilter j * longMemoryFilter (j + h) := by
  simpa [innerAutocov_apply] using integral_inner_gaussianLRDNoise (Nat.zero_le h)

/-- Variance lower bound `1 ≤ γ(0)` for `gaussianLRDNoise` (from `a_0^2 = 1`). -/
theorem one_le_innerAutocov_gaussianLRDNoise_zero :
    1 ≤ innerAutocov gaussianLRDNoise stdGaussianSeqMeasure 0 := by
  rw [innerAutocov_gaussianLRDNoise_eq 0]
  have h0 : longMemoryFilter 0 * longMemoryFilter (0 + 0) = 1 := by simp [longMemoryFilter_def]
  rw [← h0]
  exact (summable_longMemoryFilter_mul 0).le_tsum 0
    fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)

private lemma rpow_neg_three_fourths_le_tele (j : ℕ) :
    ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ)) ≤
      4 * (((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - (j : ℝ) ^ (1 / 4 : ℝ)) := by
  let u : ℝ := (j : ℝ) ^ (1 / 4 : ℝ); let v : ℝ := ((j : ℝ) + 1) ^ (1 / 4 : ℝ)
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg j) _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos (by positivity) _
  have hu_le_v : u ≤ v := Real.rpow_le_rpow (Nat.cast_nonneg j) (by linarith) (by norm_num)
  have hu4 : u ^ 4 = (j : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j)]; norm_num
  have hv4 : v ^ 4 = (j : ℝ) + 1 := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hv3 : ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ)) = (v ^ 3)⁻¹ := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity)]
    norm_num
  have hdiff : (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = 1 := by
    rw [show (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) = v ^ 4 - u ^ 4 by ring, hv4, hu4]
    ring
  have hu2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu_nn hu_le_v 2
  have hu3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu_nn hu_le_v 3
  have hv2u : v ^ 2 * u ≤ v ^ 3 :=
    (mul_le_mul_of_nonneg_left hu_le_v (sq_nonneg v)).trans_eq (by ring)
  have hvu2 : v * u ^ 2 ≤ v ^ 3 := (mul_le_mul_of_nonneg_left hu2 hv_pos.le).trans_eq (by ring)
  have h1_le : 1 ≤ (v - u) * (4 * v ^ 3) := hdiff ▸ mul_le_mul_of_nonneg_left
    (by linarith : v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 ≤ 4 * v ^ 3) (sub_nonneg.mpr hu_le_v)
  rw [hv3, inv_eq_one_div, div_le_iff₀ (pow_pos hv_pos 3)]
  push_cast; dsimp only [u, v] at h1_le; linarith

private lemma rpow_neg_three_halves_le_tele {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
      2 * ((j : ℝ) ^ (-(1 / 2 : ℝ)) - ((j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let p : ℝ := (j : ℝ) ^ (1 / 2 : ℝ); let q : ℝ := ((j : ℝ) + 1) ^ (1 / 2 : ℝ)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hj_pos _
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hp_lt_q : p < q := Real.rpow_lt_rpow hj_pos.le (by linarith) (by norm_num)
  have hp2 : p ^ 2 = (j : ℝ) := by
    dsimp only [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]; norm_num
  have hq2 : q ^ 2 = (j : ℝ) + 1 := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hq3 : ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = (q ^ 3)⁻¹ := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by positivity)]
    norm_num
  have hp_le : p ≤ 2 * q ^ 2 * (q - p) := by
    have hmul : p * (q + p) ≤ (2 * q ^ 2 * (q - p)) * (q + p) := by
      have : (2 * q ^ 2 * (q - p)) * (q + p) = 2 * q ^ 2 := by
        rw [show (2 * q ^ 2 * (q - p)) * (q + p) = 2 * q ^ 2 * (q ^ 2 - p ^ 2) by ring, hq2, hp2]
        ring
      rw [this]; nlinarith only [hp_lt_q, hp_pos, hq_pos]
    exact le_of_mul_le_mul_right hmul (add_pos hq_pos hp_pos)
  rw [hq3, Real.rpow_neg hj_pos.le (1 / 2), Nat.cast_add, Nat.cast_one,
    Real.rpow_neg (by positivity) (1 / 2)]
  change (q ^ 3)⁻¹ ≤ 2 * (p⁻¹ - q⁻¹)
  rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hp_pos.ne' hq_pos.ne',
    mul_div_assoc', div_le_div_iff₀ (pow_pos hq_pos 3) (mul_pos hp_pos hq_pos)]
  have h1 := mul_le_mul_of_nonneg_left hp_le hq_pos.le
  linarith [show q * p = 1 * (p * q) by ring,
    show q * (2 * q ^ 2 * (q - p)) = 2 * (1 * q - p * 1) * q ^ 3 by ring]

private lemma tsum_shift_sq_longMemoryFilter_le {h : ℕ} (hh : 1 ≤ h) :
    ∑' m : ℕ, (longMemoryFilter (m + h)) ^ 2 ≤ 2 * (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hsumm := (summable_nat_add_iff h).mpr summable_sq_longMemoryFilter
  have hpart : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (longMemoryFilter (m + h)) ^ 2 ≤ 2 * (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro N
    have hterm : ∀ m ∈ Finset.range N, (longMemoryFilter (m + h)) ^ 2 ≤
        2 * (((m + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
          (((m + h + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) := fun m _ ↦ by
      have hsq : (longMemoryFilter (m + h)) ^ 2 = (((m + h : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [longMemoryFilter_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; congr 1; norm_num
      exact hsq.trans_le (rpow_neg_three_halves_le_tele (by omega))
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have heq : ∀ m : ℕ, ((m + h + 1 : ℕ) : ℝ) = ((m + 1 + h : ℕ) : ℝ) :=
      fun m ↦ by congr 1; omega
    simp_rw [heq] at hsum
    have htele := Finset.sum_range_sub' (fun n : ℕ ↦ ((n + h : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) N
    simp only [zero_add] at htele; rw [htele] at hsum
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ ((N + h : ℕ) : ℝ)) (-(1 / 2 : ℝ))]
  exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (eventually_atTop.mpr ⟨0, fun N _ ↦ hpart N⟩)

/-- Autocovariance decay bound `|γ(h)| ≤ 7 * (1 + h)^(-1/2)` for `gaussianLRDNoise`. -/
theorem abs_innerAutocov_gaussianLRDNoise_le (h : ℕ) :
    |innerAutocov gaussianLRDNoise stdGaussianSeqMeasure h| ≤
      7 * (1 + (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  rw [innerAutocov_gaussianLRDNoise_eq h]
  have ha_nn : ∀ j, 0 ≤ longMemoryFilter j := fun j ↦ Real.rpow_nonneg (by positivity) _
  have hsumm := summable_longMemoryFilter_mul h
  rw [abs_of_nonneg (tsum_nonneg fun j ↦ mul_nonneg (ha_nn j) (ha_nn (j + h)))]
  rcases eq_or_ne h 0 with rfl | hh_ne
  · rw [hsumm.tsum_eq_zero_add]
    have h0 : longMemoryFilter 0 * longMemoryFilter 0 = 1 := by simp [longMemoryFilter_def]
    have htail : ∑' m : ℕ, longMemoryFilter (m + 1) * longMemoryFilter (m + 1) ≤ 2 := by
      have hsq : (fun m : ℕ ↦ longMemoryFilter (m + 1) * longMemoryFilter (m + 1)) =
          fun m ↦ (longMemoryFilter (m + 1)) ^ 2 := funext fun m ↦ by ring
      exact hsq ▸ by simpa using tsum_shift_sq_longMemoryFilter_le (h := 1) le_rfl
    simpa [add_zero, h0] using (add_le_add h0.le htail).trans (by norm_num : (1 : ℝ) + 2 ≤ 7)
  have hh_ge : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh_ne
  rw [← hsumm.sum_add_tsum_nat_add h]
  have hhead : ∑ j ∈ Finset.range h, longMemoryFilter j * longMemoryFilter (j + h) ≤
      4 * (1 + (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hfactor : ∀ j ∈ Finset.range h,
        longMemoryFilter j * longMemoryFilter (j + h) ≤
          ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ)) * (1 + (h : ℝ)) ^ (-(3 / 4 : ℝ)) := fun j _ ↦ by
      rw [longMemoryFilter_def, longMemoryFilter_def]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num))
        (Real.rpow_nonneg (by positivity) _)
    have h1 := (Finset.sum_le_sum hfactor).trans_eq (Finset.sum_mul _ _ _).symm
    have htele : ∑ j ∈ Finset.range h, ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ)) ≤
        4 * (h : ℝ) ^ (1 / 4 : ℝ) := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range h) ↦
        rpow_neg_three_fourths_le_tele j
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) h] at hsum
      simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using hsum
    have hh_pow : (h : ℝ) ^ (1 / 4 : ℝ) ≤ (1 + (h : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg h) (by linarith) (by norm_num)
    have hcombine : (1 + (h : ℝ)) ^ (1 / 4 : ℝ) * (1 + (h : ℝ)) ^ (-(3 / 4 : ℝ)) =
        (1 + (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    have h2 : (∑ j ∈ Finset.range h, ((j : ℝ) + 1) ^ (-(3 / 4 : ℝ))) *
        (1 + (h : ℝ)) ^ (-(3 / 4 : ℝ)) ≤
        (4 * (1 + (h : ℝ)) ^ (1 / 4 : ℝ)) * (1 + (h : ℝ)) ^ (-(3 / 4 : ℝ)) := by
      gcongr; linarith
    exact (h1.trans h2).trans_eq (by rw [mul_assoc, hcombine])
  have htail : ∑' m : ℕ, longMemoryFilter (m + h) * longMemoryFilter (m + h + h) ≤
      3 * (1 + (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hle_sq : ∑' m : ℕ, longMemoryFilter (m + h) * longMemoryFilter (m + h + h) ≤
        ∑' m : ℕ, (longMemoryFilter (m + h)) ^ 2 := by
      refine ((summable_nat_add_iff h).mpr hsumm).tsum_le_tsum (fun m ↦ ?_)
        ((summable_nat_add_iff h).mpr summable_sq_longMemoryFilter)
      rw [sq]; refine mul_le_mul_of_nonneg_left ?_ (ha_nn _)
      rw [longMemoryFilter_def, longMemoryFilter_def]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_ge
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge
    have hrpow_cmp := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : 1 + (h : ℝ) ≤ 2 * (h : ℝ)) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) hh_pos.le] at hrpow_cmp
    have h2_mul : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos]; norm_num
    have hh_le_sqrt2 : (h : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hrpow_cmp (Real.rpow_pos_of_pos two_pos (1 / 2 : ℝ)).le
      rwa [← mul_assoc, h2_mul, one_mul] at hm
    have hsqrt2_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have h2sqrt2_le : 2 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
      nlinarith only [hsqrt2_sq, (Real.rpow_pos_of_pos two_pos (1 / 2 : ℝ)).le]
    exact ((hle_sq.trans (tsum_shift_sq_longMemoryFilter_le hh_ge)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh_le_sqrt2 two_pos.le)).trans
      (mul_le_mul_of_nonneg_right h2sqrt2_le (Real.rpow_nonneg (by positivity) _))
  linarith

/-- Non-summability of `|innerAutocov gaussianLRDNoise stdGaussianSeqMeasure ·|`. -/
theorem not_summable_abs_innerAutocov_gaussianLRDNoise :
    ¬ Summable (fun h ↦ |innerAutocov gaussianLRDNoise stdGaussianSeqMeasure h|) := by
  intro hsum
  have hlower : ∀ h : ℕ, (6 : ℝ) ^ (-(3 / 4 : ℝ)) * ((h : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤
      |innerAutocov gaussianLRDNoise stdGaussianSeqMeasure h| := by
    intro h; rcases eq_or_ne h 0 with rfl | hh_ne
    · simp
    have hh_ge : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh_ne
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_ge
    rw [innerAutocov_gaussianLRDNoise_eq h]
    have hterm : ∀ j ∈ Finset.Ico h (2 * h),
        (6 : ℝ) ^ (-(3 / 4 : ℝ)) * (h : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          longMemoryFilter j * longMemoryFilter (j + h) := fun j hj ↦ by
      have hj1 : (j : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2
      have hjh1 : ((j + h : ℕ) : ℝ) + 1 ≤ 3 * (h : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Ico.mp hj).2; omega : j + h + 1 ≤ 3 * h)
      have hrpow_le := Real.rpow_le_rpow_of_nonpos (by positivity)
        ((mul_le_mul hj1 hjh1 (by positivity) (by positivity)).trans_eq (by ring) :
          ((j : ℝ) + 1) * (((j + h : ℕ) : ℝ) + 1) ≤ 6 * (h : ℝ) ^ 2)
        (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      have hlhs : (6 * (h : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) =
          (6 : ℝ) ^ (-(3 / 4 : ℝ)) * (h : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (h : ℝ) 2,
          ← Real.rpow_mul hh_pos.le]; congr 2; norm_num
      have hrhs : (((j : ℝ) + 1) * (((j + h : ℕ) : ℝ) + 1)) ^ (-(3 / 4 : ℝ)) =
          longMemoryFilter j * longMemoryFilter (j + h) := by
        rw [Real.mul_rpow (by positivity) (by positivity), longMemoryFilter_def,
          longMemoryFilter_def]
      rwa [hlhs, hrhs] at hrpow_le
    have hsum_ico :
        (6 : ℝ) ^ (-(3 / 4 : ℝ)) * (h : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ∑ j ∈ Finset.Ico h (2 * h), longMemoryFilter j * longMemoryFilter (j + h) := by
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, show 2 * h - h = h by omega, nsmul_eq_mul] at h1
      have hadd : (h : ℝ) * (h : ℝ) ^ (-(3 / 2 : ℝ)) = (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (h : ℝ)]
        rw [← Real.rpow_add hh_pos]; congr 1; norm_num
      exact (show (h : ℝ) * ((6 : ℝ) ^ (-(3 / 4 : ℝ)) * (h : ℝ) ^ (-(3 / 2 : ℝ))) =
        (6 : ℝ) ^ (-(3 / 4 : ℝ)) * (h : ℝ) ^ (-(1 / 2 : ℝ)) by rw [← hadd]; ring) ▸ h1
    have hle_tsum := (summable_longMemoryFilter_mul h).sum_le_tsum (Finset.Ico h (2 * h))
      fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_neg hh_pos.le] at hsum_ico
    exact hsum_ico.trans (hle_tsum.trans (le_abs_self _))
  have hc_pos : 0 < (6 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsum_p : Summable (fun h : ℕ ↦ ((h : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
    simpa [hc_pos.ne'] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlower hsum).mul_left
        ((6 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹
  exact (not_lt.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)) (Real.summable_nat_rpow_inv.mp hsum_p)

/-- Concrete stationary Gaussian LRD noise process satisfying `IsLRDNoise` with `σ = √7` and
`δ = 1 / 2`. -/
theorem isLRDNoise_gaussianLinear :
    IsLRDNoise gaussianLRDNoise stdGaussianSeqMeasure √7 (1 / 2) := by
  have ha := summable_sq_longMemoryFilter
  rw [isLRDNoise_iff]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), by norm_num, by norm_num,
    fun k ↦ memLp_two_gaussianLinearProcess ha (k : ℤ),
    fun k ↦ integral_gaussianLinearProcess_eq_zero ha (k : ℤ),
    fun i j hij ↦ by rw [integral_inner_gaussianLRDNoise hij, innerAutocov_gaussianLRDNoise_eq],
    not_summable_abs_innerAutocov_gaussianLRDNoise,
    fun h ↦ by rw [Real.sq_sqrt (by norm_num)]; exact abs_innerAutocov_gaussianLRDNoise_le h⟩

/-- Positive scalar scaling preserves `IsLRDNoise`. -/
theorem IsLRDNoise.smul {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {η : ℕ → Ω → H} {P : Measure Ω} {σ δ c : ℝ}
    (hη : IsLRDNoise η P σ δ) (hc : 0 < c) :
    IsLRDNoise (fun k ω ↦ c • η k ω) P (c * σ) δ := by
  obtain ⟨hσ, hδ₀, hδ₁, hη_mem, hη_zero, hη_cov, hη_nsum, hη_bd⟩ := isLRDNoise_iff.mp hη
  rw [isLRDNoise_iff]
  have hcov : ∀ i j, i ≤ j →
      ∫ ω, ⟪c • η i ω, c • η j ω⟫_ℝ ∂P = c ^ 2 * innerAutocov η P (j - i) := by
    intro i j hij; simp_rw [real_inner_smul_left, real_inner_smul_right]
    rw [show (fun ω ↦ c * (c * ⟪η i ω, η j ω⟫_ℝ)) = fun ω ↦ c ^ 2 * ⟪η i ω, η j ω⟫_ℝ by
      ext ω; ring, integral_const_mul, hη_cov i j hij]
  have hac : ∀ h, innerAutocov (fun k ω ↦ c • η k ω) P h = c ^ 2 * innerAutocov η P h :=
    fun h ↦ by simpa [innerAutocov_apply] using hcov 0 h (Nat.zero_le h)
  refine ⟨mul_pos hc hσ, hδ₀, hδ₁, fun k ↦ (hη_mem k).const_smul c,
    fun k ↦ by rw [integral_smul, hη_zero k, smul_zero],
    fun i j hij ↦ by rw [hac, hcov i j hij], fun hsum ↦ ?_, fun h ↦ ?_⟩
  · refine hη_nsum ((hsum.mul_left (c ^ 2)⁻¹).congr fun h ↦ ?_)
    rw [hac, abs_mul, abs_of_nonneg (sq_nonneg c), inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')]
  · rw [hac, abs_mul, abs_of_nonneg (sq_nonneg c), mul_pow]
    exact (mul_le_mul_of_nonneg_left (hη_bd h) (sq_nonneg c)).trans_eq (by ring)

/-- Identity map `id : ℝ → ℝ` is `1`-strongly monotone and `1`-Lipschitz. -/
theorem isStronglyMonotoneLipschitz_id_real : IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 :=
  isStronglyMonotoneLipschitz_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Disproof of literal `\label{lemma:LRD}` without the threshold conditions `constC7 ≤ β` and
`constC8 ≤ K₀`: both bounds in Lemma 4(a) fail on `F = id`, `η = gaussianLRDNoise`, `K₀ = 1`,
`β = 100`, `k = 1`. -/
theorem lemma_LRD_unconditioned_false :
    IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 ∧
      IsLRDNoise gaussianLRDNoise stdGaussianSeqMeasure √7 (1 / 2) ∧
      (id : ℝ → ℝ) 0 = 0 ∧
      (¬ ∀ (β K₀ : ℝ), 0 < β → 0 < K₀ → ∀ k : ℕ,
        ∫ ω, ‖avgNoise (tildeStepSize β 1 1 K₀)
            (tildeNoise 1 1 (fun j ↦ gaussianLRDNoise j ω)) k‖ ^ 2
            ∂stdGaussianSeqMeasure ≤
          (6 * contractionStep 1 1 ^ 2 * (√7) ^ 2 / (1 - (1 / 2 : ℝ))) *
            (k : ℝ) ^ (1 - (1 / 2 : ℝ)) * tildeStepSize β 1 1 K₀ k) ∧
      (¬ ∀ (β K₀ : ℝ), 0 < β → 0 < K₀ → ∀ k : ℕ,
        ∫ ω, ‖avgNoise (tildeStepSize β 1 1 K₀)
            (tildeNoise 1 1 (fun j ↦ gaussianLRDNoise j ω)) k‖ ^ 2
            ∂stdGaussianSeqMeasure ≤
          (6 * contractionStep 1 1 * (√7) ^ 2 / (1 - (1 / 2 : ℝ))) *
            (β / ((k : ℝ) + K₀) ^ (1 / 2 : ℝ))) := by
  have hlhs : 10000 ≤ ∫ ω, ‖avgNoise (tildeStepSize 100 1 1 1)
      (tildeNoise 1 1 (fun j ↦ gaussianLRDNoise j ω)) 1‖ ^ 2 ∂stdGaussianSeqMeasure := by
    have hpt : ∀ ω, ‖avgNoise (tildeStepSize 100 1 1 1)
        (tildeNoise 1 1 (fun j ↦ gaussianLRDNoise j ω)) 1‖ ^ 2 =
        10000 * ⟪gaussianLRDNoise 0 ω, gaussianLRDNoise 0 ω⟫_ℝ := fun ω ↦ by
      simp only [avgNoise_succ, avgNoise_zero, tildeNoise_apply, tildeStepSize_apply,
        tildeBeta_def, contractionStep_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
      norm_num; rw [mul_pow, sq_abs]; ring
    simp_rw [hpt, integral_const_mul]
    have h0 : 1 ≤ ∫ ω, ⟪gaussianLRDNoise 0 ω, gaussianLRDNoise 0 ω⟫_ℝ ∂stdGaussianSeqMeasure := by
      simpa [innerAutocov_apply] using one_le_innerAutocov_gaussianLRDNoise_zero
    linarith
  have hrhs1 : (6 * contractionStep 1 1 ^ 2 * (√7) ^ 2 / (1 - (1 / 2 : ℝ))) *
      ((1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) * tildeStepSize 100 1 1 1 1 = 4200 := by
    rw [contractionStep_def, tildeStepSize_apply, tildeBeta_def, contractionStep_def,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hrhs2 : (6 * contractionStep 1 1 * (√7) ^ 2 / (1 - (1 / 2 : ℝ))) *
      (100 / (((1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ)) ≤ 8400 := by
    rw [contractionStep_def, Real.sq_sqrt (by norm_num)]
    have hpow : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 100) hpow]
  refine ⟨isStronglyMonotoneLipschitz_id_real, isLRDNoise_gaussianLinear, rfl,
    fun h ↦ by have := h 100 1 (by norm_num) one_pos 1; linarith,
    fun h ↦ by have := h 100 1 (by norm_num) one_pos 1; linarith⟩

/-- Disproof of the literal uniform quantifier order in `\label{thm:LRD}` (`main.tex:206-209`),
where `C_7, C_8, C_9` are chosen independently of `β` and `K_0`: evaluated at `k = 0` on
`F = id`, `x₀ = 1`, `xStar = 0`, `η = gaussianLRDNoise`, taking `K_0 > max(C_8, C_9^2, 1)` yields
`1 ≤ C_9 / K_0^(1/2) < 1`. -/
theorem thm_LRD_uniform_quantifier_false :
    IsStronglyMonotoneLipschitz (id : ℝ → ℝ) 1 1 ∧
      IsLRDNoise gaussianLRDNoise stdGaussianSeqMeasure √7 (1 / 2) ∧
      (id : ℝ → ℝ) 0 = 0 ∧
      ¬ (∃ C7 C8 C9 : ℝ, ∀ β : ℝ, C7 < β → 0 < β → ∀ K₀ : ℝ, C8 ≤ K₀ → 0 < K₀ → ∀ k : ℕ,
        ∫ ω, ‖saIter (id : ℝ → ℝ) β K₀ (fun j ↦ gaussianLRDNoise j ω) 1 k - 0‖ ^ 2
            ∂stdGaussianSeqMeasure ≤
          C9 / ((k : ℝ) + K₀) ^ (1 / 2 : ℝ)) := by
  refine ⟨isStronglyMonotoneLipschitz_id_real, isLRDNoise_gaussianLinear, rfl, ?_⟩
  rintro ⟨C7, C8, C9, h⟩
  let β : ℝ := max C7 0 + 1; let K₀ : ℝ := max (max C8 1) (C9 ^ 2 + 1)
  have hβ : C7 < β := by linarith [le_max_left C7 0]
  have hβ_pos : 0 < β := by linarith [le_max_right C7 0]
  have hK₀ : C8 ≤ K₀ := (le_max_left C8 1).trans (le_max_left _ _)
  have hK₀_pos : 0 < K₀ := by linarith [le_max_right C8 1, le_max_left (max C8 1) (C9 ^ 2 + 1)]
  have hC9_lt : C9 ^ 2 < K₀ := by linarith [le_max_right (max C8 1) (C9 ^ 2 + 1)]
  have h0 := h β hβ hβ_pos K₀ hK₀ hK₀_pos 0
  have hlhs : ∫ ω, ‖saIter (id : ℝ → ℝ) β K₀
      (fun j ↦ gaussianLRDNoise j ω) 1 0 - 0‖ ^ 2 ∂stdGaussianSeqMeasure = 1 := by
    simp [saIter_zero]
  have hsqrt_sq : (K₀ ^ (1 / 2 : ℝ)) ^ 2 = K₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK₀_pos.le]; norm_num
  have hC9_lt_pow : C9 < K₀ ^ (1 / 2 : ℝ) := by
    nlinarith only [hC9_lt, hsqrt_sq, Real.rpow_pos_of_pos hK₀_pos (1 / 2 : ℝ)]
  have hrhs_lt : C9 / (((0 : ℕ) : ℝ) + K₀) ^ (1 / 2 : ℝ) < 1 := by
    rw [Nat.cast_zero, zero_add, div_lt_one (Real.rpow_pos_of_pos hK₀_pos _)]; exact hC9_lt_pow
  linarith

end GaussianLRDWitness

end Papers.arxiv_2603_19648

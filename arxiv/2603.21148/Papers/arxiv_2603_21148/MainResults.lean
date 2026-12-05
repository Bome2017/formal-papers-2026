module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.OuterRecursion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorem, Space-Approximation Tradeoff, and General-Norm Remark

This module completes the formalization of `arXiv:2603.21148v1` ("Fast Nearest Neighbor Search for
$\ell_p$ Metrics" by Robert Krauthgamer and Nir Petruschka) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_21148.isMeasurableRandomizedANN_holderWrap_of_equiv`: transfers a
  measurable randomized ANN data structure across a factor-$2$ Hölder norm equivalence via
  `ConcreteANN.holderWrap`.
* `Papers.arxiv_2603_21148.subpolyConst`,
  `Papers.arxiv_2603_21148.outerSpaceFactor_pow_le_const_mul_dim_rpow`: elementary domination of
  the $\tilde{O}(\log\log d)^{\log p}$ recursion overhead by $O_{\delta,\varepsilon}(d^\varepsilon)$
  for every $\varepsilon > 0$ and $0 < \delta \le 1$.
* `Papers.arxiv_2603_21148.thm_ANN_for_lp`: Main Theorem `thm:ANN-for-l_p` (`intro.tex:43-58`,
  `ANN.tex:69-293`) for all $p > 2$, $d \ge 1$, $r > 0$, and finite nonempty datasets
  $X \subset \ell_p^d$, with approximation $c \le p^{10 + \log_2 \log_2 p}$, query time
  $\mathrm{poly}(d \log n)$, and space and preprocessing time $\mathrm{poly}(d n)$ completely
  independent of $p$.
* `Papers.arxiv_2603_21148.remark1_space_tradeoff`: Remark 1 (`ANN.tex:295-297`) parameterizing
  the sparse-cover parameter by $0 < \delta < 1$ to obtain approximation
  $p^{10 + \log_2(1/\delta) + \log_2 \log_2 p}$ and space/preprocessing time
  $O_{\delta,\varepsilon}(d^{1 + \varepsilon} n^{D + \delta})$ matching `JLBase` up to
  subpolynomial factors in $d$ and an $n^\delta$ factor.
* `Papers.arxiv_2603_21148.remark2_general_norms_space_shaving`: Remark 2
  (`rem:ANN_General_Norms`, `ANN.tex:299-301`) proving that replacing per-point balls in a general
  normed space by a $(4 \lceil 1/\delta \rceil - 2, 2 c_{\mathrm{base}} r)$-sparse cover preserves
  $2/3$ success probability, inflates cluster diameter by at most $6 / \delta = O(\delta^{-1})$,
  and reduces total cluster space from $A n^{\alpha + 1}$ to
  $2 \lceil 1/\delta \rceil A n^{\alpha + \delta}$.
* `Papers.arxiv_2603_21148.thm_ANN_for_lp_nonvacuous`,
  `Papers.arxiv_2603_21148.claim_Space_Analysis_nonvacuous`,
  `Papers.arxiv_2603_21148.remark1_space_tradeoff_nonvacuous`,
  `Papers.arxiv_2603_21148.remark2_general_norms_space_shaving_nonvacuous`: concrete
  non-vacuity witnesses.

## Source correspondence

* Theorem `thm:ANN-for-l_p` (`intro.tex:43-58`, `ANN.tex:69-293`): `thm_ANN_for_lp`
* Remark 1 (`ANN.tex:295-297`): `remark1_space_tradeoff`
* Remark 2 (`rem:ANN_General_Norms`, `ANN.tex:299-301`): `remark2_general_norms_space_shaving`
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open Metric Finset MeasureTheory ProbabilityTheory

/-! ### 1. Hölder Equivalence Transfer via `ConcreteANN.holderWrap` -/

/-- If `LpSpace p₁ d` and `LpSpace p₂ d` satisfy $\|x\|_{p_1} \le \|x\|_{p_2} \le 2 \|x\|_{p_1}$,
then wrapping a measurable randomized $(c, 2r)$-ANN on `X.image (reindexLp p₁ p₂)` in
`ConcreteANN.holderWrap` yields a measurable randomized $(2c, r)$-ANN on `X` with identical space,
query time, and preprocessing time. -/
theorem isMeasurableRandomizedANN_holderWrap_of_equiv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p₁ p₂ c r : ℝ} {d : ℕ}
    [Fact (1 ≤ ENNReal.ofReal p₁)] [Fact (1 ≤ ENNReal.ofReal p₂)]
    (hequiv : ∀ x : LpSpace p₁ d,
      ‖x‖ ≤ ‖reindexLp p₁ p₂ x‖ ∧ ‖reindexLp p₁ p₂ x‖ ≤ 2 * ‖x‖)
    (X : Finset (LpSpace p₁ d)) (build : Ω → ConcreteANN d)
    (hbuild : IsMeasurableRandomizedANN μ (X.image (reindexLp p₁ p₂)) c (2 * r) build) :
    IsMeasurableRandomizedANN μ X (2 * c) r (fun ω ↦ ConcreteANN.holderWrap (build ω)) := by
  classical
  have hb := (isMeasurableRandomizedANNWithProb_iff μ _ c (2 * r) (2 / 3) build).mp
    ((isMeasurableRandomizedANN_iff μ _ c (2 * r) build).mp hbuild)
  have hc1 : 1 ≤ c := hb.1
  have hr : 0 < r := by linarith [hb.2.1]
  have heval : ∀ (ω : Ω) (q : LpSpace p₁ d),
      (ConcreteANN.holderWrap (build ω)).evalLp p₁ q =
        reindexLp p₂ p₁ ((build ω).evalLp p₂ (reindexLp p₁ p₂ q)) := fun ω q ↦ by
    ext i
    simp [ConcreteANN.evalLp_def, ConcreteANN.eval_holderWrap, reindexLp_def]
  have hdist_eq : ∀ u v : LpSpace p₁ d,
      dist (reindexLp p₁ p₂ u) (reindexLp p₁ p₂ v) = ‖reindexLp p₁ p₂ (u - v)‖ := fun u v ↦ by
    rw [dist_eq_norm, ← reindexLp_sub]
  rw [isMeasurableRandomizedANN_iff, isMeasurableRandomizedANNWithProb_iff]
  refine ⟨by linarith, hr, ?_, ?_, ?_⟩
  · intro ω q
    rw [heval ω q]
    obtain ⟨z, hzX, hzeq⟩ := Finset.mem_image.mp (hb.2.2.1 ω (reindexLp p₁ p₂ q))
    rw [← hzeq, reindexLp_reindexLp, reindexLp_self]
    exact hzX
  · intro q x
    have hset : {ω | (ConcreteANN.holderWrap (build ω)).evalLp p₁ q = x} =
        {ω | (build ω).evalLp p₂ (reindexLp p₁ p₂ q) = reindexLp p₁ p₂ x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, heval ω q]
      constructor
      · intro h; rw [← h, reindexLp_reindexLp, reindexLp_self]
      · intro h; rw [h, reindexLp_reindexLp, reindexLp_self]
    rw [hset]
    exact hb.2.2.2.1 (reindexLp p₁ p₂ q) (reindexLp p₁ p₂ x)
  · intro q hq
    obtain ⟨xStar, hxStar, hdx⟩ := (hasNearNeighborIn_iff X q r).mp hq
    have hq2 : HasNearNeighborIn (X.image (reindexLp p₁ p₂)) (reindexLp p₁ p₂ q) (2 * r) := by
      rw [hasNearNeighborIn_iff]
      refine ⟨reindexLp p₁ p₂ xStar, Finset.mem_image_of_mem _ hxStar, ?_⟩
      rw [hdist_eq]
      have h2 := (hequiv (xStar - q)).2
      rw [← dist_eq_norm] at h2
      linarith
    refine (hb.2.2.2.2 (reindexLp p₁ p₂ q) hq2).trans (measureReal_mono fun ω hω ↦ ?_)
    obtain ⟨hmem, hdist⟩ := hω
    obtain ⟨z, hzX, hzeq⟩ := Finset.mem_image.mp hmem
    simp only [Set.mem_ofPred_eq]
    rw [heval ω q, ← hzeq, reindexLp_reindexLp, reindexLp_self]
    refine ⟨hzX, ?_⟩
    have h1 := (hequiv (q - z)).1
    rw [← dist_eq_norm] at h1
    rw [← hzeq, hdist_eq] at hdist
    linarith

/-! ### 2. Elementary Overhead Domination and Approximation Algebra -/

private theorem two_rpow_ge_cube_div_48 {z : ℝ} (hz : 0 ≤ z) :
    z ^ 3 / 48 ≤ (2 : ℝ) ^ z := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : 0 ≤ z * Real.log 2 := mul_nonneg hz (by linarith)
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  have hcube : (z * Real.log 2) ^ 3 / 6 ≤ Real.exp (z * Real.log 2) := by
    have hsq : 0 ≤ (z * Real.log 2) ^ 2 / 2 := by positivity
    nlinarith
  have h2z : Real.exp (z * Real.log 2) = (2 : ℝ) ^ z := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hcmp : z ^ 3 / 48 ≤ (z * Real.log 2) ^ 3 / 6 := by
    have h1 : z / 2 ≤ z * Real.log 2 := by nlinarith
    have h2 : (z / 2) ^ 3 ≤ (z * Real.log 2) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    linarith [show (z / 2) ^ 3 / 6 = z ^ 3 / 48 by ring]
  linarith

private theorem rpow_logb_swap {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    a ^ Real.logb 2 p = p ^ Real.logb 2 a := by
  calc a ^ Real.logb 2 p
        = ((2 : ℝ) ^ Real.logb 2 a) ^ Real.logb 2 p := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) ha]
    _ = (2 : ℝ) ^ (Real.logb 2 a * Real.logb 2 p) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ = (2 : ℝ) ^ (Real.logb 2 p * Real.logb 2 a) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ Real.logb 2 p) ^ Real.logb 2 a :=
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _
    _ = p ^ Real.logb 2 a := by rw [Real.rpow_logb (by norm_num) (by norm_num) hp]

private theorem logb_le_self_of_pos {b x : ℝ} (hb : 2 ≤ b) (hx : 0 < x) :
    Real.logb b x ≤ x := by
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogb_ge : (1 / 2 : ℝ) < Real.log b := hlog2.trans_le (Real.log_le_log (by norm_num) hb)
  have hpow : x ≤ b ^ x := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hx.le hlogb_pos.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
    have h3 : (b : ℝ) ^ x = Real.exp (x * Real.log b) := by
      rw [Real.rpow_def_of_pos hb0, mul_comm]
    have hsq : 2 * (x * Real.log b) ≤ 1 + x * Real.log b + (x * Real.log b) ^ 2 / 2 := by
      nlinarith [sq_nonneg (x * Real.log b - 1)]
    rw [h3]
    nlinarith
  calc Real.logb b x ≤ Real.logb b (b ^ x) :=
        (Real.logb_le_logb hb1 hx (Real.rpow_pos_of_pos hb0 x)).mpr hpow
    _ = x := Real.logb_rpow hb0 hb1.ne'

private theorem logb2_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x :=
  logb_le_self_of_pos le_rfl hx

/-- Explicit constant $C(\delta, \varepsilon)$ dominating
`outerSpaceFactor d kCov ^ (topLevel p + 1) ≤ subpolyConst δ ε * d ^ ε` for $d \ge 5$,
$2 < p \le \log_2 d$, $0 < \delta \le 1$, and $\varepsilon > 0$. -/
noncomputable def subpolyConst (δ ε : ℝ) : ℝ :=
  let A := max 1 (Real.logb 2 (700 / δ))
  let Z := max 10 (48 * (A + 3) / ε)
  (2 : ℝ) ^ (A * Z + 3 * Z ^ 2)

theorem subpolyConst_ge_one (δ ε : ℝ) : 1 ≤ subpolyConst δ ε := by
  dsimp only [subpolyConst]
  have hA : (1 : ℝ) ≤ max 1 (Real.logb 2 (700 / δ)) := le_max_left _ _
  have hZ : (10 : ℝ) ≤ max 10 (48 * (max 1 (Real.logb 2 (700 / δ)) + 3) / ε) := le_max_left _ _
  exact Real.one_le_rpow (by norm_num) (by nlinarith)

/-- Domination of the outer-recursion space/preprocessing overhead by
`subpolyConst δ ε * d ^ ε` for $d \ge 5$, $2 < p \le \log_2 d$, $0 < \delta \le 1$, and
$\varepsilon > 0$. -/
theorem outerSpaceFactor_pow_le_const_mul_dim_rpow {d : ℕ} {p δ ε : ℝ}
    (hd : 5 ≤ d) (hp : 2 < p) (hp_le : p ≤ Real.logb 2 d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) :
    let kCov := Nat.ceil (Real.logb 2 p / δ)
    outerSpaceFactor d kCov ^ (topLevel p + 1) ≤ subpolyConst δ ε * (d : ℝ) ^ ε := by
  dsimp only
  set y : ℝ := Real.logb 2 d
  set z : ℝ := Real.logb 2 y
  set kCov := Nat.ceil (Real.logb 2 p / δ)
  have hd_real : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hy_gt2 : 2 < y := by
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [← h4]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) hd_pos).mpr (by linarith)
  have hy_pos : 0 < y := by linarith
  have hz_gt1 : 1 < z := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) hy_pos).mpr hy_gt2
  have hz_pos : 0 < z := by linarith
  have hlogp_gt1 : 1 < Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr hp
  have hlogp_le_z : Real.logb 2 p ≤ z :=
    (Real.logb_le_logb (by norm_num) (by linarith) hy_pos).mpr hp_le
  -- Bound innerSteps (3 * d^2) ≤ 4 * z
  have h3d2_le : 3 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hd2 : (25 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlog_3d2 : Real.logb 2 (3 * (d : ℝ) ^ 2) ≤ 4 * y := by
    calc Real.logb 2 (3 * (d : ℝ) ^ 2)
          ≤ Real.logb 2 ((d : ℝ) ^ (4 : ℝ)) :=
            (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr h3d2_le
      _ = 4 * y := by rw [Real.logb_rpow_eq_mul_logb_of_pos hd_pos]
  have hlog_3d2_pos : 0 < Real.logb 2 (3 * (d : ℝ) ^ 2) := by
    rw [← Real.logb_one (b := 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by positivity)).mpr (by nlinarith)
  have hloglog_le : Real.logb 2 (Real.logb 2 (3 * (d : ℝ) ^ 2)) ≤ z + 2 := by
    have h4y : Real.logb 2 (4 * y) = z + 2 := by
      rw [Real.logb_mul (by norm_num) hy_pos.ne',
        show Real.logb 2 4 = 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            Real.logb_rpow (by norm_num) (by norm_num)]]
      ring
    rw [← h4y]
    exact (Real.logb_le_logb (by norm_num) hlog_3d2_pos (by positivity)).mpr hlog_3d2
  have hkInner_le : (innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1 ≤ 5 * z := by
    rw [innerSteps_def]
    by_cases hnn : 0 ≤ Real.logb 2 (Real.logb 2 (3 * (d : ℝ) ^ 2))
    · have hceil : (Nat.ceil (Real.logb 2 (Real.logb 2 (3 * (d : ℝ) ^ 2))) : ℝ) <
          Real.logb 2 (Real.logb 2 (3 * (d : ℝ) ^ 2)) + 1 := Nat.ceil_lt_add_one hnn
      linarith
    · push Not at hnn
      have hzero : Nat.ceil (Real.logb 2 (Real.logb 2 (3 * (d : ℝ) ^ 2))) = 0 :=
        Nat.ceil_eq_zero.mpr hnn.le
      rw [hzero]; push_cast; linarith
  have hmRep_le : (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) ≤ 7 * z := by
    rw [innerReps_def]
    push_cast
    set s := (innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1
    have hs_ge1 : 1 ≤ s := by
      dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) (innerSteps (3 * (d : ℝ) ^ 2))]
    have hlog3_nn : 0 ≤ Real.logb 3 s := Real.logb_nonneg (by norm_num) hs_ge1
    have hlog3_le : Real.logb 3 s ≤ s := logb_le_self_of_pos (by norm_num) (by linarith)
    have hceil : (Nat.ceil (Real.logb 3 s) : ℝ) < Real.logb 3 s + 1 := Nat.ceil_lt_add_one hlog3_nn
    linarith
  have hkCov_le : (kCov : ℝ) ≤ 2 * z / δ := by
    have hratio_gt1 : 1 < Real.logb 2 p / δ := by
      have : Real.logb 2 p ≤ Real.logb 2 p / δ :=
        le_div_iff₀ hδ |>.mpr (by nlinarith)
      linarith
    have hceil : (kCov : ℝ) < Real.logb 2 p / δ + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1 : Real.logb 2 p / δ ≤ z / δ := div_le_div_of_nonneg_right hlogp_le_z hδ.le
    have h2 : (1 : ℝ) ≤ z / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : 2 * z / δ = z / δ + z / δ := by ring
    linarith
  have hF_le : outerSpaceFactor d kCov ≤ (700 / δ) * z ^ 3 := by
    rw [outerSpaceFactor_def]
    have h1 : (0 : ℝ) ≤ ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (kCov : ℝ) := Nat.cast_nonneg _
    have hprod1 := mul_le_mul hkInner_le hmRep_le h2 (by positivity)
    have hprod2 := mul_le_mul hprod1 hkCov_le h3 (by positivity)
    calc 10 * ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
            (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) * (kCov : ℝ)
          = 10 * (((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
              (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) * (kCov : ℝ)) := by ring
      _ ≤ 10 * (5 * z * (7 * z) * (2 * z / δ)) := mul_le_mul_of_nonneg_left hprod2 (by norm_num)
      _ = (700 / δ) * z ^ 3 := by ring
  have hkCov1 : 1 ≤ kCov := by
    have hratio_gt1 : 1 < Real.logb 2 p / δ := by
      have : Real.logb 2 p ≤ Real.logb 2 p / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
      linarith
    exact Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using hratio_gt1))
  have hF_ge1 : (1 : ℝ) ≤ outerSpaceFactor d kCov := by linarith [ten_le_outerSpaceFactor d hkCov1]
  have hL_le_z : ((topLevel p + 1 : ℕ) : ℝ) ≤ z := by
    have hspec := (topLevel_spec hp).2.2
    push_cast at hspec ⊢
    linarith
  set A := max 1 (Real.logb 2 (700 / δ))
  set Z := max 10 (48 * (A + 3) / ε)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_log : Real.logb 2 (700 / δ) ≤ A := le_max_right _ _
  have hZ10 : 10 ≤ Z := le_max_left _ _
  have hZ_div : 48 * (A + 3) / ε ≤ Z := le_max_right _ _
  have hbase_le : (700 / δ) * z ^ 3 ≤ (2 : ℝ) ^ (A + 3 * z) := by
    have h600 : 700 / δ ≤ (2 : ℝ) ^ A := by
      calc 700 / δ = (2 : ℝ) ^ Real.logb 2 (700 / δ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ A := Real.rpow_le_rpow_of_exponent_le (by norm_num) hA_log
    have hz3 : z ^ 3 ≤ (2 : ℝ) ^ (3 * z) := by
      have hz_le : z ≤ (2 : ℝ) ^ z := by
        calc z = (2 : ℝ) ^ Real.logb 2 z :=
              (Real.rpow_logb (by norm_num) (by norm_num) hz_pos).symm
          _ ≤ (2 : ℝ) ^ z :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (logb2_le_self_of_pos hz_pos)
      calc z ^ 3 ≤ ((2 : ℝ) ^ z) ^ 3 := pow_le_pow_left₀ hz_pos.le hz_le 3
        _ = ((2 : ℝ) ^ z) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        _ = (2 : ℝ) ^ (3 * z) := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    calc (700 / δ) * z ^ 3 ≤ (2 : ℝ) ^ A * (2 : ℝ) ^ (3 * z) :=
          mul_le_mul h600 hz3 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (A + 3 * z) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
  have hexp_dom : A * z + 3 * z ^ 2 ≤ (A * Z + 3 * Z ^ 2) + ε * (2 : ℝ) ^ z := by
    by_cases hzZ : z ≤ Z
    · have h1 : A * z ≤ A * Z := mul_le_mul_of_nonneg_left hzZ (by linarith)
      have h2 : 3 * z ^ 2 ≤ 3 * Z ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos.le hzZ 2) (by norm_num)
      have h3 : 0 ≤ ε * (2 : ℝ) ^ z := by positivity
      linarith
    · push Not at hzZ
      have h2z := two_rpow_ge_cube_div_48 hz_pos.le
      have hε_mul : ε * (z ^ 3 / 48) ≤ ε * (2 : ℝ) ^ z := mul_le_mul_of_nonneg_left h2z hε.le
      have hZ_mul : 48 * (A + 3) ≤ ε * Z := by
        have h := (div_le_iff₀ hε).mp hZ_div; linarith
      have hstep : 48 * (A + 3) ≤ ε * z := hZ_mul.trans (mul_le_mul_of_nonneg_left hzZ.le hε.le)
      have hεz : (A + 3) * z ^ 2 ≤ ε * (z ^ 3 / 48) := by
        have hmul := mul_le_mul_of_nonneg_right hstep (sq_nonneg z)
        linarith [show ε * z * z ^ 2 = 48 * (ε * (z ^ 3 / 48)) by ring]
      have hz_sq : z ≤ z ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right hz_pos.le hz_gt1.le
      have hAz : A * z + 3 * z ^ 2 ≤ (A + 3) * z ^ 2 := by
        have := mul_le_mul_of_nonneg_left hz_sq (by linarith : 0 ≤ A)
        linarith
      have hAZ0 : 0 ≤ A * Z + 3 * Z ^ 2 :=
        add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by norm_num) (sq_nonneg Z))
      linarith
  have hd_eq : (d : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ z) := by
    have h2z : (2 : ℝ) ^ z = y := Real.rpow_logb (by norm_num) (by norm_num) hy_pos
    rw [h2z]
    exact (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
  calc outerSpaceFactor d kCov ^ (topLevel p + 1)
        = outerSpaceFactor d kCov ^ ((topLevel p + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ outerSpaceFactor d kCov ^ z := Real.rpow_le_rpow_of_exponent_le hF_ge1 hL_le_z
    _ ≤ ((700 / δ) * z ^ 3) ^ z := Real.rpow_le_rpow (by linarith) hF_le hz_pos.le
    _ ≤ ((2 : ℝ) ^ (A + 3 * z)) ^ z :=
          Real.rpow_le_rpow (by positivity) hbase_le hz_pos.le
    _ = (2 : ℝ) ^ (A * z + 3 * z ^ 2) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ((A * Z + 3 * Z ^ 2) + ε * (2 : ℝ) ^ z) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_dom
    _ = subpolyConst δ ε * (2 : ℝ) ^ (ε * (2 : ℝ) ^ z) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; rfl
    _ = subpolyConst δ ε * (d : ℝ) ^ ε := by
          congr 1
          rw [hd_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]

/-- Approximation factor bound for `buildTopLp`: for $p > 2$, $d \ge 1$, $0 < \delta \le 1$, and
$k_{\mathrm{cov}} = \lceil \log_2 p / \delta \rceil$,
`topLpApprox p d kCov ≤ p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p))`. -/
theorem topLpApprox_le_p_rpow {p δ : ℝ} {d : ℕ} (hp : 2 < p) (hd : 1 ≤ d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let kCov := Nat.ceil (Real.logb 2 p / δ)
    topLpApprox p d kCov ≤ p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
  dsimp only
  set kCov := Nat.ceil (Real.logb 2 p / δ)
  have hp0 : 0 < p := by linarith
  have hlogp_gt1 : 1 < Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) hp0).mpr hp
  have hratio_gt1 : 1 < Real.logb 2 p / δ := by
    have : Real.logb 2 p ≤ Real.logb 2 p / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
    linarith
  have hkCov1 : 1 ≤ kCov := Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using hratio_gt1))
  have hkCov_le : (kCov : ℝ) ≤ 2 * (Real.logb 2 p / δ) := by
    have hceil : (kCov : ℝ) < Real.logb 2 p / δ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h80_le : 80 * (kCov : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) * (1 / δ) * Real.logb 2 p := by
    have h256 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
    rw [h256]
    have h1 : 80 * (kCov : ℝ) ≤ 160 * (1 / δ) * Real.logb 2 p := by
      calc 80 * (kCov : ℝ) ≤ 80 * (2 * (Real.logb 2 p / δ)) := by linarith
        _ = 160 * (1 / δ) * Real.logb 2 p := by ring
    have hpos : 0 ≤ (1 / δ) * Real.logb 2 p := by positivity
    linarith
  have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) * (1 / δ) * Real.logb 2 p := by
    have h256 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
    rw [h256]
    have h1δ : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
    nlinarith
  have hL_le : ((topLevel p + 1 : ℕ) : ℝ) ≤ Real.logb 2 p := by
    have := (topLevel_spec hp).2.2; push_cast at this ⊢; exact this
  have hpow_eq : ((2 : ℝ) ^ (8 : ℝ) * (1 / δ) * Real.logb 2 p) ^ Real.logb 2 p =
      p ^ (8 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      rpow_logb_swap (by positivity : (0 : ℝ) < (2 : ℝ) ^ (8 : ℝ)) hp0,
      rpow_logb_swap (by positivity : (0 : ℝ) < 1 / δ) hp0,
      rpow_logb_swap (by linarith : (0 : ℝ) < Real.logb 2 p) hp0,
      Real.logb_rpow (by norm_num) (by norm_num),
      ← Real.rpow_add hp0, ← Real.rpow_add hp0]
  calc topLpApprox p d kCov
        ≤ 2 * (80 * (kCov : ℝ)) ^ (topLevel p + 1) := topLpApprox_le hp hd hkCov1
    _ = 2 * (80 * (kCov : ℝ)) ^ ((topLevel p + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ 2 * ((2 : ℝ) ^ (8 : ℝ) * (1 / δ) * Real.logb 2 p) ^ ((topLevel p + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow (by positivity) h80_le (Nat.cast_nonneg _)
    _ ≤ 2 * ((2 : ℝ) ^ (8 : ℝ) * (1 / δ) * Real.logb 2 p) ^ Real.logb 2 p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hL_le) (by norm_num)
    _ = 2 * p ^ (8 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by rw [hpow_eq]
    _ ≤ p * p ^ (8 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) :=
          mul_le_mul_of_nonneg_right hp.le (Real.rpow_nonneg hp0.le _)
    _ = p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
          calc p * p ^ (8 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p))
                = p ^ (1 : ℝ) * p ^ (8 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
                  rw [Real.rpow_one]
            _ = p ^ (1 + (8 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p))) :=
                  (Real.rpow_add hp0 _ _).symm
            _ = p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by congr 1; ring

/-! ### 3. Unified Tradeoff Construction (Remark 1 and Theorem 1) -/

private theorem dim_query_step_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    d * (d * L + L ^ 2) ≤ 2 * (d * L) ^ 2 := by
  have h1 : d * (d * L) ≤ (d * L) ^ 2 := by
    calc d * (d * L) = d ^ 2 * L := by ring
      _ ≤ d ^ 2 * L ^ 2 := Nat.mul_le_mul_left (d ^ 2) (by nlinarith)
      _ = (d * L) ^ 2 := (mul_pow d L 2).symm
  have h2 : d * L ^ 2 ≤ (d * L) ^ 2 := by
    calc d * L ^ 2 ≤ d ^ 2 * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) (by nlinarith)
      _ = (d * L) ^ 2 := (mul_pow d L 2).symm
  have hdist : d * (d * L + L ^ 2) = d * (d * L) + d * L ^ 2 := by ring
  omega

private theorem query_poly_bound {d n Q : ℕ} (hd : 1 ≤ d) :
    Q * (jlQueryConst * (d * (Nat.log 2 n + 1) + (Nat.log 2 n + 1) ^ 2)) ≤
      2 * Q * jlQueryConst * (d * (Nat.log 2 n + 1)) ^ 2 := by
  set L := Nat.log 2 n + 1
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have h1 : d * L ≤ (d * L) ^ 2 := by nlinarith
  have h2 : L ^ 2 ≤ (d * L) ^ 2 := by
    rw [mul_pow]
    exact Nat.le_mul_of_pos_left (L ^ 2) (Nat.pow_pos hd)
  have hsum : d * L + L ^ 2 ≤ 2 * (d * L) ^ 2 := by omega
  calc Q * (jlQueryConst * (d * L + L ^ 2))
        ≤ Q * (jlQueryConst * (2 * (d * L) ^ 2)) :=
          Nat.mul_le_mul_left Q (Nat.mul_le_mul_left jlQueryConst hsum)
    _ = 2 * Q * jlQueryConst * (d * L) ^ 2 := by ring

private theorem outerQueryFactor_pow_le_dim {d : ℕ} {p : ℝ}
    (hd : 5 ≤ d) (hp : 2 < p) (hp_le : p ≤ Real.logb 2 d) :
    outerQueryFactor d ^ (topLevel p + 1) ≤ Nat.ceil (subpolyConst 1 1) * d := by
  set kCov := Nat.ceil (Real.logb 2 p / 1)
  have hlogp_gt1 : 1 < Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr hp
  have hkCov1 : 1 ≤ kCov := by
    have : 1 < Real.logb 2 p / 1 := by simpa using hlogp_gt1
    exact Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using this))
  have hq_le_sp : (outerQueryFactor d : ℝ) ≤ outerSpaceFactor d kCov := by
    rw [outerQueryFactor_def, outerSpaceFactor_def]
    push_cast
    have hk1 : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov1
    have hprod_nn : (0 : ℝ) ≤ ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
        (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) := by positivity
    calc 4 * ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
            (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ)
          = 4 * (((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
              (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ)) := by ring
      _ ≤ 10 * (kCov : ℝ) * (((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
              (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ)) := by nlinarith
      _ = 10 * ((innerSteps (3 * (d : ℝ) ^ 2) : ℝ) + 1) *
            (innerReps (innerSteps (3 * (d : ℝ) ^ 2)) : ℝ) * (kCov : ℝ) := by ring
  have hreal : ((outerQueryFactor d ^ (topLevel p + 1) : ℕ) : ℝ) ≤
      (Nat.ceil (subpolyConst 1 1) : ℝ) * (d : ℝ) := by
    push_cast
    calc (outerQueryFactor d : ℝ) ^ (topLevel p + 1)
          ≤ outerSpaceFactor d kCov ^ (topLevel p + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le_sp _
      _ ≤ subpolyConst 1 1 * (d : ℝ) ^ (1 : ℝ) :=
            outerSpaceFactor_pow_le_const_mul_dim_rpow hd hp hp_le one_pos le_rfl one_pos
      _ = subpolyConst 1 1 * (d : ℝ) := by rw [Real.rpow_one]
      _ ≤ (Nat.ceil (subpolyConst 1 1) : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg d)
  exact_mod_cast hreal

private theorem unified_lp_ann {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {p : ℝ} {d : ℕ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)] (hd : 1 ≤ d)
    {r : ℝ} (hr : 0 < r) (X : Finset (LpSpace p d)) (hX : X.Nonempty) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (c : ℝ) (build : Ω → ConcreteANN d),
      IsMeasurableRandomizedANN μ X c r build ∧
      c ≤ p ^ (10 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) ∧
      (∀ ω, ((build ω).space : ℝ) ≤
        (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
          (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)) ∧
      (∀ ω, ((build ω).preprocTime : ℝ) ≤
        (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
          (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)) ∧
      (∀ ω, (build ω).queryTime ≤
        (2 * Nat.ceil (subpolyConst 1 1) * jlQueryConst) *
          (d * (Nat.log 2 X.card + 1)) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hlogp_gt1 : 1 < Real.logb 2 p := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) hp0).mpr hp
  have hloglogp_nn : 0 ≤ Real.logb 2 (Real.logb 2 p) :=
    Real.logb_nonneg (by norm_num) hlogp_gt1.le
  have hlogδ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1)
  have hCsub1 : 1 ≤ subpolyConst δ ε := subpolyConst_ge_one δ ε
  have hC1_ge1 : 1 ≤ Nat.ceil (subpolyConst 1 1) :=
    Nat.one_le_cast.mp ((subpolyConst_ge_one 1 1).trans (Nat.le_ceil _))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hn1 : (1 : ℝ) ≤ (X.card : ℝ) := Nat.one_le_cast.mpr hX.card_pos
  have hd_rpow_eq : (d : ℝ) ^ ε * (d : ℝ) = (d : ℝ) ^ (1 + ε) := by
    calc (d : ℝ) ^ ε * (d : ℝ) = (d : ℝ) ^ ε * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ (ε + 1) := (Real.rpow_add (by linarith : (0 : ℝ) < (d : ℝ)) _ _).symm
      _ = (d : ℝ) ^ (1 + ε) := by rw [add_comm]
  by_cases hd4 : d ≤ 4
  · -- Case 1: d ≤ 4, factor-2 Hölder reduction to ℓ₂^d + JLBase
    let Y := X.image (reindexLp p 2)
    have hYne : Y.Nonempty := hX.image _
    have hYcard : Y.card ≤ X.card := Finset.card_image_le
    refine ⟨Fin (jlDim Y.card) → Fin d → ℝ, inferInstance,
      jlGaussianMatrixMeasure (jlDim Y.card) d, inferInstance, 2 * 2,
      fun G ↦ ConcreteANN.holderWrap (buildJLANN Y hYne le_rfl (2 * r) G),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact isMeasurableRandomizedANN_holderWrap_of_equiv
        (fun x ↦ lp_small_dim_two_equiv hd4 hp.le x) X _
        (isMeasurableRandomizedANN_buildJLANN hd Y hYne le_rfl (by linarith))
    · have hp10 : (4 : ℝ) ≤ p ^ (10 : ℝ) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ p ^ (10 : ℝ) := Real.rpow_le_rpow (by norm_num) hp.le (by norm_num)
      calc (2 * 2 : ℝ) = 4 := by norm_num
        _ ≤ p ^ (10 : ℝ) := hp10
        _ ≤ p ^ (10 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · intro G
      rw [ConcreteANN.space_holderWrap]
      have hjl : ((buildJLANN Y hYne le_rfl (2 * r) G).space : ℝ) ≤
          (jlSpaceConst : ℝ) * (d : ℝ) * (Y.card : ℝ) ^ (jlSpaceExp : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast space_buildJLANN_le hd Y hYne le_rfl (2 * r) G
      have hYc : (Y.card : ℝ) ^ (jlSpaceExp : ℝ) ≤ (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hYcard) (Nat.cast_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [← Real.rpow_one (d : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      calc ((buildJLANN Y hYne le_rfl (2 * r) G).space : ℝ)
            ≤ (jlSpaceConst : ℝ) * (d : ℝ) * (Y.card : ℝ) ^ (jlSpaceExp : ℝ) := hjl
        _ ≤ (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
              (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
            have h1 : (jlSpaceConst : ℝ) ≤ subpolyConst δ ε * (jlSpaceConst : ℝ) :=
              le_mul_of_one_le_left (Nat.cast_nonneg _) hCsub1
            have h2 := mul_le_mul h1 hd_le (by positivity) (by positivity)
            exact mul_le_mul h2 hYc (by positivity) (by positivity)
    · intro G
      rw [ConcreteANN.preprocTime_holderWrap]
      have hjl : ((buildJLANN Y hYne le_rfl (2 * r) G).preprocTime : ℝ) ≤
          (jlSpaceConst : ℝ) * (d : ℝ) * (Y.card : ℝ) ^ (jlSpaceExp : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast preprocTime_buildJLANN_le hd Y hYne le_rfl (2 * r) G
      have hYc : (Y.card : ℝ) ^ (jlSpaceExp : ℝ) ≤ (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hYcard) (Nat.cast_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ (1 + ε) := by
        conv_lhs => rw [← Real.rpow_one (d : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      calc ((buildJLANN Y hYne le_rfl (2 * r) G).preprocTime : ℝ)
            ≤ (jlSpaceConst : ℝ) * (d : ℝ) * (Y.card : ℝ) ^ (jlSpaceExp : ℝ) := hjl
        _ ≤ (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
              (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
            have h1 : (jlSpaceConst : ℝ) ≤ subpolyConst δ ε * (jlSpaceConst : ℝ) :=
              le_mul_of_one_le_left (Nat.cast_nonneg _) hCsub1
            have h2 := mul_le_mul h1 hd_le (by positivity) (by positivity)
            exact mul_le_mul h2 hYc (by positivity) (by positivity)
    · intro G
      rw [ConcreteANN.queryTime_holderWrap]
      have hjl := queryTime_buildJLANN_le hd Y hYne le_rfl (2 * r) G
      have hlog1 : Nat.log 2 Y.card + 1 ≤ Nat.log 2 X.card + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right hYcard) 1
      have hjlX : (buildJLANN Y hYne le_rfl (2 * r) G).queryTime ≤
          jlQueryConst * (d * (Nat.log 2 X.card + 1) + (Nat.log 2 X.card + 1) ^ 2) :=
        hjl.trans (Nat.mul_le_mul_left jlQueryConst
          (Nat.add_le_add (Nat.mul_le_mul_left d hlog1) (Nat.pow_le_pow_left hlog1 2)))
      have hpoly := query_poly_bound (n := X.card) (Q := Nat.ceil (subpolyConst 1 1)) hd
      have h1 : jlQueryConst * (d * (Nat.log 2 X.card + 1) + (Nat.log 2 X.card + 1) ^ 2) ≤
          Nat.ceil (subpolyConst 1 1) *
            (jlQueryConst * (d * (Nat.log 2 X.card + 1) + (Nat.log 2 X.card + 1) ^ 2)) :=
        Nat.le_mul_of_pos_left _ hC1_ge1
      exact (hjlX.trans h1).trans hpoly
  · push Not at hd4
    have hd5 : 5 ≤ d := hd4
    by_cases hp_le : p ≤ Real.logb 2 d
    · -- Case 2: d ≥ 5 and 2 < p ≤ log₂ d, direct buildTopLp
      set kCov := Nat.ceil (Real.logb 2 p / δ)
      have hratio_gt1 : 1 < Real.logb 2 p / δ := by
        have : Real.logb 2 p ≤ Real.logb 2 p / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
        linarith
      have hkCov1 : 1 ≤ kCov := Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using hratio_gt1))
      have hL_div_le : ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ) ≤ δ := by
        have hL_le : ((topLevel p + 1 : ℕ) : ℝ) ≤ Real.logb 2 p := by
          have := (topLevel_spec hp).2.2; push_cast at this ⊢; exact this
        have hk_pos : (0 : ℝ) < (kCov : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hk_pos]
        have hceil : Real.logb 2 p / δ ≤ (kCov : ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_left hceil hδ.le
        rw [mul_div_cancel₀ _ hδ.ne'] at hmul
        linarith
      have hF_dom := outerSpaceFactor_pow_le_const_mul_dim_rpow hd5 hp hp_le hδ hδ1 hε
      have hn_rpow : (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ)) ≤
          (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      refine ⟨TopLpSpace d X.card p, topLpMeasurableSpace d X.card p,
        topLpMeasure d X.card p, isProbabilityMeasure_topLpMeasure hd X.card p,
        topLpApprox p d kCov, buildTopLp hp hd hkCov1 hr X hX,
        isMeasurableRandomizedANN_buildTopLp hp hd hkCov1 hr X hX, ?_, ?_, ?_, ?_⟩
      · exact (topLpApprox_le_p_rpow hp hd hδ hδ1).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      · intro ω
        calc ((buildTopLp hp hd hkCov1 hr X hX ω).space : ℝ)
              ≤ outerSpaceFactor d kCov ^ (topLevel p + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ)) :=
                space_buildTopLp_le hp hd hkCov1 hr X hX ω
          _ ≤ (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                have h1 := mul_le_mul_of_nonneg_right hF_dom
                  (by positivity : (0 : ℝ) ≤ (jlSpaceConst : ℝ) * (d : ℝ))
                exact mul_le_mul h1 hn_rpow (by positivity) (by positivity)
          _ = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                calc (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)
                      = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * ((d : ℝ) ^ ε * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by ring
                  _ = _ := by rw [hd_rpow_eq]
      · intro ω
        calc ((buildTopLp hp hd hkCov1 hr X hX ω).preprocTime : ℝ)
              ≤ outerSpaceFactor d kCov ^ (topLevel p + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p + 1 : ℕ) : ℝ) / (kCov : ℝ)) :=
                preprocTime_buildTopLp_le hp hd hkCov1 hr X hX ω
          _ ≤ (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                have h1 := mul_le_mul_of_nonneg_right hF_dom
                  (by positivity : (0 : ℝ) ≤ (jlSpaceConst : ℝ) * (d : ℝ))
                exact mul_le_mul h1 hn_rpow (by positivity) (by positivity)
          _ = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                calc (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)
                      = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * ((d : ℝ) ^ ε * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by ring
                  _ = _ := by rw [hd_rpow_eq]
      · intro ω
        have hq := queryTime_buildTopLp_le hp hd hkCov1 hr X hX ω
        have hdom := outerQueryFactor_pow_le_dim hd5 hp hp_le
        have hL := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 X.card))
        set L := Nat.log 2 X.card + 1
        have hstep1 : (buildTopLp hp hd hkCov1 hr X hX ω).queryTime ≤
            (Nat.ceil (subpolyConst 1 1) * d) * (jlQueryConst * (d * L + L ^ 2)) :=
          hq.trans (Nat.mul_le_mul_right _ hdom)
        have hstep2 : d * (d * L + L ^ 2) ≤ 2 * (d * L) ^ 2 := dim_query_step_le hd hL
        calc (buildTopLp hp hd hkCov1 hr X hX ω).queryTime
              ≤ (Nat.ceil (subpolyConst 1 1) * d) * (jlQueryConst * (d * L + L ^ 2)) := hstep1
          _ = Nat.ceil (subpolyConst 1 1) * jlQueryConst * (d * (d * L + L ^ 2)) := by ring
          _ ≤ Nat.ceil (subpolyConst 1 1) * jlQueryConst * (2 * (d * L) ^ 2) :=
                Nat.mul_le_mul_left _ hstep2
          _ = 2 * Nat.ceil (subpolyConst 1 1) * jlQueryConst * (d * L) ^ 2 := by ring
    · -- Case 3: d ≥ 5 and log₂ d < p, factor-2 Hölder reduction to p' = log₂ d > 2
      push Not at hp_le
      set p' : ℝ := Real.logb 2 d
      have hp'_gt2 : 2 < p' := by
        have h4 : Real.logb 2 4 = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            Real.logb_rpow (by norm_num) (by norm_num)]
        rw [← h4]
        have hd_real : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
        exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr (by linarith)
      have _ : Fact (1 ≤ ENNReal.ofReal p') := fact_one_le_ofReal (by linarith)
      let Y := X.image (reindexLp p p')
      have hYne : Y.Nonempty := hX.image _
      have hYcard : Y.card ≤ X.card := Finset.card_image_le
      set kCov := Nat.ceil (Real.logb 2 p' / δ)
      have hlogp'_gt1 : 1 < Real.logb 2 p' := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr hp'_gt2
      have hratio_gt1 : 1 < Real.logb 2 p' / δ := by
        have : Real.logb 2 p' ≤ Real.logb 2 p' / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
        linarith
      have hkCov1 : 1 ≤ kCov := Nat.le_of_lt ((Nat.lt_ceil).mpr (by simpa using hratio_gt1))
      have hL_div_le : ((topLevel p' + 1 : ℕ) : ℝ) / (kCov : ℝ) ≤ δ := by
        have hL_le : ((topLevel p' + 1 : ℕ) : ℝ) ≤ Real.logb 2 p' := by
          have := (topLevel_spec hp'_gt2).2.2; push_cast at this ⊢; exact this
        have hk_pos : (0 : ℝ) < (kCov : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hk_pos]
        have hceil : Real.logb 2 p' / δ ≤ (kCov : ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_left hceil hδ.le
        rw [mul_div_cancel₀ _ hδ.ne'] at hmul
        linarith
      have hF_dom := outerSpaceFactor_pow_le_const_mul_dim_rpow hd5 hp'_gt2 le_rfl hδ hδ1 hε
      have hYc_rpow : (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p' + 1 : ℕ) : ℝ) / (kCov : ℝ)) ≤
          (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hYcard) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      refine ⟨TopLpSpace d Y.card p', topLpMeasurableSpace d Y.card p',
        topLpMeasure d Y.card p', isProbabilityMeasure_topLpMeasure hd Y.card p',
        2 * topLpApprox p' d kCov,
        fun ω ↦ ConcreteANN.holderWrap
          (buildTopLp hp'_gt2 hd hkCov1 (by linarith : 0 < 2 * r) Y hYne ω),
        ?_, ?_, ?_, ?_, ?_⟩
      · let _ : MeasurableSpace (TopLpSpace d Y.card p') := topLpMeasurableSpace d Y.card p'
        have _ : IsProbabilityMeasure (topLpMeasure d Y.card p') :=
          isProbabilityMeasure_topLpMeasure hd Y.card p'
        exact isMeasurableRandomizedANN_holderWrap_of_equiv
          (fun x ↦ lp_log_dim_two_equiv (by omega : 4 ≤ d) hp_le.le x) X _
          (isMeasurableRandomizedANN_buildTopLp hp'_gt2 hd hkCov1 (by linarith) Y hYne)
      · have hlogp'_le : Real.logb 2 p' ≤ Real.logb 2 p :=
          (Real.logb_le_logb (by norm_num) (by linarith) hp0).mpr hp_le.le
        have hll_le : Real.logb 2 (Real.logb 2 p') ≤ Real.logb 2 (Real.logb 2 p) :=
          (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr hlogp'_le
        have hexp_nn : 0 ≤ 9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p') := by
          have : 0 ≤ Real.logb 2 (Real.logb 2 p') := Real.logb_nonneg (by norm_num) hlogp'_gt1.le
          linarith
        calc 2 * topLpApprox p' d kCov
              ≤ 2 * p' ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p')) :=
                mul_le_mul_of_nonneg_left (topLpApprox_le_p_rpow hp'_gt2 hd hδ hδ1) (by norm_num)
          _ ≤ p * p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p')) :=
                mul_le_mul hp.le (Real.rpow_le_rpow (by linarith) hp_le.le hexp_nn)
                  (by positivity) hp0.le
          _ ≤ p * p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hp0.le
          _ = p ^ (10 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
                calc p * p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p))
                      = p ^ (1 : ℝ) *
                          p ^ (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
                        rw [Real.rpow_one]
                  _ = p ^ (1 + (9 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p))) :=
                        (Real.rpow_add hp0 _ _).symm
                  _ = p ^ (10 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) := by
                        congr 1; ring
      · intro ω
        rw [ConcreteANN.space_holderWrap]
        calc ((buildTopLp hp'_gt2 hd hkCov1 (by linarith : 0 < 2 * r) Y hYne ω).space : ℝ)
              ≤ outerSpaceFactor d kCov ^ (topLevel p' + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p' + 1 : ℕ) : ℝ) / (kCov : ℝ)) :=
                space_buildTopLp_le hp'_gt2 hd hkCov1 (by linarith) Y hYne ω
          _ ≤ (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                have h1 := mul_le_mul_of_nonneg_right hF_dom
                  (by positivity : (0 : ℝ) ≤ (jlSpaceConst : ℝ) * (d : ℝ))
                exact mul_le_mul h1 hYc_rpow (by positivity) (by positivity)
          _ = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                calc (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)
                      = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * ((d : ℝ) ^ ε * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by ring
                  _ = _ := by rw [hd_rpow_eq]
      · intro ω
        rw [ConcreteANN.preprocTime_holderWrap]
        calc ((buildTopLp hp'_gt2 hd hkCov1 (by linarith : 0 < 2 * r) Y hYne ω).preprocTime : ℝ)
              ≤ outerSpaceFactor d kCov ^ (topLevel p' + 1) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (Y.card : ℝ) ^ ((jlSpaceExp : ℝ) + ((topLevel p' + 1 : ℕ) : ℝ) / (kCov : ℝ)) :=
                preprocTime_buildTopLp_le hp'_gt2 hd hkCov1 (by linarith) Y hYne ω
          _ ≤ (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                have h1 := mul_le_mul_of_nonneg_right hF_dom
                  (by positivity : (0 : ℝ) ≤ (jlSpaceConst : ℝ) * (d : ℝ))
                exact mul_le_mul h1 hYc_rpow (by positivity) (by positivity)
          _ = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * (d : ℝ) ^ (1 + ε) *
                  (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by
                calc (subpolyConst δ ε * (d : ℝ) ^ ε) * ((jlSpaceConst : ℝ) * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)
                      = (subpolyConst δ ε * (jlSpaceConst : ℝ)) * ((d : ℝ) ^ ε * (d : ℝ)) *
                        (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ) := by ring
                  _ = _ := by rw [hd_rpow_eq]
      · intro ω
        rw [ConcreteANN.queryTime_holderWrap]
        have hq := queryTime_buildTopLp_le hp'_gt2 hd hkCov1 (by linarith : 0 < 2 * r) Y hYne ω
        have hdom := outerQueryFactor_pow_le_dim hd5 hp'_gt2 le_rfl
        have hlog1 : Nat.log 2 Y.card + 1 ≤ Nat.log 2 X.card + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right hYcard) 1
        set L := Nat.log 2 X.card + 1
        have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
        have hqX : (buildTopLp hp'_gt2 hd hkCov1 (by linarith : 0 < 2 * r) Y hYne ω).queryTime ≤
            (Nat.ceil (subpolyConst 1 1) * d) * (jlQueryConst * (d * L + L ^ 2)) :=
          hq.trans (Nat.mul_le_mul hdom (Nat.mul_le_mul_left jlQueryConst
            (Nat.add_le_add (Nat.mul_le_mul_left d hlog1) (Nat.pow_le_pow_left hlog1 2))))
        have hstep2 : d * (d * L + L ^ 2) ≤ 2 * (d * L) ^ 2 := dim_query_step_le hd hL
        calc (buildTopLp hp'_gt2 hd hkCov1 (by linarith : 0 < 2 * r) Y hYne ω).queryTime
              ≤ (Nat.ceil (subpolyConst 1 1) * d) * (jlQueryConst * (d * L + L ^ 2)) := hqX
          _ = Nat.ceil (subpolyConst 1 1) * jlQueryConst * (d * (d * L + L ^ 2)) := by ring
          _ ≤ Nat.ceil (subpolyConst 1 1) * jlQueryConst * (2 * (d * L) ^ 2) :=
                Nat.mul_le_mul_left _ hstep2
          _ = 2 * Nat.ceil (subpolyConst 1 1) * jlQueryConst * (d * L) ^ 2 := by ring

/-! ### 4. Main Theorem `thm:ANN-for-l_p` (`intro.tex:43-58`, `ANN.tex:69-293`) -/

/-- Main Theorem `thm:ANN-for-l_p` (`intro.tex:43-58`, `ANN.tex:69-293`): there exist absolute
constants $C_{\mathrm{approx}}, C_{\mathrm{sp}}, C_{\mathrm{q}}, a_{\mathrm{sp}}, b_{\mathrm{sp}},
a_{\mathrm{q}}$ (completely independent of $p, d, r, n$) such that for every $p > 2$, $d \ge 1$,
$r > 0$, and finite nonempty dataset $X \subset \ell_p^d$ of size $n = |X|$, there exists a
measurable randomized $(c, r)$-ANN concrete data structure on `ConcreteANN d` with
$c \le p^{C_{\mathrm{approx}} + \log_2 \log_2 p}$, worst-case space and preprocessing time at most
$C_{\mathrm{sp}} d^{a_{\mathrm{sp}}} n^{b_{\mathrm{sp}}}$, and worst-case query time at most
$C_{\mathrm{q}} (d (\lfloor \log_2 n \rfloor + 1))^{a_{\mathrm{q}}}$. -/
theorem thm_ANN_for_lp :
    ∃ (C_approx : ℝ) (C_sp C_q a_sp b_sp a_q : ℕ),
      ∀ {p : ℝ} {d : ℕ}, 2 < p → [Fact (1 ≤ ENNReal.ofReal p)] → 1 ≤ d →
        ∀ {r : ℝ}, 0 < r → ∀ (X : Finset (LpSpace p d)), X.Nonempty →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ) (c : ℝ) (build : Ω → ConcreteANN d),
          IsMeasurableRandomizedANN μ X c r build ∧
          c ≤ p ^ (C_approx + Real.logb 2 (Real.logb 2 p)) ∧
          (∀ ω, (build ω).space ≤ C_sp * d ^ a_sp * X.card ^ b_sp) ∧
          (∀ ω, (build ω).preprocTime ≤ C_sp * d ^ a_sp * X.card ^ b_sp) ∧
          (∀ ω, (build ω).queryTime ≤ C_q * (d * (Nat.log 2 X.card + 1)) ^ a_q) := by
  refine ⟨10, Nat.ceil (subpolyConst 1 1) * jlSpaceConst,
    2 * Nat.ceil (subpolyConst 1 1) * jlQueryConst, 2, jlSpaceExp + 1, 2, ?_⟩
  intro p d hp _ hd r hr X hX
  obtain ⟨Ω, hM, μ, hP, c, build, hann, happrox, hspace, hpreproc, hquery⟩ :=
    unified_lp_ann one_pos le_rfl one_pos hp hd hr X hX
  have hlog1 : Real.logb 2 (1 / (1 : ℝ)) = 0 := by norm_num
  rw [hlog1, add_zero] at happrox
  have hC_le : subpolyConst 1 1 * (jlSpaceConst : ℝ) ≤
      ((Nat.ceil (subpolyConst 1 1) * jlSpaceConst : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hd_pow : (d : ℝ) ^ ((1 : ℝ) + 1) = ((d ^ 2 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
  have hn_pow : (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + 1) = ((X.card ^ (jlSpaceExp + 1) : ℕ) : ℝ) := by
    rw [show (jlSpaceExp : ℝ) + 1 = ((jlSpaceExp + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Nat.cast_pow]
  refine ⟨Ω, hM, μ, hP, c, build, hann, happrox, ?_, ?_, hquery⟩
  · intro ω
    have hsp := hspace ω
    rw [hd_pow, hn_pow] at hsp
    have hcast : ((build ω).space : ℝ) ≤
        ((Nat.ceil (subpolyConst 1 1) * jlSpaceConst *
          d ^ 2 * X.card ^ (jlSpaceExp + 1) : ℕ) : ℝ) := by
      refine hsp.trans ?_
      push_cast
      have h1 := mul_le_mul_of_nonneg_right hC_le (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ (X.card : ℝ) ^ (jlSpaceExp + 1))
      simpa only [mul_assoc, Nat.cast_mul, Nat.cast_pow] using h2
    exact_mod_cast hcast
  · intro ω
    have hpr := hpreproc ω
    rw [hd_pow, hn_pow] at hpr
    have hcast : ((build ω).preprocTime : ℝ) ≤
        ((Nat.ceil (subpolyConst 1 1) * jlSpaceConst *
          d ^ 2 * X.card ^ (jlSpaceExp + 1) : ℕ) : ℝ) := by
      refine hpr.trans ?_
      push_cast
      have h1 := mul_le_mul_of_nonneg_right hC_le (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ (X.card : ℝ) ^ (jlSpaceExp + 1))
      simpa only [mul_assoc, Nat.cast_mul, Nat.cast_pow] using h2
    exact_mod_cast hcast

/-! ### 5. Remark 1 (`ANN.tex:295-297`) and Remark 2 (`rem:ANN_General_Norms`, `ANN.tex:299-301`) -/

/-- Remark 1 (`ANN.tex:295-297`): modifying the sparse-cover parameter from $\log_2 p$ to
$(\log_2 p) / \delta$ for $0 < \delta < 1$ yields approximation at most
$p^{10 + \log_2(1/\delta) + \log_2 \log_2 p}$, worst-case space and preprocessing time at most
$C(\delta, \varepsilon) d^{1 + \varepsilon} n^{\mathrm{jlSpaceExp} + \delta}$ for every
$\varepsilon > 0$ (matching `JLBase`'s $O(d n^{\mathrm{jlSpaceExp}})$ up to subpolynomial factors
in $d$ and an $n^\delta$ factor), and query time $\mathrm{poly}(d \log n)$. -/
theorem remark1_space_tradeoff {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ (C_sp : ℝ) (C_q : ℕ), 0 < C_sp ∧
      ∀ {p : ℝ} {d : ℕ}, 2 < p → [Fact (1 ≤ ENNReal.ofReal p)] → 1 ≤ d →
        ∀ {r : ℝ}, 0 < r → ∀ (X : Finset (LpSpace p d)), X.Nonempty →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (_ : IsProbabilityMeasure μ) (c : ℝ) (build : Ω → ConcreteANN d),
          IsMeasurableRandomizedANN μ X c r build ∧
          c ≤ p ^ (10 + Real.logb 2 (1 / δ) + Real.logb 2 (Real.logb 2 p)) ∧
          (∀ ω, ((build ω).space : ℝ) ≤
            C_sp * (d : ℝ) ^ (1 + ε) * (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)) ∧
          (∀ ω, ((build ω).preprocTime : ℝ) ≤
            C_sp * (d : ℝ) ^ (1 + ε) * (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + δ)) ∧
          (∀ ω, (build ω).queryTime ≤ C_q * (d * (Nat.log 2 X.card + 1)) ^ 2) := by
  have hCpos : 0 < subpolyConst δ ε * (jlSpaceConst : ℝ) := by
    have h1 : 1 ≤ subpolyConst δ ε := subpolyConst_ge_one δ ε
    have h2 : (0 : ℝ) < (jlSpaceConst : ℝ) := by rw [jlSpaceConst_def]; positivity
    positivity
  refine ⟨subpolyConst δ ε * (jlSpaceConst : ℝ),
    2 * Nat.ceil (subpolyConst 1 1) * jlQueryConst, hCpos, ?_⟩
  intro p d hp _ hd r hr X hX
  exact unified_lp_ann hδ hδ1.le hε hp hd hr X hX

/-- Remark 2 (`rem:ANN_General_Norms`, `ANN.tex:299-301`): in any normed space $E$, replacing the
$n$ per-point ball sub-structures by a $(4 \lceil 1/\delta \rceil - 2, 2 c_{\mathrm{base}} r)$-
sparse cover ($0 < \delta < 1$) yields a two-stage randomized ANN query map succeeding with
probability at least $2/3$, inflates cluster diameters by at most
$\beta = 4 \lceil 1/\delta \rceil - 2 \le 6 / \delta = O(\delta^{-1})$, and reduces total cluster
space from $A n^{\alpha + 1}$ to $2 \lceil 1/\delta \rceil A n^{\alpha + \delta}$ (shaving a
factor $n^{1 - \delta} / (2 \lceil 1/\delta \rceil)$). -/
theorem remark2_general_norms_space_shaving
    {E : Type*} [SeminormedAddCommGroup E]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (X : Finset E) (hX : X.Nonempty)
    {δ cBase cSub r A α : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hcBase : 1 ≤ cBase) (hr : 0 < r) (hA : 0 ≤ A) (hα : 1 ≤ α)
    (queryBase : Ω₁ → E → E)
    (hbase_mem : ∀ ω₁ q, queryBase ω₁ q ∈ X)
    (hbase_meas : ∀ q x, MeasurableSet {ω₁ | queryBase ω₁ q = x})
    (hbase_prob : ∀ q, HasNearNeighborIn X q r →
      (5 / 6 : ℝ) ≤ μ₁.real {ω₁ | queryBase ω₁ q ∈ X ∧ dist q (queryBase ω₁ q) ≤ cBase * r})
    (querySub : ∀ S : Finset E, S.Nonempty → S ⊆ X → Ω₂ → E → E)
    (spaceSub : ∀ S : Finset E, S.Nonempty → S ⊆ X → ℝ)
    (hsub_mem : ∀ S hSne hS ω₂ q, querySub S hSne hS ω₂ q ∈ S)
    (hsub_meas : ∀ S hSne hS q x, MeasurableSet {ω₂ | querySub S hSne hS ω₂ q = x})
    (hsub_prob : ∀ S hSne hS,
      (∀ u ∈ S, ∀ v ∈ S, dist u v ≤ (4 * (Nat.ceil (1 / δ) : ℝ) - 2) * (2 * cBase * r)) →
      ∀ q, HasNearNeighborIn S q r →
        (5 / 6 : ℝ) ≤ μ₂.real
          {ω₂ | querySub S hSne hS ω₂ q ∈ S ∧ dist q (querySub S hSne hS ω₂ q) ≤ cSub * r})
    (hsub_space : ∀ S hSne hS, spaceSub S hSne hS ≤ A * (S.card : ℝ) ^ α) :
    let k := Nat.ceil (1 / δ)
    let β : ℝ := 4 * (k : ℝ) - 2
    ∃ (𝒮 : Finset (Finset E)) (h𝒮 : IsSparseCover X β (2 * cBase * r) 𝒮)
      (h𝒮_ne : ∀ S ∈ 𝒮, S.Nonempty) (query : Ω₁ × Ω₂ → E → E),
      β ≤ 6 / δ ∧
      (∀ ω q, query ω q ∈ X) ∧
      (∀ q z, MeasurableSet {ω | query ω q = z}) ∧
      (∀ q, HasNearNeighborIn X q r →
        (2 / 3 : ℝ) ≤ (μ₁.prod μ₂).real {ω | query ω q ∈ X ∧ dist q (query ω q) ≤ cSub * r}) ∧
      (∑ S : {S // S ∈ 𝒮},
          spaceSub S.val (h𝒮_ne S.val S.prop)
            (((isSparseCover_iff X β (2 * cBase * r) 𝒮).mp h𝒮).1 S.val S.prop) ≤
        2 * (k : ℝ) * A * (X.card : ℝ) ^ (α + δ)) := by
  classical
  dsimp only
  set k := Nat.ceil (1 / δ)
  set β : ℝ := 4 * (k : ℝ) - 2
  have hr2 : 0 < 2 * cBase * r := by positivity
  obtain ⟨𝒮, hcov, hne, hcharge⟩ := exists_sparseCover_general_shaving X hX hδ hr2
  have hcov' := (isSparseCover_iff X β (2 * cBase * r) 𝒮).mp hcov
  let query : Ω₁ × Ω₂ → E → E := fun ω q ↦
    let x := queryBase ω.1 q
    have hx : x ∈ X := hbase_mem ω.1 q
    let S := Classical.choose (hcov'.2.2 x hx)
    have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 x hx)).1
    querySub S (hne S hSmem) (hcov'.1 S hSmem) ω.2 q
  refine ⟨𝒮, hcov, hne, query, ?_, ?_, ?_, ?_, ?_⟩
  · have h1δ : 1 < 1 / δ := (one_lt_div hδ).mpr hδ1
    have hk_lt : (k : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by linarith)
    have hdiv : 6 / δ = 6 * (1 / δ) := by ring
    dsimp only [β]
    linarith
  · intro ω q
    dsimp only [query]
    have hx : queryBase ω.1 q ∈ X := hbase_mem ω.1 q
    set S := Classical.choose (hcov'.2.2 (queryBase ω.1 q) hx)
    have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 (queryBase ω.1 q) hx)).1
    exact hcov'.1 S hSmem (hsub_mem S (hne S hSmem) (hcov'.1 S hSmem) ω.2 q)
  · intro q z
    let Bz : E → Set Ω₂ := fun x ↦
      if hx : x ∈ X then
        let S := Classical.choose (hcov'.2.2 x hx)
        have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 x hx)).1
        {ω₂ | querySub S (hne S hSmem) (hcov'.1 S hSmem) ω₂ q = z}
      else ∅
    have hEq : {ω : Ω₁ × Ω₂ | query ω q = z} =
        ⋃ x ∈ X, {ω₁ | queryBase ω₁ q = x} ×ˢ Bz x := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
      constructor
      · intro hqz
        refine ⟨queryBase ω₁ q, hbase_mem ω₁ q, rfl, ?_⟩
        simp only [Bz, hbase_mem ω₁ q, ↓reduceDIte, Set.mem_ofPred_eq]
        exact hqz
      · rintro ⟨x, hx, hbx, hω₂⟩
        simp only [Bz, hx, ↓reduceDIte, Set.mem_ofPred_eq] at hω₂
        dsimp only [query]
        subst hbx
        exact hω₂
    rw [hEq]
    refine Finset.measurableSet_biUnion X fun x hx ↦ (hbase_meas q x).prod ?_
    simp only [Bz, hx, ↓reduceDIte]
    set S := Classical.choose (hcov'.2.2 x hx)
    have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 x hx)).1
    exact hsub_meas S (hne S hSmem) (hcov'.1 S hSmem) q z
  · intro q hq
    obtain ⟨xStar, hxStar, hdx⟩ := (hasNearNeighborIn_iff X q r).mp hq
    let Bset : E → Set Ω₂ := fun x ↦
      if hx : x ∈ X then
        let S := Classical.choose (hcov'.2.2 x hx)
        have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 x hx)).1
        {ω₂ | querySub S (hne S hSmem) (hcov'.1 S hSmem) ω₂ q ∈ S ∧
          dist q (querySub S (hne S hSmem) (hcov'.1 S hSmem) ω₂ q) ≤ cSub * r}
      else ∅
    have hB_meas : ∀ x ∈ X, dist q x ≤ cBase * r → MeasurableSet (Bset x) := fun x hx _ ↦ by
      simp only [Bset, hx, ↓reduceDIte]
      set S := Classical.choose (hcov'.2.2 x hx)
      have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 x hx)).1
      have hEq : {ω₂ | querySub S (hne S hSmem) (hcov'.1 S hSmem) ω₂ q ∈ S ∧
            dist q (querySub S (hne S hSmem) (hcov'.1 S hSmem) ω₂ q) ≤ cSub * r} =
          ⋃ z ∈ S.filter (fun z ↦ dist q z ≤ cSub * r),
            {ω₂ | querySub S (hne S hSmem) (hcov'.1 S hSmem) ω₂ q = z} := by
        ext ω₂; simp
      rw [hEq]
      exact Finset.measurableSet_biUnion _ fun z _ ↦ hsub_meas S (hne S hSmem) (hcov'.1 S hSmem) q z
    have hchain := measureReal_prod_chain μ₁ μ₂ X (fun ω₁ ↦ queryBase ω₁ q)
      (fun x _ ↦ hbase_meas q x) (fun x ↦ dist q x ≤ cBase * r) Bset hB_meas
      (pA := 5 / 6) (pB := 5 / 6) (by norm_num) (hbase_prob q hq)
      (fun x hx hdist_x ↦ by
        simp only [Bset, hx, ↓reduceDIte]
        set S := Classical.choose (hcov'.2.2 x hx)
        have hSspec := Classical.choose_spec (hcov'.2.2 x hx)
        have hnearS : HasNearNeighborIn S q r := by
          rw [hasNearNeighborIn_iff]
          refine ⟨xStar, hSspec.2 (mem_metricBallIn_iff.mpr ⟨hxStar, ?_⟩), hdx⟩
          have htri := dist_triangle x q xStar
          rw [dist_comm x q, dist_comm q xStar] at htri
          have hr_le : r ≤ cBase * r := le_mul_of_one_le_left hr.le hcBase
          linarith
        exact hsub_prob S (hne S hSspec.1) (hcov'.1 S hSspec.1) (hcov'.2.1 S hSspec.1) q hnearS)
    have h23 : (2 / 3 : ℝ) ≤ (5 / 6 : ℝ) * (5 / 6 : ℝ) := by norm_num
    refine (h23.trans hchain).trans (measureReal_mono ?_)
    rintro ⟨ω₁, ω₂⟩ ⟨hx, _, hBω⟩
    simp only [Bset, hx, ↓reduceDIte] at hBω
    have hx' : queryBase ω₁ q ∈ X := hbase_mem ω₁ q
    set S := Classical.choose (hcov'.2.2 (queryBase ω₁ q) hx')
    have hSmem : S ∈ 𝒮 := (Classical.choose_spec (hcov'.2.2 (queryBase ω₁ q) hx')).1
    exact ⟨hcov'.1 S hSmem hBω.1, hBω.2⟩
  · calc ∑ S : {S // S ∈ 𝒮}, spaceSub S.val (hne S.val S.prop) (hcov'.1 S.val S.prop)
          ≤ ∑ S : {S // S ∈ 𝒮}, A * (S.val.card : ℝ) ^ α :=
            Finset.sum_le_sum fun S _ ↦ hsub_space S.val (hne S.val S.prop) (hcov'.1 S.val S.prop)
      _ = A * ∑ S ∈ 𝒮, (S.card : ℝ) ^ α := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort 𝒮 (fun S ↦ (S.card : ℝ) ^ α)]
      _ ≤ A * (2 * (k : ℝ) * (X.card : ℝ) ^ (α + δ)) :=
            mul_le_mul_of_nonneg_left (hcharge α hα) hA
      _ = 2 * (k : ℝ) * A * (X.card : ℝ) ^ (α + δ) := by ring

/-! ### 6. Public Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `thm_ANN_for_lp`: instantiates the main theorem on a concrete
2-point dataset in $\ell_3^8$ with radius $r = 1$. -/
theorem thm_ANN_for_lp_nonvacuous :
    ∃ (C_approx : ℝ) (C_sp C_q a_sp b_sp a_q : ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (c : ℝ) (build : Ω → ConcreteANN 8),
      have _ : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := fact_one_le_ofReal (by norm_num)
      let x₀ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 0)
      let x₁ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 1)
      let X : Finset (LpSpace 3 8) := {x₀, x₁}
      IsMeasurableRandomizedANN μ X c 1 build ∧
      c ≤ (3 : ℝ) ^ (C_approx + Real.logb 2 (Real.logb 2 3)) ∧
      (∀ ω, (build ω).space ≤ C_sp * 8 ^ a_sp * X.card ^ b_sp) ∧
      (∀ ω, (build ω).preprocTime ≤ C_sp * 8 ^ a_sp * X.card ^ b_sp) ∧
      (∀ ω, (build ω).queryTime ≤ C_q * (8 * (Nat.log 2 X.card + 1)) ^ a_q) := by
  obtain ⟨C_approx, C_sp, C_q, a_sp, b_sp, a_q, hmain⟩ := thm_ANN_for_lp
  have _ : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := fact_one_le_ofReal (by norm_num)
  let x₀ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 0)
  let x₁ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 1)
  let X : Finset (LpSpace 3 8) := {x₀, x₁}
  have hX : X.Nonempty := ⟨x₀, Finset.mem_insert_self x₀ _⟩
  obtain ⟨Ω, hM, μ, hP, c, build, h1, h2, h3, h4, h5⟩ :=
    hmain (p := 3) (d := 8) (by norm_num) (by norm_num) (r := 1) one_pos X hX
  exact ⟨C_approx, C_sp, C_q, a_sp, b_sp, a_q, Ω, hM, μ, hP, c, build, h1, h2, h3, h4, h5⟩

/-- Non-vacuity witness for `claim_Space_Analysis` on a concrete 2-point dataset at level $i = 1$
($\ell_4^8$) with $p = 4$ and $r = 1$. -/
theorem claim_Space_Analysis_nonvacuous :
    ∃ D : ℕ, 2 < D ∧
      let x₀ : LpSpace (outerExp 1) 8 := WithLp.toLp (ENNReal.ofReal (outerExp 1)) (fun _ ↦ 0)
      let x₁ : LpSpace (outerExp 1) 8 := WithLp.toLp (ENNReal.ofReal (outerExp 1)) (fun _ ↦ 1)
      let Y : Finset (LpSpace (outerExp 1) 8) := {x₀, x₁}
      have hY : Y.Nonempty := ⟨x₀, Finset.mem_insert_self x₀ _⟩
      let kCov := Nat.ceil (Real.logb 2 (4 : ℝ))
      have hkCov : 1 ≤ kCov := by
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            Real.logb_rpow (by norm_num) (by norm_num)]
        have hceil := Nat.le_ceil (Real.logb 2 (4 : ℝ))
        exact (Nat.one_le_cast (α := ℝ)).mp (by dsimp only [kCov]; linarith [h4, hceil])
      ∀ ω : OuterSpace 8 Y.card 1,
        ((buildOuter (by norm_num : 1 ≤ 8) hkCov one_pos 1 Y hY le_rfl ω).space : ℝ) ≤
          outerSpaceFactor 8 kCov ^ 1 * ((jlSpaceConst : ℝ) * (8 : ℝ)) *
            (Y.card : ℝ) ^ ((D : ℝ) + (1 : ℝ) / Real.logb 2 4) := by
  obtain ⟨D, hD, hclaim⟩ := claim_Space_Analysis
  refine ⟨D, hD, ?_⟩
  dsimp only
  intro ω
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    (hclaim (p := 4) (d := 8) (by norm_num) (by norm_num) one_pos 1 _
      ⟨_, Finset.mem_insert_self _ _⟩ le_rfl ω).1

/-- Non-vacuity witness for `remark1_space_tradeoff` on a concrete 2-point dataset at
$\delta = 1/2$, $\varepsilon = 1/2$, $p = 3$, $d = 8$, $r = 1$. -/
theorem remark1_space_tradeoff_nonvacuous :
    ∃ (C_sp : ℝ) (C_q : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (c : ℝ) (build : Ω → ConcreteANN 8),
      0 < C_sp ∧
      have _ : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := fact_one_le_ofReal (by norm_num)
      let x₀ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 0)
      let x₁ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 1)
      let X : Finset (LpSpace 3 8) := {x₀, x₁}
      X.card = 2 ∧
      IsMeasurableRandomizedANN μ X c 1 build ∧
      c ≤ (3 : ℝ) ^ (10 + Real.logb 2 (1 / (1 / 2 : ℝ)) + Real.logb 2 (Real.logb 2 3)) ∧
      (∀ ω, ((build ω).space : ℝ) ≤
        C_sp * (8 : ℝ) ^ (1 + (1 / 2 : ℝ)) * (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + (1 / 2 : ℝ))) ∧
      (∀ ω, ((build ω).preprocTime : ℝ) ≤
        C_sp * (8 : ℝ) ^ (1 + (1 / 2 : ℝ)) * (X.card : ℝ) ^ ((jlSpaceExp : ℝ) + (1 / 2 : ℝ))) ∧
      (∀ ω, (build ω).queryTime ≤ C_q * (8 * (Nat.log 2 X.card + 1)) ^ 2) := by
  obtain ⟨C_sp, C_q, hCpos, hrem⟩ :=
    remark1_space_tradeoff (δ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have _ : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := fact_one_le_ofReal (by norm_num)
  let x₀ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 0)
  let x₁ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 1)
  let X : Finset (LpSpace 3 8) := {x₀, x₁}
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : LpSpace 3 8 ↦ WithLp.ofLp v ⟨0, by norm_num⟩) h
    norm_num [x₀, x₁] at h0
  have hcard : X.card = 2 := Finset.card_pair hne
  obtain ⟨Ω, hM, μ, hP, c, build, hann, happrox, hsp, hpr, hq⟩ :=
    hrem (p := 3) (d := 8) (by norm_num) (by norm_num) one_pos X ⟨x₀, Finset.mem_insert_self x₀ _⟩
  exact ⟨C_sp, C_q, Ω, hM, μ, hP, c, build, hCpos, hcard, hann, happrox, hsp, hpr, hq⟩

/-- Non-vacuity witness for `remark2_general_norms_space_shaving`: instantiates all hypotheses
jointly on a concrete 2-point dataset in $\ell_3^8$ with $\delta = 1/2$, $r = 1$, using
2-repetition amplified `buildGridANN` base and cluster sub-structures. -/
theorem remark2_general_norms_space_shaving_nonvacuous :
    have _ : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := fact_one_le_ofReal (by norm_num)
    let x₀ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 0)
    let x₁ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 1)
    let X : Finset (LpSpace 3 8) := {x₀, x₁}
    let μ : Measure (Fin 2 → GridShiftSpace 8) := Measure.pi fun _ : Fin 2 ↦ gridShiftMeasure 8
    let k := Nat.ceil (1 / (1 / 2 : ℝ))
    let β : ℝ := 4 * (k : ℝ) - 2
    let cG : ℝ := 3 * (8 : ℝ) ^ 2
    ∃ (𝒮 : Finset (Finset (LpSpace 3 8)))
      (query : (Fin 2 → GridShiftSpace 8) × (Fin 2 → GridShiftSpace 8) →
        LpSpace 3 8 → LpSpace 3 8),
      X.card = 2 ∧
      IsSparseCover X β (2 * cG * 1) 𝒮 ∧
      (∀ S ∈ 𝒮, S.Nonempty) ∧
      β ≤ 6 / (1 / 2 : ℝ) ∧
      (∀ ω q, query ω q ∈ X) ∧
      (∀ q z, MeasurableSet {ω | query ω q = z}) ∧
      (∀ q, HasNearNeighborIn X q 1 →
        (2 / 3 : ℝ) ≤ (μ.prod μ).real {ω | query ω q ∈ X ∧ dist q (query ω q) ≤ cG * 1}) := by
  have _ : Fact (1 ≤ ENNReal.ofReal (3 : ℝ)) := fact_one_le_ofReal (by norm_num)
  have _ : IsProbabilityMeasure (gridShiftMeasure 8) :=
    isProbabilityMeasure_gridShiftMeasure (by norm_num)
  let x₀ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 0)
  let x₁ : LpSpace 3 8 := WithLp.toLp (ENNReal.ofReal 3) (fun _ ↦ 1)
  let X : Finset (LpSpace 3 8) := {x₀, x₁}
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : LpSpace 3 8 ↦ WithLp.ofLp v ⟨0, by norm_num⟩) h
    norm_num [x₀, x₁] at h0
  have hcard : X.card = 2 := Finset.card_pair hne
  have hX : X.Nonempty := ⟨x₀, Finset.mem_insert_self x₀ _⟩
  let cG : ℝ := 3 * (8 : ℝ) ^ 2
  let μ : Measure (Fin 2 → GridShiftSpace 8) := Measure.pi fun _ : Fin 2 ↦ gridShiftMeasure 8
  have hBase56 := isMeasurableRandomizedANNWithProb_five_sixths_of_repeat_two
    (p := 3) (by norm_num) (Finset.mem_insert_self x₀ {x₁})
    (isMeasurableRandomizedANN_buildGridANN (p := 3) (d := 8) (by norm_num) (by norm_num) X hX
      one_pos)
  have hBase' := (isMeasurableRandomizedANNWithProb_iff μ X cG 1 (5 / 6) _).mp hBase56
  let queryBase : (Fin 2 → GridShiftSpace 8) → LpSpace 3 8 → LpSpace 3 8 := fun ω q ↦
    (buildRepeatAmplify cG 1 x₀ 2 (buildGridANN X hX 1) ω).evalLp 3 q
  let querySub : ∀ S : Finset (LpSpace 3 8), S.Nonempty → S ⊆ X →
      (Fin 2 → GridShiftSpace 8) → LpSpace 3 8 → LpSpace 3 8 := fun S hSne _ ω q ↦
    (buildRepeatAmplify cG 1 hSne.choose 2 (buildGridANN S hSne 1) ω).evalLp 3 q
  let spaceSub : ∀ S : Finset (LpSpace 3 8), S.Nonempty → S ⊆ X → ℝ := fun S _ _ ↦
    (S.card : ℝ)
  have hSub56 : ∀ (S : Finset (LpSpace 3 8)) (hSne : S.Nonempty),
      IsMeasurableRandomizedANNWithProb μ S cG 1 (5 / 6)
        (buildRepeatAmplify cG 1 hSne.choose 2 (buildGridANN S hSne 1)) := fun S hSne ↦
    isMeasurableRandomizedANNWithProb_five_sixths_of_repeat_two (p := 3) (by norm_num)
      hSne.choose_spec
      (isMeasurableRandomizedANN_buildGridANN (p := 3) (d := 8) (by norm_num) (by norm_num)
        S hSne one_pos)
  obtain ⟨𝒮, h𝒮, h𝒮_ne, query, hβ, hmem, hmeas, hprob, _⟩ :=
    remark2_general_norms_space_shaving (μ₁ := μ) (μ₂ := μ) X hX
      (δ := 1 / 2) (cBase := cG) (cSub := cG) (r := 1) (A := 1) (α := 1)
      (by norm_num) (by norm_num) (by dsimp [cG]; norm_num) one_pos (by norm_num) le_rfl
      queryBase hBase'.2.2.1 hBase'.2.2.2.1 hBase'.2.2.2.2
      querySub spaceSub
      (fun S hSne _ ↦ ((isMeasurableRandomizedANNWithProb_iff μ S cG 1 (5 / 6) _).mp
        (hSub56 S hSne)).2.2.1)
      (fun S hSne _ ↦ ((isMeasurableRandomizedANNWithProb_iff μ S cG 1 (5 / 6) _).mp
        (hSub56 S hSne)).2.2.2.1)
      (fun S hSne _ _ ↦ ((isMeasurableRandomizedANNWithProb_iff μ S cG 1 (5 / 6) _).mp
        (hSub56 S hSne)).2.2.2.2)
      (fun S _ _ ↦ by dsimp [spaceSub]; rw [Real.rpow_one, one_mul])
  exact ⟨𝒮, query, hcard, h𝒮, h𝒮_ne, hβ, hmem, hmeas, hprob⟩

end Papers.arxiv_2603_21148

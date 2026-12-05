module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Mathlib.Analysis.Convex.Body
public import Papers.arxiv_2606_23556.Approximation
public import Papers.arxiv_2606_23556.Exponential
public import Papers.arxiv_2606_23556.Gaussian

/-!
# Combined Relative Taylor Approximation Theorems and Witnesses

This module combines the non-vanishing theorems (`gaussian_integral_ne_zero` and
`exponential_integral_ne_zero`) with the quantitative Taylor approximation machinery
(`Approximation`) for Alexander Barvinok, *Computing Gaussian and exponential integrals in
$\mathbb{R}^n$* (`arXiv:2606.23556v3`).

## Main declarations

* `Papers.«arxiv-2606.23556».expectationParam_add_const`: constant-shift transformation for
  `expectationParam` (Section 2.3 WLOG normalization `ϕ i 0 = 0`).
* `Papers.«arxiv-2606.23556».gaussian_relative_taylor_approx` and
  `Papers.«arxiv-2606.23556».log_max_exp_mul_two_pow_le`: combined Gaussian relative Taylor
  approximation theorem with explicit moment recurrence and logarithmic degree bound
  (Sections 1.2, 2.4, and Theorem 2.5).
* `Papers.«arxiv-2606.23556».exponential_relative_taylor_approx`: combined symmetric exponential
  relative Taylor approximation theorem for general complex-valued sparse `ℓ¹`-Lipschitz functions
  (Sections 1.3, 2.6, and Theorem 2.7).
* `Papers.«arxiv-2606.23556».witness_gaussian_integral_ne_zero`,
  `Papers.«arxiv-2606.23556».witness_gaussian_relative_taylor_approx`,
  `Papers.«arxiv-2606.23556».witness_exponential_integral_ne_zero`, and
  `Papers.«arxiv-2606.23556».witness_exponential_relative_taylor_approx`: joint intended-domain
  non-vacuity witnesses on `Fin 4 → ℝ` and `ConvexBody (EuclideanSpace ℝ (Fin 10))`.

## Source correspondence

Corresponds to `lipschitz.tex` (`arXiv:2606.23556v3`):

* Section 1.2 (lines 114–122), Section 2.4, and Theorem 2.5 (lines 226–274):
  `Papers.«arxiv-2606.23556».gaussian_relative_taylor_approx`,
  `Papers.«arxiv-2606.23556».log_max_exp_mul_two_pow_le`.
* Section 1.3 (lines 153–158), Section 2.6, and Theorem 2.7 (lines 276–309):
  `Papers.«arxiv-2606.23556».exponential_relative_taylor_approx`.
* Section 2.3 WLOG shift remark (lines 73–75 and 214):
  `Papers.«arxiv-2606.23556».expectationParam_add_const`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Section 2.3 WLOG constant-shift identity -/

/-- Shifting each function `ϕ i` by a constant `a i` multiplies `expectationParam μ ϕ lam` by
`Complex.exp (lam * ∑ i : Fin m, a i)`. -/
theorem expectationParam_add_const {n m : ℕ} (μ : Measure (Fin n → ℝ))
    (ϕ : Fin m → (Fin n → ℝ) → ℂ) (a : Fin m → ℂ) (lam : ℂ) :
    expectationParam μ (fun i x ↦ ϕ i x + a i) lam =
      Complex.exp (lam * ∑ i : Fin m, a i) * expectationParam μ ϕ lam := by
  rw [expectationParam_def, expectationParam_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Finset.sum_add_distrib, mul_add, add_comm (lam * ∑ i : Fin m, ϕ i x), Complex.exp_add]

/-! ### Sections 1.2, 2.4 & Theorem 2.5: Combined Gaussian relative Taylor approximation -/

/-- Logarithmic bound for `M = max (Real.exp (m : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) 3`, matching the
degree scaling `k = O_ρ(ln(m + n) - ln ε)`. -/
theorem log_max_exp_mul_two_pow_le (m n : ℕ) :
    Real.log (max (Real.exp (m : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) 3) ≤
      max ((m : ℝ) + ((n : ℝ) / 2) * Real.log 2) (Real.log 3) := by
  let a : ℝ := Real.exp (m : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)
  have ha_pos : 0 < a := by positivity
  have hlog_a : Real.log a = (m : ℝ) + ((n : ℝ) / 2) * Real.log 2 := by
    dsimp only [a]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_exp, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog_max : Real.log (max a 3) = max (Real.log a) (Real.log 3) := by
    rcases le_total a 3 with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log ha_pos h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log (by norm_num) h)]
  exact le_of_eq (hlog_max.trans (by rw [hlog_a]))

private lemma isL2Lipschitz_mul_sum_of_sharesCoord_bound {n m : ℕ} {c ρ : ℝ}
    (hρ : 1 < ρ) (hc : 1 ≤ c) {ϕ : Fin m → (Fin n → ℝ) → ℂ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i) (hlip : ∀ i : Fin m, IsL2Lipschitz (L i) (ϕ i))
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin m,
      (∑ i ∈ @Finset.filter (Fin m) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * ρ * c))
    {w : ℂ} (hw : ‖w‖ ≤ √ρ) :
    IsL2Lipschitz (√(m : ℝ)) (fun x ↦ w * ∑ i : Fin m, ϕ i x) := by
  classical
  have hρ_pos : 0 < ρ := by linarith
  have hc_pos : 0 < c := by linarith
  let L_eff : Fin m → ℝ := fun i ↦ if (coordSupport (ϕ i)).Nonempty then L i else 0
  have hL_eff0 : ∀ i : Fin m, 0 ≤ L_eff i := fun i ↦ by
    dsimp only [L_eff]
    split_ifs
    · exact hL0 i
    · exact le_rfl
  have hL_eff_sq : ∀ i : Fin m, L_eff i ^ 2 ≤ 1 / (64 * ρ * c) := by
    intro i
    dsimp only [L_eff]
    by_cases hi : (coordSupport (ϕ i)).Nonempty
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      have hmem : i ∈ @Finset.filter (Fin m) (fun k ↦ SharesCoord (ϕ k) (ϕ i))
          (Classical.decPred _) Finset.univ := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [sharesCoord_iff, Finset.not_disjoint_iff]
        obtain ⟨j, hj⟩ := hi
        exact ⟨j, hj, hj⟩
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hmem).trans (hsum i)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_pow two_ne_zero]
      positivity
  have hsum_L_eff : ∑ i : Fin m, L_eff i ^ 2 ≤ (m : ℝ) / (64 * ρ * c) := by
    calc ∑ i : Fin m, L_eff i ^ 2
        ≤ ∑ _i : Fin m, (1 / (64 * ρ * c)) := Finset.sum_le_sum fun i _ ↦ hL_eff_sq i
      _ = (m : ℝ) / (64 * ρ * c) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  intro x y
  let d : Fin m → ℝ := fun i ↦ √(∑ j ∈ coordSupport (ϕ i), (x j - y j) ^ 2)
  have hd0 : ∀ i : Fin m, 0 ≤ d i := fun _ ↦ Real.sqrt_nonneg _
  have hphi_sub : ∀ i : Fin m, ‖ϕ i x - ϕ i y‖ ≤ L_eff i * d i := by
    intro i
    dsimp only [L_eff, d]
    by_cases hi : (coordSupport (ϕ i)).Nonempty
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      exact norm_sub_le_of_isL2Lipschitz_coordSupport (hL0 i) (hlip i) x y
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul]
      have hempty : coordSupport (ϕ i) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
      have heq : ϕ i x = ϕ i y :=
        eq_of_eqOn_coordSupport (ϕ i) fun j hj ↦ (Finset.notMem_empty j (hempty ▸ hj)).elim
      rw [heq, sub_self, norm_zero]
  have hsum_d2 : ∑ i : Fin m, d i ^ 2 ≤ c * l2Norm (x - y) ^ 2 := by
    have hsq_eq : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        d i ^ 2 = ∑ j ∈ coordSupport (ϕ i), (x j - y j) ^ 2 := fun i _ ↦
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ i : Fin m, d i ^ 2
        = ∑ i : Fin m, ∑ j ∈ coordSupport (ϕ i), (x j - y j) ^ 2 :=
          Finset.sum_congr rfl hsq_eq
      _ = ∑ i : Fin m, ∑ j : Fin n,
            (if j ∈ coordSupport (ϕ i) then (x j - y j) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      _ = ∑ j : Fin n, ∑ i : Fin m,
            (if j ∈ coordSupport (ϕ i) then (x j - y j) ^ 2 else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin n,
            ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) *
              (x j - y j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, c * (x j - y j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = c * ∑ j : Fin n, (x - y) j ^ 2 := by
          rw [← Finset.mul_sum]
          rfl
      _ = c * l2Norm (x - y) ^ 2 := by
          rw [l2Norm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) L_eff d
  have hcs_sq :
      (∑ i : Fin m, L_eff i * d i) ^ 2 ≤
        ((m : ℝ) / (64 * ρ)) * l2Norm (x - y) ^ 2 := by
    have hmul := mul_le_mul hsum_L_eff hsum_d2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)
    have heq : ((m : ℝ) / (64 * ρ * c)) * (c * l2Norm (x - y) ^ 2) =
        ((m : ℝ) / (64 * ρ)) * l2Norm (x - y) ^ 2 := by
      field_simp [hc_pos.ne']
    exact hcs.trans (hmul.trans_eq heq)
  have hsum_le : ∑ i : Fin m, L_eff i * d i ≤ √((m : ℝ) / (64 * ρ)) * l2Norm (x - y) := by
    have hlhs : 0 ≤ ∑ i : Fin m, L_eff i * d i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL_eff0 i) (hd0 i)
    calc ∑ i : Fin m, L_eff i * d i
        = √((∑ i : Fin m, L_eff i * d i) ^ 2) := (Real.sqrt_sq hlhs).symm
      _ ≤ √(((m : ℝ) / (64 * ρ)) * l2Norm (x - y) ^ 2) := Real.sqrt_le_sqrt hcs_sq
      _ = √((m : ℝ) / (64 * ρ)) * √(l2Norm (x - y) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = √((m : ℝ) / (64 * ρ)) * l2Norm (x - y) := by
          rw [Real.sqrt_sq (l2Norm_nonneg _)]
  have hsqrt_prod : √ρ * √((m : ℝ) / (64 * ρ)) ≤ √(m : ℝ) := by
    have hmul_eq : √ρ * √((m : ℝ) / (64 * ρ)) = √(m : ℝ) / 8 := by
      rw [← Real.sqrt_mul hρ_pos.le]
      have harg : ρ * ((m : ℝ) / (64 * ρ)) = (m : ℝ) / 64 := by
        field_simp [hρ_pos.ne']
      rw [harg, Real.sqrt_div (Nat.cast_nonneg m),
        show √(64 : ℝ) = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hmul_eq]
    linarith [Real.sqrt_nonneg (m : ℝ)]
  calc ‖w * ∑ i : Fin m, ϕ i x - w * ∑ i : Fin m, ϕ i y‖
      = ‖w‖ * ‖∑ i : Fin m, (ϕ i x - ϕ i y)‖ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    _ ≤ ‖w‖ * ∑ i : Fin m, ‖ϕ i x - ϕ i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg w)
    _ ≤ ‖w‖ * ∑ i : Fin m, L_eff i * d i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hphi_sub i) (norm_nonneg w)
    _ ≤ √ρ * (√((m : ℝ) / (64 * ρ)) * l2Norm (x - y)) :=
        mul_le_mul hw hsum_le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL_eff0 i) (hd0 i))
          (Real.sqrt_nonneg ρ)
    _ = (√ρ * √((m : ℝ) / (64 * ρ))) * l2Norm (x - y) := by ring
    _ ≤ √(m : ℝ) * l2Norm (x - y) :=
        mul_le_mul_of_nonneg_right hsqrt_prod (l2Norm_nonneg _)

/-- Combined Gaussian relative Taylor approximation theorem (Theorem 2.5): for any `1 < ρ` and
`1 ≤ c`, if `ϕ i` is `L i`-Lipschitz in `ℓ²` (`0 ≤ L i`) with `ϕ i 0 = 0`, coordinate incidence at
most `c`, and coordinate-sharing `ℓ²` weight `∑_{i ∈ I_k} L i ^ 2 ≤ 1 / (64 * ρ * c)` for all `k`,
then setting `r₀ := √ρ` (`1 < r₀`, `r₀ ^ 2 = ρ`), `expectationParam (stdGaussianPi n) ϕ` is
nonvanishing and bounded by `M = max (exp m * 2^(n/2)) 3` on `Metric.closedBall 0 r₀`, and
`expectationParam (stdGaussianPi n) ϕ 1` admits a relative Taylor approximation of degree
`k ≤ Nat.ceil (Real.log ((4 * (r₀ + 1) * Real.log M) / ((r₀ - 1) ^ 2 * ε)) /`
`Real.log ((r₀ + 1) / 2))`
computed via the triangular moment recurrence. -/
theorem gaussian_relative_taylor_approx {n m : ℕ} {c ρ ε : ℝ}
    (hρ : 1 < ρ) (hε : 0 < ε) (hc : 1 ≤ c)
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL2Lipschitz (L i) (ϕ i))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    (hcol : ∀ j : Fin n,
      ((Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ c)
    (hsum : ∀ k : Fin m,
      (∑ i ∈ @Finset.filter (Fin m) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ, L i ^ 2) ≤ 1 / (64 * ρ * c)) :
    let r₀ : ℝ := √ρ
    let M : ℝ := max (Real.exp (m : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2)) 3
    (∀ w ∈ Metric.closedBall (0 : ℂ) r₀,
      expectationParam (stdGaussianPi n) ϕ w ≠ 0 ∧
        ‖expectationParam (stdGaussianPi n) ϕ w‖ ≤ M) ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 r₀) ∧ f 0 = 0 ∧
        Set.EqOn (Complex.exp ∘ f)
          (fun z ↦ expectationParam (stdGaussianPi n) ϕ z) (Metric.ball 0 r₀) ∧
        (∀ j : ℕ,
          iteratedDeriv (j + 1) f 0 =
            (∫ x, (∑ i : Fin m, ϕ i x) ^ (j + 1) ∂stdGaussianPi n) -
              ∑ l ∈ Finset.Ico 1 (j + 1),
                (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 *
                  ∫ x, (∑ i : Fin m, ϕ i x) ^ l ∂stdGaussianPi n) ∧
        ∃ k : ℕ,
          k ≤ Nat.ceil (Real.log ((4 * (r₀ + 1) * Real.log M) / ((r₀ - 1) ^ 2 * ε)) /
            Real.log ((r₀ + 1) / 2)) ∧
          RelApprox ε (Complex.exp (Complex.taylorSum k f 0 1))
            (expectationParam (stdGaussianPi n) ϕ 1) := by
  intro r₀ M
  have hρ_pos : 0 < ρ := by linarith
  have hr₀_gt1 : 1 < r₀ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hρ
  have hr₀_sq : r₀ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀,
      expectationParam (stdGaussianPi n) ϕ w ≠ 0 ∧
        ‖expectationParam (stdGaussianPi n) ϕ w‖ ≤ M := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hw_sq : ‖w‖ ^ 2 ≤ ρ := by
      calc ‖w‖ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
        _ = ρ := hr₀_sq
    refine ⟨?_, ?_⟩
    · rw [expectationParam_def]
      have hsum_eq :
          (fun x : Fin n → ℝ ↦ Complex.exp (w * ∑ i : Fin m, ϕ i x)) =
            fun x : Fin n → ℝ ↦ Complex.exp (∑ i : Fin m, w * ϕ i x) := by
        ext x
        rw [Finset.mul_sum]
      rw [hsum_eq]
      have hcol_w : ∀ j : Fin n,
          ((Finset.univ.filter fun i : Fin m ↦
            j ∈ coordSupport (fun x ↦ w * ϕ i x)).card : ℝ) ≤ c := fun j ↦ by
        refine le_trans ?_ (hcol j)
        exact_mod_cast Finset.card_le_card fun i hi ↦ by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, coordSupport_const_mul_subset w (ϕ i) hi.2⟩
      have hsum_w : ∀ k : Fin m,
          (∑ i ∈ @Finset.filter (Fin m)
            (fun i ↦ SharesCoord (fun x ↦ w * ϕ i x) (fun x ↦ w * ϕ k x))
            (Classical.decPred _) Finset.univ, (‖w‖ * L i) ^ 2) ≤ 1 / (64 * c) := by
        intro k
        have hsub :
            @Finset.filter (Fin m)
              (fun i ↦ SharesCoord (fun x ↦ w * ϕ i x) (fun x ↦ w * ϕ k x))
              (Classical.decPred _) Finset.univ ⊆
            @Finset.filter (Fin m) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
              (Classical.decPred _) Finset.univ := by
          intro i hi
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hi ⊢
          refine ⟨hi.1, fun hdisj ↦ hi.2 ?_⟩
          exact (hdisj.mono_left (coordSupport_const_mul_subset w (ϕ i))).mono_right
            (coordSupport_const_mul_subset w (ϕ k))
        calc ∑ i ∈ @Finset.filter (Fin m)
              (fun i ↦ SharesCoord (fun x ↦ w * ϕ i x) (fun x ↦ w * ϕ k x))
              (Classical.decPred _) Finset.univ, (‖w‖ * L i) ^ 2
            ≤ ∑ i ∈ @Finset.filter (Fin m) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
                (Classical.decPred _) Finset.univ, (‖w‖ * L i) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
          _ = ‖w‖ ^ 2 * ∑ i ∈ @Finset.filter (Fin m) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
                (Classical.decPred _) Finset.univ, L i ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ ≤ ρ * (1 / (64 * ρ * c)) :=
              mul_le_mul hw_sq (hsum k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hρ_pos.le
          _ = 1 / (64 * c) := by field_simp [hρ_pos.ne']
      exact gaussian_integral_ne_zero hc (fun i x ↦ w * ϕ i x) (fun i ↦ ‖w‖ * L i)
        (fun i ↦ mul_nonneg (norm_nonneg w) (hL0 i)) (fun i ↦ (hlip i).const_mul w)
        hcol_w hsum_w
    · rw [expectationParam_def]
      have hψ_lip : IsL2Lipschitz (√(m : ℝ)) (fun x ↦ w * ∑ i : Fin m, ϕ i x) :=
        isL2Lipschitz_mul_sum_of_sharesCoord_bound hρ hc hL0 hlip hcol hsum hw
      have hψ0 : (w * ∑ i : Fin m, ϕ i 0) = 0 := by simp [hϕ0]
      have hmgf := gaussian_norm_integral_exp_le_of_isL2Lipschitz hψ_lip hψ0
      rw [Real.sq_sqrt (Nat.cast_nonneg m)] at hmgf
      exact (norm_integral_le_integral_norm _).trans (hmgf.trans (le_max_left _ _))
  have hM1 : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ 3)
  have hint :
      Integrable (fun x ↦ Real.exp ((r₀ + 1) * ∑ i : Fin m, ‖ϕ i x‖)) (stdGaussianPi n) :=
    integrable_exp_mul_sum_norm_stdGaussianPi_of_family n hlip hϕ0 (r₀ + 1)
  have hrel := relative_approx_expectationParam (stdGaussianPi n) ϕ (1 : ℂ) hr₀_gt1 hM1 hε
    (by linarith) (by rw [norm_one, one_mul]; linarith)
    (fun i ↦ (hlip i).continuous.aestronglyMeasurable) hint
    (by simpa only [norm_one, one_mul] using hbound)
  obtain ⟨f, hf_diff, hf0, hf_eq, hf_deriv, k, hk_le, hk_rel⟩ := hrel
  refine ⟨hbound, f, hf_diff, hf0, fun z hz ↦ ?_, fun j ↦ ?_, k, hk_le, hk_rel⟩
  · simpa only [one_mul] using hf_eq hz
  · have hdj := hf_deriv j
    simp only [one_pow, one_mul] at hdj
    exact hdj

/-! ### Sections 1.3, 2.6 & Theorem 2.7: Combined exponential relative Taylor approximation -/

private lemma sum_norm_le_weight_mul_l1Norm_aux {n m : ℕ} {L : Fin m → ℝ}
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i)) (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    {c : ℝ} (hc : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤ c)
    (x : Fin n → ℝ) :
    ∑ i : Fin m, ‖ϕ i x‖ ≤ c * l1Norm x := by
  classical
  have h1 : ∀ i : Fin m, ‖ϕ i x‖ ≤ L i * ∑ j ∈ coordSupport (ϕ i), |x j| := fun i ↦ by
    have hsub := norm_sub_le_of_isL1Lipschitz_coordSupport (hL0 i) (hlip i) x 0
    simpa [hϕ0 i] using hsub
  calc ∑ i : Fin m, ‖ϕ i x‖
      ≤ ∑ i : Fin m, L i * ∑ j ∈ coordSupport (ϕ i), |x j| :=
        Finset.sum_le_sum fun i _ ↦ h1 i
    _ = ∑ i : Fin m, ∑ j : Fin n,
          (if j ∈ coordSupport (ϕ i) then L i * |x j| else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    _ = ∑ j : Fin n, ∑ i : Fin m,
          (if j ∈ coordSupport (ϕ i) then L i * |x j| else 0) :=
        Finset.sum_comm
    _ = ∑ j : Fin n,
          (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) * |x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul]
    _ ≤ ∑ j : Fin n, c * |x j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hc j) (abs_nonneg _)
    _ = c * l1Norm x := by rw [← Finset.mul_sum, l1Norm_def]

/-- Combined symmetric exponential relative Taylor approximation theorem (Theorem 2.7): for
complex-valued `L i`-Lipschitz functions `ϕ i` in `ℓ¹` (`0 ≤ L i`) with `ϕ i 0 = 0`, coordinate
support at most `r ≥ 9`, and `∑_{i : j ∈ coordSupport (ϕ i)} L i ≤ 1 / (24 * ρ * √r)` (`1 < ρ`),
`expectationParam (stdExponentialPi n) ϕ` is nonvanishing and bounded by `M = (2 : ℝ) ^ max n 1` on
`Metric.closedBall 0 ρ`, and `expectationParam (stdExponentialPi n) ϕ 1` admits a relative Taylor
approximation of degree
`k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /`
`Real.log ((ρ + 1) / 2))`
computed via the triangular moment recurrence. -/
theorem exponential_relative_taylor_approx {n m : ℕ} {r ρ ε : ℝ}
    (hρ : 1 < ρ) (hε : 0 < ε) (hr : 9 ≤ r)
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i))
    (hϕ0 : ∀ i : Fin m, ϕ i 0 = 0)
    (hsupp : ∀ i : Fin m, ((coordSupport (ϕ i)).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * ρ * √r)) :
    let M : ℝ := (2 : ℝ) ^ max n 1
    (∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      expectationParam (stdExponentialPi n) ϕ w ≠ 0 ∧
        ‖expectationParam (stdExponentialPi n) ϕ w‖ ≤ M) ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 ρ) ∧ f 0 = 0 ∧
        Set.EqOn (Complex.exp ∘ f)
          (fun z ↦ expectationParam (stdExponentialPi n) ϕ z) (Metric.ball 0 ρ) ∧
        (∀ j : ℕ,
          iteratedDeriv (j + 1) f 0 =
            (∫ x, (∑ i : Fin m, ϕ i x) ^ (j + 1) ∂stdExponentialPi n) -
              ∑ l ∈ Finset.Ico 1 (j + 1),
                (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 *
                  ∫ x, (∑ i : Fin m, ϕ i x) ^ l ∂stdExponentialPi n) ∧
        ∃ k : ℕ,
          k ≤ Nat.ceil (Real.log ((4 * (ρ + 1) * Real.log M) / ((ρ - 1) ^ 2 * ε)) /
            Real.log ((ρ + 1) / 2)) ∧
          RelApprox ε (Complex.exp (Complex.taylorSum k f 0 1))
            (expectationParam (stdExponentialPi n) ϕ 1) := by
  intro M
  have hρ_pos : 0 < ρ := by linarith
  have hsqrt3 : (3 : ℝ) ≤ √r := by
    calc (3 : ℝ) = √(3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √r := Real.sqrt_le_sqrt (by linarith)
  let c : ℝ := 1 / (24 * ρ * √r)
  have hc_pos : 0 < c := by positivity
  have hrho_c : ρ * c ≤ 1 / 72 := by
    calc ρ * c = 1 / (24 * √r) := by dsimp only [c]; field_simp [hρ_pos.ne']
      _ ≤ 1 / 72 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hM1 : 1 < M := by
    have h2 : (2 : ℝ) ≤ M := by
      simpa [M] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right n 1)
    linarith
  obtain ⟨_, hexp_bound, _⟩ :=
    exponential_expectationParam_holomorphic_and_bound_of_family hL0 hlip hϕ0 hsum
      (1 : ℂ) hρ (by rw [norm_one, one_mul]; exact hrho_c.trans (by norm_num))
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      expectationParam (stdExponentialPi n) ϕ w ≠ 0 ∧
        ‖expectationParam (stdExponentialPi n) ϕ w‖ ≤ M := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine ⟨?_, ?_⟩
    · rw [expectationParam_def]
      have hsum_eq :
          (fun x : Fin n → ℝ ↦ Complex.exp (w * ∑ i : Fin m, ϕ i x)) =
            fun x : Fin n → ℝ ↦ Complex.exp (∑ i : Fin m, w * ϕ i x) := by
        ext x
        rw [Finset.mul_sum]
      rw [hsum_eq]
      have hsupp_w : ∀ i : Fin m, ((coordSupport (fun x ↦ w * ϕ i x)).card : ℝ) ≤ r :=
        fun i ↦
          (Nat.cast_le.mpr
            (Finset.card_le_card (coordSupport_const_mul_subset w (ϕ i)))).trans (hsupp i)
      have hsum_w : ∀ j : Fin n,
          (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (fun x ↦ w * ϕ i x),
            ‖w‖ * L i) ≤ 1 / (24 * √r) := fun j ↦ by
        have hsub :
            (Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (fun x ↦ w * ϕ i x)) ⊆
              (Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i)) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, coordSupport_const_mul_subset w (ϕ i) hi.2⟩
        calc ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (fun x ↦ w * ϕ i x),
              ‖w‖ * L i
            ≤ ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), ‖w‖ * L i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun i _ _ ↦ mul_nonneg (norm_nonneg w) (hL0 i)
          _ = ‖w‖ * ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ρ * c :=
              mul_le_mul hw (hsum j) (Finset.sum_nonneg fun i _ ↦ hL0 i) hρ_pos.le
          _ = 1 / (24 * √r) := by dsimp only [c]; field_simp [hρ_pos.ne']
      exact exponential_integral_ne_zero hr (fun i ↦ mul_nonneg (norm_nonneg w) (hL0 i))
        (fun i ↦ (hlip i).const_mul w) hsupp_w hsum_w
    · have hw_mem : w ∈ Metric.closedBall (0 : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hw
      have h2_le : (2 : ℝ) ^ n ≤ M :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left n 1)
      exact (by simpa only [one_mul] using hexp_bound w hw_mem :
        ‖expectationParam (stdExponentialPi n) ϕ w‖ ≤ (2 : ℝ) ^ n).trans h2_le
  let R : ℝ := 3 / (4 * c)
  have hR : 0 < R := by positivity
  have hlamR : ‖(1 : ℂ)‖ * ρ < R := by
    rw [norm_one, one_mul, lt_div_iff₀ (by positivity)]
    linarith [hrho_c]
  have hint : Integrable (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) (stdExponentialPi n) := by
    have hcont_i : ∀ i : Fin m, Continuous (fun x ↦ ‖ϕ i x‖) :=
      fun i ↦ (hlip i).continuous.norm
    have hcont : Continuous (fun x ↦ Real.exp (R * ∑ i : Fin m, ‖ϕ i x‖)) := by fun_prop
    refine (integrable_exp_mul_l1Norm_stdExponentialPi n (by norm_num : (3 / 4 : ℝ) < 1)).mono'
      hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    calc R * ∑ i : Fin m, ‖ϕ i x‖
        ≤ R * (c * l1Norm x) :=
          mul_le_mul_of_nonneg_left (sum_norm_le_weight_mul_l1Norm_aux hL0 hlip hϕ0 hsum x) hR.le
      _ = (3 / 4 : ℝ) * l1Norm x := by dsimp only [R]; field_simp [hc_pos.ne']
  have hrel := relative_approx_expectationParam (stdExponentialPi n) ϕ (1 : ℂ) hρ hM1 hε hR hlamR
    (fun i ↦ (hlip i).continuous.aestronglyMeasurable) hint
    (by simpa only [norm_one, one_mul] using hbound)
  obtain ⟨f, hf_diff, hf0, hf_eq, hf_deriv, k, hk_le, hk_rel⟩ := hrel
  refine ⟨hbound, f, hf_diff, hf0, fun z hz ↦ ?_, fun j ↦ ?_, k, hk_le, hk_rel⟩
  · simpa only [one_mul] using hf_eq hz
  · have hdj := hf_deriv j
    simp only [one_pow, one_mul] at hdj
    exact hdj

/-! ### Joint intended-domain non-vacuity witnesses -/

private lemma cycle4_base_props :
    let ψ : Fin 4 → (Fin 4 → ℝ) → ℂ := fun i x ↦
      (((x i + x ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) / 2 : ℝ) : ℂ)
    let S : Fin 4 → Finset (Fin 4) := fun i ↦ {i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩}
    (∀ i : Fin 4, ψ i 0 = 0) ∧
      (∀ i : Fin 4, ψ i (Pi.single i 1) = (1 / 2 : ℂ)) ∧
      (∀ i : Fin 4, IsL2Lipschitz 1 (ψ i)) ∧
      (∀ i : Fin 4, coordSupport (ψ i) ⊆ S i) ∧
      (∀ j : Fin 4, ((Finset.univ.filter fun i : Fin 4 ↦ j ∈ S i).card : ℝ) ≤ 3) ∧
      (∀ i : Fin 4,
        ((Finset.univ.filter fun k : Fin 4 ↦ ¬ Disjoint (S i) (S k)).card : ℝ) ≤ 3) := by
  intro ψ S
  have hzero : ∀ i : Fin 4, ψ i 0 = 0 := fun i ↦ by simp [ψ]
  have hval : ∀ i : Fin 4, ψ i (Pi.single i 1) = (1 / 2 : ℂ) := fun i ↦ by
    have hj_ne : (⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ i := by
      fin_cases i <;> decide
    simp [ψ, hj_ne]
  have hlip : ∀ i : Fin 4, IsL2Lipschitz 1 (ψ i) := fun i x y ↦ by
    let j : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    have hj_ne : j ≠ i := by fin_cases i <;> decide
    have hdiff : ψ i x - ψ i y = ((((x i - y i) + (x j - y j)) / 2 : ℝ) : ℂ) := by
      simp only [ψ, j]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, one_mul, l2Norm_def]
    have hsq : (((x i - y i) + (x j - y j)) / 2) ^ 2 ≤
        (√(∑ k : Fin 4, (x k - y k) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have h2 : (((x i - y i) + (x j - y j)) / 2) ^ 2 ≤ (x i - y i) ^ 2 + (x j - y j) ^ 2 := by
        nlinarith [sq_nonneg ((x i - y i) - (x j - y j)), sq_nonneg (x i - y i),
          sq_nonneg (x j - y j)]
      have hpair : (x i - y i) ^ 2 + (x j - y j) ^ 2 =
          ∑ k ∈ ({i, j} : Finset (Fin 4)), (x k - y k) ^ 2 := by
        rw [Finset.sum_pair hj_ne.symm]
      have hsum_le : ∑ k ∈ ({i, j} : Finset (Fin 4)), (x k - y k) ^ 2 ≤
          ∑ k : Fin 4, (x k - y k) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))
  have hsupp : ∀ i : Fin 4, coordSupport (ψ i) ⊆ S i := fun i ↦
    coordSupport_subset_of_dependsOn (ψ i) (S i) fun x y hxy ↦ by
      simp only [ψ, hxy i (Finset.mem_insert_self _ _),
        hxy ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  have hcol : ∀ j : Fin 4, ((Finset.univ.filter fun i : Fin 4 ↦ j ∈ S i).card : ℝ) ≤ 3 :=
    fun j ↦ Nat.cast_le.mpr (by fin_cases j <;> decide)
  have hrow : ∀ i : Fin 4,
      ((Finset.univ.filter fun k : Fin 4 ↦ ¬ Disjoint (S i) (S k)).card : ℝ) ≤ 3 :=
    fun i ↦ Nat.cast_le.mpr (by fin_cases i <;> decide)
  exact ⟨hzero, hval, hlip, hsupp, hcol, hrow⟩

/-- Joint intended-domain witness for `Papers.«arxiv-2606.23556».gaussian_integral_ne_zero` with
`n = 4`, `m = 4`, `c = 3`, `L i = 1 / 25`, and non-constant `(1 / 25)`-Lipschitz functions on the
`4`-cycle. -/
theorem witness_gaussian_integral_ne_zero :
    let ϕ : Fin 4 → (Fin 4 → ℝ) → ℂ := fun i x ↦
      (1 / 25 : ℂ) * (((x i + x ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) / 2 : ℝ) : ℂ)
    (1 : ℝ) ≤ 3 ∧ (0 : ℝ) ≤ 1 / 25 ∧
      (∀ i : Fin 4, ∃ x y : Fin 4 → ℝ, ϕ i x ≠ ϕ i y) ∧
      (∀ i : Fin 4, IsL2Lipschitz (1 / 25) (ϕ i)) ∧
      (∀ j : Fin 4,
        ((Finset.univ.filter fun i : Fin 4 ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ 3) ∧
      (∀ k : Fin 4,
        (∑ _i ∈ @Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
          (Classical.decPred _) Finset.univ, (1 / 25 : ℝ) ^ 2) ≤ 1 / (64 * 3)) ∧
      ∫ x : Fin 4 → ℝ, Complex.exp (∑ i : Fin 4, ϕ i x) ∂stdGaussianPi 4 ≠ 0 := by
  intro ϕ
  let ψ : Fin 4 → (Fin 4 → ℝ) → ℂ := fun i x ↦
    (((x i + x ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) / 2 : ℝ) : ℂ)
  obtain ⟨h0, hval, hlip_ψ, hsupp_ψ, hcolS, hrowS⟩ := cycle4_base_props
  have hnonconst : ∀ i : Fin 4, ∃ x y : Fin 4 → ℝ, ϕ i x ≠ ϕ i y := fun i ↦
    ⟨Pi.single i 1, 0, fun heq ↦ by
      have hre := congrArg Complex.re heq
      have hval' : ψ i (Pi.single i 1) = (1 / 2 : ℂ) := hval i
      have h0'' : ψ i 0 = 0 := h0 i
      have h1 : ϕ i (Pi.single i 1) = (1 / 50 : ℂ) := by
        change (1 / 25 : ℂ) * ψ i (Pi.single i 1) = _
        rw [hval']
        norm_num
      have h0' : ϕ i 0 = 0 := by
        change (1 / 25 : ℂ) * ψ i 0 = 0
        rw [h0'', mul_zero]
      rw [h1, h0'] at hre
      norm_num at hre⟩
  have hlip : ∀ i : Fin 4, IsL2Lipschitz (1 / 25) (ϕ i) := fun i ↦ by
    have hnorm : ‖(1 / 25 : ℂ)‖ = 1 / 25 := by
      have hcast : ((1 / 25 : ℝ) : ℂ) = (1 / 25 : ℂ) := by norm_num
      rw [← hcast, Complex.norm_real]
      norm_num
    simpa only [hnorm, mul_one] using (hlip_ψ i).const_mul (1 / 25 : ℂ)
  have hsupp : ∀ i : Fin 4, coordSupport (ϕ i) ⊆
      ({i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4)) := fun i ↦
    (coordSupport_const_mul_subset (1 / 25 : ℂ) (ψ i)).trans (hsupp_ψ i)
  have hcol : ∀ j : Fin 4,
      ((Finset.univ.filter fun i : Fin 4 ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ 3 := fun j ↦ by
    refine le_trans ?_ (hcolS j)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hsupp i hi.2⟩
  have hsum : ∀ k : Fin 4,
      (∑ _i ∈ @Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ, (1 / 25 : ℝ) ^ 2) ≤ 1 / (64 * 3) := by
    intro k
    have hcard : (@Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ).card ≤ 3 := by
      have hle : (@Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
          (Classical.decPred _) Finset.univ).card ≤
          (Finset.univ.filter fun i : Fin 4 ↦
            ¬ Disjoint ({k, ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4))
              {i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩}).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hi
        rw [Finset.mem_filter]
        refine ⟨hi.1, fun hdisj ↦ ?_⟩
        rw [sharesCoord_iff] at hi
        exact hi.2 ((hdisj.symm.mono_left (hsupp i)).mono_right (hsupp k))
      have hrow_nat : (Finset.univ.filter fun i : Fin 4 ↦
          ¬ Disjoint ({k, ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4))
            {i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩}).card ≤ 3 := by
        exact_mod_cast hrowS k
      exact hle.trans hrow_nat
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((@Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
            (Classical.decPred _) Finset.univ).card : ℝ) * (1 / 25 : ℝ) ^ 2
        ≤ (3 : ℝ) * (1 / 25 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ ≤ 1 / (64 * 3) := by norm_num
  refine ⟨by norm_num, by norm_num, hnonconst, hlip, hcol, hsum, ?_⟩
  exact gaussian_integral_ne_zero (by norm_num) ϕ (fun _ ↦ 1 / 25) (fun _ ↦ by norm_num)
    hlip hcol hsum

private lemma norm_one_add_I_div_two_le_one : ‖((1 + Complex.I) / 2 : ℂ)‖ ≤ 1 := by
  have h1 : ‖(1 + Complex.I : ℂ)‖ = √2 := by
    rw [Complex.norm_def]
    congr 1
    norm_num [Complex.normSq]
  rw [norm_div, h1, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsq : √2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Joint intended-domain non-vacuity witness for
`Papers.«arxiv-2606.23556».gaussian_relative_taylor_approx` with `n = 4`, `m = 4`, `c = 3`,
`ρ = 2`, `ε = 1 / 10`, `L i = 1 / 40`, and genuinely non-real complex-valued
`(1 / 40)`-Lipschitz functions on the `4`-cycle vanishing at `0`. -/
theorem witness_gaussian_relative_taylor_approx :
    let ϕ : Fin 4 → (Fin 4 → ℝ) → ℂ := fun i x ↦
      ((1 + Complex.I) / 80 : ℂ) *
        (((x i + x ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) / 2 : ℝ) : ℂ)
    let r₀ : ℝ := √(2 : ℝ)
    let M : ℝ := max (Real.exp (4 : ℝ) * (2 : ℝ) ^ ((4 : ℝ) / 2)) 3
    (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 10 ∧ (1 : ℝ) ≤ 3 ∧ (0 : ℝ) ≤ 1 / 40 ∧
      (∀ i : Fin 4, ∃ x y : Fin 4 → ℝ, ϕ i x ≠ ϕ i y) ∧
      (∀ i : Fin 4, ∃ x : Fin 4 → ℝ, (ϕ i x).im ≠ 0) ∧
      (∀ i : Fin 4, ϕ i 0 = 0) ∧
      (∀ i : Fin 4, IsL2Lipschitz (1 / 40) (ϕ i)) ∧
      (∀ j : Fin 4,
        ((Finset.univ.filter fun i : Fin 4 ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ 3) ∧
      (∀ k : Fin 4,
        (∑ _i ∈ @Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
          (Classical.decPred _) Finset.univ, (1 / 40 : ℝ) ^ 2) ≤ 1 / (64 * 2 * 3)) ∧
      ((∀ w ∈ Metric.closedBall (0 : ℂ) r₀,
          expectationParam (stdGaussianPi 4) ϕ w ≠ 0 ∧
            ‖expectationParam (stdGaussianPi 4) ϕ w‖ ≤ M) ∧
        ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 r₀) ∧ f 0 = 0 ∧
          Set.EqOn (Complex.exp ∘ f)
            (fun z ↦ expectationParam (stdGaussianPi 4) ϕ z) (Metric.ball 0 r₀) ∧
          (∀ j : ℕ,
            iteratedDeriv (j + 1) f 0 =
              (∫ x, (∑ i : Fin 4, ϕ i x) ^ (j + 1) ∂stdGaussianPi 4) -
                ∑ l ∈ Finset.Ico 1 (j + 1),
                  (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 *
                    ∫ x, (∑ i : Fin 4, ϕ i x) ^ l ∂stdGaussianPi 4) ∧
          ∃ k : ℕ,
            k ≤ Nat.ceil (Real.log ((4 * (r₀ + 1) * Real.log M) /
              ((r₀ - 1) ^ 2 * (1 / 10 : ℝ))) / Real.log ((r₀ + 1) / 2)) ∧
            RelApprox (1 / 10 : ℝ) (Complex.exp (Complex.taylorSum k f 0 1))
              (expectationParam (stdGaussianPi 4) ϕ 1)) := by
  intro ϕ r₀ M
  let ψ : Fin 4 → (Fin 4 → ℝ) → ℂ := fun i x ↦
    (((x i + x ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) / 2 : ℝ) : ℂ)
  obtain ⟨hψ0, hψ_val, hψ_lip, hψ_supp, hcolS, hrowS⟩ := cycle4_base_props
  have hc_norm : ‖((1 + Complex.I) / 80 : ℂ)‖ ≤ 1 / 40 := by
    have heq : ((1 + Complex.I) / 80 : ℂ) = (1 / 40 : ℂ) * ((1 + Complex.I) / 2 : ℂ) := by
      ring
    have hnorm40 : ‖(1 / 40 : ℂ)‖ = 1 / 40 := by
      have hcast : ((1 / 40 : ℝ) : ℂ) = (1 / 40 : ℂ) := by norm_num
      rw [← hcast, Complex.norm_real]
      norm_num
    rw [heq, norm_mul, hnorm40]
    exact mul_le_of_le_one_right (by norm_num) norm_one_add_I_div_two_le_one
  have him : ∀ i : Fin 4, ∃ x : Fin 4 → ℝ, (ϕ i x).im ≠ 0 := fun i ↦ by
    refine ⟨Pi.single i 1, ?_⟩
    have hval' : ψ i (Pi.single i 1) = (1 / 2 : ℂ) := hψ_val i
    have hval : ϕ i (Pi.single i 1) = ((1 + Complex.I) / 80 : ℂ) * (1 / 2 : ℂ) := by
      change ((1 + Complex.I) / 80 : ℂ) * ψ i (Pi.single i 1) = _
      rw [hval']
    rw [hval]
    have him_eq : (((1 + Complex.I) / 80 : ℂ) * (1 / 2 : ℂ)).im = 1 / 160 := by
      simp [Complex.mul_im]
      norm_num
    rw [him_eq]
    norm_num
  have hϕ0 : ∀ i : Fin 4, ϕ i 0 = 0 := fun i ↦ by
    have h0' : ψ i 0 = 0 := hψ0 i
    change ((1 + Complex.I) / 80 : ℂ) * ψ i 0 = 0
    rw [h0', mul_zero]
  have hnonconst : ∀ i : Fin 4, ∃ x y : Fin 4 → ℝ, ϕ i x ≠ ϕ i y := fun i ↦ by
    obtain ⟨x, hx⟩ := him i
    refine ⟨x, 0, fun heq ↦ hx ?_⟩
    have him_eq := congrArg Complex.im heq
    rw [hϕ0 i, Complex.zero_im] at him_eq
    exact him_eq
  have hlip : ∀ i : Fin 4, IsL2Lipschitz (1 / 40) (ϕ i) := fun i ↦
    ((hψ_lip i).const_mul ((1 + Complex.I) / 80 : ℂ)).mono (by simpa using hc_norm)
  have hsupp : ∀ i : Fin 4, coordSupport (ϕ i) ⊆
      ({i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4)) := fun i ↦
    (coordSupport_const_mul_subset ((1 + Complex.I) / 80 : ℂ) (ψ i)).trans (hψ_supp i)
  have hcol : ∀ j : Fin 4,
      ((Finset.univ.filter fun i : Fin 4 ↦ j ∈ coordSupport (ϕ i)).card : ℝ) ≤ 3 := fun j ↦ by
    refine le_trans ?_ (hcolS j)
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hsupp i hi.2⟩
  have hsum : ∀ k : Fin 4,
      (∑ _i ∈ @Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ, (1 / 40 : ℝ) ^ 2) ≤ 1 / (64 * 2 * 3) := by
    intro k
    have hcard : (@Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
        (Classical.decPred _) Finset.univ).card ≤ 3 := by
      have hle : (@Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
          (Classical.decPred _) Finset.univ).card ≤
          (Finset.univ.filter fun i : Fin 4 ↦
            ¬ Disjoint ({k, ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4))
              {i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩}).card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hi
        rw [Finset.mem_filter]
        refine ⟨hi.1, fun hdisj ↦ ?_⟩
        rw [sharesCoord_iff] at hi
        exact hi.2 ((hdisj.symm.mono_left (hsupp i)).mono_right (hsupp k))
      have hrow_nat : (Finset.univ.filter fun i : Fin 4 ↦
          ¬ Disjoint ({k, ⟨(k.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩} : Finset (Fin 4))
            {i, ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩}).card ≤ 3 := by
        exact_mod_cast hrowS k
      exact hle.trans hrow_nat
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((@Finset.filter (Fin 4) (fun i ↦ SharesCoord (ϕ i) (ϕ k))
            (Classical.decPred _) Finset.univ).card : ℝ) * (1 / 40 : ℝ) ^ 2
        ≤ (3 : ℝ) * (1 / 40 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ ≤ 1 / (64 * 2 * 3) := by norm_num
  have hmain := gaussian_relative_taylor_approx (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 : ℝ) ≤ 3)
    (fun _ ↦ by norm_num) hlip hϕ0 hcol hsum
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hnonconst, him, hϕ0,
    hlip, hcol, hsum, hmain⟩

private lemma witnessBox_supportFun_props (k₀ k₁ : Fin 10) (hk : k₁ ≠ k₀)
    (B : ConvexBody (EuclideanSpace ℝ (Fin 10)))
    (hB_eq : (B : Set (EuclideanSpace ℝ (Fin 10))) =
      {y | (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y k₀ = 0})
    {L : ℝ} {a : ℂ} (ha : ‖a‖ ≤ L) :
    let s : (Fin 10 → ℝ) → ℝ := fun x ↦
      sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦ inner ℝ y (WithLp.toLp 2 x)) '' (B : Set _))
    let ϕ : (Fin 10 → ℝ) → ℂ := fun x ↦ a * (s x : ℂ)
    ϕ 0 = 0 ∧
      1 ≤ s (Pi.single k₁ 1) ∧
      IsL1Lipschitz L ϕ ∧
      (coordSupport ϕ).card ≤ 9 := by
  intro s ϕ
  have hB_mem_iff : ∀ y : EuclideanSpace ℝ (Fin 10),
      y ∈ B ↔ (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y k₀ = 0 := by
    intro y
    change y ∈ (B : Set (EuclideanSpace ℝ (Fin 10))) ↔ _
    rw [hB_eq]
    rfl
  have hbdd : ∀ x : Fin 10 → ℝ,
      BddAbove ((fun y : EuclideanSpace ℝ (Fin 10) ↦ inner ℝ y (WithLp.toLp 2 x)) ''
        (B : Set _)) := fun x ↦ by
    obtain ⟨R, hR⟩ := B.isBounded.exists_norm_le
    refine ⟨R * ‖WithLp.toLp 2 x‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (real_inner_le_norm y (WithLp.toLp 2 x)).trans
      (mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg _))
  have hs0 : s 0 = 0 := by
    have himg :
        (fun y : EuclideanSpace ℝ (Fin 10) ↦ inner ℝ y (WithLp.toLp 2 (0 : Fin 10 → ℝ))) ''
          (B : Set _) = {0} := by
      ext r
      simp only [WithLp.toLp_zero, inner_zero_right, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by obtain ⟨y, hy⟩ := B.nonempty; exact ⟨y, hy, h.symm⟩⟩
    dsimp only [s]
    rw [himg, csSup_singleton]
  have hzero : ϕ 0 = 0 := by
    dsimp only [ϕ]
    rw [hs0, Complex.ofReal_zero, mul_zero]
  have he₁_mem : EuclideanSpace.single k₁ (1 : ℝ) ∈ B := by
    rw [hB_mem_iff]
    refine ⟨fun j ↦ ?_, by simp [hk.symm]⟩
    by_cases hj : j = k₁
    · simp [hj]
    · simp [hj]
  have hge1 : 1 ≤ s (Pi.single k₁ 1) := by
    have hinner1 :
        inner ℝ (EuclideanSpace.single k₁ (1 : ℝ)) (WithLp.toLp 2 (Pi.single k₁ (1 : ℝ))) = 1 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single k₁]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hj
        exact (hj (Finset.mem_univ k₁)).elim
    calc (1 : ℝ)
        = inner ℝ (EuclideanSpace.single k₁ (1 : ℝ)) (WithLp.toLp 2 (Pi.single k₁ (1 : ℝ))) :=
          hinner1.symm
      _ ≤ s (Pi.single k₁ 1) :=
          le_csSup (hbdd (Pi.single k₁ 1)) ⟨EuclideanSpace.single k₁ (1 : ℝ), he₁_mem, rfl⟩
  have hreal_lip : IsL1Lipschitz 1 (fun x ↦ (s x : ℂ)) := by
    intro x₁ x₂
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
    have hsub_le : ∀ u v : Fin 10 → ℝ, s u - s v ≤ l1Norm (u - v) := by
      intro u v
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 10) ↦ inner ℝ y (WithLp.toLp 2 u)) :=
        Continuous.inner (𝕜 := ℝ) continuous_id
          (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 10) ↦ WithLp.toLp 2 u)
      obtain ⟨z, hz, hz_max⟩ := B.isCompact.exists_isMaxOn B.nonempty hcont.continuousOn
      have hzu : s u = inner ℝ z (WithLp.toLp 2 u) := by
        refine le_antisymm ?_ (le_csSup (hbdd u) ⟨z, hz, rfl⟩)
        refine csSup_le (B.nonempty.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hz_max hy
      have hzv : inner ℝ z (WithLp.toLp 2 v) ≤ s v := le_csSup (hbdd v) ⟨z, hz, rfl⟩
      have hdiff : s u - s v ≤ inner ℝ z (WithLp.toLp 2 (u - v)) := by
        rw [WithLp.toLp_sub, inner_sub_right, hzu]
        linarith
      refine hdiff.trans ?_
      rw [PiLp.inner_apply, l1Norm_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hz_abs : |z j| ≤ 1 := abs_le.mpr ((hB_mem_iff z).mp hz |>.1 j)
      calc inner ℝ (z j) ((WithLp.toLp 2 (u - v)) j)
          = (u j - v j) * z j := by simp [inner]
        _ ≤ |(u j - v j) * z j| := le_abs_self _
        _ = |u j - v j| * |z j| := abs_mul _ _
        _ ≤ |u j - v j| * 1 := mul_le_mul_of_nonneg_left hz_abs (abs_nonneg _)
        _ = |u j - v j| := mul_one _
    rw [abs_le]
    refine ⟨?_, hsub_le x₁ x₂⟩
    have h21 := hsub_le x₂ x₁
    rw [← neg_sub x₁ x₂, l1Norm_neg] at h21
    linarith
  have hlip : IsL1Lipschitz L ϕ :=
    ((hreal_lip.const_mul a).mono (by simpa only [mul_one] using ha))
  have hsupp_sub : coordSupport s ⊆ Finset.univ.erase k₀ := by
    refine coordSupport_subset_of_dependsOn _ (Finset.univ.erase k₀) fun x₁ x₂ hx ↦ ?_
    have hinner_eq : ∀ y ∈ B,
        inner ℝ y (WithLp.toLp 2 x₁) = inner ℝ y (WithLp.toLp 2 x₂) := fun y hy ↦ by
      have hyk : y k₀ = 0 := (hB_mem_iff y).mp hy |>.2
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j = k₀
      · subst hjk
        simp [hyk]
      · have hjS : j ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
        simp [hx j hjS]
    dsimp only [s]
    congr 1
    ext r
    simp only [Set.mem_image]
    constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by rw [hinner_eq y hy]⟩
  have hsupp_card : (coordSupport ϕ).card ≤ 9 := by
    have hsub : coordSupport ϕ ⊆ Finset.univ.erase k₀ :=
      (coordSupport_const_mul_subset a _).trans
        ((coordSupport_comp_subset (fun r : ℝ ↦ (r : ℂ)) _).trans hsupp_sub)
    calc (coordSupport ϕ).card ≤ (Finset.univ.erase k₀).card := Finset.card_le_card hsub
      _ = 9 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
  exact ⟨hzero, hge1, hlip, hsupp_card⟩

/-- Joint intended-domain witness for `Papers.«arxiv-2606.23556».exponential_integral_ne_zero`
with `n = 10`, `m = 2`, `r = 9`, `L i = 1 / 200`, using canonical `ConvexBody` slices and `sSup`
support functions. -/
theorem witness_exponential_integral_ne_zero :
    let B : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 10)) := ![
      ⟨{y | (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 9 = 0},
        fun _ hx _ hy _ _ ha hb hab ↦
          ⟨fun j ↦ convex_Icc (-1 : ℝ) 1 (hx.1 j) (hy.1 j) ha hb hab, by simp [hx.2, hy.2]⟩,
        by
          have hset :
              {y : EuclideanSpace ℝ (Fin 10) |
                  (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 9 = 0} =
                (⋂ j : Fin 10, (EuclideanSpace.proj j) ⁻¹' Icc (-1 : ℝ) 1) ∩
                  (EuclideanSpace.proj 9) ⁻¹' {0} := by
            ext y
            simp [EuclideanSpace.coe_proj]
          refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 10)) √10).of_isClosed_subset
            (by
              rw [hset]
              exact (isClosed_iInter fun j ↦
                isClosed_Icc.preimage (EuclideanSpace.proj j).continuous).inter
                (isClosed_singleton.preimage (EuclideanSpace.proj 9).continuous))
            fun y hy ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j : Fin 10, ‖y j‖ ^ 2
              ≤ ∑ _j : Fin 10, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                nlinarith [(hy.1 j).1, (hy.1 j).2]
            _ = 10 := by norm_num,
        ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩⟩,
      ⟨{y | (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 0 = 0},
        fun _ hx _ hy _ _ ha hb hab ↦
          ⟨fun j ↦ convex_Icc (-1 : ℝ) 1 (hx.1 j) (hy.1 j) ha hb hab, by simp [hx.2, hy.2]⟩,
        by
          have hset :
              {y : EuclideanSpace ℝ (Fin 10) |
                  (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 0 = 0} =
                (⋂ j : Fin 10, (EuclideanSpace.proj j) ⁻¹' Icc (-1 : ℝ) 1) ∩
                  (EuclideanSpace.proj 0) ⁻¹' {0} := by
            ext y
            simp [EuclideanSpace.coe_proj]
          refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 10)) √10).of_isClosed_subset
            (by
              rw [hset]
              exact (isClosed_iInter fun j ↦
                isClosed_Icc.preimage (EuclideanSpace.proj j).continuous).inter
                (isClosed_singleton.preimage (EuclideanSpace.proj 0).continuous))
            fun y hy ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j : Fin 10, ‖y j‖ ^ 2
              ≤ ∑ _j : Fin 10, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                nlinarith [(hy.1 j).1, (hy.1 j).2]
            _ = 10 := by norm_num,
        ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩⟩]
    let ϕ : Fin 2 → (Fin 10 → ℝ) → ℂ := fun i x ↦
      (1 / 200 : ℂ) *
        ((sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦ inner ℝ y (WithLp.toLp 2 x)) ''
          (B i : Set _)) : ℝ) : ℂ)
    (9 : ℝ) ≤ 9 ∧ (0 : ℝ) ≤ 1 / 200 ∧
      (∀ i : Fin 2, ∃ x y : Fin 10 → ℝ, ϕ i x ≠ ϕ i y) ∧
      (∀ i : Fin 2, IsL1Lipschitz (1 / 200) (ϕ i)) ∧
      (∀ i : Fin 2, ((coordSupport (ϕ i)).card : ℝ) ≤ 9) ∧
      (∀ j : Fin 10,
        (∑ _i ∈ Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i), (1 / 200 : ℝ)) ≤
          1 / (24 * √9)) ∧
      ∫ x : Fin 10 → ℝ, Complex.exp (∑ i : Fin 2, ϕ i x) ∂stdExponentialPi 10 ≠ 0 := by
  intro B ϕ
  have ha_norm : ‖(1 / 200 : ℂ)‖ ≤ 1 / 200 := by
    have hcast : ((1 / 200 : ℝ) : ℂ) = (1 / 200 : ℂ) := by norm_num
    rw [← hcast, Complex.norm_real]
    norm_num
  obtain ⟨h00, hge0, hlip0, hsupp0⟩ :=
    witnessBox_supportFun_props 9 0 (by decide) (B 0) rfl ha_norm
  obtain ⟨h01, hge1, hlip1, hsupp1⟩ :=
    witnessBox_supportFun_props 0 1 (by decide) (B 1) rfl ha_norm
  have hnonconst : ∀ i : Fin 2, ∃ x y : Fin 10 → ℝ, ϕ i x ≠ ϕ i y := fun i ↦ by
    fin_cases i
    · refine ⟨Pi.single 0 1, 0, fun heq ↦ ?_⟩
      have hre : (ϕ 0 (Pi.single 0 1)).re = (ϕ 0 0).re := congrArg Complex.re heq
      have hre_val :
          (ϕ 0 (Pi.single 0 1)).re =
            (1 / 200 : ℝ) *
              sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦
                inner ℝ y (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))) '' (B 0 : Set _)) := by
        change ((1 / 200 : ℂ) * _).re = _
        norm_num [Complex.mul_re]
      have h0' : (ϕ 0 0).re = 0 := by
        have h00' : ϕ 0 0 = 0 := h00
        rw [h00', Complex.zero_re]
      rw [hre_val, h0'] at hre
      linarith
    · refine ⟨Pi.single 1 1, 0, fun heq ↦ ?_⟩
      have hre : (ϕ 1 (Pi.single 1 1)).re = (ϕ 1 0).re := congrArg Complex.re heq
      have hre_val :
          (ϕ 1 (Pi.single 1 1)).re =
            (1 / 200 : ℝ) *
              sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦
                inner ℝ y (WithLp.toLp 2 (Pi.single 1 (1 : ℝ)))) '' (B 1 : Set _)) := by
        change ((1 / 200 : ℂ) * _).re = _
        norm_num [Complex.mul_re]
      have h0' : (ϕ 1 0).re = 0 := by
        have h01' : ϕ 1 0 = 0 := h01
        rw [h01', Complex.zero_re]
      rw [hre_val, h0'] at hre
      linarith
  have hlip : ∀ i : Fin 2, IsL1Lipschitz (1 / 200) (ϕ i) := fun i ↦ by
    fin_cases i
    · exact hlip0
    · exact hlip1
  have hsupp : ∀ i : Fin 2, ((coordSupport (ϕ i)).card : ℝ) ≤ 9 := fun i ↦ by
    fin_cases i
    · exact_mod_cast hsupp0
    · exact_mod_cast hsupp1
  have hsum : ∀ j : Fin 10,
      (∑ _i ∈ Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i), (1 / 200 : ℝ)) ≤
        1 / (24 * √9) := fun j ↦ by
    have hcard : (Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 2)
    have hsqrt : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Finset.sum_const, nsmul_eq_mul, hsqrt]
    calc ((Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i)).card : ℝ) *
          (1 / 200 : ℝ)
        ≤ (2 : ℝ) * (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ ≤ 1 / (24 * 3) := by norm_num
  refine ⟨by norm_num, by norm_num, hnonconst, hlip, hsupp, hsum, ?_⟩
  exact exponential_integral_ne_zero (by norm_num) (fun _ ↦ by norm_num) hlip hsupp hsum

/-- Joint intended-domain non-vacuity witness for
`Papers.«arxiv-2606.23556».exponential_relative_taylor_approx` with `n = 10`, `m = 2`, `r = 9`,
`ρ = 2`, `ε = 1 / 10`, `L i = 1 / 300`, and genuinely non-real complex-valued
`(1 / 300)`-Lipschitz functions `ϕ i x = ((1 + Complex.I) / 600) * (sSup ...)` on canonical
`ConvexBody (EuclideanSpace ℝ (Fin 10))` slices. -/
theorem witness_exponential_relative_taylor_approx :
    let B : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 10)) := ![
      ⟨{y | (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 9 = 0},
        fun _ hx _ hy _ _ ha hb hab ↦
          ⟨fun j ↦ convex_Icc (-1 : ℝ) 1 (hx.1 j) (hy.1 j) ha hb hab, by simp [hx.2, hy.2]⟩,
        by
          have hset :
              {y : EuclideanSpace ℝ (Fin 10) |
                  (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 9 = 0} =
                (⋂ j : Fin 10, (EuclideanSpace.proj j) ⁻¹' Icc (-1 : ℝ) 1) ∩
                  (EuclideanSpace.proj 9) ⁻¹' {0} := by
            ext y
            simp [EuclideanSpace.coe_proj]
          refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 10)) √10).of_isClosed_subset
            (by
              rw [hset]
              exact (isClosed_iInter fun j ↦
                isClosed_Icc.preimage (EuclideanSpace.proj j).continuous).inter
                (isClosed_singleton.preimage (EuclideanSpace.proj 9).continuous))
            fun y hy ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j : Fin 10, ‖y j‖ ^ 2
              ≤ ∑ _j : Fin 10, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                nlinarith [(hy.1 j).1, (hy.1 j).2]
            _ = 10 := by norm_num,
        ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩⟩,
      ⟨{y | (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 0 = 0},
        fun _ hx _ hy _ _ ha hb hab ↦
          ⟨fun j ↦ convex_Icc (-1 : ℝ) 1 (hx.1 j) (hy.1 j) ha hb hab, by simp [hx.2, hy.2]⟩,
        by
          have hset :
              {y : EuclideanSpace ℝ (Fin 10) |
                  (∀ j : Fin 10, y j ∈ Icc (-1 : ℝ) 1) ∧ y 0 = 0} =
                (⋂ j : Fin 10, (EuclideanSpace.proj j) ⁻¹' Icc (-1 : ℝ) 1) ∩
                  (EuclideanSpace.proj 0) ⁻¹' {0} := by
            ext y
            simp [EuclideanSpace.coe_proj]
          refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 10)) √10).of_isClosed_subset
            (by
              rw [hset]
              exact (isClosed_iInter fun j ↦
                isClosed_Icc.preimage (EuclideanSpace.proj j).continuous).inter
                (isClosed_singleton.preimage (EuclideanSpace.proj 0).continuous))
            fun y hy ↦ ?_
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j : Fin 10, ‖y j‖ ^ 2
              ≤ ∑ _j : Fin 10, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                nlinarith [(hy.1 j).1, (hy.1 j).2]
            _ = 10 := by norm_num,
        ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩⟩]
    let ϕ : Fin 2 → (Fin 10 → ℝ) → ℂ := fun i x ↦
      ((1 + Complex.I) / 600 : ℂ) *
        ((sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦ inner ℝ y (WithLp.toLp 2 x)) ''
          (B i : Set _)) : ℝ) : ℂ)
    let M : ℝ := (2 : ℝ) ^ max 10 1
    (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 10 ∧ (9 : ℝ) ≤ 9 ∧ (0 : ℝ) ≤ 1 / 300 ∧
      (∀ i : Fin 2, ∃ x y : Fin 10 → ℝ, ϕ i x ≠ ϕ i y) ∧
      (∀ i : Fin 2, ∃ x : Fin 10 → ℝ, (ϕ i x).im ≠ 0) ∧
      (∀ i : Fin 2, ϕ i 0 = 0) ∧
      (∀ i : Fin 2, IsL1Lipschitz (1 / 300) (ϕ i)) ∧
      (∀ i : Fin 2, ((coordSupport (ϕ i)).card : ℝ) ≤ 9) ∧
      (∀ j : Fin 10,
        (∑ _i ∈ Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i), (1 / 300 : ℝ)) ≤
          1 / (24 * 2 * √9)) ∧
      ((∀ w ∈ Metric.closedBall (0 : ℂ) 2,
          expectationParam (stdExponentialPi 10) ϕ w ≠ 0 ∧
            ‖expectationParam (stdExponentialPi 10) ϕ w‖ ≤ M) ∧
        ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 2) ∧ f 0 = 0 ∧
          Set.EqOn (Complex.exp ∘ f)
            (fun z ↦ expectationParam (stdExponentialPi 10) ϕ z) (Metric.ball 0 2) ∧
          (∀ j : ℕ,
            iteratedDeriv (j + 1) f 0 =
              (∫ x, (∑ i : Fin 2, ϕ i x) ^ (j + 1) ∂stdExponentialPi 10) -
                ∑ l ∈ Finset.Ico 1 (j + 1),
                  (Nat.choose j l : ℂ) * iteratedDeriv (j + 1 - l) f 0 *
                    ∫ x, (∑ i : Fin 2, ϕ i x) ^ l ∂stdExponentialPi 10) ∧
          ∃ k : ℕ,
            k ≤ Nat.ceil (Real.log ((4 * ((2 : ℝ) + 1) * Real.log M) /
              (((2 : ℝ) - 1) ^ 2 * (1 / 10 : ℝ))) / Real.log (((2 : ℝ) + 1) / 2)) ∧
            RelApprox (1 / 10 : ℝ) (Complex.exp (Complex.taylorSum k f 0 1))
              (expectationParam (stdExponentialPi 10) ϕ 1)) := by
  intro B ϕ M
  have hc_norm : ‖((1 + Complex.I) / 600 : ℂ)‖ ≤ 1 / 300 := by
    have heq : ((1 + Complex.I) / 600 : ℂ) = (1 / 300 : ℂ) * ((1 + Complex.I) / 2 : ℂ) := by
      ring
    have hnorm300 : ‖(1 / 300 : ℂ)‖ = 1 / 300 := by
      have hcast : ((1 / 300 : ℝ) : ℂ) = (1 / 300 : ℂ) := by norm_num
      rw [← hcast, Complex.norm_real]
      norm_num
    rw [heq, norm_mul, hnorm300]
    exact mul_le_of_le_one_right (by norm_num) norm_one_add_I_div_two_le_one
  obtain ⟨h00, hge0, hlip0, hsupp0⟩ :=
    witnessBox_supportFun_props 9 0 (by decide) (B 0) rfl hc_norm
  obtain ⟨h01, hge1, hlip1, hsupp1⟩ :=
    witnessBox_supportFun_props 0 1 (by decide) (B 1) rfl hc_norm
  have hϕ0 : ∀ i : Fin 2, ϕ i 0 = 0 := fun i ↦ by
    fin_cases i
    · exact h00
    · exact h01
  have him : ∀ i : Fin 2, ∃ x : Fin 10 → ℝ, (ϕ i x).im ≠ 0 := fun i ↦ by
    fin_cases i
    · refine ⟨Pi.single 0 1, ?_⟩
      have him_eq : (ϕ 0 (Pi.single 0 1)).im =
          (1 / 600 : ℝ) *
            sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦
              inner ℝ y (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))) '' (B 0 : Set _)) := by
        simp [ϕ, Complex.mul_im]
      change (ϕ 0 (Pi.single 0 1)).im ≠ 0
      rw [him_eq]
      linarith
    · refine ⟨Pi.single 1 1, ?_⟩
      have him_eq : (ϕ 1 (Pi.single 1 1)).im =
          (1 / 600 : ℝ) *
            sSup ((fun y : EuclideanSpace ℝ (Fin 10) ↦
              inner ℝ y (WithLp.toLp 2 (Pi.single 1 (1 : ℝ)))) '' (B 1 : Set _)) := by
        simp [ϕ, Complex.mul_im]
      change (ϕ 1 (Pi.single 1 1)).im ≠ 0
      rw [him_eq]
      linarith
  have hnonconst : ∀ i : Fin 2, ∃ x y : Fin 10 → ℝ, ϕ i x ≠ ϕ i y := fun i ↦ by
    obtain ⟨x, hx⟩ := him i
    refine ⟨x, 0, fun heq ↦ hx ?_⟩
    have him_eq := congrArg Complex.im heq
    rw [hϕ0 i, Complex.zero_im] at him_eq
    exact him_eq
  have hlip : ∀ i : Fin 2, IsL1Lipschitz (1 / 300) (ϕ i) := fun i ↦ by
    fin_cases i
    · exact hlip0
    · exact hlip1
  have hsupp : ∀ i : Fin 2, ((coordSupport (ϕ i)).card : ℝ) ≤ 9 := fun i ↦ by
    fin_cases i
    · exact_mod_cast hsupp0
    · exact_mod_cast hsupp1
  have hsum : ∀ j : Fin 10,
      (∑ _i ∈ Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i), (1 / 300 : ℝ)) ≤
        1 / (24 * 2 * √9) := fun j ↦ by
    have hcard : (Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 2)
    have hsqrt : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Finset.sum_const, nsmul_eq_mul, hsqrt]
    calc ((Finset.univ.filter fun i : Fin 2 ↦ j ∈ coordSupport (ϕ i)).card : ℝ) *
          (1 / 300 : ℝ)
        ≤ (2 : ℝ) * (1 / 300 : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)
      _ ≤ 1 / (24 * 2 * 3) := by norm_num
  have hmain := exponential_relative_taylor_approx (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (9 : ℝ) ≤ 9)
    (fun _ ↦ by norm_num) hlip hϕ0 hsupp hsum
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hnonconst, him, hϕ0, hlip, hsupp,
    hsum, hmain⟩

end Papers.arxiv_2606_23556

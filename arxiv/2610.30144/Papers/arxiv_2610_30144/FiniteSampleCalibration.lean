module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.InteriorCurvature
public import PaperLib.Probability.Concentration.EmpiricalL1

/-!
# Finite-Sample Multinomial Containment Radius

Formalizes the finite-sample deviation bound and containment guarantee of Theorem 5.2
(`thm:calibration`, `main.tex:322-335`,
`appendix.tex:358-385`) for `arXiv:2610.30144`.

## Main declarations

* `Papers.arxiv_2610_30144.l2NormSq_onesVec_sub_nsmul_le`: simplex vertex bound
  $\|\mathbf{1} - m p\|_2^2 \le m(m - 1)$ (`appendix.tex:371`).
* `Papers.arxiv_2610_30144.l2Norm_addASmoothEstimator_sub_le`: Euclidean bias-variance triangle
  decomposition for the add-$a$ smoothed estimator (`appendix.tex:367-372`).
* `Papers.arxiv_2610_30144.tcDivergence_le_finiteSampleThresholdRho_of_l2Norm_sub_le`:
  deterministic containment bound $D_\gamma^{\mathrm{TC}}(p^\star \Vert \widetilde p_n) \le
  \rho_{n, \delta, \gamma}^{\mathrm{FS}}$.
* `Papers.arxiv_2610_30144.finiteSample_tcDivergence_confidence`: $(1 - \delta)$-probability
  finite-sample containment guarantee for multinomial sampling (`thm:calibration`).

## Source correspondence

* `main.tex`.
* `appendix.tex` (`appendix.tex:358-385`).

## Formalization Notes

None.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2610_30144

section FiniteSampleCalibration

variable {m : ℕ}

private lemma sqrt_l2NormSq_smul (c : ℝ) (x : Fin m → ℝ) :
    Real.sqrt (l2NormSq (c • x)) = |c| * Real.sqrt (l2NormSq x) := by
  have hsq : l2NormSq (c • x) = c ^ 2 * l2NormSq x := by
    simp only [l2NormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma sqrt_l2NormSq_add_le (x y : Fin m → ℝ) :
    Real.sqrt (l2NormSq (x + y)) ≤ Real.sqrt (l2NormSq x) + Real.sqrt (l2NormSq y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) x y
  rw [← l2NormSq_def x, ← l2NormSq_def y] at hcs
  have hdot_le : ∑ j, x j * y j ≤ Real.sqrt (l2NormSq x) * Real.sqrt (l2NormSq y) := by
    have h1 : (∑ j, x j * y j) ^ 2 ≤ (Real.sqrt (l2NormSq x) * Real.sqrt (l2NormSq y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (l2NormSq_nonneg x), Real.sq_sqrt (l2NormSq_nonneg y)]
      exact hcs
    have hnn : 0 ≤ Real.sqrt (l2NormSq x) * Real.sqrt (l2NormSq y) := by positivity
    rcases le_or_gt (∑ j, x j * y j) 0 with hle | hgt
    · exact hle.trans hnn
    · have := sq_le_sq.mp h1
      rwa [abs_of_pos hgt, abs_of_nonneg hnn] at this
  have hexp : l2NormSq (x + y) ≤ (Real.sqrt (l2NormSq x) + Real.sqrt (l2NormSq y)) ^ 2 := by
    have hsum : l2NormSq (x + y) = l2NormSq x + 2 * (∑ j, x j * y j) + l2NormSq y := by
      have hterm (j : Fin m) : (x j + y j) ^ 2 = x j ^ 2 + 2 * (x j * y j) + y j ^ 2 := by ring
      simp only [l2NormSq_def, Pi.add_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, add_sq, Real.sq_sqrt (l2NormSq_nonneg x), Real.sq_sqrt (l2NormSq_nonneg y)]
    linarith
  calc Real.sqrt (l2NormSq (x + y))
    _ ≤ Real.sqrt ((Real.sqrt (l2NormSq x) + Real.sqrt (l2NormSq y)) ^ 2) :=
        Real.sqrt_le_sqrt hexp
    _ = Real.sqrt (l2NormSq x) + Real.sqrt (l2NormSq y) :=
        Real.sqrt_sq (by positivity)

/-- Simplex vertex deviation bound (`appendix.tex:371`):
for every $p \in \Delta_m$, $\|\mathbf{1} - m p\|_2^2 \le m(m - 1)$. -/
theorem l2NormSq_onesVec_sub_nsmul_le {p : Fin m → ℝ} (hp : p ∈ simplex m) :
    l2NormSq (onesVec m - (m : ℝ) • p) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have hsum_sq : ∑ j : Fin m, p j ^ 2 ≤ 1 := by
    calc ∑ j : Fin m, p j ^ 2 ≤ (∑ j : Fin m, p j) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hp0 j
      _ = 1 := by rw [hp1, one_pow]
  have hexp : l2NormSq (onesVec m - (m : ℝ) • p) =
      (m : ℝ) ^ 2 * (∑ j : Fin m, p j ^ 2) - (m : ℝ) := by
    have hterm (j : Fin m) :
        (1 - (m : ℝ) * p j) ^ 2 = 1 - 2 * (m : ℝ) * p j + (m : ℝ) ^ 2 * p j ^ 2 := by ring
    simp only [l2NormSq_def, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, hterm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp]
  nlinarith [sq_nonneg (m : ℝ)]

/-- Bias-variance coordinate decomposition of the add-$a$ estimator (`appendix.tex:367-369`):
when $\sum_j N_j = n$,
$\widetilde p_{n, j} - p_j = \frac{n}{n + m a}(\widehat p_{n, j} - p_j) +
\frac{a}{n + m a}(1 - m p_j)$. -/
theorem addASmoothEstimator_sub_apply {n : ℕ} {a : ℝ} (hden : (n : ℝ) + m * a ≠ 0)
    {N : Fin m → ℝ} (hN0 : ∀ j, 0 ≤ N j) (hN_sum : ∑ j, N j = n) (p : Fin m → ℝ) (j : Fin m) :
    addASmoothEstimator m n a N j - p j =
      (n : ℝ) / (n + m * a) * (N j / (n : ℝ) - p j) +
        a / (n + m * a) * (1 - (m : ℝ) * p j) := by
  rw [addASmoothEstimator_def, ← sub_eq_zero]
  have h1 : (N j + a) / ((n : ℝ) + m * a) - p j =
      (N j + a - p j * ((n : ℝ) + m * a)) / ((n : ℝ) + m * a) := by
    rw [sub_div, mul_div_cancel_right₀ _ hden]
  rw [h1]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero] at hN_sum
    have hNj0 : N j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hN0 k).mp hN_sum j (Finset.mem_univ j)
    simp only [Nat.cast_zero, zero_add, div_zero, zero_mul, zero_div, hNj0] at hden ⊢
    rw [div_mul_eq_mul_div, ← sub_div, ← zero_div ((m : ℝ) * a)]
    congr 1; ring
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h2 : (n : ℝ) / ((n : ℝ) + m * a) * (N j / (n : ℝ) - p j) =
        (N j - (n : ℝ) * p j) / ((n : ℝ) + m * a) := by
      rw [div_mul_eq_mul_div, mul_sub, mul_div_cancel₀ _ hn_ne]
    rw [h2, div_mul_eq_mul_div, ← add_div, ← sub_div, ← zero_div ((n : ℝ) + m * a)]
    congr 1; ring

/-- Add-$a$ smoothed estimator lies in the closed simplex $\Delta_m$ when $N_j \ge 0$,
$\sum_j N_j = n$, $a \ge 0$, and $n + m a > 0$. -/
theorem addASmoothEstimator_mem_simplex {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hden : 0 < (n : ℝ) + m * a) {N : Fin m → ℝ}
    (hN0 : ∀ j, 0 ≤ N j) (hN_sum : ∑ j, N j = n) :
    addASmoothEstimator m n a N ∈ simplex m := by
  refine mem_simplex_iff.2 ⟨fun j ↦ ?_, ?_⟩
  · rw [addASmoothEstimator_def]; exact div_nonneg (by linarith [hN0 j, ha]) hden.le
  · simp only [addASmoothEstimator_def, ← Finset.sum_div, Finset.sum_add_distrib, hN_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_self hden.ne'

/-- Euclidean error bound for the add-$a$ estimator (`appendix.tex:372`):
for $p \in \Delta_m$, $a \ge 0$, $n + m a > 0$, $N_j \ge 0$, and $\sum_j N_j = n$,
$\|\widetilde p_n - p\|_2 \le \frac{n}{n + m a}\|\widehat p_n - p\|_2 +
\frac{a\sqrt{m(m - 1)}}{n + m a}$. -/
theorem l2Norm_addASmoothEstimator_sub_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hden : 0 < (n : ℝ) + m * a) {N : Fin m → ℝ}
    (hN0 : ∀ j, 0 ≤ N j) (hN_sum : ∑ j, N j = n) {p : Fin m → ℝ}
    (hp : p ∈ simplex m) :
    Real.sqrt (l2NormSq (addASmoothEstimator m n a N - p)) ≤
      (n : ℝ) / (n + m * a) * Real.sqrt (l2NormSq (fun j ↦ N j / (n : ℝ) - p j)) +
        a * Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) / (n + m * a) := by
  let x : Fin m → ℝ := ((n : ℝ) / (n + m * a)) • (fun j ↦ N j / (n : ℝ) - p j)
  let y : Fin m → ℝ := (a / (n + m * a)) • (onesVec m - (m : ℝ) • p)
  have hdecomp : addASmoothEstimator m n a N - p = x + y := by
    ext j
    simp only [x, y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul]
    exact addASmoothEstimator_sub_apply hden.ne' hN0 hN_sum p j
  have htri : Real.sqrt (l2NormSq (addASmoothEstimator m n a N - p)) ≤
      Real.sqrt (l2NormSq x) + Real.sqrt (l2NormSq y) := by
    rw [hdecomp]; exact sqrt_l2NormSq_add_le x y
  have hx : Real.sqrt (l2NormSq x) =
      (n : ℝ) / (n + m * a) * Real.sqrt (l2NormSq (fun j ↦ N j / (n : ℝ) - p j)) := by
    rw [sqrt_l2NormSq_smul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hden.le)]
  have hy : Real.sqrt (l2NormSq y) ≤
      a * Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) / (n + m * a) := by
    rw [sqrt_l2NormSq_smul, abs_of_nonneg (div_nonneg ha hden.le), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (l2NormSq_onesVec_sub_nsmul_le hp)) ha)
      hden.le
  linarith

/-- Proximity to a lower-bounded simplex vector $p^\star$ with $p^\star_j \ge \underline p \ge 0$
places both $p^\star$ and $q$ inside $\Delta_m(\underline p / 2)$ (`appendix.tex:373-374`). -/
theorem mem_interiorSimplexEps_of_l2Norm_sub_le {p_star q : Fin m → ℝ}
    (hp_star : p_star ∈ simplex m) (hq : q ∈ simplex m)
    {p_min r : ℝ} (hp_min_nonneg : 0 ≤ p_min) (hp_min : ∀ j, p_min ≤ p_star j)
    (hdist : Real.sqrt (l2NormSq (q - p_star)) ≤ r) (hr : r ≤ p_min / 2) :
    p_star ∈ interiorSimplexEps m (p_min / 2) ∧ q ∈ interiorSimplexEps m (p_min / 2) := by
  obtain ⟨_, hp1⟩ := mem_simplex_iff.1 hp_star
  obtain ⟨_, hq1⟩ := mem_simplex_iff.1 hq
  have hp_sub : p_star ∈ interiorSimplexEps m (p_min / 2) :=
    mem_interiorSimplexEps_iff.2 ⟨fun j ↦ by linarith [hp_min j, hp_min_nonneg], hp1⟩
  have hq_sub : q ∈ interiorSimplexEps m (p_min / 2) := by
    refine mem_interiorSimplexEps_iff.2 ⟨fun j ↦ ?_, hq1⟩
    have hj_sq : (q j - p_star j) ^ 2 ≤ l2NormSq (q - p_star) := by
      rw [l2NormSq_def]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ((q - p_star) k)) (Finset.mem_univ j)
    have habs : |q j - p_star j| ≤ r := by
      calc |q j - p_star j| = Real.sqrt ((q j - p_star j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (l2NormSq (q - p_star)) := Real.sqrt_le_sqrt hj_sq
        _ ≤ r := hdist
    linarith [(abs_le.mp habs).1, hp_min j]
  exact ⟨hp_sub, hq_sub⟩

/-- Deterministic finite-sample containment bound (`thm:calibration`,
`appendix.tex:378-383`): whenever $\|\widetilde p_n - p^\star\|_2 \le r_{n, \delta, a} \le
\underline p / 2$,
$D_\gamma^{\mathrm{TC}}(p^\star \Vert \widetilde p_n) \le
\rho_{n, \delta, \gamma}^{\mathrm{FS}}$. -/
theorem tcDivergence_le_finiteSampleThresholdRho_of_l2Norm_sub_le
    {C : Matrix (Fin m) (Fin m) ℝ} {M_C : ℝ}
    (hC : ∀ j i, 0 ≤ C j i ∧ C j i ≤ M_C) {γ : ℝ} (hγ : 0 < γ)
    {p_star p_tilde : Fin m → ℝ} (hp_star : p_star ∈ simplex m) (hp_tilde : p_tilde ∈ simplex m)
    {p_min : ℝ} (hp_min_pos : 0 < p_min) (hp_min : ∀ j, p_min ≤ p_star j)
    {n : ℕ} {δ a : ℝ}
    (hdist : Real.sqrt (l2NormSq (p_tilde - p_star)) ≤ finiteSampleRadiusR m n δ a)
    (hr : finiteSampleRadiusR m n δ a ≤ p_min / 2) :
    tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
      finiteSampleThresholdRho m n γ M_C p_min δ a := by
  obtain ⟨hp_eps, hpt_eps⟩ :=
    mem_interiorSimplexEps_of_l2Norm_sub_le hp_star hp_tilde hp_min_pos.le hp_min hdist hr
  have hcurv := tcDivergence_le_of_mem_interiorSimplexEps hC hγ (half_pos hp_min_pos) hp_eps hpt_eps
  have hsq : l2NormSq (p_star - p_tilde) ≤ finiteSampleRadiusR m n δ a ^ 2 := by
    have hsymm : l2NormSq (p_star - p_tilde) = l2NormSq (p_tilde - p_star) := by
      simp only [l2NormSq_def, Pi.sub_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsymm]
    calc l2NormSq (p_tilde - p_star) = Real.sqrt (l2NormSq (p_tilde - p_star)) ^ 2 :=
          (Real.sq_sqrt (l2NormSq_nonneg _)).symm
      _ ≤ finiteSampleRadiusR m n δ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
  have hcoeff : 2⁻¹ * (γ * Real.exp (2 * M_C / γ) / (p_min / 2)) =
      γ * Real.exp (2 * M_C / γ) / p_min := by
    field_simp [hp_min_pos.ne']
  rw [finiteSampleThresholdRho_def]
  calc tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde
    _ ≤ 2⁻¹ * (γ * Real.exp (2 * M_C / γ) / (p_min / 2)) * l2NormSq (p_star - p_tilde) := hcurv
    _ = (γ * Real.exp (2 * M_C / γ) / p_min) * l2NormSq (p_star - p_tilde) := by rw [hcoeff]
    _ ≤ (γ * Real.exp (2 * M_C / γ) / p_min) * finiteSampleRadiusR m n δ a ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **Finite-sample containment theorem** (`thm:calibration`, `main.tex:322-335`,
`appendix.tex:358-385`):
for $n \ge 1$ i.i.d. categorical observations $X_1, \ldots, X_n$ with distribution
$p^\star \in \Delta_m^\circ$ satisfying $p^\star_j \ge \underline p > 0$, $0 < \delta < 1$,
$a > 0$, and $r_{n, \delta, a} \le \underline p / 2$, the add-$a$ estimator $\widetilde p_n$
contains $p^\star$ inside the $\rho_{n, \delta, \gamma}^{\mathrm{FS}}$-ball of
$D_\gamma^{\mathrm{TC}}$ with probability at least $1 - \delta$. -/
theorem finiteSample_tcDivergence_confidence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : Fin n, IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k : Fin n, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ simplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    {C : Matrix (Fin m) (Fin m) ℝ} {M_C : ℝ}
    (hC : ∀ j i, 0 ≤ C j i ∧ C j i ≤ M_C) {γ : ℝ} (hγ : 0 < γ)
    {p_min : ℝ} (hp_min_pos : 0 < p_min) (hp_min : ∀ j, p_min ≤ p_star j)
    {δ a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a)
    (hr : finiteSampleRadiusR m n δ a ≤ p_min / 2) :
    1 - δ ≤ P.real {ω |
      let N : Fin m → ℝ := fun j ↦ ∑ k : Fin n, if X k ω = j then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
        finiteSampleThresholdRho m n γ M_C p_min δ a} := by
  have hm_ne : NeZero m := neZero_of_mem_simplex hp_star
  have : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  let f : Fin m → Fin m → ℝ := fun j ξ ↦ if ξ = j then (1 : ℝ) else 0
  have hf_meas (j : Fin m) : Measurable (f j) :=
    (measurable_const.ite (measurableSet_singleton j) measurable_const)
  have hf_mem (j : Fin m) (ξ : Fin m) : f j ξ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [f]; split_ifs <;> norm_num
  have hf_int (j : Fin m) : ∫ ω', f j (X 0 ω') ∂P = p_star j := by
    have hpre : ∀ ω', f j (X 0 ω') = (X 0 ⁻¹' {j}).indicator (1 : Ω → ℝ) ω' := fun ω' ↦ by
      simp [f, Set.indicator]
    simp_rw [hpre]
    rw [integral_indicator_one (hX_meas 0 (measurableSet_singleton j))]
    exact h_law j
  have hhoeff := uniform_hoeffding_confidence (Y := Fin m) h_indep h_ident hf_meas hf_mem
    hδ0 hδ1.le
  simp only [Fintype.card_fin] at hhoeff
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hden_pos : 0 < (n : ℝ) + m * a := by positivity
  refine hhoeff.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  let N : Fin m → ℝ := fun j ↦ ∑ k : Fin n, if X k ω = j then (1 : ℝ) else 0
  have hN0 (j : Fin m) : 0 ≤ N j := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
  have hN_sum : ∑ j : Fin m, N j = n := by
    simp only [N]
    rw [Finset.sum_comm]
    simp
  let p_tilde := addASmoothEstimator m n a N
  have hpt_simp : p_tilde ∈ simplex m := addASmoothEstimator_mem_simplex ha.le hden_pos hN0 hN_sum
  have hcoord_sq (j : Fin m) :
      (N j / (n : ℝ) - p_star j) ^ 2 ≤ Real.log (2 * (m : ℝ) / δ) / (2 * (n : ℝ)) := by
    have hj := hω j
    rw [hf_int j, one_mul] at hj
    have heq_freq : ((n : ℝ)⁻¹ * ∑ k : Fin n, f j (X k ω)) = N j / (n : ℝ) := by
      simp only [N, f]; ring
    rw [heq_freq] at hj
    have hrad_nn : 0 ≤ Real.log (2 * (m : ℝ) / δ) / (2 * (n : ℝ)) := by
      have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (NeZero.pos m)
      have hrat : 1 ≤ 2 * (m : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      exact div_nonneg (Real.log_nonneg hrat) (by positivity)
    calc (N j / (n : ℝ) - p_star j) ^ 2 = |N j / (n : ℝ) - p_star j| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sqrt (Real.log (2 * (m : ℝ) / δ) / (2 * (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = Real.log (2 * (m : ℝ) / δ) / (2 * (n : ℝ)) := Real.sq_sqrt hrad_nn
  have hl2_hat :
      Real.sqrt (l2NormSq (fun j ↦ N j / (n : ℝ) - p_star j)) ≤
        Real.sqrt ((m : ℝ) / (2 * (n : ℝ)) * Real.log (2 * (m : ℝ) / δ)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [l2NormSq_def]
    calc ∑ j : Fin m, (N j / (n : ℝ) - p_star j) ^ 2
      _ ≤ ∑ _j : Fin m, Real.log (2 * (m : ℝ) / δ) / (2 * (n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hcoord_sq j
      _ = (m : ℝ) / (2 * (n : ℝ)) * Real.log (2 * (m : ℝ) / δ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hl2_tilde : Real.sqrt (l2NormSq (p_tilde - p_star)) ≤ finiteSampleRadiusR m n δ a := by
    rw [finiteSampleRadiusR_def]
    calc Real.sqrt (l2NormSq (p_tilde - p_star))
      _ ≤ (n : ℝ) / (n + m * a) * Real.sqrt (l2NormSq (fun j ↦ N j / (n : ℝ) - p_star j)) +
            a * Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) / (n + m * a) :=
          l2Norm_addASmoothEstimator_sub_le ha.le hden_pos hN0 hN_sum hp_star
      _ ≤ (n : ℝ) / (n + m * a) *
            Real.sqrt ((m : ℝ) / (2 * (n : ℝ)) * Real.log (2 * (m : ℝ) / δ)) +
            a * Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) / (n + m * a) := by
          gcongr
  exact tcDivergence_le_finiteSampleThresholdRho_of_l2Norm_sub_le hC hγ hp_star hpt_simp
    hp_min_pos hp_min hl2_tilde hr

end FiniteSampleCalibration

end Papers.arxiv_2610_30144

end

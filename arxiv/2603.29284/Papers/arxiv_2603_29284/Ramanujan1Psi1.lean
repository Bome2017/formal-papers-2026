module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Ramanujan's ${}_1\psi_1$ Summation Formula

Formalization of Ramanujan's ${}_1\psi_1$ summation formula `\eqref{e1}` and its shifted
integer-power specializations over $\mathbb{C}$ under standard Lean axioms on top of
`TauCeti.qPochhammerInf` and `QCalculus.tsum_qBinomial`:

1. **Absolute convergence (`summable_norm_ramanujan_1psi1`)**: bilateral series
   $\sum_{j \in \mathbb{Z}} z^j / (1 - x q^j)$ on $\lVert q \rVert < \lVert z \rVert < 1$
   with $q \ne 0$ (ensuring nondegenerate negative powers), $x \ne 0$, $(x; q)_\infty \ne 0$,
   and $(q / x; q)_\infty \ne 0$.
2. **Ismail's analytic continuation (`hasSum_ramanujan_1psi1`, `tsum_ramanujan_1psi1`)**:
   analyticity in $w \in B(0, \lVert x z \rVert)$, matching at $w = q^{n+1}$ via
   `QCalculus.tsum_qBinomial`, identity theorem, and specialization $w = x q$.
3. **Shifted power specializations & witness (`tsum_ramanujan_1psi1_pow`,
   `zpow_ne_zpow_pow_of_not_dvd`, `hasSum_ramanujan_1psi1_witness`)**.

## Main declarations

* `Papers.arxiv_2603_29284.summable_norm_ramanujan_1psi1`
* `Papers.arxiv_2603_29284.hasSum_ramanujan_1psi1`
* `Papers.arxiv_2603_29284.tsum_ramanujan_1psi1`
* `Papers.arxiv_2603_29284.zpow_ne_zpow_pow_of_not_dvd`
* `Papers.arxiv_2603_29284.summable_norm_ramanujan_1psi1_pow`
* `Papers.arxiv_2603_29284.hasSum_ramanujan_1psi1_pow`
* `Papers.arxiv_2603_29284.tsum_ramanujan_1psi1_pow`
* `Papers.arxiv_2603_29284.hasSum_ramanujan_1psi1_witness`

## Source correspondence

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`):
  - Section 4, `\eqref{e1}`: `Papers.arxiv_2603_29284.summable_norm_ramanujan_1psi1`,
    `Papers.arxiv_2603_29284.hasSum_ramanujan_1psi1`,
    `Papers.arxiv_2603_29284.tsum_ramanujan_1psi1`.
  - Section 4, shifted power specialization:
    `Papers.arxiv_2603_29284.summable_norm_ramanujan_1psi1_pow`,
    `Papers.arxiv_2603_29284.hasSum_ramanujan_1psi1_pow`,
    `Papers.arxiv_2603_29284.tsum_ramanujan_1psi1_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29284

/-! ### Private algebraic and analytic helpers -/

private lemma qPochhammer_ne_zero_of_qPochhammerInf_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n] at ha; exact left_ne_zero_of_mul ha

private lemma qPochhammerInf_mul_pow_ne_zero {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0 := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n] at ha; exact right_ne_zero_of_mul ha

private lemma one_sub_mul_zpow_ne_zero {x q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx1 : TauCeti.qPochhammerInf x q ≠ 0) (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0)
    (j : ℤ) : 1 - x * q ^ j ≠ 0 := by
  rcases j with k | m
  · have hk := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx1 (k + 1)
    rw [TauCeti.qPochhammer_succ] at hk
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using right_ne_zero_of_mul hk
  · have hm := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx2 (m + 1)
    rw [TauCeti.qPochhammer_succ] at hm
    have hid : 1 - x * q ^ Int.negSucc m =
        -(x * (q ^ (m + 1))⁻¹) * (1 - q / x * q ^ m) := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_succ]
      field_simp [hq0, hx0, pow_ne_zero m hq0]; ring
    rw [hid]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hx0 (inv_ne_zero (pow_ne_zero _ hq0))))
      (right_ne_zero_of_mul hm)

private lemma exists_bound_inv_qPochhammer {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((TauCeti.tendsto_qPochhammer hq a).inv₀ ha).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf a q)⁻¹ one_pos))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖
  refine ⟨max M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr hn), le_max_left M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]
  · have hball := hN n (by omega); rw [dist_eq_norm] at hball
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q n)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹,
      le_max_right M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]

/-! ### Absolute convergence of Ramanujan's ${}_1\psi_1$ series -/

/-- Absolute convergence of Ramanujan's ${}_1\psi_1$ series
$\sum_{j \in \mathbb{Z}} \frac{z^j}{1 - x q^j}$ on the annulus
$\lVert q \rVert < \lVert z \rVert < 1$ over $\mathbb{C}$. The hypothesis `hq0 : q ≠ 0` ensures
that $q^j$ for $j < 0$ is the genuine reciprocal $(q^{-j})^{-1}$ rather than Lean's totalized
$0^{-1} = 0$, while `hx1` and `hx2` ensure every denominator $1 - x q^j$ is nonzero. -/
theorem summable_norm_ramanujan_1psi1 {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) (hx0 : x ≠ 0) (hx1 : TauCeti.qPochhammerInf x q ≠ 0)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    Summable fun j : ℤ ↦ ‖z ^ j / (1 - x * q ^ j)‖ := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg q).trans_lt hqz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hq1 : ‖q‖ < 1 := hqz.trans hz
  have hqz_div : ‖q / z‖ < 1 := by rwa [norm_div, div_lt_one hz_pos]
  have hne := one_sub_mul_zpow_ne_zero hq0 hq1 hx0 hx1 hx2
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · have hlim : Filter.Tendsto (fun j : ℕ ↦ ‖x * q ^ j‖) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).norm.const_mul ‖x‖).congr
        fun j ↦ (norm_mul x (q ^ j)).symm
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    have h1x_pos : 0 < ‖1 - x * q ^ j‖ := norm_pos_iff.mpr (by simpa using hne j)
    have hden : (1 / 2 : ℝ) ≤ ‖1 - x * q ^ j‖ := by
      have htri := norm_le_norm_sub_add (1 : ℂ) (x * q ^ j); rw [norm_one] at htri; linarith
    rw [norm_norm, zpow_natCast, zpow_natCast, norm_div, norm_pow, ← div_one (2 * ‖z‖ ^ j)]
    exact (div_le_div_iff₀ h1x_pos zero_lt_one).mpr
      (by nlinarith [pow_nonneg (norm_nonneg z) j])
  · rw [← summable_nat_add_iff 1]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖q ^ (m + 1)‖) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp
        (Filter.tendsto_add_atTop_nat 1)).norm
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one (norm_nonneg _) hqz_div).mul_left (2 / ‖x‖ * ‖q / z‖)) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hx_pos))] with m hm
    have hrew : z ^ (-(m + 1 : ℕ) : ℤ) / (1 - x * q ^ (-(m + 1 : ℕ) : ℤ)) =
        (q / z) ^ (m + 1) / (q ^ (m + 1) - x) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hzm := pow_ne_zero (m + 1) hz0
      field_simp [pow_ne_zero (m + 1) hq0, hzm]; rw [div_pow, mul_div_cancel₀ _ hzm]
    have hden : ‖x‖ / 2 ≤ ‖q ^ (m + 1) - x‖ := by
      have htri := norm_le_norm_sub_add x (q ^ (m + 1)); rw [norm_sub_rev] at htri; linarith
    rw [norm_norm, hrew, norm_div, norm_pow, pow_succ']
    calc ‖q / z‖ * ‖q / z‖ ^ m / ‖q ^ (m + 1) - x‖
        ≤ ‖q / z‖ * ‖q / z‖ ^ m / (‖x‖ / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) m))
            (half_pos hx_pos) hden
      _ = 2 / ‖x‖ * ‖q / z‖ * ‖q / z‖ ^ m := by ring

/-! ### Ismail's analytic continuation proof -/

private noncomputable def ramanujanPos (q z x w : ℂ) : ℂ :=
  ∑' j : ℕ, TauCeti.qPochhammer x q j * TauCeti.qPochhammerInf (w * q ^ j) q * z ^ j

private noncomputable def ramanujanNeg (q z x w : ℂ) : ℂ :=
  ∑' m : ℕ, TauCeti.qPochhammerInf w q * (∏ k ∈ Finset.range (m + 1), (w - q ^ (k + 1))) /
    TauCeti.qPochhammer (q / x) q (m + 1) * (x * z) ^ (-(m + 1 : ℤ))

private noncomputable def ramanujanLHS (q z x w : ℂ) : ℂ :=
  ramanujanPos q z x w + ramanujanNeg q z x w

private noncomputable def ramanujanRHS (q z x w : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / x) q *
      TauCeti.qPochhammerInf (x * z) q * TauCeti.qPochhammerInf (q / (x * z)) q /
    (TauCeti.qPochhammerInf (q / x) q * TauCeti.qPochhammerInf (w / (x * z)) q *
      TauCeti.qPochhammerInf z q)

private lemma analyticOnNhd_ramanujanPos {q z x : ℂ} (hq1 : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    AnalyticOnNhd ℂ (ramanujanPos q z x) (Metric.ball 0 ‖x * z‖) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) ‖x * z‖
  let g : ℕ → ℂ → ℂ := fun j w ↦
    TauCeti.qPochhammer x q j * TauCeti.qPochhammerInf (w * q ^ j) q * z ^ j
  let M : ℝ := Real.exp (‖x‖ / (1 - ‖q‖)) *
    ((1 + ‖x * z‖) * Real.exp (‖q‖ * ‖x * z‖ / (1 - ‖q‖)))
  have hg_diff : ∀ j : ℕ, DifferentiableOn ℂ (g j) U := fun j ↦
    ((((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.mul_const (q ^ j))).const_mul _).mul_const _).differentiableOn
  have hg_le : ∀ (j : ℕ) (w : ℂ), w ∈ U → ‖g j w‖ ≤ M * ‖z‖ ^ j := fun j w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwq : ‖w * q ^ j‖ ≤ ‖x * z‖ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg w)
        (pow_le_one₀ (norm_nonneg q) hq1.le)).trans hw.le
    have h1 := QCalculus.norm_qPochhammer_le_exp x hq1 j
    have h2 : ‖TauCeti.qPochhammerInf (w * q ^ j) q‖ ≤
        (1 + ‖x * z‖) * Real.exp (‖q‖ * ‖x * z‖ / (1 - ‖q‖)) :=
      (TauCeti.norm_qPochhammerInf_le hq1 (w * q ^ j)).trans <| mul_le_mul
        ((norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith))
        (Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwq (norm_nonneg q)) (sub_pos.mpr hq1).le)
        (Real.exp_pos _).le (by positivity)
    dsimp only [g]; rw [norm_mul, norm_mul, norm_pow]
    exact (show _ ≤ M * ‖z‖ ^ j by dsimp only [M]; gcongr)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M)
    hg_diff Metric.isOpen_ball hg_le).analyticOnNhd Metric.isOpen_ball

private lemma prod_range_sub_pow_le {q : ℂ} (hq1 : ‖q‖ < 1) {r s : ℝ} (hr0 : 0 ≤ r)
    (hrs : r < s) : ∃ C > (0 : ℝ), ∀ (m : ℕ) (w : ℂ), ‖w‖ < r →
      ‖∏ k ∈ Finset.range (m + 1), (w - q ^ (k + 1))‖ ≤ C * s ^ (m + 1) := by
  have hs_pos : 0 < s := hr0.trans_lt hrs
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (sub_pos.mpr hrs)))
  let B : ℝ := max 1 ((r + 1) / s)
  have hB1 : 1 ≤ B := le_max_left 1 _
  refine ⟨B ^ K, pow_pos (lt_of_lt_of_le zero_lt_one hB1) K, fun m w hw ↦ ?_⟩
  have hfac : ∀ k : ℕ, ‖w - q ^ (k + 1)‖ ≤ (if k < K then B else 1) * s := fun k ↦ by
    have hq_le1 : ‖q‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
    have htri : ‖w - q ^ (k + 1)‖ ≤ r + ‖q‖ ^ (k + 1) := by
      have hsub := norm_sub_le w (q ^ (k + 1)); rw [norm_pow] at hsub; linarith
    split_ifs with hk
    · have h2 : r + 1 ≤ B * s := by
        calc r + 1 = ((r + 1) / s) * s := by field_simp [hs_pos.ne']
          _ ≤ B * s := mul_le_mul_of_nonneg_right (le_max_right 1 _) hs_pos.le
      linarith
    · have hq_lt : ‖q‖ ^ (k + 1) < s - r := hK k (Nat.le_of_not_lt hk); linarith
  have hprod_le : (∏ k ∈ Finset.range (m + 1), (if k < K then B else 1)) ≤ B ^ K := by
    rcases le_or_gt (m + 1) K with hmk | hKm
    · calc (∏ k ∈ Finset.range (m + 1), (if k < K then B else 1))
          ≤ ∏ _ ∈ Finset.range (m + 1), B := by gcongr; split_ifs <;> linarith [hB1]
        _ = B ^ (m + 1) := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ B ^ K := pow_le_pow_right₀ hB1 hmk
    · rw [← Finset.prod_range_mul_prod_Ico _ hKm.le]
      have h1 : (∏ k ∈ Finset.range K, (if k < K then B else 1)) = B ^ K := by
        rw [Finset.prod_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_range.mp hk) h, Finset.prod_const, Finset.card_range]
      have h2 : (∏ k ∈ Finset.Ico K (m + 1), (if k < K then B else 1)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.mem_Ico.mp hk).1.not_gt
      rw [h1, h2, mul_one]
  rw [norm_prod]
  calc (∏ k ∈ Finset.range (m + 1), ‖w - q ^ (k + 1)‖)
      ≤ ∏ k ∈ Finset.range (m + 1), (if k < K then B else 1) * s := by
        gcongr with k _; exact hfac k
    _ = (∏ k ∈ Finset.range (m + 1), (if k < K then B else 1)) * s ^ (m + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ B ^ K * s ^ (m + 1) := mul_le_mul_of_nonneg_right hprod_le (pow_nonneg hs_pos.le _)

private lemma differentiableOn_ramanujanNeg_ball {q z x : ℂ} (hq1 : ‖q‖ < 1)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) (hxz0 : x * z ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ‖x * z‖) :
    DifferentiableOn ℂ (ramanujanNeg q z x) (Metric.ball 0 r) := by
  let s : ℝ := (r + ‖x * z‖) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsxz : s < ‖x * z‖ := by dsimp only [s]; linarith
  have hs_pos : 0 < s := hr0.trans hrs
  have hxz_pos : 0 < ‖x * z‖ := norm_pos_iff.mpr hxz0
  obtain ⟨C₁, _, hprod⟩ := prod_range_sub_pow_le hq1 hr0.le hrs
  obtain ⟨C₂, _, hinv⟩ := exists_bound_inv_qPochhammer hq1 hx2
  let C₀ : ℝ := (1 + r) * Real.exp (‖q‖ * r / (1 - ‖q‖))
  let M : ℝ := C₀ * C₁ * C₂ * (s / ‖x * z‖)
  let ρ : ℝ := s / ‖x * z‖
  let g : ℕ → ℂ → ℂ := fun m w ↦
    TauCeti.qPochhammerInf w q * (∏ k ∈ Finset.range (m + 1), (w - q ^ (k + 1))) /
      TauCeti.qPochhammer (q / x) q (m + 1) * (x * z) ^ (-(m + 1 : ℤ))
  have hg_diff : ∀ m : ℕ, DifferentiableOn ℂ (g m) (Metric.ball 0 r) := fun m ↦
    ((((TauCeti.differentiable_qPochhammerInf_left hq1).mul
      (Differentiable.fun_finsetProd fun _ _ ↦ differentiable_id.sub_const _)).div_const
      _).mul_const _).differentiableOn
  have hg_le : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      ‖g m w‖ ≤ M * ρ ^ m := fun m w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hinf : ‖TauCeti.qPochhammerInf w q‖ ≤ C₀ :=
      (TauCeti.norm_qPochhammerInf_le hq1 w).trans (mul_le_mul
        ((norm_sub_le (1 : ℂ) w).trans (by rw [norm_one]; linarith))
        (Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw.le (norm_nonneg q)) (sub_pos.mpr hq1).le)
        (Real.exp_pos _).le (by positivity))
    have hp := hprod m w hw
    have hi := hinv (m + 1)
    have hzpow : ‖(x * z) ^ (-(m + 1 : ℤ))‖ = (‖x * z‖ ^ (m + 1))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, norm_inv, norm_pow]
    have h_assoc (a b c d e : ℝ) : a * (b * c) * d * e = a * b * d * (c * e) := by ring
    dsimp only [g]; rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, hzpow]
    calc ‖TauCeti.qPochhammerInf w q‖ * ‖∏ k ∈ Finset.range (m + 1), (w - q ^ (k + 1))‖ *
          ‖(TauCeti.qPochhammer (q / x) q (m + 1))⁻¹‖ * (‖x * z‖ ^ (m + 1))⁻¹
        ≤ C₀ * (C₁ * s ^ (m + 1)) * C₂ * (‖x * z‖ ^ (m + 1))⁻¹ := by gcongr
      _ = C₀ * C₁ * C₂ * (s / ‖x * z‖) ^ (m + 1) := by rw [h_assoc, ← div_eq_mul_inv, ← div_pow]
      _ = M * ρ ^ m := by
          dsimp only [M, ρ]; rw [mul_assoc (C₀ * C₁ * C₂), ← pow_succ' (s / ‖x * z‖) m]
  exact Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (div_nonneg hs_pos.le hxz_pos.le)
      ((div_lt_one hxz_pos).mpr hsxz)).mul_left M) hg_diff Metric.isOpen_ball hg_le

private lemma analyticOnNhd_ramanujanNeg {q z x : ℂ} (hq1 : ‖q‖ < 1)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) (hxz0 : x * z ≠ 0) :
    AnalyticOnNhd ℂ (ramanujanNeg q z x) (Metric.ball 0 ‖x * z‖) := fun w₀ hw₀ ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw₀
  let r : ℝ := (‖w₀‖ + ‖x * z‖) / 2
  exact ((differentiableOn_ramanujanNeg_ball hq1 hx2 hxz0 (r := r)
    (div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hxz0)) zero_lt_two)
    (by dsimp only [r]; linarith)).analyticOnNhd Metric.isOpen_ball) w₀
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith)

private lemma analyticOnNhd_ramanujanRHS {q z x : ℂ} (hq1 : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hxz0 : x * z ≠ 0) (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    AnalyticOnNhd ℂ (ramanujanRHS q z x) (Metric.ball 0 ‖x * z‖) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) ‖x * z‖
  have hnum : DifferentiableOn ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / x) q *
        TauCeti.qPochhammerInf (x * z) q * TauCeti.qPochhammerInf (q / (x * z)) q) U :=
    (((((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.div_const x)).const_mul _).mul_const _).mul_const _).differentiableOn
  have hden : DifferentiableOn ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf (q / x) q * TauCeti.qPochhammerInf (w / (x * z)) q *
        TauCeti.qPochhammerInf z q) U :=
    ((((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.div_const (x * z))).const_mul _).mul_const _).differentiableOn
  refine (hnum.div hden fun w hw ↦ ?_).analyticOnNhd Metric.isOpen_ball
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hwxz : ‖w / (x * z)‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hxz0)]
  exact mul_ne_zero (mul_ne_zero hx2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hwxz))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz)

private lemma prod_range_pow_sub_pow {R : Type*} [CommRing R] (q : R) (k m : ℕ) :
    (∏ r ∈ Finset.range (m + 1), (q ^ (k + m + 2) - q ^ (r + 1))) =
      (-1 : R) ^ (m + 1) * q ^ ((m + 2).choose 2) *
        TauCeti.qPochhammer (q ^ (k + 1)) q (m + 1) := by
  induction m with
  | zero =>
    simp only [Finset.prod_range_one, pow_zero, Nat.reduceAdd, Nat.choose_self,
      TauCeti.qPochhammer_one, pow_succ]; ring
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ r ∈ Finset.range (m + 1), (q ^ (k + (m + 1) + 2) - q ^ (r + 1 + 1))) =
        q ^ (m + 1) * ∏ r ∈ Finset.range (m + 1), (q ^ (k + m + 2) - q ^ (r + 1)) := by
      calc (∏ r ∈ Finset.range (m + 1), (q ^ (k + (m + 1) + 2) - q ^ (r + 1 + 1)))
          = ∏ r ∈ Finset.range (m + 1), (q * (q ^ (k + m + 2) - q ^ (r + 1))) :=
            Finset.prod_congr rfl fun r _ ↦ by
              rw [show k + (m + 1) + 2 = (k + m + 2) + 1 by omega, pow_succ', pow_succ' q (r + 1)]
              ring
        _ = q ^ (m + 1) * ∏ r ∈ Finset.range (m + 1), (q ^ (k + m + 2) - q ^ (r + 1)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hch : (m + 3).choose 2 = (m + 2).choose 2 + (m + 2) := by
      rw [Nat.choose_succ_succ' (m + 2) 1, Nat.choose_one_right, add_comm]
    have h0 : q ^ (k + (m + 1) + 2) - q ^ (0 + 1) = -q * (1 - q ^ (k + 1) * q ^ (m + 1)) := by
      rw [← pow_add, show k + 1 + (m + 1) = k + m + 2 by omega,
        show k + (m + 1) + 2 = (k + m + 2) + 1 by omega, pow_succ']; ring
    rw [hshift, ih, TauCeti.qPochhammer_succ (q ^ (k + 1)) q (m + 1), hch, pow_add q, h0]
    simp only [pow_add, pow_succ]; ring

private lemma ramanujanLHS_eq_ramanujanRHS_at_pow {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) (hx0 : x ≠ 0) (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) {n : ℕ}
    (hn : ‖q ^ (n + 1)‖ < ‖x * z‖) :
    ramanujanLHS q z x (q ^ (n + 1)) = ramanujanRHS q z x (q ^ (n + 1)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg q).trans_lt hqz).ne'
  have hq1 : ‖q‖ < 1 := hqz.trans hz
  have hxz0 : x * z ≠ 0 := mul_ne_zero hx0 hz0
  have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hxn_ne : TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n ≠ 0 := by
    rw [QCalculus.qPochhammer_mul_inv_pow_eq hq0 hx0 n]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
      (pow_ne_zero n hx0)) (inv_ne_zero (pow_ne_zero _ hq0)))
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx2 n)
  let c : ℂ := z ^ (-n : ℤ) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n)
  let f : ℕ → ℂ := fun k ↦
    c * (TauCeti.qPochhammer (x * (q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k * z ^ k)
  have hf_sum : Summable f := (QCalculus.summable_qBinomial_term (x * (q ^ n)⁻¹) hq1 hz).mul_left c
  have hsplit : (∑' k : ℕ, f k) = (∑ k ∈ Finset.range n, f k) + ∑' j : ℕ, f (j + n) :=
    (hf_sum.sum_add_tsum_nat_add n).symm
  have hpos_eq : (∑' j : ℕ, f (j + n)) = ramanujanPos q z x (q ^ (n + 1)) := by
    refine tsum_congr fun j ↦ ?_
    have hqjn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (j + n)
    have hadd_x : TauCeti.qPochhammer (x * (q ^ n)⁻¹) q (j + n) =
        TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n * TauCeti.qPochhammer x q j := by
      rw [add_comm j n, TauCeti.qPochhammer_add,
        show x * (q ^ n)⁻¹ * q ^ n = x by field_simp [hqn0]]
    have hinf_q := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 q (j + n)
    rw [show q * q ^ (j + n) = q ^ (n + 1) * q ^ j by rw [pow_succ', pow_add]; ring] at hinf_q
    have hz_pow : z ^ (-n : ℤ) * z ^ (j + n) = z ^ j := by
      rw [zpow_neg, zpow_natCast, pow_add, mul_comm (z ^ j),
        inv_mul_cancel_left₀ (pow_ne_zero n hz0)]
    set Ax := TauCeti.qPochhammer (x * (q ^ n)⁻¹) q (j + n)
    set Bx := TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n
    set Cq := TauCeti.qPochhammer q q (j + n)
    calc f (j + n)
        = (Ax / Bx) * (TauCeti.qPochhammerInf q q / Cq) * (z ^ (-n : ℤ) * z ^ (j + n)) := by
          dsimp only [f, c]; ring
      _ = TauCeti.qPochhammer x q j * TauCeti.qPochhammerInf (q ^ (n + 1) * q ^ j) q * z ^ j := by
          rw [show Ax = Bx * TauCeti.qPochhammer x q j from hadd_x, hinf_q, hz_pow,
            mul_div_cancel_left₀ _ hxn_ne, mul_div_cancel_left₀ _ hqjn]
  have hneg_eq : (∑ k ∈ Finset.range n, f k) = ramanujanNeg q z x (q ^ (n + 1)) := by
    have hfin : ramanujanNeg q z x (q ^ (n + 1)) = ∑ m ∈ Finset.range n,
        TauCeti.qPochhammerInf (q ^ (n + 1)) q *
          (∏ k ∈ Finset.range (m + 1), (q ^ (n + 1) - q ^ (k + 1))) /
          TauCeti.qPochhammer (q / x) q (m + 1) * (x * z) ^ (-(m + 1 : ℤ)) :=
      tsum_eq_sum fun m hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) (sub_self _),
          mul_zero, zero_div, zero_mul]
    rw [hfin, ← Finset.sum_range_reflect f n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    let k : ℕ := n - 1 - m
    have hkn : k + (m + 1) = n := by omega
    have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 k
    have hqx := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx2 (m + 1)
    have hxk : TauCeti.qPochhammer (x * (q ^ n)⁻¹) q k ≠ 0 := fun h0 ↦ hxn_ne <| by
      have h := TauCeti.qPochhammer_add (x * (q ^ n)⁻¹) q k (m + 1)
      rwa [hkn, h0, zero_mul] at h
    have hz_pow : z ^ (-n : ℤ) * z ^ k = (z ^ (m + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← hkn, pow_add]; field_simp [pow_ne_zero k hz0, pow_ne_zero _ hz0]
    have hadd_x : TauCeti.qPochhammer (x * (q ^ n)⁻¹) q n =
        TauCeti.qPochhammer (x * (q ^ n)⁻¹) q k *
          TauCeti.qPochhammer (x * (q ^ (m + 1))⁻¹) q (m + 1) := by
      have h := TauCeti.qPochhammer_add (x * (q ^ n)⁻¹) q k (m + 1)
      have hmul : x * (q ^ n)⁻¹ * q ^ k = x * (q ^ (m + 1))⁻¹ := by
        rw [← hkn, pow_add]; field_simp [pow_ne_zero k hq0, pow_ne_zero _ hq0]
      rwa [hkn, hmul] at h
    have hinf_q : TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q (m + 1) *
          TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
      have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 q n
      have h2 := TauCeti.qPochhammer_add q q k (m + 1)
      rw [hkn, ← pow_succ' q k] at h2; rw [h1, h2, mul_comm q (q ^ n), ← pow_succ]
    have hprod_id : (∏ r ∈ Finset.range (m + 1), (q ^ (n + 1) - q ^ (r + 1))) =
        (-1 : ℂ) ^ (m + 1) * q ^ ((m + 2).choose 2) *
          TauCeti.qPochhammer (q ^ (k + 1)) q (m + 1) := by
      rw [show n + 1 = k + m + 2 by omega]; exact prod_range_pow_sub_pow q k m
    have hxz_pow : (x * z) ^ (-(m + 1 : ℤ)) = (x ^ (m + 1) * z ^ (m + 1))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, mul_pow]
    have hm1_sq : ((-1 : ℂ) ^ (m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    change f k = _; dsimp only [f, c]
    rw [hinf_q, hadd_x, QCalculus.qPochhammer_mul_inv_pow_eq hq0 hx0 (m + 1), hxz_pow]
    set A := TauCeti.qPochhammer (x * (q ^ n)⁻¹) q k; set B := TauCeti.qPochhammer q q k
    set C := TauCeti.qPochhammer (q ^ (k + 1)) q (m + 1)
    set D := TauCeti.qPochhammerInf (q ^ (n + 1)) q; set E := TauCeti.qPochhammer (q / x) q (m + 1)
    calc z ^ (-n : ℤ) * (B * C * D / (A * ((-1 : ℂ) ^ (m + 1) * x ^ (m + 1) *
            (q ^ ((m + 2).choose 2))⁻¹ * E))) * (A / B * z ^ k)
        = (z ^ (-n : ℤ) * z ^ k) * ((A / A) * (B / B)) * (C * D / ((-1 : ℂ) ^ (m + 1) *
            x ^ (m + 1) * (q ^ ((m + 2).choose 2))⁻¹ * E)) := by ring
      _ = D * ((-1 : ℂ) ^ (m + 1) * q ^ ((m + 2).choose 2) * C) / E *
            (x ^ (m + 1) * z ^ (m + 1))⁻¹ := by
          rw [hz_pow, div_self hxk, div_self hqk, mul_one, mul_one]
          field_simp [pow_ne_zero _ hq0, pow_ne_zero _ hx0, pow_ne_zero _ hz0, hqx,
            pow_ne_zero (m + 1) (by norm_num : (-1 : ℂ) ≠ 0)]
          rw [hm1_sq, mul_one]
      _ = _ := by rw [← hprod_id]
  have hsum_eval : (∑' k : ℕ, f k) = ramanujanRHS q z x (q ^ (n + 1)) := by
    dsimp only [f]; rw [tsum_mul_left, QCalculus.tsum_qBinomial (x * (q ^ n)⁻¹) hq1 hz]
    have hwxz_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1
      (by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hxz0)] : ‖q ^ (n + 1) / (x * z)‖ < 1)
    have hqx_pow_ne : TauCeti.qPochhammerInf (q ^ (n + 1) / x) q ≠ 0 := by
      rw [show q ^ (n + 1) / x = q / x * q ^ n by rw [pow_succ']; ring]
      exact qPochhammerInf_mul_pow_ne_zero hq1 hx2 n
    have hz_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz
    have hqxn_ne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx2 n
    have hinf (a : ℂ) := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 a n
    have hnum_inf := hinf (x * z * (q ^ n)⁻¹)
    rw [mul_assoc (x * z), inv_mul_cancel₀ hqn0, mul_one] at hnum_inf
    have hqxz_inf := hinf (q / (x * z))
    rw [show q / (x * z) * q ^ n = q ^ (n + 1) / (x * z) by rw [pow_succ']; ring] at hqxz_inf
    have hqx_inf := hinf (q / x)
    rw [show q / x * q ^ n = q ^ (n + 1) / x by rw [pow_succ']; ring] at hqx_inf
    dsimp only [c, ramanujanRHS]
    rw [show x * (q ^ n)⁻¹ * z = x * z * (q ^ n)⁻¹ by ring, hnum_inf,
      QCalculus.qPochhammer_mul_inv_pow_eq hq0 hxz0 n,
      QCalculus.qPochhammer_mul_inv_pow_eq hq0 hx0 n, hqxz_inf, hqx_inf,
      show z ^ (-n : ℤ) = (z ^ n)⁻¹ by rw [zpow_neg, zpow_natCast], mul_pow]
    set W1 : ℂ := TauCeti.qPochhammerInf (q ^ (n + 1) / (x * z)) q
    set W2 : ℂ := TauCeti.qPochhammerInf (q ^ (n + 1) / x) q
    field_simp [pow_ne_zero _ hq0, pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0),
      pow_ne_zero _ hx0, pow_ne_zero _ hz0, hqxn_ne, hwxz_ne, hz_ne, hx2, hqx_pow_ne]
  rw [ramanujanLHS, ← hpos_eq, ← hneg_eq, add_comm, ← hsplit, hsum_eval]

private lemma ramanujanLHS_eq_ramanujanRHS {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖)
    (hz : ‖z‖ < 1) (hx0 : x ≠ 0) (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    Set.EqOn (ramanujanLHS q z x) (ramanujanRHS q z x) (Metric.ball 0 ‖x * z‖) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg q).trans_lt hqz).ne'
  have hq1 : ‖q‖ < 1 := hqz.trans hz
  have hxz0 : x * z ≠ 0 := mul_ne_zero hx0 hz0
  have hxz_pos : 0 < ‖x * z‖ := norm_pos_iff.mpr hxz0
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp (Filter.tendsto_add_atTop_nat 1)
  have htend : Filter.Tendsto (fun n : ℕ ↦ q ^ (n + 1)) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
      (Filter.Eventually.of_forall fun n ↦ pow_ne_zero (n + 1) hq0)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ramanujanLHS q z x (q ^ (n + 1)) = ramanujanRHS q z x (q ^ (n + 1)) := by
    filter_upwards [(by simpa using hpow.norm :
      Filter.Tendsto (fun n : ℕ ↦ ‖q ^ (n + 1)‖) Filter.atTop (nhds 0)).eventually
      (gt_mem_nhds hxz_pos)] with n hn
    exact ramanujanLHS_eq_ramanujanRHS_at_pow hq0 hqz hz hx0 hx2 hn
  exact ((analyticOnNhd_ramanujanPos hq1 hz).add
      (analyticOnNhd_ramanujanNeg hq1 hx2 hxz0)).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_ramanujanRHS hq1 hz hxz0 hx2)
    (convex_ball (0 : ℂ) ‖x * z‖).isPreconnected (Metric.mem_ball_self hxz_pos)
    (htend.frequently hev.frequently)

private lemma prod_range_mul_sub_pow {K : Type*} [Field K] {x q : K} (hx0 : x ≠ 0) (m : ℕ) :
    (∏ k ∈ Finset.range (m + 1), (x * q - q ^ (k + 1))) =
      -q * (1 - x) * (x * q) ^ m * TauCeti.qPochhammer (q / x) q m := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, TauCeti.qPochhammer_succ]
    have hfac : x * q - q ^ (m + 1 + 1) = x * q * (1 - q / x * q ^ m) := by
      rw [pow_succ', pow_succ' q m]; field_simp [hx0]
    rw [hfac, pow_succ (x * q) m]; ring

private lemma ramanujanPos_at_mul {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1)
    (hx0 : x ≠ 0) (hx1 : TauCeti.qPochhammerInf x q ≠ 0)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    ramanujanPos q z x (x * q) =
      TauCeti.qPochhammerInf x q * ∑' j : ℕ, z ^ (j : ℤ) / (1 - x * q ^ (j : ℤ)) := by
  have hq1 : ‖q‖ < 1 := hqz.trans hz
  rw [ramanujanPos, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hne' : 1 - x * q ^ j ≠ 0 := by
    simpa only [zpow_natCast] using one_sub_mul_zpow_ne_zero hq0 hq1 hx0 hx1 hx2 j
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 x (j + 1)
  rw [TauCeti.qPochhammer_succ, pow_succ'] at hfac
  rw [zpow_natCast, zpow_natCast, show x * q * q ^ j = x * (q * q ^ j) by ring, hfac]
  field_simp [hne']

private lemma ramanujanNeg_at_mul {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1)
    (hx0 : x ≠ 0) (hx1 : TauCeti.qPochhammerInf x q ≠ 0)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    ramanujanNeg q z x (x * q) =
      TauCeti.qPochhammerInf x q *
        ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) / (1 - x * q ^ (-(m + 1 : ℤ))) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg q).trans_lt hqz).ne'
  have hq1 : ‖q‖ < 1 := hqz.trans hz
  have h1x : 1 - x ≠ 0 := by
    simpa only [zpow_zero, mul_one] using one_sub_mul_zpow_ne_zero hq0 hq1 hx0 hx1 hx2 0
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq1 x
  rw [ramanujanNeg, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hqm := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx2 m
  have h1qx : 1 - q / x * q ^ m ≠ 0 := by
    have h := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hx2 (m + 1)
    rw [TauCeti.qPochhammer_succ] at h; exact right_ne_zero_of_mul h
  have hden := one_sub_mul_zpow_ne_zero hq0 hq1 hx0 hx1 hx2 (-(m + 1 : ℤ))
  have hneg_pow : (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by omega
  rw [hneg_pow, zpow_neg, zpow_natCast] at hden
  rw [prod_range_mul_sub_pow hx0 m, TauCeti.qPochhammer_succ (q / x) q m,
    show TauCeti.qPochhammerInf (x * q) q * (-q * (1 - x) * (x * q) ^ m *
        TauCeti.qPochhammer (q / x) q m) =
      ((1 - x) * TauCeti.qPochhammerInf (x * q) q) *
        (-q * (x * q) ^ m * TauCeti.qPochhammer (q / x) q m) by ring,
    ← hshift, hneg_pow, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
    mul_pow]
  field_simp [h1x, hqm, h1qx, hden, pow_ne_zero (m + 1) hx0, pow_ne_zero (m + 1) hz0,
    pow_ne_zero (m + 1) hq0]
  rw [show x - q * q ^ m = -(q ^ (m + 1) - x) by rw [pow_succ']; ring, div_neg, neg_neg,
    mul_pow, pow_succ' x m, pow_succ' q m]
  ring

/-! ### Ramanujan's ${}_1\psi_1$ summation theorem -/

/-- Ramanujan's ${}_1\psi_1$ summation formula (`HasSum` form) over $\mathbb{C}$: for $q \ne 0$,
$\lVert q \rVert < \lVert z \rVert < 1$, $x \ne 0$, $(x; q)_\infty \ne 0$, and
$(q / x; q)_\infty \ne 0$,
$$\sum_{j \in \mathbb{Z}} \frac{z^j}{1 - x q^j} =
\frac{(x z; q)_\infty (q / (x z); q)_\infty (q; q)_\infty^2}
{(x; q)_\infty (q / x; q)_\infty (z; q)_\infty (q / z; q)_\infty}.$$
The hypothesis `hq0 : q ≠ 0` ensures $q^j$ for $j < 0$ is nondegenerate rather than Lean's
totalized $0^{-1} = 0$. -/
theorem hasSum_ramanujan_1psi1 {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1)
    (hx0 : x ≠ 0) (hx1 : TauCeti.qPochhammerInf x q ≠ 0)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    HasSum (fun j : ℤ ↦ z ^ j / (1 - x * q ^ j))
      (TauCeti.qPochhammerInf (x * z) q * TauCeti.qPochhammerInf (q / (x * z)) q *
          TauCeti.qPochhammerInf q q ^ 2 /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q)) := by
  have hsum := (summable_norm_ramanujan_1psi1 hq0 hqz hz hx0 hx1 hx2).of_norm
  have htsum_split : (∑' j : ℤ, z ^ j / (1 - x * q ^ j)) =
      (∑' j : ℕ, z ^ (j : ℤ) / (1 - x * q ^ (j : ℤ))) +
        ∑' m : ℕ, z ^ (-(m + 1 : ℤ)) / (1 - x * q ^ (-(m + 1 : ℤ))) :=
    tsum_of_nat_of_neg_add_one (hsum.comp_injective Nat.cast_injective)
      (hsum.comp_injective fun _ _ hab ↦ by omega)
  have hmem : x * q ∈ Metric.ball (0 : ℂ) ‖x * z‖ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hqz (norm_pos_iff.mpr hx0)
  have heq := ramanujanLHS_eq_ramanujanRHS hq0 hqz hz hx0 hx2 hmem
  rw [ramanujanLHS, ramanujanPos_at_mul hq0 hqz hz hx0 hx1 hx2,
    ramanujanNeg_at_mul hq0 hqz hz hx0 hx1 hx2, ← mul_add, ← htsum_split] at heq
  dsimp only [ramanujanRHS] at heq
  rw [mul_div_cancel_left₀ q hx0, mul_div_mul_left q z hx0] at heq
  have htsum : (∑' j : ℤ, z ^ j / (1 - x * q ^ j)) =
      TauCeti.qPochhammerInf (x * z) q * TauCeti.qPochhammerInf (q / (x * z)) q *
          TauCeti.qPochhammerInf q q ^ 2 /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) := by
    rw [← mul_div_cancel_left₀ (∑' j : ℤ, z ^ j / (1 - x * q ^ j)) hx1, heq, div_div]; ring
  exact htsum ▸ hsum.hasSum

/-- Ramanujan's ${}_1\psi_1$ summation formula (`tsum` form) over $\mathbb{C}$; see
`hasSum_ramanujan_1psi1`. -/
theorem tsum_ramanujan_1psi1 {q z x : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz : ‖z‖ < 1)
    (hx0 : x ≠ 0) (hx1 : TauCeti.qPochhammerInf x q ≠ 0)
    (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    (∑' j : ℤ, z ^ j / (1 - x * q ^ j)) =
      TauCeti.qPochhammerInf (x * z) q * TauCeti.qPochhammerInf (q / (x * z)) q *
          TauCeti.qPochhammerInf q q ^ 2 /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) :=
  (hasSum_ramanujan_1psi1 hq0 hqz hz hx0 hx1 hx2).tsum_eq

/-! ### Shifted power specializations and non-vacuity witness -/

private lemma zpow_strictAnti_norm {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    StrictAnti fun k : ℤ ↦ ‖q‖ ^ k := by
  intro m n hmn
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℕ, 0 < d ∧ n = m + d := ⟨(n - m).toNat, by omega, by omega⟩
  dsimp only; rw [hd, zpow_add₀ hpos.ne', zpow_natCast]
  exact mul_lt_of_lt_one_right (zpow_pos hpos m) (pow_lt_one₀ hpos.le hq1 hd0.ne')

/-- If $0 < \lVert q \rVert < 1$ and $c \nmid d$ in $\mathbb{Z}$, then $q^d \ne (q^c)^k$ for
every $k \in \mathbb{Z}$. -/
theorem zpow_ne_zpow_pow_of_not_dvd {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {c d : ℤ}
    (hcd : ¬ c ∣ d) (k : ℤ) : q ^ d ≠ (q ^ c) ^ k := fun h ↦
  hcd ⟨k, (zpow_strictAnti_norm hq0 hq1).injective <| by
    rw [← norm_zpow, h, ← zpow_mul, norm_zpow]⟩

private lemma pow_ramanujan_side_conditions {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a c d : ℤ}
    (ha : 0 < a) (hac : a < c) (hd : ∀ k : ℤ, q ^ d ≠ (q ^ c) ^ k) :
    q ^ c ≠ 0 ∧ ‖q ^ c‖ < ‖q ^ a‖ ∧ ‖q ^ a‖ < 1 ∧ q ^ d ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ d) (q ^ c) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ c / q ^ d) (q ^ c) ≠ 0 := by
  have hqca : ‖q ^ c‖ < ‖q ^ a‖ := by
    simpa only [norm_zpow] using zpow_strictAnti_norm hq0 hq1 hac
  have hqa1 : ‖q ^ a‖ < 1 := by
    simpa only [norm_zpow, zpow_zero] using zpow_strictAnti_norm hq0 hq1 ha
  have hqc1 : ‖q ^ c‖ < 1 := hqca.trans hqa1
  have hqd0 : q ^ d ≠ 0 := zpow_ne_zero d hq0
  refine ⟨zpow_ne_zero c hq0, hqca, hqa1, hqd0, ?_, ?_⟩
  · refine TauCeti.qPochhammerInf_ne_zero hqc1 fun k h ↦ hd (-(k : ℤ)) ?_
    rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left h
  · refine TauCeti.qPochhammerInf_ne_zero hqc1 fun k h ↦ hd ((k + 1 : ℕ) : ℤ) ?_
    rw [zpow_natCast, pow_succ, eq_comm]
    calc (q ^ c) ^ k * q ^ c
        = (q ^ c / q ^ d * (q ^ c) ^ k) * q ^ d := by field_simp [hqd0]
      _ = q ^ d := by rw [h, one_mul]

/-- Absolute convergence of the shifted integer-power specialization of Ramanujan's ${}_1\psi_1$
series: for $0 < \lVert q \rVert < 1$, $a, b, c, d \in \mathbb{Z}$ with $0 < a < c$ and
$q^d \ne (q^c)^k$ for all $k \in \mathbb{Z}$, the series
$\sum_{j \in \mathbb{Z}} \frac{q^{a j + b}}{1 - q^{c j + d}}$ converges absolutely. -/
theorem summable_norm_ramanujan_1psi1_pow {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b c d : ℤ}
    (ha : 0 < a) (hac : a < c) (hd : ∀ k : ℤ, q ^ d ≠ (q ^ c) ^ k) :
    Summable fun j : ℤ ↦ ‖q ^ (a * j + b) / (1 - q ^ (c * j + d))‖ := by
  obtain ⟨hqc0, hqca, hqa1, hqd0, hx1, hx2⟩ :=
    pow_ramanujan_side_conditions hq0 hq1 ha hac hd
  refine ((summable_norm_ramanujan_1psi1 hqc0 hqca hqa1 hqd0 hx1 hx2).mul_left ‖q ^ b‖).congr
    fun j ↦ ?_
  rw [← norm_mul, mul_div_assoc', ← zpow_mul q a j, ← zpow_mul q c j,
    ← zpow_add₀ hq0 b (a * j), add_comm b (a * j), ← zpow_add₀ hq0 d (c * j), add_comm d (c * j)]

/-- Shifted integer-power specialization of Ramanujan's ${}_1\psi_1$ summation formula (`HasSum`
form): for $0 < \lVert q \rVert < 1$, $a, b, c, d \in \mathbb{Z}$ with $0 < a < c$ and
$q^d \ne (q^c)^k$ for all $k \in \mathbb{Z}$,
$$\sum_{j \in \mathbb{Z}} \frac{q^{a j + b}}{1 - q^{c j + d}} =
q^b \frac{(q^{a + d}; q^c)_\infty (q^{c - a - d}; q^c)_\infty (q^c; q^c)_\infty^2}
{(q^d; q^c)_\infty (q^{c - d}; q^c)_\infty (q^a; q^c)_\infty (q^{c - a}; q^c)_\infty}.$$ -/
theorem hasSum_ramanujan_1psi1_pow {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b c d : ℤ}
    (ha : 0 < a) (hac : a < c) (hd : ∀ k : ℤ, q ^ d ≠ (q ^ c) ^ k) :
    HasSum (fun j : ℤ ↦ q ^ (a * j + b) / (1 - q ^ (c * j + d)))
      (q ^ b *
        (TauCeti.qPochhammerInf (q ^ (a + d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ c) (q ^ c) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ d) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ a) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a)) (q ^ c)))) := by
  obtain ⟨hqc0, hqca, hqa1, hqd0, hx1, hx2⟩ :=
    pow_ramanujan_side_conditions hq0 hq1 ha hac hd
  have h := (hasSum_ramanujan_1psi1 hqc0 hqca hqa1 hqd0 hx1 hx2).mul_left (q ^ b)
  have hterm : ∀ j : ℤ, q ^ (a * j + b) / (1 - q ^ (c * j + d)) =
      q ^ b * ((q ^ a) ^ j / (1 - q ^ d * (q ^ c) ^ j)) := fun j ↦ by
    rw [mul_div_assoc', ← zpow_mul q a j, ← zpow_mul q c j, ← zpow_add₀ hq0 b (a * j),
      add_comm b (a * j), ← zpow_add₀ hq0 d (c * j), add_comm d (c * j)]
  have hrhs1 : q ^ d * q ^ a = q ^ (a + d) := by rw [← zpow_add₀ hq0, add_comm]
  have hrhs2 : q ^ c / (q ^ d * q ^ a) = q ^ (c - a - d) := by
    rw [← zpow_add₀ hq0, ← zpow_sub₀ hq0, sub_add_eq_sub_sub_swap]
  rw [← hrhs1, ← hrhs2, zpow_sub₀ hq0 c d, zpow_sub₀ hq0 c a]
  exact h.congr_fun hterm

/-- Shifted integer-power specialization of Ramanujan's ${}_1\psi_1$ summation formula (`tsum`
form); see `hasSum_ramanujan_1psi1_pow`. -/
theorem tsum_ramanujan_1psi1_pow {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b c d : ℤ}
    (ha : 0 < a) (hac : a < c) (hd : ∀ k : ℤ, q ^ d ≠ (q ^ c) ^ k) :
    (∑' j : ℤ, q ^ (a * j + b) / (1 - q ^ (c * j + d))) =
      q ^ b *
        (TauCeti.qPochhammerInf (q ^ (a + d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ c) (q ^ c) ^ 2 /
          (TauCeti.qPochhammerInf (q ^ d) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - d)) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ a) (q ^ c) *
            TauCeti.qPochhammerInf (q ^ (c - a)) (q ^ c))) :=
  (hasSum_ramanujan_1psi1_pow hq0 hq1 ha hac hd).tsum_eq

/-- Non-vacuity witness for Ramanujan's ${}_1\psi_1$ summation on $\mathbb{C}$ at
$(q, z, x) = (1 / 4, 1 / 2, -1)$, showing the hypotheses are jointly satisfiable and the
evaluated sum is nonzero. -/
theorem hasSum_ramanujan_1psi1_witness :
    HasSum (fun j : ℤ ↦ (1 / 2 : ℂ) ^ j / (1 - (-1 : ℂ) * (1 / 4 : ℂ) ^ j))
      (TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) *
          TauCeti.qPochhammerInf (-1 / 2) (1 / 4) * TauCeti.qPochhammerInf (1 / 4) (1 / 4) ^ 2 /
        (TauCeti.qPochhammerInf (-1) (1 / 4) * TauCeti.qPochhammerInf (-1 / 4) (1 / 4) *
          TauCeti.qPochhammerInf (1 / 2) (1 / 4) * TauCeti.qPochhammerInf (1 / 2) (1 / 4))) ∧
      TauCeti.qPochhammerInf (-1 / 2 : ℂ) (1 / 4) *
          TauCeti.qPochhammerInf (-1 / 2) (1 / 4) * TauCeti.qPochhammerInf (1 / 4) (1 / 4) ^ 2 /
        (TauCeti.qPochhammerInf (-1) (1 / 4) * TauCeti.qPochhammerInf (-1 / 4) (1 / 4) *
          TauCeti.qPochhammerInf (1 / 2) (1 / 4) * TauCeti.qPochhammerInf (1 / 2) (1 / 4)) ≠
        0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hne : ∀ a : ℂ, ‖a‖ < 1 → TauCeti.qPochhammerInf a (1 / 4) ≠ 0 :=
    fun _ ha ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hx1 : TauCeti.qPochhammerInf (-1 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq (by norm_num) (by norm_num)
  have hsum := hasSum_ramanujan_1psi1 (q := (1 / 4 : ℂ)) (z := 1 / 2) (x := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx1 (hne _ (by norm_num))
  rw [show (-1 : ℂ) * (1 / 2 : ℂ) = -1 / 2 by norm_num,
    show (1 / 4 : ℂ) / (-1 / 2 : ℂ) = -1 / 2 by norm_num,
    show (1 / 4 : ℂ) / (-1 : ℂ) = -1 / 4 by norm_num,
    show (1 / 4 : ℂ) / (1 / 2 : ℂ) = 1 / 2 by norm_num] at hsum
  exact ⟨hsum, div_ne_zero (mul_ne_zero (mul_ne_zero (hne _ (by norm_num)) (hne _ (by norm_num)))
    (pow_ne_zero 2 (hne _ hq)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hx1 (hne _ (by norm_num))) (hne _ (by norm_num)))
      (hne _ (by norm_num)))⟩

end Papers.arxiv_2603_29284

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2602_07563.RationalCumulants

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# Large-$n$ Limits of the First and Second Cumulants of Bipartite Matching

Exact large-$n$ asymptotics of the algebraic first and second cumulants of $n \times n$ minimum-cost
bipartite perfect matching from Johan Wästlund, *Moment generating functions in combinatorial
optimization: Bipartite matching* (`arXiv:2602.07563v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_07563.riemannZeta_two_re`,
  `Papers.arxiv_2602_07563.ratFirstCumulant_diag_eq_harmonic_sq`,
  `Papers.arxiv_2602_07563.tendsto_ratFirstCumulant_diag_atTop`,
  `Papers.arxiv_2602_07563.tendsto_ratFirstCumulant_diag_atTop_zeta`:
  $\kappa_1(C_n) = \sum_{i=1}^n i^{-2} \to \frac{\pi^2}{6} = \mathrm{Re}\,\zeta(2)$.
* `Papers.arxiv_2602_07563.ratFirstCumulant_diag_le_pi_sq_div_six`,
  `Papers.arxiv_2602_07563.abs_ratFirstCumulant_diag_sub_pi_sq_div_six_le`,
  `Papers.arxiv_2602_07563.tendsto_sqrt_mul_ratFirstCumulant_sub_pi_sq_div_six`:
  $\kappa_1(C_n) \le \pi^2/6$, $|\kappa_1(C_n) - \pi^2/6| \le 1/n$, and
  $\sqrt{n}(\kappa_1(C_n) - \pi^2/6) \to 0$.
* `Papers.arxiv_2602_07563.asymptoticMatchingVariance`,
  `Papers.arxiv_2602_07563.asymptoticMatchingVariance_def`,
  `Papers.arxiv_2602_07563.asymptoticMatchingVariance_pos`:
  $4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3) > 0$.
* `Papers.arxiv_2602_07563.tendsto_mul_ratSecondCumulant_diag_atTop_zeta`,
  `Papers.arxiv_2602_07563.tendsto_mul_ratSecondCumulant_diag_atTop`,
  `Papers.arxiv_2602_07563.tendsto_ratSecondCumulant_diag_atTop_zero`:
  $n\,\kappa_2(C_n) \to 4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3)$, $\kappa_2(C_n) \to 0$.

## Source correspondence

* Section 1.1, equations `\eqref{zeta2}` and `\eqref{varLimit}`, and Section 1.4, lines 5407–5408:
  all 13 public declarations above.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Topology Interval ENNReal
open Filter MeasureTheory Set

namespace Papers.arxiv_2602_07563

/-! ### 1. Zeta Values, First Cumulant Limit, and Rescaled Mean Bound -/

/-- Real part of Euler's evaluation $\mathrm{Re}\,\zeta(2) = \frac{\pi^2}{6}$. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by rw [riemannZeta_two]; push_cast; rfl
  rw [h, Complex.ofReal_re]

private theorem summable_one_div_nat_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) := by
  simpa [one_div] using Real.summable_nat_pow_inv.mpr hk
private theorem hasSum_zeta_nat_re {k : ℕ} (hk : 1 < k) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) (riemannZeta k).re := by
  have hsum := (summable_one_div_nat_pow hk).hasSum
  have hzeta := zeta_nat_eq_tsum_of_gt_one hk
  rw [show (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ k) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k : ℝ) : ℂ) by
    rw [Complex.ofReal_tsum]; congr 1 with n; push_cast; rfl] at hzeta
  have hre := congrArg Complex.re hzeta; rw [Complex.ofReal_re] at hre; rwa [hre]
private theorem hasSum_zeta_nat_succ_re {k : ℕ} (hk : 1 < k) :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ k) (riemannZeta k).re := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat_re hk)
  rwa [Finset.sum_range_one, show (1 : ℝ) / ((0 : ℕ) : ℝ) ^ k = 0 by
    rw [Nat.cast_zero, zero_pow (by omega), div_zero], sub_zero] at hshift

/-- Diagonal first cumulant identity $\kappa_1(C_n) = \sum_{i=1}^n \frac{1}{i^2}$ on $K_{n,n}$. -/
theorem ratFirstCumulant_diag_eq_harmonic_sq (n : ℕ) :
    ratFirstCumulant n n n = ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 := by
  rw [ratFirstCumulant_eq le_rfl le_rfl, coppersmithSorkin_diag_eq_harmonic_sq]

private theorem sum_Icc_one_inv_sq_eq_sum_range_succ (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
  have hsplit : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [Finset.range_eq_Ico, hsplit, Finset.sum_insert (by simp)]; simp

/-- Large-$n$ convergence of the first cumulant $\kappa_1(C_n) \to \frac{\pi^2}{6}$. -/
theorem tendsto_ratFirstCumulant_diag_atTop :
    Tendsto (fun n : ℕ ↦ ratFirstCumulant n n n) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
  (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    dsimp; rw [ratFirstCumulant_diag_eq_harmonic_sq, sum_Icc_one_inv_sq_eq_sum_range_succ]

/-- Large-$n$ convergence of the first cumulant $\kappa_1(C_n) \to \mathrm{Re}\,\zeta(2)$. -/
theorem tendsto_ratFirstCumulant_diag_atTop_zeta :
    Tendsto (fun n : ℕ ↦ ratFirstCumulant n n n) atTop (𝓝 (riemannZeta 2).re) :=
  riemannZeta_two_re ▸ tendsto_ratFirstCumulant_diag_atTop

/-- Monotone upper bound $\kappa_1(C_n) \le \frac{\pi^2}{6}$ for all $n \in \mathbb{N}$. -/
theorem ratFirstCumulant_diag_le_pi_sq_div_six (n : ℕ) :
    ratFirstCumulant n n n ≤ Real.pi ^ 2 / 6 := by
  rw [ratFirstCumulant_diag_eq_harmonic_sq, sum_Icc_one_inv_sq_eq_sum_range_succ,
    ← hasSum_zeta_two.tsum_eq]
  exact Summable.sum_le_tsum (Finset.range (n + 1)) (fun _ _ ↦ by positivity)
    hasSum_zeta_two.summable

/-- Quantitative $O(1/n)$ tail bound $\left|\kappa_1(C_n) - \frac{\pi^2}{6}\right| \le \frac{1}{n}$
for all $n \ge 1$. -/
theorem abs_ratFirstCumulant_diag_sub_pi_sq_div_six_le {n : ℕ} (hn : 1 ≤ n) :
    |ratFirstCumulant n n n - Real.pi ^ 2 / 6| ≤ 1 / (n : ℝ) := by
  have hdecomp : (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k : ℝ) ^ 2) +
      ∑' m : ℕ, (1 : ℝ) / ((m + (n + 1) : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 :=
    hasSum_zeta_two.tsum_eq ▸ Summable.sum_add_tsum_nat_add (n + 1) hasSum_zeta_two.summable
  have hdiff : Real.pi ^ 2 / 6 - ratFirstCumulant n n n =
      ∑' m : ℕ, (1 : ℝ) / ((m + (n + 1) : ℕ) : ℝ) ^ 2 := by
    rw [ratFirstCumulant_diag_eq_harmonic_sq, sum_Icc_one_inv_sq_eq_sum_range_succ]; linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ratFirstCumulant_diag_le_pi_sq_div_six n)),
    hdiff]
  refine ((summable_nat_add_iff (n + 1)).mpr hasSum_zeta_two.summable).tsum_le_of_sum_range_le
    fun M ↦ ?_
  have htel : ∀ K : ℕ, (∑ m ∈ Finset.range K,
      ((1 : ℝ) / ((m + n : ℕ) : ℝ) - 1 / ((m + 1 + n : ℕ) : ℝ))) =
      1 / (n : ℝ) - 1 / ((K + n : ℕ) : ℝ) := fun K ↦ by
    induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
    ((htel M).trans_le (by linarith [show (0 : ℝ) ≤ 1 / ((M + n : ℕ) : ℝ) by positivity]))
  have hpos1 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos2 : (0 : ℝ) < ((m + (n + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show ((m + 1 + n : ℕ) : ℝ) = ((m + (n + 1) : ℕ) : ℝ) from
      Nat.cast_inj.mpr (by omega : m + 1 + n = m + (n + 1)),
    show (1 : ℝ) / ((m + n : ℕ) : ℝ) - 1 / ((m + (n + 1) : ℕ) : ℝ) =
      1 / (((m + n : ℕ) : ℝ) * ((m + (n + 1) : ℕ) : ℝ)) by field_simp; push_cast; ring]
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [Nat.cast_le (α := ℝ).mpr (by omega : m + n ≤ m + (n + 1))])

private theorem tendsto_inv_sqrt_nat_atTop :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp; rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]

/-- Vanishing of the rescaled first cumulant
$\sqrt{n}\left(\kappa_1(C_n) - \frac{\pi^2}{6}\right) \to 0$ as $n \to \infty$. -/
theorem tendsto_sqrt_mul_ratFirstCumulant_sub_pi_sq_div_six :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (ratFirstCumulant n n n - Real.pi ^ 2 / 6))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_sqrt_nat_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  refine (mul_le_mul_of_nonneg_left (abs_ratFirstCumulant_diag_sub_pi_sq_div_six_le hn)
    (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp [hsq_pos.ne', hn_pos.ne']; exact Real.sq_sqrt hn_pos.le

/-- Asymptotic scaled variance constant $4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3)$ of
minimum-cost bipartite perfect matching on $K_{n,n}$. -/
noncomputable def asymptoticMatchingVariance : ℝ :=
  4 * (riemannZeta 2).re - 4 * (riemannZeta 3).re
/-- Unfolding lemma for `asymptoticMatchingVariance`. -/
theorem asymptoticMatchingVariance_def :
    asymptoticMatchingVariance = 4 * (riemannZeta 2).re - 4 * (riemannZeta 3).re := by rfl

/-- Strict positivity of the asymptotic matching variance constant
$4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3) > 0$. -/
theorem asymptoticMatchingVariance_pos : 0 < asymptoticMatchingVariance := by
  rw [asymptoticMatchingVariance_def]
  have h2 := hasSum_zeta_nat_re (k := 2) (by decide)
  have h3 := hasSum_zeta_nat_re (k := 3) (by decide)
  simp only [Nat.cast_ofNat] at h2 h3; rw [← h2.tsum_eq, ← h3.tsum_eq]
  have hlt : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3) < ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    refine Summable.tsum_lt_tsum (i := 2) (fun n ↦ ?_) (by norm_num) h3.summable h2.summable
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-! ### 2. Improper Logarithmic Integrals on `(0, 1)` -/

private noncomputable def leftEnd (k : ℕ) : ℝ := 1 / ((k : ℝ) + 3)
private noncomputable def rightEnd (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 3)
private theorem leftEnd_pos (k : ℕ) : 0 < leftEnd k := by dsimp [leftEnd]; positivity
private theorem rightEnd_lt_one (k : ℕ) : rightEnd k < 1 := by
  have h := leftEnd_pos k; dsimp [leftEnd, rightEnd] at h ⊢; linarith
private theorem leftEnd_lt_rightEnd (k : ℕ) : leftEnd k < rightEnd k := by
  dsimp [leftEnd, rightEnd]
  linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (3 : ℝ) ≤ (k : ℝ) + 3)]
private theorem tendsto_leftEnd : Tendsto leftEnd atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun k ↦ by
    dsimp [leftEnd]; push_cast; ring_nf
private theorem tendsto_rightEnd : Tendsto rightEnd atTop (𝓝 1) := by
  simpa [show rightEnd = fun k ↦ 1 - leftEnd k from rfl] using
    tendsto_const_nhds.sub tendsto_leftEnd
private theorem aecover_Ioc_ends :
    AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop (fun k : ℕ ↦ Ioc (leftEnd k) (rightEnd k)) :=
  aecover_Ioo_of_Ioc tendsto_leftEnd tendsto_rightEnd
private theorem Icc_ends_subset_Ioo (k : ℕ) :
    Icc (leftEnd k) (rightEnd k) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨(leftEnd_pos k).trans_le hx.1, hx.2.trans_lt (rightEnd_lt_one k)⟩

private theorem restrict_Ioc_ends_eq (k : ℕ) :
    (volume.restrict (Ioo (0 : ℝ) 1)).restrict (Ioc (leftEnd k) (rightEnd k)) =
      volume.restrict (Ioc (leftEnd k) (rightEnd k)) :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_ends_subset_Ioo k))

private theorem integrableOn_and_setIntegral_Ioo_zero_one_of_nonneg {f : ℝ → ℝ} {I : ℝ}
    (hcont : ContinuousOn f (Ioo 0 1)) (hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hlim : Tendsto (fun k : ℕ ↦ ∫ x in leftEnd k..rightEnd k, f x) atTop (𝓝 I)) :
    IntegrableOn f (Ioo 0 1) ∧ ∫ x in Ioo 0 1, f x = I := by
  have hfi : ∀ k : ℕ, IntegrableOn f (Ioc (leftEnd k) (rightEnd k))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦ by
    rw [IntegrableOn, restrict_Ioc_ends_eq]
    exact (hcont.mono (Icc_ends_subset_Ioo k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnng : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f :=
    (ae_restrict_mem measurableSet_Ioo).mono hnn
  have hlim' : Tendsto (fun k : ℕ ↦ ∫ x in Ioc (leftEnd k) (rightEnd k), f x
      ∂volume.restrict (Ioo (0 : ℝ) 1)) atTop (𝓝 I) := hlim.congr fun k ↦ by
    rw [intervalIntegral.integral_of_le (leftEnd_lt_rightEnd k).le, restrict_Ioc_ends_eq]
  exact ⟨aecover_Ioc_ends.integrable_of_integral_tendsto_of_nonneg_ae I hfi hnng hlim',
    aecover_Ioc_ends.integral_eq_of_tendsto_of_nonneg_ae I hnng hfi hlim'⟩

private theorem tendsto_intervalIntegral_ends_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun k : ℕ ↦ ∫ x in leftEnd k..rightEnd k, f x) atTop (𝓝 (∫ x in Ioo 0 1, f x)) :=
  (aecover_Ioc_ends.integral_tendsto_of_countably_generated hf).congr fun k ↦ by
    rw [restrict_Ioc_ends_eq, ← intervalIntegral.integral_of_le (leftEnd_lt_rightEnd k).le]

private theorem integrableOn_and_setIntegral_Ioo_of_hasSum
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c : ℕ → ℝ} {S : ℝ} (hmeas : Measurable f)
    (hF_nn : ∀ m, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F m x) (hF_int : ∀ m, IntegrableOn (F m) (Ioo 0 1))
    (hF_val : ∀ m, ∫ x in Ioo 0 1, F m x = c m)
    (hsum_pt : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun m ↦ F m x) (f x)) (hsum_c : HasSum c S) :
    IntegrableOn f (Ioo 0 1) ∧ ∫ x in Ioo 0 1, f x = S := by
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hnorm_eq : ∀ m, ∫ x, ‖F m x‖ ∂μ = c m := fun m ↦ by
    rw [← hF_val m]; exact integral_congr_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ Real.norm_of_nonneg (hF_nn m x hx))
  have hsum_norm : Summable (fun m ↦ ∫ x, ‖F m x‖ ∂μ) := by
    simpa only [hnorm_eq] using hsum_c.summable
  have hpt_eq : (fun x ↦ ∑' m, F m x) =ᵐ[μ] f :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hsum_pt x hx).tsum_eq
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]
    have hae_enorm : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun x ↦ ∑' m, ENNReal.ofReal (F m x) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        have hfx_nn : 0 ≤ f x := (hsum_pt x hx).tsum_eq ▸ tsum_nonneg fun m ↦ hF_nn m x hx
        dsimp; rw [Real.eNorm_eq_ofReal hfx_nn, ← (hsum_pt x hx).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hF_nn m x hx) (hsum_pt x hx).summable]
    have hmeas_m : ∀ m, AEMeasurable (fun x ↦ ENNReal.ofReal (F m x)) μ := fun m ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hF_int m).aemeasurable
    rw [lintegral_congr_ae hae_enorm, lintegral_tsum hmeas_m]
    have hterm : ∀ m, ∫⁻ x, ENNReal.ofReal (F m x) ∂μ = ENNReal.ofReal (c m) := fun m ↦ by
      rw [← hF_val m]; exact (ofReal_integral_eq_lintegral_ofReal (hF_int m)
        ((ae_restrict_mem measurableSet_Ioo).mono (hF_nn m))).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ by rw [← hnorm_eq m]; exact integral_nonneg fun _ ↦ norm_nonneg _) hsum_c.summable]
    exact ENNReal.ofReal_lt_top
  · have hhasSum_c' : HasSum (fun m ↦ ∫ x, F m x ∂μ) S := by simpa only [hF_val] using hsum_c
    rw [← integral_congr_ae hpt_eq]
    exact (hasSum_integral_of_summable_integral_norm hF_int hsum_norm).unique hhasSum_c'

private theorem indicator_one_sub_Ioo_eq (f : ℝ → ℝ) :
    (Ioo (0 : ℝ) 1).indicator (fun x ↦ f (1 - x)) =
      fun x ↦ (Ioo (0 : ℝ) 1).indicator f (1 - x) := by
  ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp [hx, show 1 - x ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  · simp [hx, show 1 - x ∉ Ioo (0 : ℝ) 1 from fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩]

private theorem integrableOn_comp_one_sub_Ioo {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun x ↦ f (1 - x)) (Ioo 0 1) := by
  rw [← integrable_indicator_iff measurableSet_Ioo] at hf ⊢
  rw [indicator_one_sub_Ioo_eq]; exact hf.comp_sub_left 1
private theorem setIntegral_one_sub_Ioo (f : ℝ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, f (1 - x)) = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    indicator_one_sub_Ioo_eq, integral_sub_left_eq_self _ volume 1]
private theorem tendsto_comp_leftEnd_zero {q : ℝ → ℝ} (hc : Continuous q) (hq0 : q 0 = 0) :
    Tendsto (fun k : ℕ ↦ q (leftEnd k)) atTop (𝓝 0) :=
  hq0 ▸ (hc.tendsto 0).comp tendsto_leftEnd
private theorem neg_log_le_four_div_fourth_root {x : ℝ} (hx0 : 0 < x) :
    -Real.log x ≤ 4 / Real.sqrt (Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hub := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs1))
  rw [Real.log_inv, Real.log_sqrt hs1.le, Real.log_sqrt hx0.le, ← one_div] at hub
  rw [div_eq_mul_one_div]; linarith
private theorem mul_neg_log_le_four_mul_three_fourths {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (-Real.log x) ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hs1_le : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
  refine (mul_le_mul_of_nonneg_left (neg_log_le_four_div_fourth_root hx0) hx0.le).trans ?_
  rw [show x * (4 / Real.sqrt (Real.sqrt x)) = 4 * Real.sqrt x * Real.sqrt (Real.sqrt x) by
    field_simp [hs2.ne']; nlinarith [Real.mul_self_sqrt hs1.le, Real.mul_self_sqrt hx0.le] ]
  exact mul_le_mul_of_nonneg_right (by linarith) hs2.le
private theorem mul_log_sq_le_sixteen_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hsq_ub : (Real.log x) ^ 2 ≤ (4 / Real.sqrt (Real.sqrt x)) ^ 2 := by
    simpa using pow_le_pow_left₀ (by linarith [Real.log_nonpos hx0.le hx1])
      (neg_log_le_four_div_fourth_root hx0) 2
  refine (mul_le_mul_of_nonneg_left hsq_ub hx0.le).trans_eq ?_
  field_simp [hs2.ne']; rw [Real.sq_sqrt hs1.le]; nlinarith [Real.sq_sqrt hx0.le]
private theorem integrableOn_and_setIntegral_pow_Ioo (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, x ^ m) = 1 / ((m : ℝ) + 1) := by
  refine ⟨(continuous_pow m).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [zero_pow (Nat.succ_ne_zero m)]

private theorem integrableOn_and_setIntegral_neg_log_mul_pow_Ioo (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (-Real.log x) * x ^ m) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, (-Real.log x) * x ^ m) = 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  set G : ℝ → ℝ := fun x ↦
    -(x ^ (m + 1) / ((m : ℝ) + 1)) * Real.log x + x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2
  have hcont : ContinuousOn (fun x : ℝ ↦ (-Real.log x) * x ^ m) (Ioo 0 1) :=
    (Real.continuousOn_log.mono fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').neg.mul
      (continuousOn_pow m)
  refine integrableOn_and_setIntegral_Ioo_zero_one_of_nonneg hcont
    (fun x hx ↦ mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
      (pow_nonneg hx.1.le m)) ?_
  have hftc : ∀ k : ℕ, (∫ x in leftEnd k..rightEnd k, (-Real.log x) * x ^ m) =
      G (rightEnd k) - G (leftEnd k) := fun k ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      ((hcont.mono (Icc_ends_subset_Ioo k)).intervalIntegrable_of_Icc (leftEnd_lt_rightEnd k).le)
    rw [uIcc_of_le (leftEnd_lt_rightEnd k).le] at hx
    have hx0 : 0 < x := (Icc_ends_subset_Ioo k hx).1
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ (m + 1) / ((m : ℝ) + 1))) (-(x ^ m)) x :=
      (((hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)).neg).congr_deriv (by simp [hm1])
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)
        (x ^ m / ((m : ℝ) + 1)) x :=
      ((hasDerivAt_pow (m + 1) x).div_const (((m + 1 : ℕ) : ℝ) ^ 2)).congr_deriv
        (by push_cast; field_simp [hm1])
    exact ((hd1.mul (Real.hasDerivAt_log hx0.ne')).add hd3).congr_deriv
      (by field_simp [hx0.ne', hm1]; ring)
  simp_rw [hftc]
  have hcG : ContinuousAt G 1 := by dsimp [G]; fun_prop (disch := norm_num)
  have hright : Tendsto (fun k : ℕ ↦ G (rightEnd k)) atTop (𝓝 (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [← (by simp [G] : G 1 = 1 / ((m + 1 : ℕ) : ℝ) ^ 2)]; exact hcG.tendsto.comp tendsto_rightEnd
  have h1 : Tendsto (fun k : ℕ ↦
      -((leftEnd k) ^ (m + 1) / ((m : ℝ) + 1)) * Real.log (leftEnd k)) atTop (𝓝 0) := by
    have hsq := tendsto_comp_leftEnd_zero
      (q := fun t ↦ 4 * Real.sqrt (Real.sqrt t) / ((m : ℝ) + 1)) (by fun_prop) (by simp)
    have hrew : ∀ k, -((leftEnd k) ^ (m + 1) / ((m : ℝ) + 1)) * Real.log (leftEnd k) =
        (leftEnd k) ^ m * ((leftEnd k) * (-Real.log (leftEnd k))) / ((m : ℝ) + 1) :=
      fun _ ↦ by rw [pow_succ]; ring
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hsq
    · have hx0 := leftEnd_pos k; have hx1 := (leftEnd_lt_rightEnd k).le.trans (rightEnd_lt_one k).le
      have := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1); rw [hrew k]; positivity
    · have hx0 := leftEnd_pos k; have hx1 := (leftEnd_lt_rightEnd k).le.trans (rightEnd_lt_one k).le
      have := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1); rw [hrew k]
      have hprod := mul_le_mul (pow_le_one₀ hx0.le hx1 (n := m))
        (mul_neg_log_le_four_mul_three_fourths hx0 hx1) (by positivity) zero_le_one
      rw [one_mul] at hprod; exact div_le_div_of_nonneg_right hprod (by positivity)
  have h2 := tendsto_comp_leftEnd_zero (q := fun t ↦ t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 2)
    (by fun_prop) (by simp [zero_pow (Nat.succ_ne_zero m)])
  have hleft : Tendsto (fun k : ℕ ↦ G (leftEnd k)) atTop (𝓝 0) := by simpa [G] using h1.add h2
  simpa using hright.sub hleft
private theorem integrableOn_neg_log_Ioo : IntegrableOn (fun x : ℝ ↦ -Real.log x) (Ioo 0 1) := by
  simpa using (integrableOn_and_setIntegral_neg_log_mul_pow_Ioo 0).1
private theorem integrableOn_neg_log_one_sub_Ioo :
    IntegrableOn (fun x : ℝ ↦ -Real.log (1 - x)) (Ioo 0 1) :=
  integrableOn_comp_one_sub_Ioo integrableOn_neg_log_Ioo
private theorem hasSum_pow_div_succ_eq_neg_log_div {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ x ^ m / ((m : ℝ) + 1)) ((-Real.log (1 - x)) / x) := by
  rw [div_eq_mul_inv]
  refine ((Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_pos hx.1]; exact hx.2)).mul_right x⁻¹).congr_fun fun _ ↦ by
    rw [pow_succ]; field_simp [hx.1.ne']

private theorem integrableOn_and_setIntegral_neg_log_one_sub_div_Ioo :
    IntegrableOn (fun x : ℝ ↦ (-Real.log (1 - x)) / x) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, (-Real.log (1 - x)) / x) = (riemannZeta 2).re := by
  refine integrableOn_and_setIntegral_Ioo_of_hasSum
    (F := fun m x ↦ x ^ m / ((m : ℝ) + 1)) (c := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2)
    (by fun_prop) (fun m _ hx ↦ div_nonneg (pow_nonneg hx.1.le m) (by positivity))
    (fun m ↦ (integrableOn_and_setIntegral_pow_Ioo m).1.div_const _) (fun m ↦ ?_)
    (fun _ hx ↦ hasSum_pow_div_succ_eq_neg_log_div hx) (hasSum_zeta_nat_succ_re (by decide : 1 < 2))
  rw [integral_div, (integrableOn_and_setIntegral_pow_Ioo m).2]; push_cast
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
private theorem integrableOn_and_setIntegral_neg_log_div_one_sub_Ioo :
    IntegrableOn (fun x : ℝ ↦ (-Real.log x) / (1 - x)) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, (-Real.log x) / (1 - x)) = (riemannZeta 2).re := by
  obtain ⟨hint, hval⟩ := integrableOn_and_setIntegral_neg_log_one_sub_div_Ioo
  exact ⟨by simpa [sub_sub_cancel] using integrableOn_comp_one_sub_Ioo hint,
    by simpa [sub_sub_cancel, hval] using
      setIntegral_one_sub_Ioo (fun x : ℝ ↦ (-Real.log (1 - x)) / x)⟩

private theorem integrableOn_and_setIntegral_log_one_sub_sq_div_sq_Ioo :
    IntegrableOn (fun x : ℝ ↦ (Real.log (1 - x)) ^ 2 / x ^ 2) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, (Real.log (1 - x)) ^ 2 / x ^ 2) = 2 * (riemannZeta 2).re := by
  set H : ℝ → ℝ := fun x ↦ -(1 - x) / x * (Real.log (1 - x)) ^ 2
  have hcont_log1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Ioo 0 1) :=
    Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hx.2).ne'
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.log (1 - x)) ^ 2 / x ^ 2) (Ioo 0 1) :=
    (hcont_log1.pow 2).div (continuousOn_pow 2) fun _ hx ↦ pow_ne_zero 2 hx.1.ne'
  refine integrableOn_and_setIntegral_Ioo_zero_one_of_nonneg hcont (fun _ _ ↦ by positivity) ?_
  obtain ⟨hint_z2, hval_z2⟩ := integrableOn_and_setIntegral_neg_log_one_sub_div_Ioo
  have hcont_z2 : ContinuousOn (fun x : ℝ ↦ (-Real.log (1 - x)) / x) (Ioo 0 1) :=
    hcont_log1.neg.div continuousOn_id fun _ hx ↦ hx.1.ne'
  have hftc : ∀ k : ℕ, (∫ x in leftEnd k..rightEnd k,
      ((Real.log (1 - x)) ^ 2 / x ^ 2 - 2 * ((-Real.log (1 - x)) / x))) =
      H (rightEnd k) - H (leftEnd k) := fun k ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
      (((hcont.sub (continuousOn_const.mul hcont_z2)).mono
        (Icc_ends_subset_Ioo k)).intervalIntegrable_of_Icc (leftEnd_lt_rightEnd k).le)
    rw [uIcc_of_le (leftEnd_lt_rightEnd k).le] at hx
    have hx0 : 0 < x := (Icc_ends_subset_Ioo k hx).1
    have hx1 : 0 < 1 - x := sub_pos.mpr (Icc_ends_subset_Ioo k hx).2
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd_factor : HasDerivAt (fun t : ℝ ↦ -(1 - t) / t) (1 / x ^ 2) x :=
      (hd_sub.neg.div (hasDerivAt_id x) hx0.ne').congr_deriv (by dsimp; field_simp [hx0.ne']; ring)
    have hd_log : HasDerivAt (fun t : ℝ ↦ (Real.log (1 - t)) ^ 2)
        (2 * Real.log (1 - x) * (-(1 - x)⁻¹)) x :=
      (((Real.hasDerivAt_log hx1.ne').comp x hd_sub).pow 2).congr_deriv (by dsimp; ring)
    exact (hd_factor.mul hd_log).congr_deriv (by field_simp [hx0.ne', hx1.ne']; ring)
  have hsplit : ∀ k : ℕ, (∫ x in leftEnd k..rightEnd k, (Real.log (1 - x)) ^ 2 / x ^ 2) =
      (H (rightEnd k) - H (leftEnd k)) +
        2 * ∫ x in leftEnd k..rightEnd k, (-Real.log (1 - x)) / x := fun k ↦ by
    have hsub := intervalIntegral.integral_sub
      ((hcont.mono (Icc_ends_subset_Ioo k)).intervalIntegrable_of_Icc
        (μ := volume) (leftEnd_lt_rightEnd k).le)
      (((hcont_z2.mono (Icc_ends_subset_Ioo k)).intervalIntegrable_of_Icc
        (μ := volume) (leftEnd_lt_rightEnd k).le).const_mul 2)
    rw [intervalIntegral.integral_const_mul] at hsub; linarith [hftc k, hsub]
  simp_rw [hsplit]
  have hH_right : Tendsto (fun k : ℕ ↦ H (rightEnd k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnum := tendsto_comp_leftEnd_zero (q := fun t ↦ 16 * Real.sqrt t) (by fun_prop) (by simp)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by rw [← zero_div (1 : ℝ)]; exact hnum.div tendsto_rightEnd one_ne_zero)
    have hr_pos : 0 < rightEnd k := (leftEnd_pos k).trans (leftEnd_lt_rightEnd k)
    have hl_pos := leftEnd_pos k
    rw [Real.norm_eq_abs]; dsimp [H]
    rw [show 1 - rightEnd k = leftEnd k by dsimp [leftEnd, rightEnd]; ring,
      abs_mul, abs_div, abs_neg, abs_of_pos hl_pos, abs_of_pos hr_pos,
      abs_of_nonneg (sq_nonneg _), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_log_sq_le_sixteen_sqrt hl_pos ((leftEnd_lt_rightEnd k).le.trans (rightEnd_lt_one k).le))
      hr_pos.le
  have hH_left : Tendsto (fun k : ℕ ↦ H (leftEnd k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub_lim : Tendsto (fun k : ℕ ↦ leftEnd k / (1 - leftEnd k)) atTop (𝓝 0) := by
      rw [← zero_div (1 : ℝ)]
      exact tendsto_leftEnd.div (by simpa using tendsto_const_nhds.sub tendsto_leftEnd) one_ne_zero
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hub_lim
    have hl_pos := leftEnd_pos k
    have h1_pos : 0 < 1 - leftEnd k :=
      sub_pos.mpr ((leftEnd_lt_rightEnd k).trans (rightEnd_lt_one k))
    have hlog_ub : -Real.log (1 - leftEnd k) ≤ leftEnd k / (1 - leftEnd k) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1_pos)
      rw [Real.log_inv] at h; exact h.trans_eq (by field_simp [h1_pos.ne']; ring)
    have hsq_ub : (Real.log (1 - leftEnd k)) ^ 2 ≤ (leftEnd k / (1 - leftEnd k)) ^ 2 := by
      simpa using pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos h1_pos.le (by linarith)))
        hlog_ub 2
    rw [Real.norm_eq_abs]; dsimp [H]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos h1_pos, abs_of_pos hl_pos,
      abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hsq_ub (by positivity)).trans_eq
      (by field_simp [hl_pos.ne', h1_pos.ne'])
  have hint_lim := tendsto_intervalIntegral_ends_of_integrableOn hint_z2
  rw [hval_z2] at hint_lim; simpa using (hH_right.sub hH_left).add (hint_lim.const_mul 2)

private theorem integrableOn_and_setIntegral_neg_log_mul_neg_log_one_sub_div_Ioo :
    IntegrableOn (fun y : ℝ ↦ (-Real.log y) * (-Real.log (1 - y)) / y) (Ioo 0 1) ∧
      (∫ y in Ioo (0 : ℝ) 1, (-Real.log y) * (-Real.log (1 - y)) / y) = (riemannZeta 3).re := by
  refine integrableOn_and_setIntegral_Ioo_of_hasSum
    (F := fun m y ↦ ((-Real.log y) * y ^ m) / ((m : ℝ) + 1))
    (c := fun m ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3)
    (by fun_prop) (fun m y hy ↦ div_nonneg (mul_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)) (pow_nonneg hy.1.le m)) (by positivity))
    (fun m ↦ (integrableOn_and_setIntegral_neg_log_mul_pow_Ioo m).1.div_const _) (fun m ↦ ?_)
    (fun y hy ↦ ?_) (hasSum_zeta_nat_succ_re (by decide : 1 < 3))
  · rw [integral_div, (integrableOn_and_setIntegral_neg_log_mul_pow_Ioo m).2]; push_cast
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  · have h := (hasSum_pow_div_succ_eq_neg_log_div hy).mul_left (-Real.log y)
    rw [← mul_div_assoc] at h; exact h.congr_fun fun _ ↦ mul_div_assoc _ _ _
private theorem integrableOn_and_setIntegral_neg_log_mul_neg_log_one_sub_div_one_sub_Ioo :
    IntegrableOn (fun y : ℝ ↦ (-Real.log y) * (-Real.log (1 - y)) / (1 - y)) (Ioo 0 1) ∧
      (∫ y in Ioo (0 : ℝ) 1, (-Real.log y) * (-Real.log (1 - y)) / (1 - y)) =
        (riemannZeta 3).re := by
  obtain ⟨hint, hval⟩ := integrableOn_and_setIntegral_neg_log_mul_neg_log_one_sub_div_Ioo
  have heq : (fun y : ℝ ↦ (-Real.log (1 - y)) * (-Real.log (1 - (1 - y))) / (1 - y)) =
      fun y : ℝ ↦ (-Real.log y) * (-Real.log (1 - y)) / (1 - y) := by
    ext y; rw [sub_sub_cancel, mul_comm]
  exact ⟨by simpa only [heq] using integrableOn_comp_one_sub_Ioo hint,
    by have h := setIntegral_one_sub_Ioo (fun y : ℝ ↦ (-Real.log y) * (-Real.log (1 - y)) / y)
       rwa [heq, hval] at h⟩
private theorem setIntegral_partC_limit_Ioo :
    (∫ y in Ioo (0 : ℝ) 1,
        2 * (-Real.log y) * (1 / y) * ((-Real.log (1 - y) - y) / (1 - y))) =
      4 * (riemannZeta 3).re - 2 * (riemannZeta 2).re := by
  obtain ⟨hi1, hv1⟩ := integrableOn_and_setIntegral_neg_log_mul_neg_log_one_sub_div_Ioo
  obtain ⟨hi2, hv2⟩ := integrableOn_and_setIntegral_neg_log_mul_neg_log_one_sub_div_one_sub_Ioo
  obtain ⟨hi3, hv3⟩ := integrableOn_and_setIntegral_neg_log_div_one_sub_Ioo
  have h12 : IntegrableOn (fun y : ℝ ↦ 2 * ((-Real.log y) * (-Real.log (1 - y)) / y) +
      2 * ((-Real.log y) * (-Real.log (1 - y)) / (1 - y))) (Ioo 0 1) :=
    (hi1.const_mul 2).add (hi2.const_mul 2)
  have hae : (fun y : ℝ ↦ 2 * (-Real.log y) * (1 / y) * ((-Real.log (1 - y) - y) / (1 - y)))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun y : ℝ ↦ (2 * ((-Real.log y) * (-Real.log (1 - y)) / y) +
        2 * ((-Real.log y) * (-Real.log (1 - y)) / (1 - y))) - 2 * ((-Real.log y) / (1 - y)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ by
      have hy0 := hy.1.ne'; have hy1 := (sub_pos.mpr hy.2).ne'; field_simp [hy0, hy1]; ring
  rw [integral_congr_ae hae, integral_sub h12 (hi3.const_mul 2),
    integral_add (hi1.const_mul 2) (hi2.const_mul 2),
    integral_const_mul, integral_const_mul, integral_const_mul, hv1, hv2, hv3]; ring

/-! ### 3. Step Functions, Harmonic Sums, and Convergence of $A_n$ -/

private noncomputable def stepFun (n : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  if 1 ≤ ⌊(n : ℝ) * x⌋₊ ∧ ⌊(n : ℝ) * x⌋₊ < n then c ⌊(n : ℝ) * x⌋₊ else 0

private theorem mem_Ico_div_iff_floor_eq {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) (x : ℝ) :
    x ∈ Ico ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ)) ↔ ⌊(n : ℝ) * x⌋₊ = i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hfl ↦ ?_⟩
  · have hle : (i : ℝ) ≤ (n : ℝ) * x := by have := (div_le_iff₀ hn_pos).mp hx1; linarith
    have hlt : (n : ℝ) * x < (i : ℝ) + 1 := by
      have := (lt_div_iff₀ hn_pos).mp hx2; push_cast at this; linarith
    exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hle)).mpr ⟨hle, hlt⟩
  · have hnn : 0 < (n : ℝ) * x := by
      by_contra hle; push Not at hle; have := Nat.floor_of_nonpos hle; omega
    obtain ⟨hle, hlt⟩ := (Nat.floor_eq_iff hnn.le).mp hfl
    exact ⟨(div_le_iff₀ hn_pos).mpr (by linarith),
      (lt_div_iff₀ hn_pos).mpr (by push_cast; linarith)⟩

private theorem floor_div_bounds {n k : ℕ} {x : ℝ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hfl : ⌊(n : ℝ) * x⌋₊ = k) : (k : ℝ) / (n : ℝ) ≤ x ∧ x / 2 ≤ (k : ℝ) / (n : ℝ) := by
  obtain ⟨h1, h2⟩ := (mem_Ico_div_iff_floor_eq hk1 hkn x).mpr hfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
  have h3 := h2.trans_le (div_le_div_of_nonneg_right hk2 hn_pos.le)
  rw [mul_div_assoc] at h3; exact ⟨h1, by linarith⟩

private theorem eventually_two_le_floor_and_lt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ ⌊(n : ℝ) * x⌋₊ ∧ ⌊(n : ℝ) * x⌋₊ < n := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / x))] with n hn hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_lt : 2 < (n : ℝ) * x := by have := (div_lt_iff₀ hx.1).mp hgt; linarith
  exact ⟨Nat.le_floor (by exact_mod_cast h2_lt.le),
    (Nat.floor_lt (by positivity)).mpr (by nlinarith [hx.2])⟩

private theorem stepFun_eq_sum_indicator (n : ℕ) (c : ℕ → ℝ) :
    stepFun n c = fun x : ℝ ↦ ∑ i ∈ Finset.Ico 1 n,
      (Ico ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ))).indicator (fun _ ↦ c i) x := by
  ext x; dsimp [stepFun]; split_ifs with hk
  · symm; refine Finset.sum_eq_single ⌊(n : ℝ) * x⌋₊ ?_
      (fun hmem ↦ absurd (Finset.mem_Ico.mpr hk) hmem) |>.trans
      (indicator_of_mem ((mem_Ico_div_iff_floor_eq hk.1 hk.2 x).mpr rfl) _)
    intro i hi hne; have := Finset.mem_Ico.mp hi
    exact indicator_of_notMem
      (fun hx ↦ hne ((mem_Ico_div_iff_floor_eq this.1 this.2 x).mp hx).symm) _
  · symm; refine Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun hx ↦ hk ?_) _
    have := Finset.mem_Ico.mp hi; rwa [(mem_Ico_div_iff_floor_eq this.1 this.2 x).mp hx]

private theorem integrableOn_and_setIntegral_stepFun (n : ℕ) (c : ℕ → ℝ) :
    IntegrableOn (stepFun n c) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, stepFun n c x) = (1 / (n : ℝ)) * ∑ i ∈ Finset.Ico 1 n, c i := by
  rw [stepFun_eq_sum_indicator]
  set s : ℕ → Set ℝ := fun i ↦ Ico ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ))
  have hs_sub : ∀ i ∈ Finset.Ico 1 n, s i ⊆ Ioo (0 : ℝ) 1 := fun i hi _ hx ↦ by
    have := Finset.mem_Ico.mp hi; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (by omega)) hn_pos) hx.1,
      lt_of_lt_of_le hx.2 ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega)))⟩
  have hint_i : ∀ i ∈ Finset.Ico 1 n,
      IntegrableOn (fun x ↦ (s i).indicator (fun _ ↦ c i) x) (Ioo 0 1) := fun i _ ↦
    ((integrableOn_const (by simp [s, Real.volume_Ico] : volume (s i) ≠ ⊤)).integrable_indicator
      measurableSet_Ico).integrableOn
  have hsum_int : ∀ t : Finset ℕ, (∀ i ∈ t, IntegrableOn (fun x ↦ (s i).indicator (fun _ ↦ c i) x)
      (Ioo 0 1)) → IntegrableOn (fun x ↦ ∑ i ∈ t, (s i).indicator (fun _ ↦ c i) x) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, ∑ i ∈ t, (s i).indicator (fun _ ↦ c i) x) =
        ∑ i ∈ t, ∫ x in Ioo (0 : ℝ) 1, (s i).indicator (fun _ ↦ c i) x := by
    classical
    intro t; induction t using Finset.induction with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro ht; obtain ⟨ht_i, ht_v⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have ha_i := ht a (Finset.mem_insert_self a t); simp_rw [Finset.sum_insert ha]
      exact ⟨ha_i.add ht_i, by rw [integral_add ha_i ht_i, ht_v]⟩
  obtain ⟨hint_tot, hval_tot⟩ := hsum_int (Finset.Ico 1 n) hint_i
  refine ⟨hint_tot, ?_⟩; rw [hval_tot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := Finset.mem_Ico.mp hi; exact Nat.cast_pos.mpr (by omega)
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict_of_subset (hs_sub i hi),
    setIntegral_const, Measure.real]; dsimp [s]
  rw [Real.volume_Ico, show ((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ) = 1 / (n : ℝ) by
    push_cast; field_simp [hn_pos.ne']; ring, ENNReal.toReal_ofReal (by positivity)]

private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (f k - f (k + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private theorem sum_range_sub_reindex {n m : ℕ} (hm : m ≤ n) (g : ℕ → ℝ) :
    (∑ r ∈ Finset.range m, g (n - r)) = ∑ k ∈ Finset.Ico (n - m) n, g (k + 1) :=
  Finset.sum_bij (fun r _ ↦ n - 1 - r)
    (fun r hr ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hr; omega))
    (fun _ hr₁ _ hr₂ _ ↦ by have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
    (fun k hk ↦ ⟨n - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
      by have := Finset.mem_Ico.mp hk; omega⟩)
    (fun _ hr ↦ by have := Finset.mem_range.mp hr; congr 1; omega)

private theorem sum_range_inv_sub_bounds {n m : ℕ} (hm : m < n) :
    -Real.log (1 - (m : ℝ) / (n : ℝ)) - 1 / ((n - m : ℕ) : ℝ) ≤
        (∑ r ∈ Finset.range m, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ∧
      (∑ r ∈ Finset.range m, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ≤
        -Real.log (1 - (m : ℝ) / (n : ℝ)) := by
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hanti : AntitoneOn (fun t : ℝ ↦ t⁻¹) (Icc ((n - m : ℕ) : ℝ) (n : ℝ)) :=
    antitoneOn_inv_pos.mono fun _ ht ↦ lt_of_lt_of_le hnm_pos ht.1
  have hint_eq : (∫ t in ((n - m : ℕ) : ℝ)..(n : ℝ), t⁻¹) =
      -Real.log (1 - (m : ℝ) / (n : ℝ)) := by
    have hsub_ne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
    rw [integral_inv_of_pos hnm_pos hn_pos, show (n : ℝ) / ((n - m : ℕ) : ℝ) =
      (1 - (m : ℝ) / (n : ℝ))⁻¹ by rw [Nat.cast_sub hm.le]; field_simp [hn_pos.ne', hsub_ne],
      Real.log_inv]
  rw [sum_range_sub_reindex hm.le (fun j ↦ (1 : ℝ) / (j : ℝ))]; simp only [one_div]
  have hub : (∑ k ∈ Finset.Ico (n - m) n, ((k + 1 : ℕ) : ℝ)⁻¹) ≤
      -Real.log (1 - (m : ℝ) / (n : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, hint_eq] using hanti.sum_le_integral_Ico (by omega)
  have hlb_int : -Real.log (1 - (m : ℝ) / (n : ℝ)) ≤ ∑ k ∈ Finset.Ico (n - m) n, (k : ℝ)⁻¹ := by
    simpa only [hint_eq] using hanti.integral_le_sum_Ico (by omega)
  have htel := sum_Ico_sub_succ (fun k : ℕ ↦ (k : ℝ)⁻¹) (a := n - m) (b := n) (by omega)
  rw [Finset.sum_sub_distrib] at htel
  exact ⟨by linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity, one_div ((n - m : ℕ) : ℝ)], hub⟩

private theorem sum_Icc_inv_bounds {l n : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    Real.log ((n : ℝ) / (l : ℝ)) ≤ (∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ)) ∧
      (∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ)) ≤
        1 / (l : ℝ) + Real.log ((n : ℝ) / (l : ℝ)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hl1 hln)
  have hanti : AntitoneOn (fun t : ℝ ↦ t⁻¹) (Icc (l : ℝ) (n : ℝ)) :=
    antitoneOn_inv_pos.mono fun _ ht ↦ lt_of_lt_of_le hl_pos ht.1
  have hint_eq : (∫ t in (l : ℝ)..(n : ℝ), t⁻¹) = Real.log ((n : ℝ) / (l : ℝ)) :=
    integral_inv_of_pos hl_pos hn_pos
  have hlb : Real.log ((n : ℝ) / (l : ℝ)) ≤ ∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ) := by
    simpa only [one_div, hint_eq] using (hanti.integral_le_sum_Ico hln).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦ by positivity)
  have hIcc : Finset.Icc l n = insert l (Finset.Ico (l + 1) (n + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit : (∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ)) =
      1 / (l : ℝ) + ∑ k ∈ Finset.Ico l n, ((k + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hIcc, Finset.sum_insert (by simp)]; congr 1
    exact Finset.sum_bij (fun j _ ↦ j - 1)
      (fun _ hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun _ hj₁ _ hj₂ _ ↦ by have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hk; omega),
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ hj ↦ by have := Finset.mem_Ico.mp hj; rw [one_div, Nat.sub_add_cancel (by omega)])
  have hub_tail : (∑ k ∈ Finset.Ico l n, ((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((n : ℝ) / (l : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, hint_eq] using hanti.sum_le_integral_Ico hln
  exact ⟨hlb, by linarith⟩

private theorem sum_range_inv_sub_self_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ Finset.range n, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have hre : (∑ r ∈ Finset.range n, (1 : ℝ) / ((n - r : ℕ) : ℝ)) =
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) := by
    rw [sum_range_sub_reindex le_rfl (fun j ↦ (1 : ℝ) / (j : ℝ)), Nat.sub_self]
    exact Finset.sum_bij (fun k _ ↦ k + 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp hk; omega))
      (fun _ _ _ _ _ ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hre]; simpa using (sum_Icc_inv_bounds le_rfl hn).2

private theorem tendsto_one_add_log_sq_div_nat :
    Tendsto (fun n : ℕ ↦ (1 + Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (by filter_upwards [eventually_ge_atTop 1] with _ _; positivity) ?_
    (by simpa [div_eq_mul_inv] using tendsto_inv_sqrt_nat_atTop.const_mul 25)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs2 : 1 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn1)
  have hub := neg_log_le_four_div_fourth_root (inv_pos.mpr hn_pos)
  rw [Real.log_inv, neg_neg, Real.sqrt_inv, Real.sqrt_inv, div_inv_eq_mul] at hub
  have hsq_le : (1 + Real.log (n : ℝ)) ^ 2 ≤ (5 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1]) (by linarith) 2
  refine (div_le_div_of_nonneg_right hsq_le hn_pos.le).trans_eq ?_
  have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne', hs_ne]
  nlinarith [Real.sq_sqrt hn_pos.le]

private theorem tendsto_nat_floor_mul_div_nat {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 x) :=
  ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).congr
    fun _ ↦ by dsimp; rw [mul_comm]

private theorem tendsto_inv_natCast_zero : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ (one_div (n : ℝ)).symm

private theorem tendsto_sum_range_inv_sub {m : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (m n), (1 : ℝ) / ((n - r : ℕ) : ℝ))
      atTop (𝓝 (-Real.log (1 - x))) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog_lim : Tendsto (fun n : ℕ ↦ -Real.log (1 - (m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-Real.log (1 - x))) :=
    (Real.continuousAt_log h1x.ne').tendsto.comp (tendsto_const_nhds.sub hm) |>.neg
  have herr_lim : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) / (1 - (m n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    rw [← zero_div (1 - x)]; exact tendsto_inv_natCast_zero.div (tendsto_const_nhds.sub hm) h1x.ne'
  have hlow_lim : Tendsto (fun n : ℕ ↦ -Real.log (1 - (m n : ℝ) / (n : ℝ)) -
      (1 / (n : ℝ)) / (1 - (m n : ℝ) / (n : ℝ))) atTop (𝓝 (-Real.log (1 - x))) := by
    simpa using hlog_lim.sub herr_lim
  have hev_lt := hm.eventually (gt_mem_nhds (show x < (1 + x) / 2 by linarith [hx.2]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hlog_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_lt] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmn_lt_r : (m n : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp (by linarith [hx.2])
    have hmn_lt : m n < n := Nat.cast_lt.mp hmn_lt_r
    rw [← show 1 / ((n - m n : ℕ) : ℝ) = (1 / (n : ℝ)) / (1 - (m n : ℝ) / (n : ℝ)) by
      rw [Nat.cast_sub hmn_lt.le]; field_simp [hn_pos.ne', sub_ne_zero.mpr hmn_lt_r.ne'] ]
    exact (sum_range_inv_sub_bounds hmn_lt).1
  · filter_upwards [eventually_ge_atTop 1, hev_lt] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (sum_range_inv_sub_bounds
      (Nat.cast_lt.mp ((div_lt_one hn_pos).mp (by linarith [hx.2])))).2

private noncomputable def termA (n : ℕ) : ℝ :=
  (n : ℝ) * ∑ i ∈ Finset.Icc 1 n,
    ((∑ r ∈ Finset.range i, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ^ 2) / (i : ℝ) ^ 2

private noncomputable def coeffA (n i : ℕ) : ℝ :=
  ((∑ r ∈ Finset.range i, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ^ 2) / ((i : ℝ) / (n : ℝ)) ^ 2

private theorem tendsto_termA_atTop : Tendsto termA atTop (𝓝 (2 * (riemannZeta 2).re)) := by
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, stepFun n (coeffA n) x)
      atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, (Real.log (1 - x)) ^ 2 / x ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 4 * ((Real.log (1 - x)) ^ 2 / x ^ 2))
      (fun n ↦ (integrableOn_and_setIntegral_stepFun n (coeffA n)).1.aestronglyMeasurable)
      (integrableOn_and_setIntegral_log_one_sub_sq_div_sq_Ioo.1.const_mul 4) (fun n ↦ ?_) ?_
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      rw [Real.norm_eq_abs]; dsimp [stepFun, coeffA]; split_ifs with hk
      · set k := ⌊(n : ℝ) * x⌋₊
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, (1 : ℝ) / ((n - r : ℕ) : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        rw [abs_of_nonneg (by positivity)]
        obtain ⟨_, hx_half_le⟩ := floor_div_bounds hk.1 hk.2 (k := k) rfl
        have hsum_ub : (∑ r ∈ Finset.range k, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ≤ -Real.log (1 - x) :=
          (sum_range_inv_sub_bounds hk.2).2.trans
            (neg_le_neg (Real.log_le_log (sub_pos.mpr hx.2) (by linarith)))
        have hsq_num : (∑ r ∈ Finset.range k, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ^ 2 ≤
            (Real.log (1 - x)) ^ 2 := by simpa using pow_le_pow_left₀ hsum_nn hsum_ub 2
        have hsq_den : (x / 2) ^ 2 ≤ ((k : ℝ) / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [hx.1]) hx_half_le 2
        have hx_pos : 0 < x := hx.1
        exact (div_le_div_of_nonneg_right hsq_num (by positivity)).trans
          ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_den).trans_eq
            (by field_simp [hx_pos.ne']; ring))
      · rw [abs_zero]; positivity
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_
      have hdiv := tendsto_nat_floor_mul_div_nat hx.1.le
      have hnum : Tendsto
          (fun n : ℕ ↦ (∑ r ∈ Finset.range ⌊(n : ℝ) * x⌋₊, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ^ 2)
          atTop (𝓝 ((Real.log (1 - x)) ^ 2)) := by
        simpa using (tendsto_sum_range_inv_sub hx hdiv).pow 2
      refine (hnum.div (hdiv.pow 2) (pow_ne_zero 2 hx.1.ne')).congr' ?_
      filter_upwards [eventually_two_le_floor_and_lt hx] with n ⟨hk2, hkn⟩
      simp only [stepFun, coeffA, (by omega : 1 ≤ ⌊(n : ℝ) * x⌋₊), hkn, and_self, ↓reduceIte]; rfl
  rw [integrableOn_and_setIntegral_log_one_sub_sq_div_sq_Ioo.2] at hint_lim
  have hbnd_lim : Tendsto
      (fun n : ℕ ↦ ((∑ r ∈ Finset.range n, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ^ 2) / (n : ℝ))
      atTop (𝓝 0) :=
    squeeze_zero' (by filter_upwards [eventually_ge_atTop 1] with _ _; positivity)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_range_inv_sub_self_le hn) 2)
            (Nat.cast_nonneg n))
      tendsto_one_add_log_sq_div_nat
  have hsum_lim : Tendsto (fun n : ℕ ↦ (∫ x in Ioo (0 : ℝ) 1, stepFun n (coeffA n) x) +
      ((∑ r ∈ Finset.range n, (1 : ℝ) / ((n - r : ℕ) : ℝ)) ^ 2) / (n : ℝ))
      atTop (𝓝 (2 * (riemannZeta 2).re)) := by simpa using hint_lim.add hbnd_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [(integrableOn_and_setIntegral_stepFun n (coeffA n)).2]; dsimp [termA, coeffA]
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.sum_Ico_succ_top hn,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : (i : ℝ) ≠ 0 := by
      have := Finset.mem_Ico.mp hi; exact Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_pos.ne', hi_ne]
  · field_simp [hn_pos.ne']

/-! ### 4. Convergence of $B_n$ and Scaled Second Cumulant Limit -/

private theorem tendsto_sum_Icc_inv_of_div {l : ℕ → ℕ} {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hl : Tendsto (fun n : ℕ ↦ (l n : ℝ) / (n : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc (l n) n, (1 : ℝ) / (j : ℝ))
      atTop (𝓝 (-Real.log y)) := by
  have hlog : Tendsto (fun n : ℕ ↦ -Real.log ((l n : ℝ) / (n : ℝ))) atTop (𝓝 (-Real.log y)) :=
    ((Real.continuousAt_log hy.1.ne').tendsto.comp hl).neg
  have herr : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) / ((l n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    rw [← zero_div y]; exact tendsto_inv_natCast_zero.div hl hy.1.ne'
  have hub_lim : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) / ((l n : ℝ) / (n : ℝ)) - Real.log ((l n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-Real.log y)) := by simpa [sub_eq_add_neg] using herr.add hlog
  have h_aux : ∀ᶠ n : ℕ in atTop, 1 ≤ l n ∧ l n ≤ n ∧
      Real.log ((n : ℝ) / (l n : ℝ)) = -Real.log ((l n : ℝ) / (n : ℝ)) ∧
      1 / (l n : ℝ) = (1 / (n : ℝ)) / ((l n : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hl.eventually (Ioo_mem_nhds
      (show y / 2 < y by linarith [hy.1]) (show y < (1 + y) / 2 by linarith [hy.2])),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / y))] with n hn ⟨hgt, hlt⟩ hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul : (y / 2) * (n : ℝ) < (l n : ℝ) := (lt_div_iff₀ hn_pos).mp hgt
    have hbig : 1 < (y / 2) * (n : ℝ) := by have := (div_lt_iff₀ hy.1).mp hb; nlinarith
    have hln_lt : (l n : ℝ) < (n : ℝ) := (div_lt_one hn_pos).mp (by linarith [hy.2])
    have hl0 : 0 < l n := by exact_mod_cast (show (0 : ℝ) < l n by linarith)
    have hl_ne : (l n : ℝ) ≠ 0 := by positivity
    refine ⟨hl0, Nat.cast_le.mp hln_lt.le, ?_, by field_simp [hn_pos.ne', hl_ne]⟩
    rw [show (n : ℝ) / (l n : ℝ) = ((l n : ℝ) / (n : ℝ))⁻¹ by field_simp [hn_pos.ne', hl_ne],
      Real.log_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog hub_lim
    (by filter_upwards [h_aux] with _ ⟨hl1, hln, heq, _⟩
        exact heq ▸ (sum_Icc_inv_bounds hl1 hln).1)
    (by filter_upwards [h_aux] with _ ⟨hl1, hln, _, _⟩; linarith [(sum_Icc_inv_bounds hl1 hln).2])

private theorem tendsto_mul_sum_range_inv_sub_sq {m : ℕ → ℕ} {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ r ∈ Finset.range (m n), (1 : ℝ) / ((n - r : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (y / (1 - y))) := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hden1 : Tendsto (fun n : ℕ ↦ 1 - (m n : ℝ) / (n : ℝ) + 1 / (n : ℝ))
      atTop (𝓝 (1 - y)) := by simpa using (tendsto_const_nhds.sub hm).add tendsto_inv_natCast_zero
  have hden2 : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_inv_natCast_zero
  have hlim_eq : 1 / (1 - y) - 1 = y / (1 - y) := by field_simp [h1y.ne']; ring
  have hlb_lim : Tendsto (fun n : ℕ ↦
      1 / (1 - (m n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) - 1 / (1 + 1 / (n : ℝ)))
      atTop (𝓝 (y / (1 - y))) := by
    rw [← show (1 : ℝ) / (1 - y) - (1 : ℝ) / 1 = y / (1 - y) by rw [div_one]; exact hlim_eq]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).div hden1 h1y.ne').sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden2 one_ne_zero)
  have hub_lim : Tendsto (fun n : ℕ ↦ 1 / (1 - (m n : ℝ) / (n : ℝ)) - 1)
      atTop (𝓝 (y / (1 - y))) := by
    rw [← hlim_eq]; exact ((tendsto_const_nhds (x := (1 : ℝ))).div
      (tendsto_const_nhds.sub hm) h1y.ne').sub tendsto_const_nhds
  have h_sqz : ∀ᶠ n : ℕ in atTop,
      1 / (1 - (m n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) - 1 / (1 + 1 / (n : ℝ)) ≤
        (n : ℝ) * ∑ r ∈ Finset.range (m n), (1 : ℝ) / ((n - r : ℕ) : ℝ) ^ 2 ∧
      (n : ℝ) * ∑ r ∈ Finset.range (m n), (1 : ℝ) / ((n - r : ℕ) : ℝ) ^ 2 ≤
        1 / (1 - (m n : ℝ) / (n : ℝ)) - 1 := by
    filter_upwards [eventually_ge_atTop 1,
      hm.eventually (gt_mem_nhds (show y < (1 + y) / 2 by linarith [hy.2])),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4 / (1 - y)))] with n hn hlt hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiff_gt : 2 < (n : ℝ) - (m n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hlt; have := (div_lt_iff₀ h1y).mp hb; linarith
    have hmn_add : m n + 2 < n := by exact_mod_cast (show (m n : ℝ) + 2 < (n : ℝ) by linarith)
    have hmn_le : m n ≤ n := by omega
    rw [sum_range_sub_reindex hmn_le (fun j ↦ (1 : ℝ) / (j : ℝ) ^ 2)]
    have hsum_lb : 1 / ((n - m n + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Ico (n - m n) n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← sum_Ico_sub_succ (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) (by omega)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) =
        1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) by push_cast; field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
    have hsum_ub : (∑ k ∈ Finset.Ico (n - m n) n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / ((n - m n : ℕ) : ℝ) - 1 / (n : ℝ) := by
      rw [← sum_Ico_sub_succ (fun k : ℕ ↦ 1 / (k : ℝ)) (by omega)]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have := Finset.mem_Ico.mp hk; exact Nat.cast_pos.mpr (by omega)
      rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
        1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
    have hsub_ne : (n : ℝ) - (m n : ℝ) ≠ 0 := by linarith
    have hsub1_ne : (n : ℝ) - (m n : ℝ) + 1 ≠ 0 := by linarith
    have hlhs : (n : ℝ) * (1 / ((n - m n + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
        1 / (1 - (m n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) - 1 / (1 + 1 / (n : ℝ)) := by
      push_cast; rw [Nat.cast_sub hmn_le]; field_simp [hn_pos.ne', hsub1_ne]
    have hrhs : (n : ℝ) * (1 / ((n - m n : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (1 - (m n : ℝ) / (n : ℝ)) - 1 := by
      rw [Nat.cast_sub hmn_le]; field_simp [hn_pos.ne', hsub_ne]
    exact ⟨hlhs ▸ mul_le_mul_of_nonneg_left hsum_lb hn_pos.le,
      hrhs ▸ mul_le_mul_of_nonneg_left hsum_ub hn_pos.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim
    (h_sqz.mono fun _ h ↦ h.1) (h_sqz.mono fun _ h ↦ h.2)

private noncomputable def innerT (n l : ℕ) : ℝ :=
  (n : ℝ) * ∑ r ∈ Finset.range (l - 1),
    (1 / (((n - r : ℕ) : ℝ) * ((n - (l - 1) : ℕ) : ℝ)) - 1 / ((n - r : ℕ) : ℝ) ^ 2)

private theorem innerT_eq_sum_pos {n l : ℕ} (hln : l ≤ n) :
    innerT n l = ((n : ℝ) / ((n - (l - 1) : ℕ) : ℝ)) *
      ∑ r ∈ Finset.range (l - 1), ((l - 1 - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ^ 2 := by
  dsimp [innerT]; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have := Finset.mem_range.mp hr
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnl_pos : (0 : ℝ) < ((n - (l - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hnr_pos.ne', hnl_pos.ne']
  rw [show n - r = (n - (l - 1)) + (l - 1 - r) by omega, Nat.cast_add]; ring

private theorem innerT_nonneg {n l : ℕ} (hln : l ≤ n) : 0 ≤ innerT n l :=
  (innerT_eq_sum_pos hln).symm ▸
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem innerT_eq_diff (n l : ℕ) :
    innerT n l = ((n : ℝ) / ((n - (l - 1) : ℕ) : ℝ)) *
        (∑ r ∈ Finset.range (l - 1), (1 : ℝ) / ((n - r : ℕ) : ℝ)) -
      (n : ℝ) * ∑ r ∈ Finset.range (l - 1), (1 : ℝ) / ((n - r : ℕ) : ℝ) ^ 2 := by
  dsimp [innerT]; rw [Finset.sum_sub_distrib, mul_sub]; simp_rw [Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_sub_div_sq_le_sum_inv {n l : ℕ} (hln : l ≤ n) :
    (∑ r ∈ Finset.range (l - 1), ((l - 1 - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ^ 2) ≤
      ∑ r ∈ Finset.range l, (1 : ℝ) / ((n - r : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum fun r hr ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le l 1))
      fun _ _ _ ↦ by positivity)
  have := Finset.mem_range.mp hr
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : l - 1 - r ≤ n - r))
    (by positivity)).trans_eq (by field_simp [hnr_pos.ne'])

private noncomputable def coeffB (n l : ℕ) : ℝ :=
  2 * (∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ)) * ((n : ℝ) / (l : ℝ)) * innerT n l

private theorem coeffB_le_bound {n l : ℕ} {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hl1 : 1 ≤ l) (hln : l < n) (hfl : ⌊(n : ℝ) * y⌋₊ = l) :
    coeffB n l ≤ 8 * (1 + Real.log 2 - Real.log y - Real.log (1 - y)) := by
  obtain ⟨hln_le_y, hy_half_le⟩ := floor_div_bounds hl1 hln hfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1
  have hy_pos : 0 < y := hy.1
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hlog1_nn : 0 ≤ 1 + Real.log 2 - Real.log y := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.log_nonpos hy.1.le hy.2.le]
  have hlog2_nn : 0 ≤ -Real.log (1 - y) := neg_nonneg.mpr (Real.log_nonpos h1y_pos.le (by linarith))
  by_cases hhalf : 2 * l ≤ n
  · have hharm_ub : (∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ)) ≤ 1 + Real.log 2 - Real.log y := by
      have h1 : 1 / (l : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hl1) (by positivity)
      have h2 : (n : ℝ) / (l : ℝ) ≤ 2 / y := by
        rw [div_le_div_iff₀ hl_pos hy_pos]; have := (le_div_iff₀ hn_pos).mp hy_half_le; nlinarith
      linarith [(sum_Icc_inv_bounds hl1 hln.le).2,
        (Real.log_le_log (by positivity) h2).trans_eq (Real.log_div two_ne_zero hy_pos.ne')]
    have hnl_half : (n : ℝ) / 2 ≤ ((n - (l - 1) : ℕ) : ℝ) := by
      linarith [show (n : ℝ) ≤ 2 * ((n - (l - 1) : ℕ) : ℝ) by
        exact_mod_cast (by omega : n ≤ 2 * (n - (l - 1)))]
    have hfac_ub : (n : ℝ) / ((n - (l - 1) : ℕ) : ℝ) ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hsum_T : (∑ r ∈ Finset.range (l - 1), ((l - 1 - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ^ 2) ≤
        4 * (l : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      have hterm : ∀ r ∈ Finset.range (l - 1),
          ((l - 1 - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ^ 2 ≤ 4 * (l : ℝ) / (n : ℝ) ^ 2 := fun r hr ↦ by
        have := Finset.mem_range.mp hr
        have hsq_ge : ((n : ℝ) / 2) ^ 2 ≤ ((n - r : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
          (hnl_half.trans (Nat.cast_le.mpr (by omega : n - (l - 1) ≤ n - r))) 2
        refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : l - 1 - r ≤ l))
          (by positivity)).trans ?_
        exact (div_le_div_of_nonneg_left hl_pos.le (by positivity) hsq_ge).trans_eq
          (by field_simp [hn_pos.ne']; ring)
      have hcard := Finset.sum_le_card_nsmul (Finset.range (l - 1)) _ _ hterm
      rw [Finset.card_range, nsmul_eq_mul] at hcard
      exact hcard.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le l 1))
        (by positivity)).trans_eq (by ring))
    have hT_ub : ((n : ℝ) / (l : ℝ)) * innerT n l ≤ 4 := by
      rw [innerT_eq_sum_pos hln.le]
      have hl2 : 2 * (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hfac_ub hsum_T
        (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_two) (by positivity)).trans ?_
      rw [show ((n : ℝ) / (l : ℝ)) * (2 * (4 * (l : ℝ) ^ 2 / (n : ℝ) ^ 2)) =
        8 * (l : ℝ) / (n : ℝ) by field_simp [hn_pos.ne', hl_pos.ne']; ring]
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    dsimp [coeffB]; linarith [mul_le_mul (mul_le_mul_of_nonneg_left hharm_ub zero_le_two) hT_ub
      (mul_nonneg (by positivity) (innerT_nonneg hln.le)) (by positivity)]
  · push Not at hhalf
    have hnl_lt2 : (n : ℝ) / (l : ℝ) ≤ 2 :=
      (div_le_iff₀ hl_pos).mpr (by exact_mod_cast (by omega : n ≤ 2 * l))
    have hharm_ub : (∑ j ∈ Finset.Icc l n, (1 : ℝ) / (j : ℝ)) ≤
        ((n - (l - 1) : ℕ) : ℝ) / (l : ℝ) := by
      have hcard := Finset.sum_le_card_nsmul (Finset.Icc l n) _ (1 / (l : ℝ)) fun j hj ↦
        one_div_le_one_div_of_le hl_pos (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
      rwa [Nat.card_Icc, nsmul_eq_mul, one_div, ← div_eq_mul_inv,
        show n + 1 - l = n - (l - 1) by omega] at hcard
    have hsum_T : (∑ r ∈ Finset.range (l - 1), ((l - 1 - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ^ 2) ≤
        -Real.log (1 - y) :=
      (sum_sub_div_sq_le_sum_inv hln.le).trans ((sum_range_inv_sub_bounds hln).2.trans
        (neg_le_neg (Real.log_le_log h1y_pos (by linarith))))
    have hnl_pos : (0 : ℝ) < ((n - (l - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [coeffB]; rw [innerT_eq_sum_pos hln.le]
    have hp3 := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hharm_ub zero_le_two) (show 0 ≤ (n : ℝ) / (l : ℝ) by positivity))
      (mul_le_mul_of_nonneg_left hsum_T (show 0 ≤ (n : ℝ) / ((n - (l - 1) : ℕ) : ℝ) by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)
    rw [show (2 * (((n - (l - 1) : ℕ) : ℝ) / (l : ℝ)) * ((n : ℝ) / (l : ℝ))) *
      (((n : ℝ) / ((n - (l - 1) : ℕ) : ℝ)) * (-Real.log (1 - y))) =
      2 * ((n : ℝ) / (l : ℝ)) ^ 2 * (-Real.log (1 - y)) by field_simp [hl_pos.ne', hnl_pos.ne'] ]
      at hp3
    linarith [hp3.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [pow_le_pow_left₀ (by positivity) hnl_lt2 2] : 2 * ((n : ℝ) / (l : ℝ)) ^ 2 ≤ 8)
      hlog2_nn)]

private theorem tendsto_stepFun_coeffB_pointwise {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ stepFun n (coeffB n) y) atTop
      (𝓝 (2 * (-Real.log y) * (1 / y) * ((-Real.log (1 - y) - y) / (1 - y)))) := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hl_div := tendsto_nat_floor_mul_div_nat hy.1.le
  have hm_div : Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * y⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 y) := by
    refine (show Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * y⌋₊ : ℝ) / (n : ℝ) - 1 / (n : ℝ))
        atTop (𝓝 y) by simpa using hl_div.sub tendsto_inv_natCast_zero).congr' ?_
    filter_upwards [eventually_two_le_floor_and_lt hy] with n ⟨hl2, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ ⌊(n : ℝ) * y⌋₊), Nat.cast_one]; field_simp [hn_pos.ne']
  have hnl_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / (⌊(n : ℝ) * y⌋₊ : ℝ)) atTop (𝓝 (1 / y)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div hl_div hy.1.ne').congr' ?_
    filter_upwards [eventually_two_le_floor_and_lt hy] with n ⟨hl2, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl_pos : (0 : ℝ) < (⌊(n : ℝ) * y⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp; field_simp [hn_pos.ne', hl_pos.ne']
  have hT_lim : Tendsto (fun n : ℕ ↦ innerT n ⌊(n : ℝ) * y⌋₊)
      atTop (𝓝 ((-Real.log (1 - y) - y) / (1 - y))) := by
    have hfac : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - (⌊(n : ℝ) * y⌋₊ - 1) : ℕ) : ℝ))
        atTop (𝓝 (1 / (1 - y))) := by
      refine ((tendsto_const_nhds (x := (1 : ℝ))).div
          (tendsto_const_nhds.sub hm_div) h1y.ne').congr' ?_
      filter_upwards [eventually_two_le_floor_and_lt hy] with n ⟨_, hln⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_ne : (n : ℝ) - ((⌊(n : ℝ) * y⌋₊ - 1 : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ ⌊(n : ℝ) * y⌋₊ - 1))
      dsimp; rw [Nat.cast_sub (by omega : ⌊(n : ℝ) * y⌋₊ - 1 ≤ n)]; field_simp [hn_pos.ne', hsub_ne]
    rw [← show (1 / (1 - y)) * (-Real.log (1 - y)) - y / (1 - y) =
      (-Real.log (1 - y) - y) / (1 - y) by field_simp [h1y.ne'] ]
    exact ((hfac.mul (tendsto_sum_range_inv_sub hy hm_div)).sub
      (tendsto_mul_sum_range_inv_sub_sq hy hm_div)).congr fun n ↦
        (innerT_eq_diff n ⌊(n : ℝ) * y⌋₊).symm
  refine (((tendsto_const_nhds (x := (2 : ℝ)).mul (tendsto_sum_Icc_inv_of_div hy hl_div)).mul
      hnl_lim).mul hT_lim).congr' ?_
  filter_upwards [eventually_two_le_floor_and_lt hy] with n ⟨hl2, hln⟩
  simp only [stepFun, coeffB, (by omega : 1 ≤ ⌊(n : ℝ) * y⌋₊), hln, and_self, ↓reduceIte]

private theorem sum_Icc_Icc_swap (n : ℕ) (Φ : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 i, Φ i l) =
      ∑ l ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc l n, Φ i l := by
  have h1 : ∀ i ∈ Finset.Icc 1 n, (∑ l ∈ Finset.Icc 1 i, Φ i l) =
      ∑ l ∈ Finset.Icc 1 n, if l ≤ i then Φ i l else 0 := fun i hi ↦ by
    rw [← Finset.sum_filter]; congr 1; ext l
    have := Finset.mem_Icc.mp hi; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have h2 : ∀ l ∈ Finset.Icc 1 n, (∑ i ∈ Finset.Icc l n, Φ i l) =
      ∑ i ∈ Finset.Icc 1 n, if l ≤ i then Φ i l else 0 := fun l hl ↦ by
    rw [← Finset.sum_filter]; congr 1; ext i
    have := Finset.mem_Icc.mp hl; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]

private noncomputable def termB (n : ℕ) : ℝ :=
  (n : ℝ) * ∑ i ∈ Finset.Icc 1 n, (2 / (i : ℝ)) * ∑ l ∈ Finset.Icc 1 i, (1 / (l : ℝ)) *
    ∑ r ∈ Finset.range (l - 1),
      (1 / ((n - r : ℕ) : ℝ) ^ 2 - 1 / (((n - r : ℕ) : ℝ) * ((n - (l - 1) : ℕ) : ℝ)))

private theorem sum_coeffB_eq_neg_termB {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * (∑ l ∈ Finset.Icc 1 n, coeffB n l) = -termB n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : ℕ → ℝ := fun l ↦ ∑ r ∈ Finset.range (l - 1),
    (1 / ((n - r : ℕ) : ℝ) ^ 2 - 1 / (((n - r : ℕ) : ℝ) * ((n - (l - 1) : ℕ) : ℝ)))
  have hinner : ∀ l, innerT n l = -(n : ℝ) * S l := fun l ↦ by
    dsimp [innerT, S]; rw [neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show -termB n = -(n : ℝ) * ∑ i ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 i, (2 / (i : ℝ)) * ((1 / (l : ℝ)) * S l) by
      dsimp [termB, S]; rw [neg_mul]; congr 2
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum],
    sum_Icc_Icc_swap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_ne : (l : ℝ) ≠ 0 := by have := Finset.mem_Icc.mp hl; exact Nat.cast_ne_zero.mpr (by omega)
  rw [show (∑ i ∈ Finset.Icc l n, (2 / (i : ℝ)) * ((1 / (l : ℝ)) * S l)) =
    (∑ i ∈ Finset.Icc l n, (1 : ℝ) / (i : ℝ)) * (2 * ((1 / (l : ℝ)) * S l)) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  dsimp [coeffB]; rw [hinner l]; field_simp [hn_ne, hl_ne]

private theorem tendsto_termB_atTop :
    Tendsto termB atTop (𝓝 (2 * (riemannZeta 2).re - 4 * (riemannZeta 3).re)) := by
  suffices hneg : Tendsto (fun n : ℕ ↦ -termB n)
      atTop (𝓝 (4 * (riemannZeta 3).re - 2 * (riemannZeta 2).re)) by simpa using hneg.neg
  have hdom_int : IntegrableOn
      (fun y : ℝ ↦ 8 * (1 + Real.log 2 - Real.log y - Real.log (1 - y))) (Ioo 0 1) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ 1 + Real.log 2) (Ioo 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hsum : IntegrableOn
        (fun y : ℝ ↦ 8 * (((1 + Real.log 2) + (-Real.log y)) + (-Real.log (1 - y)))) (Ioo 0 1) :=
      ((hc.add integrableOn_neg_log_Ioo).add integrableOn_neg_log_one_sub_Ioo).const_mul 8
    exact hsum.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ y in Ioo (0 : ℝ) 1, stepFun n (coeffB n) y)
      atTop (𝓝 (∫ y in Ioo (0 : ℝ) 1,
        2 * (-Real.log y) * (1 / y) * ((-Real.log (1 - y) - y) / (1 - y)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ 8 * (1 + Real.log 2 - Real.log y - Real.log (1 - y)))
      (fun n ↦ (integrableOn_and_setIntegral_stepFun n (coeffB n)).1.aestronglyMeasurable)
      hdom_int (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_)
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ tendsto_stepFun_coeffB_pointwise hy)
    rw [Real.norm_eq_abs]; dsimp [stepFun]; split_ifs with hl
    · rw [abs_of_nonneg (by
        dsimp [coeffB]; exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)) (innerT_nonneg hl.2.le))]
      exact coeffB_le_bound hy hl.1 hl.2 rfl
    · rw [abs_zero]; linarith [neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le),
        neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hy.2).le (by linarith [hy.1])),
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  rw [setIntegral_partC_limit_Ioo] at hint_lim
  have hbnd_lim : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * coeffB n n) atTop (𝓝 0) := by
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop 1] with n _; dsimp [coeffB]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)) (innerT_nonneg le_rfl))) ?_
      (by simpa using tendsto_one_add_log_sq_div_nat.const_mul 2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hTn : innerT n n ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
      rw [innerT_eq_sum_pos le_rfl, show n - (n - 1) = 1 by omega, Nat.cast_one, div_one]
      exact mul_le_mul_of_nonneg_left
        ((sum_sub_div_sq_le_sum_inv le_rfl).trans (sum_range_inv_sub_self_le hn)) hn_pos.le
    rw [show (1 / (n : ℝ)) * coeffB n n = (2 / (n : ℝ) ^ 2) * innerT n n by
      dsimp [coeffB]; rw [Finset.Icc_self, Finset.sum_singleton]; field_simp [hn_pos.ne'] ]
    exact (mul_le_mul_of_nonneg_left hTn (by positivity)).trans
      ((by field_simp [hn_pos.ne'] : (2 / (n : ℝ) ^ 2) * ((n : ℝ) * (1 + Real.log (n : ℝ))) =
          2 * ((1 + Real.log (n : ℝ)) / (n : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by nlinarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]) hn_pos.le) zero_le_two))
  refine (show Tendsto
      (fun n : ℕ ↦ (∫ y in Ioo (0 : ℝ) 1, stepFun n (coeffB n) y) + (1 / (n : ℝ)) * coeffB n n)
      atTop (𝓝 (4 * (riemannZeta 3).re - 2 * (riemannZeta 2).re)) by
      simpa using hint_lim.add hbnd_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(integrableOn_and_setIntegral_stepFun n (coeffB n)).2, ← mul_add,
    ← Finset.sum_Ico_succ_top hn, ← sum_coeffB_eq_neg_termB hn]; rfl

private theorem mul_ratSecondCumulant_diag_eq (n : ℕ) :
    (n : ℝ) * ratSecondCumulant n n n = termA n + termB n := by
  rw [ratSecondCumulant_eq le_rfl le_rfl]; simp only [Nat.sub_self, zero_add]
  rw [Finset.sum_add_distrib, mul_add]; rfl

/-- Large-$n$ convergence of the scaled second cumulant
$n\,\kappa_2(C_n) \to 4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3)$ on $K_{n,n}$. -/
theorem tendsto_mul_ratSecondCumulant_diag_atTop_zeta :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ratSecondCumulant n n n) atTop
      (𝓝 (4 * (riemannZeta 2).re - 4 * (riemannZeta 3).re)) := by
  rw [← show 2 * (riemannZeta 2).re + (2 * (riemannZeta 2).re - 4 * (riemannZeta 3).re) =
    4 * (riemannZeta 2).re - 4 * (riemannZeta 3).re by ring]
  exact (tendsto_termA_atTop.add tendsto_termB_atTop).congr fun n ↦
    (mul_ratSecondCumulant_diag_eq n).symm

/-- Large-$n$ convergence of the scaled second cumulant
$n\,\kappa_2(C_n) \to \mathrm{asymptoticMatchingVariance}$ on $K_{n,n}$. -/
theorem tendsto_mul_ratSecondCumulant_diag_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ratSecondCumulant n n n) atTop
      (𝓝 asymptoticMatchingVariance) :=
  asymptoticMatchingVariance_def ▸ tendsto_mul_ratSecondCumulant_diag_atTop_zeta

/-- Vanishing of the unscaled second cumulant $\kappa_2(C_n) \to 0$ as $n \to \infty$ on
$K_{n,n}$. -/
theorem tendsto_ratSecondCumulant_diag_atTop_zero :
    Tendsto (fun n : ℕ ↦ ratSecondCumulant n n n) atTop (𝓝 0) := by
  have hprod : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ((n : ℝ) * ratSecondCumulant n n n))
      atTop (𝓝 0) := by
    rw [← zero_mul asymptoticMatchingVariance]
    exact tendsto_inv_natCast_zero.mul tendsto_mul_ratSecondCumulant_diag_atTop
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  field_simp [(Nat.cast_ne_zero.mpr (by omega : n ≠ 0) : (n : ℝ) ≠ 0)]

end Papers.arxiv_2602_07563

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "de la Vallée Poussin
   Means of Walsh-Fourier Expansions", arXiv:2605.05135, https://arxiv.org/abs/2605.05135.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WalshFourier.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2605_05135.BlockPolynomial
public import Papers.arxiv_2605_05135.DeLaValleePoussin
public import Papers.arxiv_2605_05135.Orlicz
public import Papers.arxiv_2605_05135.WindowSeq

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Everywhere Divergence of Walsh de la Vallée Poussin Means in Subcritical Orlicz Classes

Formalization of series commutation for Walsh–Fourier coefficients, partial sums, and de la Vallée
Poussin means, three-way block polynomial decomposition bounds, everywhere divergence in every
Orlicz class strictly below `t √(log t)` when `⨆ n ≥ 1, n / λ_n = ∞`, and the critical
logarithmic-square-root Orlicz convergence question for Ushangi Goginava, *"de la Vallée Poussin
Means of Walsh-Fourier Expansions"* (arXiv:2605.05135).

## Main declarations

* `Papers.arxiv_2605_05135.walshCoeff_tsum`,
  `Papers.arxiv_2605_05135.walshPartialSum_tsum`,
  `Papers.arxiv_2605_05135.walshVPMean_tsum`: term-by-term commutation of Walsh coefficients,
  partial sums, and de la Vallée Poussin means with `L¹([0, 1))`-summable series.
* `Papers.arxiv_2605_05135.walshVPMean_blockPoly_eq_zero_of_lt_two_pow_sub`,
  `Papers.arxiv_2605_05135.walshVPMean_blockPoly_eq_self_of_two_pow_lt`,
  `Papers.arxiv_2605_05135.abs_walshVPMean_tsum_blockPoly_gt`: tail vanishing, head reproduction,
  and combined three-way block lower bound (`\eqref{eq:I-bound}`, `\eqref{eq:II-bound}`).
* `Papers.arxiv_2605_05135.exists_memOrliczClass_forall_gt_walshVPMean`,
  `Papers.arxiv_2605_05135.exists_memOrliczClass_limsup_walshVPMean_eq_top`: everywhere
  divergence of `V_n^{(λ)}(f; x)` for every subcritical Orlicz function `ω(t) = o(t √(log t))`
  under `⨆ n ≥ 1, n / λ_n = ∞` (`\label{thm:main}` part (b), `\eqref{eq:main-div}`).
* `Papers.arxiv_2605_05135.CriticalOrliczWalshVPQuestion`,
  `Papers.arxiv_2605_05135.criticalOrliczWalshVPQuestion_def`,
  `Papers.arxiv_2605_05135.tendsto_walshVPMean_ae_of_criticalOrliczWalshVPQuestion`: open
  critical Orlicz borderline problem at `t √(log t)`.
* `Papers.arxiv_2605_05135.exists_memOrliczClass_subcriticalLogQuarter_natSqrt_div`: concrete
  superlinear Orlicz and `Nat.sqrt` window divergence witness.

## Source correspondence

Corresponds to `walshVP.tex`:
* Theorem 1.1(b) (`\label{thm:main}`, lines 137–154) and proof (lines 470–638):
  `walshCoeff_tsum`, `walshPartialSum_tsum`, `walshVPMean_tsum`,
  `walshVPMean_blockPoly_eq_zero_of_lt_two_pow_sub`,
  `walshVPMean_blockPoly_eq_self_of_two_pow_lt`, `abs_walshVPMean_tsum_blockPoly_gt`,
  `exists_memOrliczClass_forall_gt_walshVPMean`,
  `exists_memOrliczClass_limsup_walshVPMean_eq_top`.
* Question 3.1 (`\label{prob:critical}`, lines 640–648):
  `CriticalOrliczWalshVPQuestion`, `criticalOrliczWalshVPQuestion_def`,
  `tendsto_walshVPMean_ae_of_criticalOrliczWalshVPQuestion`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2605_05135

section SeriesCommutation

private lemma summable_walshCoeff_of_summable_integral_abs {g : ℕ → ℝ → ℝ}
    (hg_sum : Summable (fun a ↦ ∫ x in Set.Ico (0 : ℝ) 1, |g a x|)) (k : ℕ) :
    Summable (fun a ↦ walshCoeff (g a) k) := by
  refine hg_sum.of_norm_bounded fun a ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_walshCoeff_le (g a) k

private lemma summable_walshPartialSum_of_summable_integral_abs {g : ℕ → ℝ → ℝ}
    (hg_sum : Summable (fun a ↦ ∫ x in Set.Ico (0 : ℝ) 1, |g a x|)) (n : ℕ) (x : ℝ) :
    Summable (fun a ↦ walshFunPartialSum (g a) n x) := by
  refine (hg_sum.mul_left (n : ℝ)).of_norm_bounded fun a ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_walshFunPartialSum_le (g a) n x

/-- Term-by-term commutation of the `k`-th Walsh–Fourier coefficient with an `L¹([0, 1))`-summable
series of measurable functions. -/
theorem walshCoeff_tsum {g : ℕ → ℝ → ℝ} (hg_meas : ∀ a, Measurable (g a))
    (hg_int : ∀ a, IntegrableOn (g a) (Set.Ico (0 : ℝ) 1) volume)
    (hg_sum : Summable (fun a ↦ ∫ x in Set.Ico (0 : ℝ) 1, |g a x|)) (k : ℕ) :
    walshCoeff (fun x ↦ ∑' a, g a x) k = ∑' a, walshCoeff (g a) k := by
  let s : Set ℝ := Set.Ico (0 : ℝ) 1
  have hs_meas : MeasurableSet s := measurableSet_Ico
  have heq_mul : (fun x ↦ (∑' a, g a x) * walshFun k x) =
      fun x ↦ ∑' a, g a x * walshFun k x :=
    funext fun _ ↦ tsum_mul_right.symm
  rw [walshCoeff_def, heq_mul]
  have haes : ∀ a, AEStronglyMeasurable (fun x ↦ g a x * walshFun k x) (volume.restrict s) :=
    fun a ↦ ((hg_meas a).mul (measurable_walshFun k)).aestronglyMeasurable
  have hlint_ne : (∑' a, ∫⁻ x in s, ‖g a x * walshFun k x‖ₑ) ≠ ⊤ := by
    have hterm : ∀ a, (∫⁻ x in s, ‖g a x * walshFun k x‖ₑ) =
        ENNReal.ofReal (∫ x in s, |g a x|) := fun a ↦ by
      have hcongr : (fun x ↦ ‖g a x * walshFun k x‖ₑ) =
          fun x ↦ ENNReal.ofReal ‖g a x‖ := funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, abs_mul, abs_walshFun, mul_one]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hg_int a).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp only [s, Real.norm_eq_abs]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun a ↦ setIntegral_nonneg hs_meas fun _ _ ↦ abs_nonneg _) hg_sum]
    exact ENNReal.ofReal_ne_top
  simpa only [s, walshCoeff_def] using integral_tsum haes hlint_ne

/-- Term-by-term commutation of the `n`-th Walsh–Fourier partial sum with an `L¹([0, 1))`-summable
series of measurable functions. -/
theorem walshPartialSum_tsum {g : ℕ → ℝ → ℝ} (hg_meas : ∀ a, Measurable (g a))
    (hg_int : ∀ a, IntegrableOn (g a) (Set.Ico (0 : ℝ) 1) volume)
    (hg_sum : Summable (fun a ↦ ∫ x in Set.Ico (0 : ℝ) 1, |g a x|)) (n : ℕ) (x : ℝ) :
    walshFunPartialSum (fun y ↦ ∑' a, g a y) n x = ∑' a, walshFunPartialSum (g a) n x := by
  have hcoeff : ∀ k, walshCoeff (fun y ↦ ∑' a, g a y) k = ∑' a, walshCoeff (g a) k :=
    walshCoeff_tsum hg_meas hg_int hg_sum
  rw [walshFunPartialSum_def]
  simp_rw [hcoeff, ← tsum_mul_right]
  rw [← (Summable.tsum_finsetSum fun k _ ↦
    (summable_walshCoeff_of_summable_integral_abs hg_sum k).mul_right _)]
  simp_rw [← walshFunPartialSum_def]

/-- Term-by-term commutation of the `n`-th Walsh de la Vallée Poussin mean with an
`L¹([0, 1))`-summable series of measurable functions. -/
theorem walshVPMean_tsum (lam : ℕ → ℕ) {g : ℕ → ℝ → ℝ} (hg_meas : ∀ a, Measurable (g a))
    (hg_int : ∀ a, IntegrableOn (g a) (Set.Ico (0 : ℝ) 1) volume)
    (hg_sum : Summable (fun a ↦ ∫ x in Set.Ico (0 : ℝ) 1, |g a x|)) (n : ℕ) (x : ℝ) :
    walshVPMean lam (fun y ↦ ∑' a, g a y) n x = ∑' a, walshVPMean lam (g a) n x := by
  have hps : ∀ k, walshFunPartialSum (fun y ↦ ∑' a, g a y) k x =
      ∑' a, walshFunPartialSum (g a) k x :=
    fun k ↦ walshPartialSum_tsum hg_meas hg_int hg_sum k x
  rw [walshVPMean_def]
  simp_rw [hps]
  rw [← (Summable.tsum_finsetSum fun k _ ↦
    summable_walshPartialSum_of_summable_integral_abs hg_sum k x), ← tsum_mul_left]
  simp_rw [← walshVPMean_def]

end SeriesCommutation

section ThreeWayBlockEstimates

private lemma lt_sub_two_mul_of_sep {m gamma : ℕ → ℕ}
    (hsep : ∀ a, m a + 2 * gamma (a + 1) < m (a + 1)) {a k : ℕ} (hak : a < k) :
    m a < m k - 2 * gamma k := by
  have hmono : Monotone m :=
    monotone_nat_of_le_succ fun j ↦ (Nat.le_add_right _ _).trans (hsep j).le
  have hle : m a ≤ m (k - 1) := hmono (Nat.le_sub_one_of_lt hak)
  have hlast := hsep (k - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hak)] at hlast
  omega

/-- Tail block vanishing: if `2 * γ < m` and `l < 2^{m - 2γ}`, then all Walsh partial sums of
`P_{m, γ}` up to order `l` vanish, so `V_l^{(λ)}(P_{m, γ}; x) = 0`. -/
theorem walshVPMean_blockPoly_eq_zero_of_lt_two_pow_sub (lam : ℕ → ℕ) {m gamma l : ℕ}
    (hm : 2 * gamma < m) (hl : l < 2 ^ (m - 2 * gamma)) (x : ℝ) :
    walshVPMean lam (blockPoly m gamma) l x = 0 := by
  rw [walshVPMean_def]
  have hsum0 : ∑ k ∈ Finset.Icc (l - lam l) l, walshFunPartialSum (blockPoly m gamma) k x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    refine walshFunPartialSum_eq_zero_of_forall_mem_walshSpec (fun r hr ↦ ?_) x
    have hkl : k ≤ l := (Finset.mem_Icc.1 hk).2
    have hr_lo : 2 ^ (m - 2 * gamma) ≤ r := (walshSpec_blockPoly_subset hm hr).1
    omega
  rw [hsum0, mul_zero]

/-- Head block reproduction: when `1 ≤ γ_a`, `2 * γ_a < m_a`, `2^{m_a - γ_a} ≤ l`,
`lam l ≤ l`, `lam l < 2^{m_a - 2γ_a}`, `2 * γ_k < m_k`, and `m_k < m_a - 2γ_a`, every partial sum in
`V_l^{(λ)}(P_{m_k, γ_k}; x)` already equals `P_{m_k, γ_k}(x)`, so
`V_l^{(λ)}(P_{m_k, γ_k}; x) = P_{m_k, γ_k}(x)`. -/
theorem walshVPMean_blockPoly_eq_self_of_two_pow_lt {lam : ℕ → ℕ}
    {m_a gamma_a l m_k gamma_k : ℕ}
    (hgamma_a : 1 ≤ gamma_a) (hm_a : 2 * gamma_a < m_a)
    (hl_ge : 2 ^ (m_a - gamma_a) ≤ l) (hlam_le : lam l ≤ l)
    (hlam_lt : lam l < 2 ^ (m_a - 2 * gamma_a))
    (hm_k : 2 * gamma_k < m_k) (hmk_lt : m_k < m_a - 2 * gamma_a) (x : ℝ) :
    walshVPMean lam (blockPoly m_k gamma_k) l x = blockPoly m_k gamma_k x := by
  have hpow_hi : 2 * 2 ^ (m_a - 2 * gamma_a) ≤ 2 ^ (m_a - gamma_a) := by
    have hpow_eq : 2 ^ (m_a - gamma_a) = 2 ^ (m_a - 2 * gamma_a) * 2 ^ gamma_a := by
      rw [← pow_add]; congr 1; omega
    have h2le : 2 ≤ 2 ^ gamma_a := by
      simpa using Nat.pow_le_pow_right (by norm_num) hgamma_a
    rw [hpow_eq]; nlinarith
  have hpow_mk : 2 ^ m_k < 2 ^ (m_a - 2 * gamma_a) :=
    Nat.pow_lt_pow_right one_lt_two hmk_lt
  have hsub_gt : 2 ^ m_k < l - lam l := by omega
  have hbp : blockPoly m_k gamma_k = fun y ↦ (Real.sqrt (gamma_k : ℝ))⁻¹ *
      ∑ v ∈ Finset.range (2 ^ gamma_k), ∑ i ∈ Finset.range gamma_k,
        walshFun (blockIndex m_k gamma_k v i) y :=
    funext fun y ↦ blockPoly_def m_k gamma_k y
  have hterm : ∀ j ∈ Finset.Icc (l - lam l) l,
      walshFunPartialSum (blockPoly m_k gamma_k) j x = blockPoly m_k gamma_k x := by
    intro j hj
    have hj_gt : 2 ^ m_k < j := hsub_gt.trans_le (Finset.mem_Icc.1 hj).1
    rw [hbp, walshFunPartialSum_const_mul]
    congr 1
    let P : Finset (ℕ × ℕ) := Finset.range (2 ^ gamma_k) ×ˢ Finset.range gamma_k
    have hsum1 : (fun y ↦ ∑ v ∈ Finset.range (2 ^ gamma_k), ∑ i ∈ Finset.range gamma_k,
        walshFun (blockIndex m_k gamma_k v i) y) =
        fun y ↦ ∑ p ∈ P, (1 : ℝ) * walshFun (blockIndex m_k gamma_k p.1 p.2) y := by
      ext y; simp [P, Finset.sum_product]
    rw [hsum1, walshFunPartialSum_eq_self_of_finset_sum_lt P _ _ fun p hp ↦ ?_]
    · simp [P, Finset.sum_product]
    · obtain ⟨hv, hi⟩ := Finset.mem_product.1 hp
      exact (blockIndex_lt_two_pow hm_k (Finset.mem_range.1 hv) (Finset.mem_range.1 hi)).trans hj_gt
  rw [walshVPMean_def, Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show l + 1 - (l - lam l) = lam l + 1 by omega, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpos : (0 : ℝ) < (lam l : ℝ) + 1 := by positivity
  rw [inv_mul_cancel_left₀ hpos.ne']

/-- Three-way block lower bound: for `f(y) = ∑' k, δ_k P_{m_k, γ_k}(y)` with `2γ`-separated
block scales and dominant weights `δ_a √γ_a > 16 ((a + 1) + ∑_{k < a} δ_k 2^{γ_k} √γ_k)`, if
`l ∈ [2^{m_a - γ_a}, 2^{m_a})` satisfies `lam l ≤ l`, `lam l < 2^{m_a - 2γ_a}`, and
`|S_l(P_{m_a, γ_a}; x)| ≥ (1 / 4) √γ_a`, then `|V_l^{(λ)}(f; x)| > 3 (a + 1)`. -/
theorem abs_walshVPMean_tsum_blockPoly_gt {lam : ℕ → ℕ} {gamma m : ℕ → ℕ} {delta : ℕ → ℝ}
    (hgamma : ∀ a, 1 ≤ gamma a) (hdelta_pos : ∀ a, 0 < delta a)
    (hm_gt : ∀ a, 2 * gamma a < m a)
    (hm_sep : ∀ a, m a + 2 * gamma (a + 1) < m (a + 1))
    (hdom : ∀ a : ℕ, 16 * (((a : ℝ) + 1) + ∑ k ∈ Finset.range a,
        delta k * (2 : ℝ) ^ (gamma k) * Real.sqrt (gamma k : ℝ)) <
      delta a * Real.sqrt (gamma a : ℝ))
    (hsum : Summable (fun a ↦ ∫ y in Set.Ico (0 : ℝ) 1,
      |delta a * blockPoly (m a) (gamma a) y|))
    {a l : ℕ} (hl_ge : 2 ^ (m a - gamma a) ≤ l) (hl_lt : l < 2 ^ (m a))
    (hl_dvd : 2 ^ (m a - 2 * gamma a) ∣ l)
    (hlam_le : lam l ≤ l) (hlam_lt : lam l < 2 ^ (m a - 2 * gamma a))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hS : (1 / 4 : ℝ) * Real.sqrt (gamma a : ℝ) ≤
      |walshFunPartialSum (blockPoly (m a) (gamma a)) l x|) :
    3 * ((a : ℝ) + 1) <
      |walshVPMean lam (fun y ↦ ∑' k : ℕ, delta k * blockPoly (m k) (gamma k) y) l x| := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hg_meas : ∀ k, Measurable (fun y ↦ delta k * blockPoly (m k) (gamma k) y) := fun k ↦
    measurable_const.mul (measurable_blockPoly (m k) (gamma k))
  have hg_int : ∀ k, IntegrableOn (fun y ↦ delta k * blockPoly (m k) (gamma k) y)
      (Set.Ico (0 : ℝ) 1) volume := fun k ↦ by
    refine (integrableOn_const (C := delta k * ((2 : ℝ) ^ (gamma k) * Real.sqrt (gamma k : ℝ)))
      (hs := hfin)).mono' (hg_meas k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hdelta_pos k)]
    exact mul_le_mul_of_nonneg_left (abs_blockPoly_le (hm_gt k) hy) (hdelta_pos k).le
  rw [walshVPMean_tsum lam hg_meas hg_int hsum l x]
  simp_rw [walshVPMean_const_mul]
  have htail : ∀ k ∉ Finset.range (a + 1),
      delta k * walshVPMean lam (blockPoly (m k) (gamma k)) l x = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    have hak : a < k := Nat.lt_of_succ_le hk
    have hmk_sub : m a < m k - 2 * gamma k := lt_sub_two_mul_of_sep hm_sep hak
    have hl_sub : l < 2 ^ (m k - 2 * gamma k) :=
      hl_lt.trans (Nat.pow_lt_pow_right one_lt_two hmk_sub)
    rw [walshVPMean_blockPoly_eq_zero_of_lt_two_pow_sub lam (hm_gt k) hl_sub x, mul_zero]
  rw [tsum_eq_sum htail, Finset.sum_range_succ]
  set II_a : ℝ := ∑ k ∈ Finset.range a, delta k * walshVPMean lam (blockPoly (m k) (gamma k)) l x
  set I_a : ℝ := delta a * walshVPMean lam (blockPoly (m a) (gamma a)) l x
  have hI_ge : (1 / 4 : ℝ) * (delta a * Real.sqrt (gamma a : ℝ)) ≤ |I_a| := by
    dsimp only [I_a]
    rw [abs_mul, abs_of_pos (hdelta_pos a)]
    have hvp := abs_walshVPMean_blockPoly_ge (hm_gt a) hlam_le hlam_lt hl_dvd hS
    calc (1 / 4 : ℝ) * (delta a * Real.sqrt (gamma a : ℝ))
        = delta a * ((1 / 4 : ℝ) * Real.sqrt (gamma a : ℝ)) := by ring
      _ ≤ delta a * |walshVPMean lam (blockPoly (m a) (gamma a)) l x| :=
          mul_le_mul_of_nonneg_left hvp (hdelta_pos a).le
  have hII_lt : |II_a| < (1 / 16 : ℝ) * (delta a * Real.sqrt (gamma a : ℝ)) := by
    have hsum_le : |II_a| ≤ ∑ k ∈ Finset.range a,
        delta k * (2 : ℝ) ^ (gamma k) * Real.sqrt (gamma k : ℝ) := by
      dsimp only [II_a]
      calc |∑ k ∈ Finset.range a, delta k * walshVPMean lam (blockPoly (m k) (gamma k)) l x|
          ≤ ∑ k ∈ Finset.range a,
              |delta k * walshVPMean lam (blockPoly (m k) (gamma k)) l x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range a,
              delta k * (2 : ℝ) ^ (gamma k) * Real.sqrt (gamma k : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hka : k < a := Finset.mem_range.1 hk
            have hmk_lt : m k < m a - 2 * gamma a := lt_sub_two_mul_of_sep hm_sep hka
            rw [walshVPMean_blockPoly_eq_self_of_two_pow_lt (hgamma a) (hm_gt a)
              hl_ge hlam_le hlam_lt (hm_gt k) hmk_lt x, abs_mul, abs_of_pos (hdelta_pos k),
              mul_assoc]
            exact mul_le_mul_of_nonneg_left (abs_blockPoly_le (hm_gt k) hx) (hdelta_pos k).le
    have hdom_a := hdom a
    have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    linarith
  have htri : |I_a| ≤ |II_a + I_a| + |II_a| := by
    simpa [sub_eq_add_neg] using abs_sub_le (II_a + I_a) 0 II_a
  have hdom_a := hdom a
  have hnonneg_sum : 0 ≤ ∑ k ∈ Finset.range a,
      delta k * (2 : ℝ) ^ (gamma k) * Real.sqrt (gamma k : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity [hdelta_pos k]
  linarith

end ThreeWayBlockEstimates

section EverywhereDivergence

private lemma limsup_ofReal_abs_eq_top_of_forall_gt {u : ℕ → ℝ}
    (hgt : ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < |u n|) :
    Filter.limsup (fun n ↦ ENNReal.ofReal |u n|) Filter.atTop = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine le_limsup_of_frequently_le ?_ ?_
  · rw [Filter.frequently_atTop]
    intro B
    let C : ℝ := ∑ k ∈ Finset.range B, |u k|
    obtain ⟨n, _, hn⟩ := hgt (max (r : ℝ) C)
    refine ⟨n, ?_, ?_⟩
    · by_contra! hlt
      have hleC : |u n| ≤ C :=
        Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 hlt)
      linarith [le_max_right (r : ℝ) C]
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((le_max_left (r : ℝ) C).trans_lt hn).le
  · isBoundedDefault

private theorem exists_memOrliczClass_walshVPMean_divergent {lam : ℕ → ℕ}
    (hlam : IsWalshWindowSeq lam)
    (hsup : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞)
    {ω : ℝ → ℝ} (hω : IsOrliczFunction ω)
    (hω_sub : ω =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t))) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemOrliczClass ω f ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < |walshVPMean lam f n x|) ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        Filter.limsup (fun n ↦ ENNReal.ofReal |walshVPMean lam f n x|) Filter.atTop = ∞) := by
  obtain ⟨γ, δ, hγ, hδ_pos, hδ_le2, hδω, hdom⟩ := hω.exists_subcriticalOrliczParams hω_sub
  obtain ⟨N, _, hN_one, _, hN_log, hN_sep, hN_lam⟩ := hlam.exists_divergentWindowIndices hsup hγ
  let m : ℕ → ℕ := fun a ↦ Nat.log 2 (N a)
  let W : ℕ → ℝ → ℝ := fun a ↦ blockPoly (m a) (γ a)
  let f : ℝ → ℝ := fun x ↦ ∑' a : ℕ, δ a * W a x
  obtain ⟨hf_meas, hsum, _, hf_orlicz⟩ := hω.memOrliczClass_tsum_of_blockBounds
    hγ (fun a ↦ ⟨hδ_pos a, hδ_le2 a⟩) hδω
    (fun a ↦ measurable_blockPoly (m a) (γ a))
    (fun a ↦ integral_abs_blockPoly_le_one (hγ a) (hN_log a))
    (fun a x hx ↦ abs_blockPoly_le (hN_log a) hx)
  have hgt_all : ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ M : ℝ,
      ∃ n : ℕ, 1 ≤ n ∧ M < |walshVPMean lam f n x| := by
    intro x hx M
    let a : ℕ := ⌈max M 0⌉₊
    obtain ⟨l, hl_ge, hl_lt, hl_dvd, hS⟩ :=
      exists_partialSum_blockPoly_ge (hγ a) (hN_log a) x
    have hl1 : 1 ≤ l := Nat.one_le_two_pow.trans hl_ge
    have hl_le_N : l ≤ N a :=
      hl_lt.le.trans (Nat.pow_log_le_self 2 (by have := hN_one a; omega))
    have hlam_l_le : lam l ≤ l := hlam.le_self hl1
    have hlam_l_lt : lam l < 2 ^ (m a - 2 * γ a) :=
      (hlam.mono hl1 hl_le_N).trans_lt (hN_lam a)
    have hbound := abs_walshVPMean_tsum_blockPoly_gt hγ hδ_pos hN_log hN_sep hdom hsum
      hl_ge hl_lt hl_dvd hlam_l_le hlam_l_lt hx hS
    have hMa : M ≤ 3 * ((a : ℝ) + 1) := by
      have hceil : max M 0 ≤ (a : ℝ) := Nat.le_ceil _
      linarith [le_max_left M 0, le_max_right M 0]
    exact ⟨l, hl1, hMa.trans_lt hbound⟩
  exact ⟨f, hf_meas, hf_orlicz, hgt_all,
    fun x hx ↦ limsup_ofReal_abs_eq_top_of_forall_gt (hgt_all x hx)⟩

/-- Real-threshold formulation of everywhere divergence in subcritical Orlicz classes: if `lam`
is a Walsh window sequence with `⨆ n ≥ 1, n / lam n = ∞` and `ω` is an Orlicz function with
`ω(t) = o(t √(log t))`, there exists a measurable `f ∈ L_ω([0, 1))` such that at every
`x ∈ [0, 1)` the means `|V_n^{(λ)}(f; x)|` exceed every real bound `M`. -/
theorem exists_memOrliczClass_forall_gt_walshVPMean {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam)
    (hsup : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞)
    {ω : ℝ → ℝ} (hω : IsOrliczFunction ω)
    (hω_sub : ω =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t))) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemOrliczClass ω f ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ M : ℝ, ∃ n : ℕ, 1 ≤ n ∧ M < |walshVPMean lam f n x| := by
  obtain ⟨f, hf_meas, hf_orlicz, hgt, _⟩ :=
    exists_memOrliczClass_walshVPMean_divergent hlam hsup hω hω_sub
  exact ⟨f, hf_meas, hf_orlicz, hgt⟩

/-- Everywhere divergence in subcritical Orlicz classes: if `lam` is a Walsh window sequence with
`⨆ n ≥ 1, n / lam n = ∞` and `ω` is an Orlicz function with `ω(t) = o(t √(log t))` as
`t → +∞`, then there exists a measurable function `f ∈ L_ω([0, 1))` whose Walsh de la Vallée
Poussin means satisfy `limsup_{n → ∞} |V_n^{(λ)}(f; x)| = ∞` for every `x ∈ [0, 1)`. -/
theorem exists_memOrliczClass_limsup_walshVPMean_eq_top {lam : ℕ → ℕ}
    (hlam : IsWalshWindowSeq lam)
    (hsup : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞)
    {ω : ℝ → ℝ} (hω : IsOrliczFunction ω)
    (hω_sub : ω =o[Filter.atTop] (fun t : ℝ ↦ t * Real.sqrt (Real.log t))) :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemOrliczClass ω f ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1,
        Filter.limsup (fun n ↦ ENNReal.ofReal |walshVPMean lam f n x|) Filter.atTop = ∞ := by
  obtain ⟨f, hf_meas, hf_orlicz, _, hlim⟩ :=
    exists_memOrliczClass_walshVPMean_divergent hlam hsup hω hω_sub
  exact ⟨f, hf_meas, hf_orlicz, hlim⟩

/-- Concrete non-vacuity witness: for the integer square-root window `λ_n = ⌊√n⌋` and the
superlinear subcritical Orlicz function `ω(t) = ∫_0^{|t|} (log(1 + s))^{1/4} ds`, there exists a
measurable `f ∈ L_ω([0, 1))` whose de la Vallée Poussin means diverge everywhere on `[0, 1)`. -/
theorem exists_memOrliczClass_subcriticalLogQuarter_natSqrt_div :
    ∃ f : ℝ → ℝ, Measurable f ∧ MemOrliczClass subcriticalLogQuarterOrlicz f ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1,
        Filter.limsup (fun n ↦ ENNReal.ofReal |walshVPMean Nat.sqrt f n x|) Filter.atTop = ∞ :=
  exists_memOrliczClass_limsup_walshVPMean_eq_top
    isWalshWindowSeq_natSqrt iSup_div_natSqrt_eq_top
    isOrliczFunction_subcriticalLogQuarterOrlicz
    subcriticalLogQuarterOrlicz_isLittleO_mul_sqrt_log

end EverywhereDivergence

section CriticalQuestion

/-- Open borderline problem at the logarithmic-square-root Orlicz threshold: if `lam` is a Walsh
window sequence with `⨆ n ≥ 1, n / lam n = ∞`, does every function `f` in the critical Orlicz class
generated by `criticalSqrtLogOrlicz` have almost everywhere convergent Walsh de la Vallée Poussin
means `V_n^{(λ)}(f; x) → f(x)` on `[0, 1)`? -/
def CriticalOrliczWalshVPQuestion : Prop :=
  ∀ (lam : ℕ → ℕ), IsWalshWindowSeq lam →
    (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞ →
    ∀ (f : ℝ → ℝ), MemOrliczClass criticalSqrtLogOrlicz f →
      ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
        Tendsto (fun n ↦ walshVPMean lam f n x) Filter.atTop (𝓝 (f x))

/-- Unfolding equality for `CriticalOrliczWalshVPQuestion`. -/
theorem criticalOrliczWalshVPQuestion_def :
    CriticalOrliczWalshVPQuestion =
      (∀ (lam : ℕ → ℕ), IsWalshWindowSeq lam →
        (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞ →
        ∀ (f : ℝ → ℝ), MemOrliczClass criticalSqrtLogOrlicz f →
          ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
            Tendsto (fun n ↦ walshVPMean lam f n x) Filter.atTop (𝓝 (f x))) := (rfl)

/-- Conditional almost everywhere convergence of Walsh de la Vallée Poussin means in the critical
`t √(log t)` Orlicz class under `CriticalOrliczWalshVPQuestion`. -/
theorem tendsto_walshVPMean_ae_of_criticalOrliczWalshVPQuestion
    (hq : CriticalOrliczWalshVPQuestion) {lam : ℕ → ℕ} (hlam : IsWalshWindowSeq lam)
    (hsup : (⨆ n ∈ Set.Ici (1 : ℕ), ((n : ℝ≥0∞) / (lam n : ℝ≥0∞))) = ∞)
    {f : ℝ → ℝ} (hf : MemOrliczClass criticalSqrtLogOrlicz f) :
    ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      Tendsto (fun n ↦ walshVPMean lam f n x) Filter.atTop (𝓝 (f x)) :=
  hq lam hlam hsup f hf

end CriticalQuestion

end Papers.arxiv_2605_05135

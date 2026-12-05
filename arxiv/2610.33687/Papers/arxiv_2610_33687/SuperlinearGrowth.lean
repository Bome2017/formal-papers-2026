module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2610_33687.AsymptoticMoments
public import Papers.arxiv_2610_33687.IntendedDomainModels
public import Papers.arxiv_2610_33687.MainTermAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Superlinear Fold Growth: Moment Blow-Up and Largest-Eigenvalue Divergence

Asymptotic spectral moment growth and largest-eigenvalue lower bounds for the normalized tensor
sample covariance matrix $\widetilde{M}_{n,k,m}$ in the non-constant-modulus superlinear fold
regime ($m_4 > 1$ and $k(n) / n \to \infty$, without an upper growth restriction on $k(n)$).

## Main declarations
- `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_dominant`,
  `tendsto_integral_trace_normalizedTensorSampleCov_pow_div_dominant`,
  `exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow_dominant`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant`,
  `ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant`,
  `ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow_dominant`,
  `ae_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow_dominant`: dominant singleton
  ($s = 1$) moment growth in expectation and almost surely when $m_4 > 1$ and $k(n) / n \to \infty$.
- `exists_exp_expansion_integral_re_trace_normalizedTensorSampleCov_pow`,
  `ae_forall_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow`,
  `ae_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow`: exponential $k(n) / n$ moment
  expansion with $O(n^{-1})$ exponent correction in expectation and almost surely.
- `tendsto_div_atTop_of_tendsto_div_rpow_one`,
  `exists_exp_rpow_integral_re_trace_normalizedTensorSampleCov_pow`,
  `tendsto_rpow_inv_mul_log_integral_re_trace_normalizedTensorSampleCov_pow`,
  `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_rpow_atTop`,
  `ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow`,
  `ae_exists_exp_rpow_re_trace_normalizedTensorSampleCov_pow`,
  `ae_tendsto_rpow_inv_mul_log_re_trace_normalizedTensorSampleCov_pow`,
  `ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_rpow_atTop`: polynomial fold growth
  $k(n) / n^a \to 1$ ($a > 1$) and super-polynomial blow-up of normalized spectral moments.
- `ae_tendsto_re_trace_normalizedTensorSampleCov_sq_div_one_add_pow`,
  `ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_one_add_pow`,
  `ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow`,
  `ae_tendsto_tensorMaxEigenvalue_atTop`,
  `ae_eventually_one_lt_tensorMaxEigenvalue`,
  `ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue_quad`,
  `ae_le_liminf_div_mul_log_tensorMaxEigenvalue`,
  `ae_le_liminf_div_mul_log_tensorMaxEigenvalue_and_pos`: quadratic trace-ratio lower bound on
  $\lambda_{\max}(\widetilde{M}_{n,k,m})$, almost sure divergence $\lambda_{\max} \to +\infty$,
  and first logarithmic lower bound $\liminf (n / k) \log \lambda_{\max} \ge m_4 - 1 > 0$.
- `ae_forall_tendsto_re_trace_ratio_mul_pow`,
  `ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_ratio_pow`,
  `ae_forall_le_liminf_tensorMaxEigenvalue_div_ratio_pow`,
  `ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue`,
  `ae_forall_le_liminf_div_mul_log_tensorMaxEigenvalue`,
  `ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop`,
  `ae_tendsto_tensorMaxEigenvalue_div_one_add_pow_atTop`,
  `ae_eventually_le_tensorMaxEigenvalue_div_one_add_pow`,
  `ae_eventually_le_div_mul_log_tensorMaxEigenvalue_quad`,
  `ae_forall_tendsto_tensorMaxEigenvalue_div_ratio_pow_atTop`,
  `ae_forall_eventually_le_tensorMaxEigenvalue_div_ratio_pow`: higher-order trace-ratio lower
  bounds, almost sure divergence $(n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k,m}) \to
  +\infty$,
  and real-valued (`ℝ`) `Filter.Tendsto` / eventual lower-bound companions (note that in `ℝ`,
  `Filter.liminf` totalizes sequences tending to $+\infty$ to `sSup Set.univ = 0`, so faithful
  `ℝ`-valued statements use `Filter.Tendsto ... Filter.atTop Filter.atTop` and `∀ᶠ` bounds while
  faithful `Filter.liminf` inequalities live in `EReal`).
- `exists_concrete_superlinear_moment_and_top_eigenvalue_blowup`,
  `exists_concrete_cor_quadratic_and_higher_order_top`: end-to-end witnesses on concrete
  non-degenerate complex probability spaces with injective weights (`decreasingWeightSeq`) in the
  quadratic fold regime.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 6.4 (`\label{sec:example-quadratic-k}`, lines 1424--1570):
    - `\label{prop-example-moment-growth}`, and the super-polynomial moment and unbounded
      top-eigenvalue
      observation (lines 1478--1479).
    - `\label{cor-example-quadratic-top}`, and
      the logarithmic remark after Corollary 6.8 (lines 1511--1518).
    - `\label{cor-example-higher-order-top}`, and
      `\label{eq-example-higher-order-log}`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_33687

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology

/-! ### Private Analytic and Extended-Real Limit Inferior Helpers -/

section PrivateHelpers

private lemma tendsto_natCast_pnat_atTop :
    Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp <| Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
      have : b + 1 ≤ (n : ℕ) := Subtype.coe_le_coe.mpr hn
      omega⟩

private lemma exists_mul_one_add_of_tendsto_div_one {u v : ℕ+ → ℝ} (hv : ∀ n : ℕ+, 0 < v n)
    (hlim : Filter.Tendsto (fun n : ℕ+ ↦ u n / v n) Filter.atTop (nhds 1)) :
    ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ n : ℕ+, u n = v n * (1 + o n) :=
  ⟨fun n ↦ u n / v n - 1, by simpa only [sub_self] using hlim.sub_const 1, fun n ↦ by
    rw [add_sub_cancel, mul_div_cancel₀ _ (hv n).ne']⟩

private lemma ereal_le_liminf_of_forall_lt_eventually_le {M : ℝ} {g : ℕ+ → ℝ}
    (h : ∀ L < M, ∀ᶠ n : ℕ+ in Filter.atTop, L ≤ g n) :
    (M : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦ ((g n : ℝ) : EReal)) Filter.atTop := by
  have hL : ∀ L < M,
      (L : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦ ((g n : ℝ) : EReal)) Filter.atTop :=
    fun L hLM ↦ Filter.le_liminf_of_le (by isBoundedDefault)
      ((h L hLM).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)
  generalize hX : Filter.liminf (fun n : ℕ+ ↦ ((g n : ℝ) : EReal)) Filter.atTop = X at hL ⊢
  induction X using EReal.rec with
  | bot =>
    exact False.elim (EReal.coe_ne_bot (M - 1) (le_bot_iff.mp (hL (M - 1) (by linarith))))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    have hmid := EReal.coe_le_coe_iff.mp (hL ((x + M) / 2) (by linarith))
    linarith
  | top => exact le_top

private lemma integral_trace_norm_pow_eq_ofReal_re {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (p : ℕ) :
    (∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P) =
      ((∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (coe_re_trace_normalizedTensorSampleCov_pow τ (fun α l b ↦ y α l b ω) p).symm),
    integral_complex_ofReal]

private lemma dominant_singleton_pos {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {c : ℝ} (hc : 0 < c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) (k : ℕ+ → ℕ) {p : ℕ} (hp : 1 ≤ p)
    (n : ℕ+) :
    0 < c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n :=
  mul_pos (mul_pos hc (hτ.limit_pos p hp))
    (pow_pos (zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ n.pos p)) (k n))

private lemma tendsto_div_dominant_of_tendsto_div_mainTerm {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    (hm4 : 1 < absMoment ξ P 4) {c : ℝ} (hc : 0 < c) {τ mTau : ℕ → ℝ}
    (hτ : IsConvergentWeightSeq τ mTau) {k : ℕ+ → ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {u : ℕ+ → ℝ}
    (hu : Filter.Tendsto (fun n : ℕ+ ↦
      u n / normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ+ ↦
      u n / (c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n))
      Filter.atTop (nhds 1) := by
  have hp1 : 1 ≤ p := by omega
  have hprod := hu.mul
    (tendsto_normalizedMomentMainTerm_div_dominant_of_tendsto_atTop hξ hm4 hc hτ hp hkn)
  rw [mul_one] at hprod
  refine hprod.congr fun n ↦ ?_
  have hM_ne : normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p ≠ 0 :=
    (normalizedMomentMainTerm_pos hξ hc hτ n.pos (k n) hp1).ne'
  exact div_mul_div_cancel₀ hM_ne

private lemma choose_two_mul_absMoment_sub_one_pos {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} (hm4 : 1 < absMoment ξ P 4) {p : ℕ} (hp : 2 ≤ p) :
    0 < (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) := by
  have hch : 1 ≤ p.choose 2 := by
    simpa only [Nat.choose_self] using Nat.choose_mono 2 hp
  have hch_pos : (0 : ℝ) < (p.choose 2 : ℝ) := by exact_mod_cast hch
  exact mul_pos hch_pos (sub_pos.mpr hm4)

private lemma polynomial_growth_of_exp_expansion {cm A a : ℝ} (hcm : 0 < cm) (hA : 0 < A)
    (ha : 1 < a) {k : ℕ+ → ℕ}
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {r o₁ u : ℕ+ → ℝ} (hr : r =O[Filter.atTop] fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ))
    (ho₁ : Filter.Tendsto o₁ Filter.atTop (nhds 0))
    (hu : ∀ n : ℕ+, u n = cm * Real.exp ((A + r n) * ((k n : ℝ) / (n : ℕ))) * (1 + o₁ n)) :
    (∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ+ in Filter.atTop, u n = cm * Real.exp ((A + o n) * ((n : ℕ) : ℝ) ^ (a - 1))) ∧
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log (u n / cm))
      Filter.atTop (nhds A) ∧
    (∀ B : ℝ, Filter.Tendsto (fun n : ℕ+ ↦ u n / ((n : ℕ) : ℝ) ^ B) Filter.atTop Filter.atTop) := by
  have ha_sub : 0 < a - 1 := sub_pos.mpr ha
  have hr0 : Filter.Tendsto r Filter.atTop (nhds 0) :=
    hr.trans_tendsto (tendsto_const_nhds.div_atTop tendsto_natCast_pnat_atTop)
  have hrpow_atTop : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (a - 1)) Filter.atTop
      Filter.atTop := (tendsto_rpow_atTop ha_sub).comp tendsto_natCast_pnat_atTop
  have hinv_rpow : Filter.Tendsto (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ) ^ (a - 1)) Filter.atTop
      (nhds 0) := tendsto_const_nhds.div_atTop hrpow_atTop
  have h1o : Filter.Tendsto (fun n : ℕ+ ↦ 1 + o₁ n) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add ho₁
  have hlog1o : Filter.Tendsto (fun n : ℕ+ ↦ Real.log (1 + o₁ n)) Filter.atTop (nhds 0) := by
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp h1o
    rw [Real.log_one] at hc; exact hc
  have hev_pos : ∀ᶠ n : ℕ+ in Filter.atTop, 0 < 1 + o₁ n :=
    h1o.eventually (Ioi_mem_nhds zero_lt_one)
  have hlog_lim : Filter.Tendsto
      (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log (u n / cm)) Filter.atTop (nhds A) := by
    have hG : Filter.Tendsto (fun n : ℕ+ ↦ (A + r n) * ((k n : ℝ) / ((n : ℕ) : ℝ) ^ a) +
        (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log (1 + o₁ n)) Filter.atTop (nhds A) := by
      simpa only [add_zero, mul_one, mul_zero] using
        ((tendsto_const_nhds.add hr0).mul hka).add (hinv_rpow.mul hlog1o)
    refine hG.congr' (hev_pos.mono fun n hpos ↦ ?_)
    dsimp only
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hrpow_split : ((n : ℕ) : ℝ) ^ a = ((n : ℕ) : ℝ) ^ (a - 1) * ((n : ℕ) : ℝ) := by
      rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
    have hudiv : u n / cm = Real.exp ((A + r n) * ((k n : ℝ) / (n : ℕ))) * (1 + o₁ n) := by
      rw [hu n, mul_assoc, mul_div_cancel_left₀ _ hcm.ne']
    rw [hudiv, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, hrpow_split]
    ring
  let o : ℕ+ → ℝ := fun n ↦ (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log (u n / cm) - A
  have ho_lim : Filter.Tendsto o Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hlog_lim.sub_const A
  have hev_eq : ∀ᶠ n : ℕ+ in Filter.atTop,
      u n = cm * Real.exp ((A + o n) * ((n : ℕ) : ℝ) ^ (a - 1)) := by
    refine hev_pos.mono fun n hpos ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hrp_ne : ((n : ℕ) : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (a - 1)).ne'
    have hudiv_pos : 0 < u n / cm := by
      rw [hu n, mul_assoc, mul_div_cancel_left₀ _ hcm.ne']
      exact mul_pos (Real.exp_pos _) hpos
    have hexp_arg : (A + o n) * ((n : ℕ) : ℝ) ^ (a - 1) = Real.log (u n / cm) := by
      dsimp only [o]; field_simp [hrp_ne]; ring
    rw [hexp_arg, Real.exp_log hudiv_pos, mul_div_cancel₀ _ hcm.ne']
  refine ⟨⟨o, ho_lim, hev_eq⟩, hlog_lim, fun B ↦ ?_⟩
  have hAo : Filter.Tendsto (fun n : ℕ+ ↦ A + o n) Filter.atTop (nhds A) := by
    simpa only [add_zero] using tendsto_const_nhds.add ho_lim
  have hev_half : ∀ᶠ n : ℕ+ in Filter.atTop, A / 2 ≤ A + o n :=
    (hAo.eventually (Ioi_mem_nhds (half_lt_self hA))).mono fun _ h ↦ h.le
  have hdom : Filter.Tendsto (fun n : ℕ+ ↦
      cm * (Real.exp ((A / 2) * ((n : ℕ) : ℝ) ^ (a - 1)) / ((n : ℕ) : ℝ) ^ B))
      Filter.atTop Filter.atTop := by
    have hcomp := (tendsto_exp_mul_div_rpow_atTop (B / (a - 1)) (A / 2)
      (half_pos hA)).comp hrpow_atTop
    refine (Filter.Tendsto.const_mul_atTop hcm hcomp).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ B ha_sub.ne']
  refine Filter.tendsto_atTop_mono' _ ((hev_eq.and hev_half).mono fun n ⟨heq, hhalf⟩ ↦ ?_) hdom
  dsimp only
  rw [heq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg (Nat.cast_nonneg _) B)) hcm.le
  exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg (Nat.cast_nonneg _) (a - 1))

end PrivateHelpers

/-! ### Dominant Singleton Moment Growth and Exponential Expansion -/

section DominantMomentGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- In the non-constant-modulus superlinear fold regime ($m_4 > 1$ and $k(n) / n \to \infty$), for
every fixed integer $p \ge 2$, the ratio of $n^{-k(n)} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\,
\widetilde{M}_{n,k(n),m(n)}^p]$ to the singleton term $c\, m_p^{(\tau)} (H_n(p) / n^p)^{k(n)}$
converges to $1$ as $n \to \infty$. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      (c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n))
      Filter.atTop (nhds 1) :=
  tendsto_div_dominant_of_tendsto_div_mainTerm hξ hm4 hreg.c_pos hτ hp hkn
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy
      (by omega))

/-- Complex-valued dominant singleton ratio limit for $n^{-k(n)}
\mathbb{E}[\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^p]$ ($p \ge 2$) in $\mathbb{C}$ when
$m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov_pow_div_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℂ) ^ k n) *
        ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P) /
      ((c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n : ℝ) : ℂ))
      Filter.atTop (nhds (1 : ℂ)) := by
  have hreal := (Complex.continuous_ofReal.continuousAt.tendsto).comp
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_dominant
      hξ hmix hreg hτ hy hm4 hkn hp)
  rw [Complex.ofReal_one] at hreal
  refine hreal.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_trace_norm_pow_eq_ofReal_re P τ (y n) p]; push_cast; rfl

/-- Multiplicative $(1 + o(1))$ expectation representation of $n^{-k(n)}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^p]$ relative to the singleton
term $c\, m_p^{(\tau)} (H_n(p) / n^p)^{k(n)}$ when $m_4 > 1$, $k(n) / n \to \infty$, and
$p \ge 2$. -/
theorem exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P =
        c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n *
          (1 + o n) :=
  exists_mul_one_add_of_tendsto_div_one (dominant_singleton_pos hξ hreg.c_pos hτ k (by omega))
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_dominant
      hξ hmix hreg hτ hy hm4 hkn hp)

/-- Simultaneous almost sure dominant singleton ratio limit across all fixed orders $p \ge 2$ when
$m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 2 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
      (c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n))
      Filter.atTop (nhds 1) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy] with ω hω p hp
  exact tendsto_div_dominant_of_tendsto_div_mainTerm hξ hm4 hreg.c_pos hτ hp hkn (hω p (by omega))

/-- Per-order almost sure dominant singleton ratio limit for fixed $p \ge 2$ when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦
      ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
      (c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n))
      Filter.atTop (nhds 1) :=
  (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    hξ hmix hreg hτ hy hm4 hkn).mono fun _ hω ↦ hω p hp

/-- Simultaneous almost sure multiplicative $(1 + o(1))$ dominant singleton representation across
all fixed orders $p \ge 2$ when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 2 ≤ p → ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n *
          (1 + o n) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    hξ hmix hreg hτ hy hm4 hkn] with ω hω p hp
  exact exists_mul_one_add_of_tendsto_div_one
    (dominant_singleton_pos hξ hreg.c_pos hτ k (by omega)) (hω p hp)

/-- Per-order almost sure multiplicative $(1 + o(1))$ dominant singleton representation for fixed
$p \ge 2$ when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow_dominant
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ ω ∂P, ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n *
          (1 + o n) :=
  (ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow_dominant
    hξ hmix hreg hτ hy hm4 hkn).mono fun _ hω ↦ hω p hp

/-- Exponential $k(n) / n$ expansion of $n^{-k(n)} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\,
\widetilde{M}_{n,k(n),m(n)}^p]$ ($p \ge 2$) with $O(n^{-1})$ exponent remainder and $(1 + o(1))$
multiplicative error when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem exists_exp_expansion_integral_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    ∃ r o : ℕ+ → ℝ, (r =O[Filter.atTop] fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) ∧
      Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P =
        c * mTau p *
          Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + r n) * ((k n : ℝ) / (n : ℕ))) *
          (1 + o n) := by
  obtain ⟨r, hrO, hreq⟩ := exists_isBigO_inv_nat_exp_normMomentSum_div_pow hξ (p := p) (by omega)
  obtain ⟨o, ho0, hoeq⟩ := exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow_dominant
    hξ hmix hreg hτ hy hm4 hkn hp
  refine ⟨r, o, hrO, ho0, fun n ↦ ?_⟩
  rw [hoeq n, hreq n k]

/-- Simultaneous almost sure exponential $k(n) / n$ expansion across all fixed orders $p \ge 2$
with $O(n^{-1})$ exponent remainder and $(1 + o(1))$ multiplicative error when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_forall_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 2 ≤ p → ∃ r o : ℕ+ → ℝ,
      (r =O[Filter.atTop] fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) ∧
      Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        c * mTau p *
          Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + r n) * ((k n : ℝ) / (n : ℕ))) *
          (1 + o n) := by
  filter_upwards [ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow_dominant
    hξ hmix hreg hτ hy hm4 hkn] with ω hω p hp
  obtain ⟨r, hrO, hreq⟩ := exists_isBigO_inv_nat_exp_normMomentSum_div_pow hξ (p := p) (by omega)
  obtain ⟨o, ho0, hoeq⟩ := hω p hp
  refine ⟨r, o, hrO, ho0, fun n ↦ ?_⟩
  rw [hoeq n, hreq n k]

/-- Per-order almost sure exponential $k(n) / n$ expansion for fixed $p \ge 2$ when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ ω ∂P, ∃ r o : ℕ+ → ℝ,
      (r =O[Filter.atTop] fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) ∧
      Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ+, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        c * mTau p *
          Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + r n) * ((k n : ℝ) / (n : ℕ))) *
          (1 + o n) :=
  (ae_forall_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy hm4 hkn).mono fun _ hω ↦ hω p hp

end DominantMomentGrowth

/-! ### Polynomial Fold Growth and Super-Polynomial Moment Blow-Up -/

section PolynomialFoldGrowth

/-- If $k(n) / n^a \to 1$ as $n \to \infty$ for a fixed real exponent $a > 1$, then
$k(n) / n \to \infty$. -/
theorem tendsto_div_atTop_of_tendsto_div_rpow_one {k : ℕ+ → ℕ} {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop := by
  have hrpow : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (a - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_pnat_atTop
  refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hka hrpow).congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hrp_ne : ((n : ℕ) : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (a - 1)).ne'
  have hsplit : ((n : ℕ) : ℝ) ^ a = ((n : ℕ) : ℝ) ^ (a - 1) * ((n : ℕ) : ℝ) := by
    rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
  rw [hsplit]; field_simp [hn_pos.ne', hrp_ne]

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Under polynomial fold growth $k(n) / n^a \to 1$ with $a > 1$ and $m_4 > 1$, for every fixed
$p \ge 2$ there exists $o(n) \to 0$ such that eventually $n^{-k(n)}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^p] =
c\, m_p^{(\tau)} \exp((\binom{p}{2}(m_4 - 1) + o(n)) n^{a - 1})$. -/
theorem exists_exp_rpow_integral_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {p : ℕ} (hp : 2 ≤ p) :
    ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ+ in Filter.atTop, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P =
        c * mTau p *
          Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + o n) *
            ((n : ℕ) : ℝ) ^ (a - 1)) := by
  obtain ⟨r, o₁, hr, ho₁, hu⟩ :=
    exists_exp_expansion_integral_re_trace_normalizedTensorSampleCov_pow
      hξ hmix hreg hτ hy hm4 (tendsto_div_atTop_of_tendsto_div_rpow_one ha hka) hp
  exact (polynomial_growth_of_exp_expansion (mul_pos hreg.c_pos (hτ.limit_pos p (by omega)))
    (choose_two_mul_absMoment_sub_one_pos hm4 hp) ha hka hr ho₁ hu).1

/-- Logarithmic asymptotic rate $n^{-(a - 1)} \log((n^{-k(n)}
\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^p]) / (c\, m_p^{(\tau)})) \to
\binom{p}{2}(m_4 - 1)$ when $m_4 > 1$, $a > 1$, $k(n) / n^a \to 1$, and $p \ge 2$. -/
theorem tendsto_rpow_inv_mul_log_integral_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {p : ℕ} (hp : 2 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
          ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
        (c * mTau p)))
      Filter.atTop (nhds ((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1))) := by
  obtain ⟨r, o₁, hr, ho₁, hu⟩ :=
    exists_exp_expansion_integral_re_trace_normalizedTensorSampleCov_pow
      hξ hmix hreg hτ hy hm4 (tendsto_div_atTop_of_tendsto_div_rpow_one ha hka) hp
  exact (polynomial_growth_of_exp_expansion (mul_pos hreg.c_pos (hτ.limit_pos p (by omega)))
    (choose_two_mul_absMoment_sub_one_pos hm4 hp) ha hka hr ho₁ hu).2.1

/-- Super-polynomial expectation growth: when $m_4 > 1$, $a > 1$, $k(n) / n^a \to 1$, and
$p \ge 2$, the expected $p$-th spectral moment grows faster than $n^B$ for every real $B$. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_rpow_atTop
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {p : ℕ} (hp : 2 ≤ p) (B : ℝ) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
      ((n : ℕ) : ℝ) ^ B) Filter.atTop Filter.atTop := by
  obtain ⟨r, o₁, hr, ho₁, hu⟩ :=
    exists_exp_expansion_integral_re_trace_normalizedTensorSampleCov_pow
      hξ hmix hreg hτ hy hm4 (tendsto_div_atTop_of_tendsto_div_rpow_one ha hka) hp
  exact (polynomial_growth_of_exp_expansion (mul_pos hreg.c_pos (hτ.limit_pos p (by omega)))
    (choose_two_mul_absMoment_sub_one_pos hm4 hp) ha hka hr ho₁ hu).2.2 B

/-- Simultaneous almost sure exponential $n^{a - 1}$ representation, logarithmic rate, and
super-polynomial blow-up across all fixed orders $p \ge 2$ when $m_4 > 1$, $a > 1$, and
$k(n) / n^a \to 1$. -/
theorem ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1)) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 2 ≤ p →
      (∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
        ∀ᶠ n : ℕ+ in Filter.atTop, (1 / ((n : ℕ) : ℝ) ^ k n) *
            ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
          c * mTau p *
            Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + o n) *
              ((n : ℕ) : ℝ) ^ (a - 1))) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log
        (((1 / ((n : ℕ) : ℝ) ^ k n) *
            ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
          (c * mTau p)))
        Filter.atTop (nhds ((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1))) ∧
      (∀ B : ℝ, Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
        ((n : ℕ) : ℝ) ^ B) Filter.atTop Filter.atTop) := by
  filter_upwards [ae_forall_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy hm4 (tendsto_div_atTop_of_tendsto_div_rpow_one ha hka)] with ω hω p hp
  obtain ⟨r, o₁, hr, ho₁, hu⟩ := hω p hp
  exact polynomial_growth_of_exp_expansion (mul_pos hreg.c_pos (hτ.limit_pos p (by omega)))
    (choose_two_mul_absMoment_sub_one_pos hm4 hp) ha hka hr ho₁ hu

/-- Per-order almost sure exponential $n^{a - 1}$ representation for fixed $p \ge 2$ when $m_4 > 1$,
$a > 1$, and $k(n) / n^a \to 1$. -/
theorem ae_exists_exp_rpow_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ ω ∂P, ∃ o : ℕ+ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ+ in Filter.atTop, (1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re =
        c * mTau p *
          Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + o n) *
            ((n : ℕ) : ℝ) ^ (a - 1)) :=
  (ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy hm4 ha hka).mono fun _ hω ↦ (hω p hp).1

/-- Per-order almost sure logarithmic rate $n^{-(a - 1)} \log((n^{-k(n)}
\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^p) / (c\, m_p^{(\tau)})) \to
\binom{p}{2}(m_4 - 1)$ for fixed $p \ge 2$ when $m_4 > 1$, $a > 1$, and $k(n) / n^a \to 1$. -/
theorem ae_tendsto_rpow_inv_mul_log_re_trace_normalizedTensorSampleCov_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ (a - 1)) * Real.log
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
        (c * mTau p)))
      Filter.atTop (nhds ((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1))) :=
  (ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy hm4 ha hka).mono fun _ hω ↦ (hω p hp).2.1

/-- Per-order almost sure super-polynomial moment growth relative to $n^B$ for fixed $p \ge 2$ and
any real $B$ when $m_4 > 1$, $a > 1$, and $k(n) / n^a \to 1$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_rpow_atTop
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    {a : ℝ} (ha : 1 < a)
    (hka : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ a) Filter.atTop (nhds 1))
    {p : ℕ} (hp : 2 ≤ p) (B : ℝ) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
      ((n : ℕ) : ℝ) ^ B) Filter.atTop Filter.atTop :=
  (ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow
    hξ hmix hreg hτ hy hm4 ha hka).mono fun _ hω ↦ (hω p hp).2.2 B

end PolynomialFoldGrowth

/-! ### Quadratic Trace-Ratio Lower Bound on the Largest Eigenvalue -/

section QuadraticTopEigenvalueBound

private lemma normMomentSum_two_div_sq {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    (hξ : IsAdmissibleBaseEntry ξ P) (n : ℕ+) :
    normMomentSum (absMoment ξ P) (n : ℕ) 2 / ((n : ℕ) : ℝ) ^ 2 =
      1 + (absMoment ξ P 4 - 1) / (n : ℕ) := by
  have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  rw [normMomentSum_two hξ.second_moment_eq_one (n : ℕ)]
  field_simp [hn_ne]

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Almost sure second-moment scaling limit $(n^{-k(n)} \mathrm{Re}\,\mathrm{Tr}\,
\widetilde{M}_{n,k(n),m(n)}^2) / (1 + (m_4 - 1) / n)^{k(n)} \to c\, m_2^{(\tau)}$ when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_sq_div_one_add_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦
      ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ 2).trace).re) /
      (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n)
      Filter.atTop (nhds (c * mTau 2)) := by
  filter_upwards [ae_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    hξ hmix hreg hτ hy hm4 hkn (le_rfl : 2 ≤ 2)] with ω hω
  have hc_ne : c ≠ 0 := hreg.c_pos.ne'
  have hm2_ne : mTau 2 ≠ 0 := (hτ.limit_pos 2 (by omega)).ne'
  have hmul := hω.const_mul (c * mTau 2)
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [normMomentSum_two_div_sq hξ n]
  field_simp [hc_ne, hm2_ne]

/-- Almost sure eventual lower bound on $\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) /
(1 + (m_4 - 1) / n)^{k(n)}$ for every threshold $L < m_2^{(\tau)} / m_1^{(\tau)}$ when $m_4 > 1$
and $k(n) / n \to \infty$. -/
theorem ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_one_add_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ L < mTau 2 / mTau 1, ∀ᶠ n : ℕ+ in Filter.atTop,
      L ≤ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n := by
  filter_upwards [ae_tendsto_re_trace_normalizedTensorSampleCov hξ hreg hτ hy,
    ae_tendsto_re_trace_normalizedTensorSampleCov_sq_div_one_add_pow
      hξ hmix hreg hτ hy hm4 hkn] with ω h1 h2 L hL
  have hc_ne : c ≠ 0 := hreg.c_pos.ne'
  have hcm1_pos : 0 < c * mTau 1 := mul_pos hreg.c_pos (hτ.limit_pos 1 le_rfl)
  have hquot : Filter.Tendsto (fun n : ℕ+ ↦
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ 2).trace).re) /
        (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n) /
      ((1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω)).trace).re))
      Filter.atTop (nhds (mTau 2 / mTau 1)) := by
    have hdiv := h2.div h1 hcm1_pos.ne'
    rw [mul_div_mul_left _ _ hc_ne] at hdiv
    exact hdiv
  refine ((hquot.eventually (Ioi_mem_nhds hL)).and
    (h1.eventually (Ioi_mem_nhds hcm1_pos))).mono fun n ⟨hgt, htr1_scaled⟩ ↦ hgt.le.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hscale_pos : 0 < (1 : ℝ) / ((n : ℕ) : ℝ) ^ k n := by positivity
  have htr1_pos : 0 < ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ 1).trace).re := by
    rw [pow_one]
    exact pos_of_mul_pos_right htr1_scaled hscale_pos.le
  have hpsd_bound := div_re_trace_normalizedTensorSampleCov_pow_le_tensorMaxEigenvalue n
    (fun j _ ↦ hτ.nonneg j) (fun α l b ↦ y n α l b ω) htr1_pos
  rw [pow_one] at hpsd_bound
  have hbase_pos : 0 < (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n := by
    have hm4_sub : 0 < absMoment ξ P 4 - 1 := sub_pos.mpr hm4
    positivity
  have hdiv_bound := div_le_div_of_nonneg_right hpsd_bound hbase_pos.le
  refine le_trans ?_ hdiv_bound
  rw [div_right_comm, mul_div_mul_left _ _ hscale_pos.ne']

/-- Extended-real limit inferior bound $\liminf_{n \to \infty}
\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) / (1 + (m_4 - 1) / n)^{k(n)} \ge
m_2^{(\tau)} / m_1^{(\tau)}$ almost surely when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ((mTau 2 / mTau 1 : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
      ((tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n : ℝ) : EReal)) Filter.atTop := by
  filter_upwards [ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_one_add_pow
    hξ hmix hreg hτ hy hm4 hkn] with ω hω
  exact ereal_le_liminf_of_forall_lt_eventually_le hω

/-- Almost sure divergence $\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \to +\infty$ in the
superlinear regime $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_tendsto_tensorMaxEigenvalue_atTop
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ+ ↦ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω))
      Filter.atTop Filter.atTop := by
  let L₀ : ℝ := mTau 2 / (2 * mTau 1)
  have hm1 : 0 < mTau 1 := hτ.limit_pos 1 le_rfl
  have hm2 : 0 < mTau 2 := hτ.limit_pos 2 (by omega)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  have hL₀_lt : L₀ < mTau 2 / mTau 1 := by
    dsimp only [L₀]
    rw [div_lt_div_iff₀ (by positivity) hm1]
    nlinarith
  filter_upwards [ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_one_add_pow
    hξ hmix hreg hτ hy hm4 hkn] with ω hω
  have hm4_sub : 0 < absMoment ξ P 4 - 1 := sub_pos.mpr hm4
  have hlin_atTop : Filter.Tendsto
      (fun n : ℕ+ ↦ L₀ * (1 + (absMoment ξ P 4 - 1) * ((k n : ℝ) / (n : ℕ))))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hL₀_pos <|
      Filter.tendsto_atTop_add_const_left _ 1 (hkn.const_mul_atTop hm4_sub)
  refine Filter.tendsto_atTop_mono' _ ((hω L₀ hL₀_lt).mono fun n hle ↦ ?_) hlin_atTop
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hx_nn : 0 ≤ (absMoment ξ P 4 - 1) / (n : ℕ) := by positivity
  have hbase_pos : 0 < (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n := by positivity
  have hbern : 1 + (absMoment ξ P 4 - 1) * ((k n : ℝ) / (n : ℕ)) ≤
      (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (absMoment ξ P 4 - 1) / (n : ℕ)) (k n)
    calc
      1 + (absMoment ξ P 4 - 1) * ((k n : ℝ) / (n : ℕ)) =
          1 + (k n : ℝ) * ((absMoment ξ P 4 - 1) / (n : ℕ)) := by ring
      _ ≤ (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n := hb
  exact (mul_le_mul_of_nonneg_left hbern hL₀_pos.le).trans ((le_div_iff₀ hbase_pos).mp hle)

/-- Almost surely, $\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) > 1$ for all sufficiently large $n$
when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_eventually_one_lt_tensorMaxEigenvalue
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ+ in Filter.atTop,
      1 < tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) :=
  (ae_tendsto_tensorMaxEigenvalue_atTop hξ hmix hreg hτ hy hm4 hkn).mono fun _ hω ↦
    hω.eventually (Filter.eventually_gt_atTop 1)

private lemma tendsto_natCast_mul_log_one_add_div {d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) * Real.log (1 + d / (n : ℕ)))
      Filter.atTop (nhds d) := by
  have hdiv0 : Filter.Tendsto (fun n : ℕ+ ↦ d / ((n : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := d)).div_atTop tendsto_natCast_pnat_atTop
  have hlow : Filter.Tendsto (fun n : ℕ+ ↦ d / (1 + d / ((n : ℕ) : ℝ))) Filter.atTop (nhds d) := by
    have h1 : Filter.Tendsto (fun n : ℕ+ ↦ 1 + d / ((n : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv0
    have hdiv := (tendsto_const_nhds (x := d)).div h1 one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have h1_pos : 0 < 1 + d / (n : ℕ) := by positivity
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1_pos)
    rw [Real.log_inv] at hlog_inv
    have hlog_ge : 1 - (1 + d / (n : ℕ))⁻¹ ≤ Real.log (1 + d / (n : ℕ)) := by linarith
    have heq : ((n : ℕ) : ℝ) * (1 - (1 + d / (n : ℕ))⁻¹) = d / (1 + d / ((n : ℕ) : ℝ)) := by
      field_simp [hn_pos.ne', h1_pos.ne']; ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hlog_ge hn_pos.le
  · have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have h1_pos : 0 < 1 + d / (n : ℕ) := by positivity
    have hlog_le : Real.log (1 + d / (n : ℕ)) ≤ d / (n : ℕ) := by
      linarith [Real.log_le_sub_one_of_pos h1_pos]
    calc
      ((n : ℕ) : ℝ) * Real.log (1 + d / (n : ℕ)) ≤ ((n : ℕ) : ℝ) * (d / (n : ℕ)) :=
        mul_le_mul_of_nonneg_left hlog_le hn_pos.le
      _ = d := mul_div_cancel₀ d hn_pos.ne'

/-- Direct deterministic implication from the quadratic top-eigenvalue limit-inferior bound to the
real-valued threshold form of the quadratic logarithmic lower bound: if
$\liminf_{n \to \infty} \lambda_n / (1 + d / n)^{k(n)} \ge c_0 > 0$ with $d > 0$ and
$k(n) / n \to \infty$, then for every $L < d$ eventually
$L \le (n / k(n)) \log \lambda_n$. -/
private theorem forall_lt_eventually_le_div_mul_log_of_le_liminf_div_one_add_pow
    {lam : ℕ+ → ℝ} {k : ℕ+ → ℕ} {d c₀ : ℝ} (hd : 0 < d) (hc₀ : 0 < c₀)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    (hlim : (c₀ : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
      ((lam n / (1 + d / (n : ℕ)) ^ k n : ℝ) : EReal)) Filter.atTop) :
    ∀ L < d, ∀ᶠ n : ℕ+ in Filter.atTop,
      L ≤ ((n : ℕ) : ℝ) / (k n : ℝ) * Real.log (lam n) := by
  let L₀ : ℝ := c₀ / 2
  have hL₀_pos : 0 < L₀ := half_pos hc₀
  have hL₀_lt_liminf : (L₀ : EReal) < Filter.liminf (fun n : ℕ+ ↦
      ((lam n / (1 + d / (n : ℕ)) ^ k n : ℝ) : EReal)) Filter.atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (half_lt_self hc₀)) hlim
  have hev_lb : ∀ᶠ n : ℕ+ in Filter.atTop,
      L₀ ≤ lam n / (1 + d / (n : ℕ)) ^ k n :=
    (Filter.eventually_lt_of_lt_liminf hL₀_lt_liminf).mono fun _ h ↦
      (EReal.coe_lt_coe_iff.mp h).le
  have hev_k : ∀ᶠ n : ℕ+ in Filter.atTop, (1 : ℝ) ≤ (k n : ℝ) / (n : ℕ) :=
    hkn.eventually (Filter.eventually_ge_atTop 1)
  have hnk0 : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) / (k n : ℝ)) Filter.atTop (nhds 0) :=
    hkn.inv_tendsto_atTop.congr fun _ ↦ inv_div _ _
  have hlower_lim : Filter.Tendsto (fun n : ℕ+ ↦
      ((n : ℕ) : ℝ) * Real.log (1 + d / (n : ℕ)) +
        (((n : ℕ) : ℝ) / (k n : ℝ)) * Real.log L₀)
      Filter.atTop (nhds d) := by
    simpa only [add_zero, zero_mul] using
      (tendsto_natCast_mul_log_one_add_div hd).add (hnk0.mul_const (Real.log L₀))
  intro L hL
  refine (hev_lb.and (hev_k.and (hlower_lim.eventually (Ioi_mem_nhds hL)))).mono
    fun n ⟨hle, hk1, hgt⟩ ↦ hgt.le.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by
    have hkn_le := (le_div_iff₀ hn_pos).mp hk1
    linarith
  have h1_pos : 0 < 1 + d / (n : ℕ) := by positivity
  have hpow_pos : 0 < (1 + d / (n : ℕ)) ^ k n := pow_pos h1_pos (k n)
  have hprod_le : L₀ * (1 + d / (n : ℕ)) ^ k n ≤ lam n := (le_div_iff₀ hpow_pos).mp hle
  have hlog_le := Real.log_le_log (mul_pos hL₀_pos hpow_pos) hprod_le
  rw [Real.log_mul hL₀_pos.ne' hpow_pos.ne', Real.log_pow] at hlog_le
  have hmul_nk := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hn_pos.le hk_pos.le)
  refine le_trans ?_ hmul_nk
  field_simp [hk_pos.ne']; ring_nf; rfl

/-- Direct deterministic implication for the remark following the quadratic top-eigenvalue bound:
$\liminf_{n \to \infty} \lambda_n / (1 + d / n)^{k(n)} \ge c_0 > 0$ with $d > 0$ and
$k(n) / n \to \infty$ implies $\liminf_{n \to \infty} (n / k(n)) \log \lambda_n \ge d > 0$. -/
private theorem le_liminf_div_mul_log_of_le_liminf_div_one_add_pow
    {lam : ℕ+ → ℝ} {k : ℕ+ → ℕ} {d c₀ : ℝ} (hd : 0 < d) (hc₀ : 0 < c₀)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    (hlim : (c₀ : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
      ((lam n / (1 + d / (n : ℕ)) ^ k n : ℝ) : EReal)) Filter.atTop) :
    (d : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
      ((((n : ℕ) : ℝ) / (k n : ℝ) * Real.log (lam n) : ℝ) : EReal)) Filter.atTop :=
  ereal_le_liminf_of_forall_lt_eventually_le
    (forall_lt_eventually_le_div_mul_log_of_le_liminf_div_one_add_pow hd hc₀ hkn hlim)

/-- Real-valued almost sure threshold form of the quadratic logarithmic lower bound: for every
$L < m_4 - 1$, eventually $L \le (n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)})$
almost surely, deduced directly from the quadratic top-eigenvalue limit-inferior bound. -/
theorem ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue_quad
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ L < absMoment ξ P 4 - 1, ∀ᶠ n : ℕ+ in Filter.atTop,
      L ≤ ((n : ℕ) : ℝ) / (k n : ℝ) *
        Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) := by
  have hc₀ : 0 < mTau 2 / mTau 1 := div_pos (hτ.limit_pos 2 (by omega)) (hτ.limit_pos 1 le_rfl)
  filter_upwards [ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow
    hξ hmix hreg hτ hy hm4 hkn] with ω hω
  exact forall_lt_eventually_le_div_mul_log_of_le_liminf_div_one_add_pow
    (sub_pos.mpr hm4) hc₀ hkn hω

/-- Extended-real limit inferior bound $\liminf_{n \to \infty} (n / k(n))
\log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \ge m_4 - 1$ almost surely when $m_4 > 1$ and
$k(n) / n \to \infty$, deduced directly from `ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow`. -/
theorem ae_le_liminf_div_mul_log_tensorMaxEigenvalue
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ((absMoment ξ P 4 - 1 : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
      ((((n : ℕ) : ℝ) / (k n : ℝ) *
        Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) : ℝ) : EReal))
      Filter.atTop := by
  have hc₀ : 0 < mTau 2 / mTau 1 := div_pos (hτ.limit_pos 2 (by omega)) (hτ.limit_pos 1 le_rfl)
  filter_upwards [ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow
    hξ hmix hreg hτ hy hm4 hkn] with ω hω
  exact le_liminf_div_mul_log_of_le_liminf_div_one_add_pow (sub_pos.mpr hm4) hc₀ hkn hω

/-- Extended-real limit inferior bound $\liminf_{n \to \infty} (n / k(n))
\log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \ge m_4 - 1 > 0$ almost surely when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_le_liminf_div_mul_log_tensorMaxEigenvalue_and_pos
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    (∀ᵐ ω ∂P, ((absMoment ξ P 4 - 1 : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
      ((((n : ℕ) : ℝ) / (k n : ℝ) *
        Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) : ℝ) : EReal))
      Filter.atTop) ∧ 0 < absMoment ξ P 4 - 1 :=
  ⟨ae_le_liminf_div_mul_log_tensorMaxEigenvalue hξ hmix hreg hτ hy hm4 hkn, sub_pos.mpr hm4⟩

end QuadraticTopEigenvalueBound

/-! ### Higher-Order Trace Ratios and Divergence of the Normalized Log Largest Eigenvalue -/

section HigherOrderTopEigenvalueDivergence

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- Simultaneous almost sure convergence across all fixed integers $p \ge 3$ of the consecutive
trace ratio $(\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^p /
\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k(n),m(n)}^{p - 1})
(n\, H_n(p - 1) / H_n(p))^{k(n)}$ to $m_p^{(\tau)} / m_{p - 1}^{(\tau)}$ when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_forall_tendsto_re_trace_ratio_mul_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      (((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re /
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ (p - 1)).trace).re) *
        (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) /
          normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n)
      Filter.atTop (nhds (mTau p / mTau (p - 1))) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    hξ hmix hreg hτ hy hm4 hkn] with ω hω p hp
  have hp2 : 2 ≤ p := by omega
  have hp1_2 : 2 ≤ p - 1 := by omega
  have hQp := hω p hp2
  have hQp1 := hω (p - 1) hp1_2
  have hcomb : Filter.Tendsto (fun n : ℕ+ ↦ (mTau p / mTau (p - 1)) *
      ((((1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
        (c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n)) /
      (((1 / ((n : ℕ) : ℝ) ^ k n) *
          ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ (p - 1)).trace).re) /
        (c * mTau (p - 1) *
          (normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) /
            ((n : ℕ) : ℝ) ^ (p - 1)) ^ k n))))
      Filter.atTop (nhds (mTau p / mTau (p - 1))) := by
    have hdiv := (hQp.div hQp1 one_ne_zero).const_mul (mTau p / mTau (p - 1))
    rw [div_one, mul_one] at hdiv
    exact hdiv
  refine hcomb.congr' ((hQp1.eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hQpos ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  have hc_ne : c ≠ 0 := hreg.c_pos.ne'
  have hmp_ne : mTau p ≠ 0 := (hτ.limit_pos p (by omega)).ne'
  have hmp1_ne : mTau (p - 1) ≠ 0 := (hτ.limit_pos (p - 1) (by omega)).ne'
  have hHp_ne : normMomentSum (absMoment ξ P) (n : ℕ) p ≠ 0 :=
    (normMomentSum_pos hξ n.pos p).ne'
  have hHp1_ne : normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) ≠ 0 :=
    (normMomentSum_pos hξ n.pos (p - 1)).ne'
  have hdom1_pos := dominant_singleton_pos hξ hreg.c_pos hτ k (p := p - 1) (by omega) n
  have hscale_pos : 0 < (1 : ℝ) / ((n : ℕ) : ℝ) ^ k n := by positivity
  have htr1_pos :
      0 < ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ (p - 1)).trace).re :=
    pos_of_mul_pos_right ((div_pos_iff_of_pos_right hdom1_pos).mp hQpos) hscale_pos.le
  have htr1_ne := htr1_pos.ne'
  have hpow_n : ((n : ℕ) : ℝ) ^ p = ((n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hpow_rat : (normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) / ((n : ℕ) : ℝ) ^ (p - 1)) ^ k n /
      (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n =
      (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) /
        normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n := by
    rw [← div_pow, hpow_n]
    congr 1; field_simp [hn_ne, hHp_ne, hHp1_ne]
  dsimp only
  rw [← hpow_rat]
  have hn_k_ne : ((n : ℕ) : ℝ) ^ k n ≠ 0 := pow_ne_zero _ hn_ne
  field_simp [hn_ne, hn_k_ne, hc_ne, hmp_ne, hmp1_ne, hHp_ne, hHp1_ne, htr1_ne]

/-- Simultaneous almost sure eventual lower bound across all fixed integers $p \ge 3$ and thresholds
$L < m_p^{(\tau)} / m_{p - 1}^{(\tau)}$ on $\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) /
(H_n(p) / (n\, H_n(p - 1)))^{k(n)}$ when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_ratio_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p → ∀ L < mTau p / mTau (p - 1), ∀ᶠ n : ℕ+ in Filter.atTop,
      L ≤ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (normMomentSum (absMoment ξ P) (n : ℕ) p /
          (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant
    hξ hmix hreg hτ hy hm4 hkn,
    ae_forall_tendsto_re_trace_ratio_mul_pow hξ hmix hreg hτ hy hm4 hkn] with ω hdom hrat p hp L hL
  have hQp1 := hdom (p - 1) (by omega)
  refine (((hrat p hp).eventually (Ioi_mem_nhds hL)).and
    (hQp1.eventually (Ioi_mem_nhds zero_lt_one))).mono fun n ⟨hgt, hQpos⟩ ↦ hgt.le.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hHp_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) p := normMomentSum_pos hξ n.pos p
  have hHp1_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) :=
    normMomentSum_pos hξ n.pos (p - 1)
  have hdom1_pos := dominant_singleton_pos hξ hreg.c_pos hτ k (p := p - 1) (by omega) n
  have hscale_pos : 0 < (1 : ℝ) / ((n : ℕ) : ℝ) ^ k n := by positivity
  have htr1_pos :
      0 < ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ (p - 1)).trace).re :=
    pos_of_mul_pos_right ((div_pos_iff_of_pos_right hdom1_pos).mp hQpos) hscale_pos.le
  have hpsd_bound :
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re /
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ (p - 1)).trace).re ≤
      tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
      div_re_trace_normalizedTensorSampleCov_pow_le_tensorMaxEigenvalue n
        (fun j _ ↦ hτ.nonneg j) (fun α l b ↦ y n α l b ω) htr1_pos
  have hpow_inv_nn : 0 ≤ (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) /
      normMomentSum (absMoment ξ P) (n : ℕ) p) ^ k n := by positivity
  refine (mul_le_mul_of_nonneg_right hpsd_bound hpow_inv_nn).trans_eq ?_
  conv_rhs => rw [div_eq_mul_inv, ← inv_pow, inv_div]

/-- Simultaneous almost sure extended-real limit inferior bound across all fixed integers $p \ge 3$:
$\liminf_{n \to \infty} \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) /
(H_n(p) / (n\, H_n(p - 1)))^{k(n)} \ge m_p^{(\tau)} / m_{p - 1}^{(\tau)}$ when $m_4 > 1$ and
$k(n) / n \to \infty$. -/
theorem ae_forall_le_liminf_tensorMaxEigenvalue_div_ratio_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p → ((mTau p / mTau (p - 1) : ℝ) : EReal) ≤ Filter.liminf
      (fun n : ℕ+ ↦ ((tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (normMomentSum (absMoment ξ P) (n : ℕ) p /
          (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n : ℝ) : EReal))
      Filter.atTop := by
  filter_upwards [ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_ratio_pow
    hξ hmix hreg hτ hy hm4 hkn] with ω hω p hp
  exact ereal_le_liminf_of_forall_lt_eventually_le (hω p hp)

/-- Simultaneous almost sure eventual lower bound across all fixed integers $p \ge 3$ and thresholds
$L < (p - 1)(m_4 - 1)$ on $(n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)})$ when
$m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p → ∀ L < ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1),
      ∀ᶠ n : ℕ+ in Filter.atTop,
        L ≤ ((n : ℕ) : ℝ) / (k n : ℝ) *
          Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) := by
  have hnk0 : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) / (k n : ℝ)) Filter.atTop (nhds 0) :=
    hkn.inv_tendsto_atTop.congr fun _ ↦ inv_div _ _
  filter_upwards [ae_forall_lt_eventually_le_tensorMaxEigenvalue_div_ratio_pow
    hξ hmix hreg hτ hy hm4 hkn] with ω hω p hp L hL
  let L₀ : ℝ := mTau p / (2 * mTau (p - 1))
  have hmp : 0 < mTau p := hτ.limit_pos p (by omega)
  have hmp1 : 0 < mTau (p - 1) := hτ.limit_pos (p - 1) (by omega)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  have hL₀_lt : L₀ < mTau p / mTau (p - 1) := by
    dsimp only [L₀]
    rw [div_lt_div_iff₀ (by positivity) hmp1]
    nlinarith
  obtain ⟨C, _, hC⟩ := exists_abs_log_normMomentSum_ratio_sub_le hξ (p := p) (by omega)
  have hn_log : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) *
      Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
        (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))))
      Filter.atTop (nhds (((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_pnat_atTop)
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hmul := mul_le_mul_of_nonneg_left (hC (n : ℕ) n.pos) hn_pos.le
    have hlhs : ((n : ℕ) : ℝ) *
        |Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
            (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) -
          ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) / (n : ℕ)| =
        ‖((n : ℕ) : ℝ) *
          Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
            (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) -
          ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1)‖ := by
      have hmul_sub : ((n : ℕ) : ℝ) * Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
            (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) -
          ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) =
          ((n : ℕ) : ℝ) * (Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
            (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) -
          ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) / (n : ℕ)) := by
        field_simp [hn_pos.ne']
      rw [Real.norm_eq_abs, hmul_sub, abs_mul, abs_of_pos hn_pos]
    have hrhs : ((n : ℕ) : ℝ) * (C / ((n : ℕ) : ℝ) ^ 2) = C / (n : ℕ) := by
      rw [sq]; field_simp [hn_pos.ne']
    linarith
  have hlower_lim : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) *
      Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
        (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) +
      (((n : ℕ) : ℝ) / (k n : ℝ)) * Real.log L₀)
      Filter.atTop (nhds (((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1))) := by
    simpa only [add_zero, zero_mul] using hn_log.add (hnk0.mul_const (Real.log L₀))
  refine ((hω p hp L₀ hL₀_lt).and ((hreg.tendsto_k.eventually (Filter.eventually_ge_atTop 1)).and
    (hlower_lim.eventually (Ioi_mem_nhds hL)))).mono fun n ⟨hle, hk1, hgt⟩ ↦ hgt.le.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk1
  have hHp_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) p := normMomentSum_pos hξ n.pos p
  have hHp1_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) :=
    normMomentSum_pos hξ n.pos (p - 1)
  have hR_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) p /
      (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1)) := by positivity
  have hRpow_pos : 0 < (normMomentSum (absMoment ξ P) (n : ℕ) p /
      (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n :=
    pow_pos hR_pos (k n)
  have hprod_le := (le_div_iff₀ hRpow_pos).mp hle
  have hlog_le := Real.log_le_log (mul_pos hL₀_pos hRpow_pos) hprod_le
  rw [Real.log_mul hL₀_pos.ne' hRpow_pos.ne', Real.log_pow] at hlog_le
  have hmul_nk := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hn_pos.le hk_pos.le)
  refine le_trans ?_ hmul_nk
  field_simp [hk_pos.ne']; ring_nf; rfl

/-- Simultaneous almost sure extended-real limit inferior bound across all fixed integers $p \ge 3$:
$\liminf_{n \to \infty} (n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \ge
(p - 1)(m_4 - 1)$ when $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_forall_le_liminf_div_mul_log_tensorMaxEigenvalue
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p →
      ((((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
        ((((n : ℕ) : ℝ) / (k n : ℝ) *
          Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) : ℝ) : EReal))
        Filter.atTop := by
  filter_upwards [ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue
    hξ hmix hreg hτ hy hm4 hkn] with ω hω p hp
  exact ereal_le_liminf_of_forall_lt_eventually_le (hω p hp)

/-- Almost sure divergence $(n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \to +\infty$
in the non-constant-modulus superlinear fold regime $m_4 > 1$ and $k(n) / n \to \infty$. -/
theorem ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) / (k n : ℝ) *
      Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)))
      Filter.atTop Filter.atTop := by
  have hm4_sub : 0 < absMoment ξ P 4 - 1 := sub_pos.mpr hm4
  filter_upwards [ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue
    hξ hmix hreg hτ hy hm4 hkn] with ω hω
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  let q : ℕ := Nat.ceil (B / (absMoment ξ P 4 - 1))
  let p : ℕ := max 3 (q + 2)
  have hp3 : 3 ≤ p := le_max_left 3 (q + 2)
  have hqp : q + 1 ≤ p - 1 := by omega
  have hB_lt : B < ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) := by
    have hq_lt : B / (absMoment ξ P 4 - 1) < ((p - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self q) hqp)
    exact (div_lt_iff₀ hm4_sub).mp hq_lt
  exact hω p hp3 B hB_lt

private lemma tendsto_div_pow_atTop_of_tendsto_div_mul_log_atTop
    {lam R : ℕ+ → ℝ} {k : ℕ+ → ℕ} {A : ℝ} (hR_pos : ∀ n : ℕ+, 0 < R n)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop)
    (hR_le : ∀ᶠ n : ℕ+ in Filter.atTop, ((n : ℕ) : ℝ) * Real.log (R n) ≤ A)
    (hlam_pos : ∀ᶠ n : ℕ+ in Filter.atTop, 0 < lam n)
    (hlog : Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) / (k n : ℝ) * Real.log (lam n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ+ ↦ lam n / R n ^ k n) Filter.atTop Filter.atTop := by
  have hexp : Filter.Tendsto (fun n : ℕ+ ↦ Real.exp ((k n : ℝ) / (n : ℕ))) Filter.atTop
      Filter.atTop := Real.tendsto_exp_atTop.comp hkn
  have hev_k : ∀ᶠ n : ℕ+ in Filter.atTop, (1 : ℝ) ≤ (k n : ℝ) / (n : ℕ) :=
    hkn.eventually (Filter.eventually_ge_atTop 1)
  have hev_log : ∀ᶠ n : ℕ+ in Filter.atTop,
      A + 1 ≤ ((n : ℕ) : ℝ) / (k n : ℝ) * Real.log (lam n) :=
    hlog.eventually (Filter.eventually_ge_atTop (A + 1))
  refine Filter.tendsto_atTop_mono' _ ((hev_k.and (hR_le.and (hlam_pos.and hev_log))).mono
    fun n ⟨hk1, hR, hpos, hlg⟩ ↦ ?_) hexp
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by
    have := (le_div_iff₀ hn_pos).mp hk1
    linarith
  have hpow_pos : 0 < R n ^ k n := pow_pos (hR_pos n) (k n)
  have hdiv_pos : 0 < lam n / R n ^ k n := div_pos hpos hpow_pos
  dsimp only
  rw [← Real.exp_log hdiv_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div hpos.ne' hpow_pos.ne', Real.log_pow]
  have hkn_nn : 0 ≤ (k n : ℝ) / (n : ℕ) := div_nonneg hk_pos.le hn_pos.le
  have h1 : ((k n : ℝ) / (n : ℕ)) * (A + 1) ≤ Real.log (lam n) := by
    have hm := mul_le_mul_of_nonneg_left hlg hkn_nn
    have hsimp : ((k n : ℝ) / (n : ℕ)) * (((n : ℕ) : ℝ) / (k n : ℝ) * Real.log (lam n)) =
        Real.log (lam n) := by field_simp [hn_pos.ne', hk_pos.ne']
    linarith
  have h2 : (k n : ℝ) * Real.log (R n) ≤ ((k n : ℝ) / (n : ℕ)) * A := by
    have hm := mul_le_mul_of_nonneg_left hR hkn_nn
    have hsimp : ((k n : ℝ) / (n : ℕ)) * (((n : ℕ) : ℝ) * Real.log (R n)) =
        (k n : ℝ) * Real.log (R n) := by field_simp [hn_pos.ne']
    linarith
  linarith

/-- Real-valued (`ℝ`) divergence companion to the quadratic top-eigenvalue bound: in the
superlinear regime $m_4 > 1$ and $k(n) / n \to \infty$,
$\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) / (1 + (m_4 - 1) / n)^{k(n)} \to +\infty$ almost
surely. -/
theorem ae_tendsto_tensorMaxEigenvalue_div_one_add_pow_atTop
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦
      tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n) Filter.atTop Filter.atTop := by
  have hm4_sub : 0 < absMoment ξ P 4 - 1 := sub_pos.mpr hm4
  have hR_le : ∀ᶠ n : ℕ+ in Filter.atTop,
      ((n : ℕ) : ℝ) * Real.log (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ≤ absMoment ξ P 4 - 1 :=
    Filter.Eventually.of_forall fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
      have h1_pos : 0 < 1 + (absMoment ξ P 4 - 1) / (n : ℕ) := by positivity
      have hle : Real.log (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ≤ (absMoment ξ P 4 - 1) / (n : ℕ) :=
        by linarith [Real.log_le_sub_one_of_pos h1_pos]
      calc
        ((n : ℕ) : ℝ) * Real.log (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ≤
            ((n : ℕ) : ℝ) * ((absMoment ξ P 4 - 1) / (n : ℕ)) :=
          mul_le_mul_of_nonneg_left hle hn_pos.le
        _ = absMoment ξ P 4 - 1 := mul_div_cancel₀ _ hn_pos.ne'
  filter_upwards [ae_eventually_one_lt_tensorMaxEigenvalue hξ hmix hreg hτ hy hm4 hkn,
    ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop hξ hmix hreg hτ hy hm4 hkn] with ω h1 hlog
  exact tendsto_div_pow_atTop_of_tendsto_div_mul_log_atTop
    (fun n ↦ by have : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos; positivity)
    hkn hR_le (h1.mono fun _ h ↦ zero_lt_one.trans h) hlog

/-- Real-valued (`ℝ`) eventual lower-bound companion to the quadratic top-eigenvalue bound:
almost surely, $m_2^{(\tau)} / m_1^{(\tau)} \le \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) /
(1 + (m_4 - 1) / n)^{k(n)}$ for all sufficiently large $n$. -/
theorem ae_eventually_le_tensorMaxEigenvalue_div_one_add_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ+ in Filter.atTop,
      mTau 2 / mTau 1 ≤ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n :=
  (ae_tendsto_tensorMaxEigenvalue_div_one_add_pow_atTop hξ hmix hreg hτ hy hm4 hkn).mono
    fun _ hω ↦ hω.eventually (Filter.eventually_ge_atTop (mTau 2 / mTau 1))

/-- Real-valued (`ℝ`) eventual lower-bound companion to the quadratic logarithmic remark: almost
surely, $m_4 - 1 \le (n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)})$ for all
sufficiently large $n$, with $m_4 - 1 > 0$. -/
theorem ae_eventually_le_div_mul_log_tensorMaxEigenvalue_quad
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    (∀ᵐ ω ∂P, ∀ᶠ n : ℕ+ in Filter.atTop,
      absMoment ξ P 4 - 1 ≤ ((n : ℕ) : ℝ) / (k n : ℝ) *
        Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω))) ∧
      0 < absMoment ξ P 4 - 1 :=
  ⟨(ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop hξ hmix hreg hτ hy hm4 hkn).mono
    fun _ hω ↦ hω.eventually (Filter.eventually_ge_atTop (absMoment ξ P 4 - 1)), sub_pos.mpr hm4⟩

/-- Simultaneous real-valued (`ℝ`) divergence companion to the higher-order trace-ratio lower
bound: almost surely, for every fixed integer $p \ge 3$,
$\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) / (H_n(p) / (n\, H_n(p - 1)))^{k(n)} \to +\infty$. -/
theorem ae_forall_tendsto_tensorMaxEigenvalue_div_ratio_pow_atTop
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (normMomentSum (absMoment ξ P) (n : ℕ) p /
          (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n)
      Filter.atTop Filter.atTop := by
  filter_upwards [ae_eventually_one_lt_tensorMaxEigenvalue hξ hmix hreg hτ hy hm4 hkn,
    ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop hξ hmix hreg hτ hy hm4 hkn] with ω h1 hlog p hp
  obtain ⟨C, _, hC⟩ := exists_abs_log_normMomentSum_ratio_sub_le hξ (p := p) (by omega)
  have hCdiv : Filter.Tendsto (fun n : ℕ+ ↦ C / ((n : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_pnat_atTop
  have hR_le : ∀ᶠ n : ℕ+ in Filter.atTop, ((n : ℕ) : ℝ) *
      Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
        (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ≤
      ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) + 1 := by
    refine (hCdiv.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hCn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hle := (abs_sub_le_iff.mp (hC (n : ℕ) n.pos)).1
    have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
    have h1eq : ((n : ℕ) : ℝ) * (Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
          (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) -
        ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) / (n : ℕ)) =
        ((n : ℕ) : ℝ) * Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p /
          (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) -
        ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) := by field_simp [hn_pos.ne']
    have h2eq : ((n : ℕ) : ℝ) * (C / ((n : ℕ) : ℝ) ^ 2) = C / (n : ℕ) := by
      rw [sq]; field_simp [hn_pos.ne']
    linarith
  refine tendsto_div_pow_atTop_of_tendsto_div_mul_log_atTop (fun n ↦ ?_) hkn hR_le
    (h1.mono fun _ h ↦ zero_lt_one.trans h) hlog
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hHp_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) p := normMomentSum_pos hξ n.pos p
  have hHp1_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) (p - 1) :=
    normMomentSum_pos hξ n.pos (p - 1)
  positivity

/-- Simultaneous real-valued (`ℝ`) eventual lower-bound companion to the higher-order trace-ratio
bound: almost surely, for every fixed integer $p \ge 3$, eventually
$m_p^{(\tau)} / m_{p - 1}^{(\tau)} \le \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) /
(H_n(p) / (n\, H_n(p - 1)))^{k(n)}$. -/
theorem ae_forall_eventually_le_tensorMaxEigenvalue_div_ratio_pow
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : 1 < absMoment ξ P 4)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 3 ≤ p → ∀ᶠ n : ℕ+ in Filter.atTop,
      mTau p / mTau (p - 1) ≤ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
        (normMomentSum (absMoment ξ P) (n : ℕ) p /
          (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n :=
  (ae_forall_tendsto_tensorMaxEigenvalue_div_ratio_pow_atTop
    hξ hmix hreg hτ hy hm4 hkn).mono fun _ hω p hp ↦
    (hω p hp).eventually (Filter.eventually_ge_atTop (mTau p / mTau (p - 1)))

end HigherOrderTopEigenvalueDivergence

/-! ### Concrete Intended-Domain Specialization -/

section ConcreteIntendedDomain

/-- End-to-end witness on a concrete non-degenerate complex probability space in the quadratic fold
regime ($k(n) / n^2 \to 1$, $m_4 = \int \|\xi\|^4 \, dP > 1$, injective weights
`decreasingWeightSeq`, and non-zero imaginary entry part): every normalized moment of order
$p \ge 2$ exhibits exponential growth rate $\binom{p}{2}(m_4 - 1)$ and super-polynomial blow-up in
expectation and almost surely, while $\lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) > 1$ eventually
and $(n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \to +\infty$ almost surely. -/
theorem exists_concrete_superlinear_moment_and_top_eigenvalue_blowup (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ (∃ ω : Ω, (ξ ω).im ≠ 0) ∧
      1 < (∫ ω, ‖ξ ω‖ ^ 4 ∂P) ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / ((n : ℕ) : ℝ) ^ (2 : ℝ)) Filter.atTop (nhds 1) ∧
      (∀ p : ℕ, 2 ≤ p →
        Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ ((2 : ℝ) - 1)) * Real.log
          (((1 / ((n : ℕ) : ℝ) ^ k n) *
              ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
            ((cNat : ℝ) * mTau p)))
          Filter.atTop (nhds ((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1))) ∧
        ∀ B : ℝ, Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
            ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P) /
          ((n : ℕ) : ℝ) ^ B) Filter.atTop Filter.atTop) ∧
      (∀ᵐ ω ∂P, (∀ p : ℕ, 2 ≤ p →
        Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ ((2 : ℝ) - 1)) * Real.log
          (((1 / ((n : ℕ) : ℝ) ^ k n) *
              ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
            ((cNat : ℝ) * mTau p)))
          Filter.atTop (nhds ((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1))) ∧
        ∀ B : ℝ, Filter.Tendsto (fun n : ℕ+ ↦ ((1 / ((n : ℕ) : ℝ) ^ k n) *
            ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) /
          ((n : ℕ) : ℝ) ^ B) Filter.atTop Filter.atTop) ∧
        (∀ᶠ n : ℕ+ in Filter.atTop,
          1 < tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) ∧
        Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) / (k n : ℝ) *
          Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)))
          Filter.atTop Filter.atTop) := by
  obtain ⟨Ω, hMeas, P, hProb, ξ, k, m, y, τ, mTau, hξ, hmix, him, hm4, hy, hτinj, hτ, _, hreg,
    hkn, hka⟩ := exists_jointModel_nonUnitModulus_superlinear cNat
  have hm4_int : 1 < ∫ ω, ‖ξ ω‖ ^ 4 ∂P := by rwa [absMoment_def] at hm4
  have ha : (1 : ℝ) < 2 := one_lt_two
  refine ⟨Ω, hMeas, P, hProb, ξ, k, m, y, τ, mTau, hξ, hmix, him, hm4_int, hy, hτinj, hτ, hreg,
    hka, fun p hp ↦ ⟨tendsto_rpow_inv_mul_log_integral_re_trace_normalizedTensorSampleCov_pow
      hξ hmix hreg hτ hy hm4 ha hka hp,
      tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_rpow_atTop
        hξ hmix hreg hτ hy hm4 ha hka hp⟩, ?_⟩
  filter_upwards [ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow
      hξ hmix hreg hτ hy hm4 ha hka,
    ae_eventually_one_lt_tensorMaxEigenvalue hξ hmix hreg hτ hy hm4 hkn,
    ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop hξ hmix hreg hτ hy hm4 hkn] with
    ω hpoly h1 hlog
  exact ⟨fun p hp ↦ ⟨(hpoly p hp).2.1, (hpoly p hp).2.2⟩, h1, hlog⟩

/-- Concrete non-degenerate intended-domain witness for the quadratic and higher-order top
eigenvalue bounds (using `decreasingWeightSeq` with `Function.Injective τ` and `eightPointEntry`
with $1 < \int \|\xi\|^4 \, dP$): simultaneously exhibits the `EReal` `Filter.liminf` bounds,
the real-valued `Filter.Tendsto ... Filter.atTop Filter.atTop` divergence of the normalized top
eigenvalue ratios, the quadratic logarithmic lower bound $\ge m_4 - 1 > 0$, and the almost sure
divergence $(n / k(n)) \log \lambda_{\max}(\widetilde{M}_{n,k(n),m(n)}) \to +\infty$. -/
theorem exists_concrete_cor_quadratic_and_higher_order_top (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ) (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ (∃ ω : Ω, (ξ ω).im ≠ 0) ∧
      1 < (∫ ω, ‖ξ ω‖ ^ 4 ∂P) ∧ (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop ∧
      (∀ᵐ ω ∂P,
        ((mTau 2 / mTau 1 : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
          ((tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
            (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n : ℝ) : EReal)) Filter.atTop ∧
        Filter.Tendsto (fun n : ℕ+ ↦ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
          (1 + (absMoment ξ P 4 - 1) / (n : ℕ)) ^ k n) Filter.atTop Filter.atTop ∧
        ((absMoment ξ P 4 - 1 : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
          ((((n : ℕ) : ℝ) / (k n : ℝ) *
            Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)) : ℝ) : EReal))
          Filter.atTop ∧
        (∀ p : ℕ, 3 ≤ p →
          ((mTau p / mTau (p - 1) : ℝ) : EReal) ≤ Filter.liminf (fun n : ℕ+ ↦
            ((tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
              (normMomentSum (absMoment ξ P) (n : ℕ) p /
                (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n : ℝ) :
              EReal)) Filter.atTop ∧
          Filter.Tendsto (fun n : ℕ+ ↦ tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω) /
            (normMomentSum (absMoment ξ P) (n : ℕ) p /
              (((n : ℕ) : ℝ) * normMomentSum (absMoment ξ P) (n : ℕ) (p - 1))) ^ k n)
            Filter.atTop Filter.atTop) ∧
        Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) / (k n : ℝ) *
          Real.log (tensorMaxEigenvalue n τ (fun α l j ↦ y n α l j ω)))
          Filter.atTop Filter.atTop) := by
  obtain ⟨Ω, hMeas, P, hProb, ξ, k, m, y, τ, mTau, hξ, hmix, him, hm4, hy, hτinj, hτ, _, hreg,
    hkn, _⟩ := exists_jointModel_nonUnitModulus_superlinear cNat
  have hm4_int : 1 < ∫ ω, ‖ξ ω‖ ^ 4 ∂P := by rwa [absMoment_def] at hm4
  refine ⟨Ω, hMeas, P, hProb, ξ, k, m, y, τ, mTau, hξ, hmix, him, hm4_int, hy, hτinj, hτ, hreg,
    hkn, ?_⟩
  filter_upwards [ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow hξ hmix hreg hτ hy hm4 hkn,
    ae_tendsto_tensorMaxEigenvalue_div_one_add_pow_atTop hξ hmix hreg hτ hy hm4 hkn,
    ae_le_liminf_div_mul_log_tensorMaxEigenvalue hξ hmix hreg hτ hy hm4 hkn,
    ae_forall_le_liminf_tensorMaxEigenvalue_div_ratio_pow hξ hmix hreg hτ hy hm4 hkn,
    ae_forall_tendsto_tensorMaxEigenvalue_div_ratio_pow_atTop hξ hmix hreg hτ hy hm4 hkn,
    ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop hξ hmix hreg hτ hy hm4 hkn] with
    ω hquad_lim hquad_top hlog_lim hho_lim hho_top hlog_top
  exact ⟨hquad_lim, hquad_top, hlog_lim, fun p hp ↦ ⟨hho_lim p hp, hho_top p hp⟩, hlog_top⟩

end ConcreteIntendedDomain

end Papers.arxiv_2610_33687

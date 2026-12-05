module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.LittlewoodPaley
public import Papers.arxiv_2606_06916.WienerSpace
public import Papers.arxiv_2606_06916.IntermittentSlab
public import Papers.arxiv_2606_06916.Increment

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Absolute Fourier Summability Closure (Section 5.5, Item 5)

Formalizes Section 5.5 (`\label{subsec:i5}`, `gkdv.tex`, L2431–3352) of `arXiv:2606.06916`:
`afSum` ($AF$), `zfSum` ($ZF$), Taylor binomial expansion of `amplitudeFun` and `stageIncrement`,
`pureErrorCoeff` ($K_{q+1} \le 1$), Lemma `lem:horrible1` (`afSum_stageIncrement_k_le`,
`afSum_stageIncrement_le`), Lemma `lem:horrible2` (`zfSum_stageIncrement_le`), mixed product
estimates (`\eqref{eq:mixed-prod-bound}`), and Item 5 closure (`exists_A0_and_N_item5_step`,
`exists_A_and_N_item5_step`).

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`): `\eqref{eq:abs_sum_expansion}`
  (L2434–2441), $AF$/$ZF$ (L2446–2452), binomial expansion (L2458–2472), `\label{lem:horrible1}`
  (L2476–2837), `\label{lem:horrible2}` (L2838–3092), `\eqref{eq:E-coeff-pure-w}`–`bound`
  (L3094–3116), `\eqref{eq:mixed-prod-bound}` (L3117–3272), Item 5 closure (L3273–3352).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2606_06916

/-! ### 1. Auxiliary Product Sums (`AF`, `ZF`) and Finite-Support Helpers -/

/-- Auxiliary nonzero-sum $j$-fold product quantity $AF(f, j)$ (`gkdv.tex`, L2447). -/
def afSum (s : ℝ) (j : ℕ) (f : TimeCoeff) : ℝ :=
  ∑' ξ : Fin j → ℤ,
    if (∑ i, ξ i) = 0 then (0 : ℝ) else ‖∏ i, f (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)
/-- Auxiliary zero-sum $j$-fold product quantity $ZF(f, j)$ (`gkdv.tex`, L2451). -/
def zfSum (j : ℕ) (f : TimeCoeff) : ℝ :=
  ∑' ξ : Fin j → ℤ, if (∑ i, ξ i) = 0 then ‖∏ i, f (ξ i)‖ else (0 : ℝ)
theorem afSum_def (s : ℝ) (j : ℕ) (f : TimeCoeff) : afSum s j f =
    ∑' ξ : Fin j → ℤ,
      if (∑ i, ξ i) = 0 then (0 : ℝ) else ‖∏ i, f (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) := by
  rfl
theorem zfSum_def (j : ℕ) (f : TimeCoeff) :
    zfSum j f = ∑' ξ : Fin j → ℤ, if (∑ i, ξ i) = 0 then ‖∏ i, f (ξ i)‖ else (0 : ℝ) := by rfl
theorem afSum_eq_absSummableProductSum (s : ℝ) (k : ℕ) (f : TimeCoeff) :
    afSum s k f = absSummableProductSum k (-s) (fun _ ↦ f) := by
  rw [afSum_def, absSummableProductSum_def]
theorem afSum_nonneg (s : ℝ) (j : ℕ) (f : TimeCoeff) : 0 ≤ afSum s j f :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity
theorem zfSum_nonneg (j : ℕ) (f : TimeCoeff) : 0 ≤ zfSum j f :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity
private theorem continuous_eval_slice' (u : SmoothSpacetimeFun) (t : ℝ) : Continuous (u.eval t) :=
  by rw [← u.slice_eval]; exact (u.slice t).continuous_eval

/-- Additivity of `toTimeCoeff` under `SmoothSpacetimeFun.add`. -/
theorem SmoothSpacetimeFun.toTimeCoeff_add_eq (u v : SmoothSpacetimeFun) (ξ : ℤ) :
    (u.add v).toTimeCoeff ξ = u.toTimeCoeff ξ + v.toTimeCoeff ξ := by
  ext t; simp only [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.add_apply]
  rw [show (u.add v).eval t.1 = fun x ↦ u.eval t.1 x + v.eval t.1 x from funext (u.add_eval v t.1)]
  exact realFourierCoeff_add
    ((continuous_eval_slice' u t.1).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_eval_slice' v t.1).integrable_of_hasCompactSupport (.of_compactSpace _)) ξ

/-- Pointwise $C^0([0, 1] \times \mathbb{T})$ bound by the $\mathbb{A}^0_{x,t}$ Wiener norm. -/
theorem SmoothSpacetimeFun.abs_eval_le_wienerSTNorm_zero (E : SmoothSpacetimeFun)
    (t : TimeIcc) (x : UnitCircle) : |E.eval t.1 x| ≤ wienerSTNorm 0 E.toTimeCoeff := by
  have hmem0 : Summable fun ξ : ℤ ↦ ‖E.toTimeCoeff ξ‖ := by
    simpa using (memWienerST_def 0 E.toTimeCoeff).1 (E.memWienerST 0)
  have hsum_t : Summable fun ξ : ℤ ↦ ‖E.toTimeCoeff ξ t‖ := Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun ξ ↦ ContinuousMap.norm_coe_le_norm _ t) hmem0
  let G : C(UnitCircle, ℂ) :=
    ⟨fun y ↦ (E.eval t.1 y : ℂ), Complex.continuous_ofReal.comp (continuous_eval_slice' E t.1)⟩
  have hGc : fourierCoeff G = fun ξ ↦ E.toTimeCoeff ξ t :=
    funext fun ξ ↦ by rw [SmoothSpacetimeFun.toTimeCoeff_apply, realFourierCoeff_apply]; rfl
  have hpt : (E.eval t.1 x : ℂ) = ∑' ξ : ℤ, E.toTimeCoeff ξ t * fourier ξ x := by
    have h := (has_pointwise_sum_fourier_series_of_summable (hGc ▸ hsum_t.of_norm) x).tsum_eq
    rw [hGc] at h; simpa [G, smul_eq_mul] using h.symm
  calc |E.eval t.1 x| = ‖∑' ξ : ℤ, E.toTimeCoeff ξ t * fourier ξ x‖ := by rw [← hpt]; simp
    _ ≤ ∑' ξ : ℤ, ‖E.toTimeCoeff ξ t * fourier ξ x‖ :=
        norm_tsum_le_tsum_norm (hsum_t.congr fun _ ↦ by simp [fourier_apply])
    _ = ∑' ξ : ℤ, ‖E.toTimeCoeff ξ t‖ := tsum_congr fun _ ↦ by simp [fourier_apply]
    _ ≤ wienerSTNorm 0 E.toTimeCoeff := by
        simpa [wienerSTNorm_def] using
          hsum_t.tsum_le_tsum (fun _ ↦ ContinuousMap.norm_coe_le_norm _ t) hmem0
private theorem prod_eq_zero_of_notMem_pi {α β : Type*} [CommMonoidWithZero β] {k : ℕ}
    {S : Finset α} {f : α → β} (hf : ∀ a ∉ S, f a = 0) {ξ : Fin k → α}
    (hξ : ξ ∉ Fintype.piFinset fun _ : Fin k ↦ S) : ∏ i : Fin k, f (ξ i) = 0 := by
  rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hf _ hi₀)

/-- Any `TimeCoeff` vanishing outside a finite frequency box gives an `IsAbsSummableProduct`. -/
theorem isAbsSummableProduct_of_finite_support {k : ℕ} {s : ℝ} {f : TimeCoeff} {S : Finset ℤ}
    (hS : ∀ ξ ∉ S, f ξ = 0) : IsAbsSummableProduct k s (fun _ ↦ f) := by
  rw [isAbsSummableProduct_def]; exact summable_of_ne_finset_zero
    (s := Fintype.piFinset fun _ : Fin k ↦ S) fun _ hξ ↦ by simp [prod_eq_zero_of_notMem_pi hS hξ]
private theorem exists_freqBox_of_bound {u : SmoothSpacetimeFun}
    (hu : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0) :
    ∃ S : Finset ℤ, ∀ ξ ∉ S, u.toTimeCoeff ξ = 0 := by
  obtain ⟨R, hR⟩ := hu; refine ⟨Finset.Icc (-⌈max R 0⌉) ⌈max R 0⌉, fun ξ hξ ↦ ?_⟩
  ext t; simp only [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.zero_apply]
  apply hR t.1 ξ; simp only [Finset.mem_Icc, not_and_or, not_le] at hξ
  have hint : (⌈max R 0⌉ : ℤ) < |ξ| := hξ.elim (fun h ↦ lt_of_lt_of_le (by omega) (neg_le_abs ξ))
    (fun h ↦ lt_of_lt_of_le h (le_abs_self ξ))
  exact ((le_max_left R 0).trans (Int.le_ceil _)).trans_lt
    (by rw [← Int.cast_abs]; exact_mod_cast hint)
private theorem fin_prod_tsum_nonneg_indexed {α : Type*} {m : ℕ} {g : Fin m → α → ℝ}
    (hg0 : ∀ i a, 0 ≤ g i a) (hg : ∀ i, Summable (g i)) :
    Summable (fun v : Fin m → α ↦ ∏ i : Fin m, g i (v i)) ∧
      ∑' v : Fin m → α, ∏ i : Fin m, g i (v i) = ∏ i : Fin m, ∑' a : α, g i a := by
  induction m with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ m ih =>
    rcases ih (g := fun i ↦ g i.succ) (fun i ↦ hg0 i.succ) (fun i ↦ hg i.succ) with ⟨hs_m, ht_m⟩
    let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      ⟨fun p ↦ Fin.cons p.1 p.2, fun v ↦ (v 0, fun i ↦ v i.succ), fun ⟨_, _⟩ ↦ by ext <;> simp,
       fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp⟩
    have hmul := (hg 0).mul_of_nonneg hs_m (hg0 0) fun _ ↦ Finset.prod_nonneg fun i _ ↦ hg0 i.succ _
    have heq : ∀ p, ∏ i : Fin (m + 1), g i (e p i) = g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i) :=
      fun _ ↦ by rw [Fin.prod_univ_succ]; simp [e]
    refine ⟨e.summable_iff.1 (hmul.congr fun p ↦ (heq p).symm), ?_⟩
    rw [← e.tsum_eq, tsum_congr heq, hmul.tsum_prod' fun a ↦ hs_m.mul_left (g 0 a)]
    simp_rw [tsum_mul_left]; rw [tsum_mul_right, ht_m, Fin.prod_univ_succ]
private theorem fin_prod_tsum_nonneg {α : Type*} {m : ℕ} {g : α → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g) :
    Summable (fun v : Fin m → α ↦ ∏ i : Fin m, g (v i)) ∧
      ∑' v : Fin m → α, ∏ i : Fin m, g (v i) = (∑' a : α, g a) ^ m := by
  simpa using fin_prod_tsum_nonneg_indexed (m := m) (g := fun _ ↦ g) (fun _ ↦ hg0) (fun _ ↦ hg)

/-! ### 2. Binomial Taylor Expansion of `amplitudeFun` and `stageIncrement` -/

/-- For `0 ≤ r ≤ 1`, every generalized binomial coefficient satisfies `|Ring.choose r n| ≤ 1`. -/
theorem abs_ringChoose_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    |Ring.choose r n| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : Ring.choose r (n + 1) = Ring.choose r n * ((r - (n : ℝ)) / ((n : ℝ) + 1)) := by
      simp only [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul,
        pow_one, pow_zero, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n), hn1]
    rw [hsucc, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact (mul_le_mul ih (div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity))
      (by positivity) zero_le_one).trans_eq (mul_one 1)

/-- Pointwise Taylor binomial expansion of `amplitudeFun` on `[0, 1] × 𝕋` (`gkdv.tex`, L2460). -/
theorem amplitudeFun_eval_hasSum (k : ℕ) {σ A : ℝ} (hσ : σ ^ 2 = 1)
    {E : SmoothSpacetimeFun} (hA : ∀ t x, 0 < A - σ * E.liftFun t x)
    (hA_lt : wienerSTNorm 0 E.toTimeCoeff < A) (t : TimeIcc) (x : UnitCircle) :
    HasSum (fun n : ℕ ↦ Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) *
        (-σ) ^ n * (E.eval t.1 x) ^ n) ((amplitudeFun k σ A E hA).eval t.1 x) := by
  have hA_pos : 0 < A := (wienerSTNorm_nonneg 0 E.toTimeCoeff).trans_lt hA_lt
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  let y : ℝ := -σ * E.eval t.1 x / A; have hy_lt : |y| < 1 := by
    rw [show |y| = |E.eval t.1 x| / A by dsimp only [y]; rw [abs_div, abs_mul, abs_neg, hσ_abs,
      one_mul, abs_of_pos hA_pos], div_lt_one hA_pos]
    exact (E.abs_eval_le_wienerSTNorm_zero t x).trans_lt hA_lt
  have hser := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 : ℝ) / (k : ℝ))).hasSum (by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hy_lt)
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hser
  have hmul := hser.mul_left (A ^ ((1 : ℝ) / (k : ℝ)))
  rw [show A ^ ((1 : ℝ) / (k : ℝ)) * (1 + y) ^ ((1 : ℝ) / (k : ℝ)) =
      (amplitudeFun k σ A E hA).eval t.1 x by
    rw [← Real.mul_rpow hA_pos.le (by linarith [(abs_lt.1 hy_lt).1])]
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothSpacetimeFun.eval_coe, amplitudeFun_liftFun]; congr 1
      dsimp only [y]; rw [SmoothSpacetimeFun.eval_coe]; field_simp [hA_pos.ne']; ring] at hmul
  exact hmul.congr_fun fun n ↦ by
    dsimp only [y]; rw [div_pow, mul_pow, Real.rpow_sub hA_pos, Real.rpow_natCast]; ring

/-- Exact Fourier coefficient Taylor expansion of `amplitudeFun` (`gkdv.tex`, L2460). -/
theorem realFourierCoeff_amplitudeFun_hasSum {k : ℕ} (hk : 1 ≤ k) {σ A : ℝ} (hσ : σ ^ 2 = 1)
    {E : SmoothSpacetimeFun} (hA : ∀ t x, 0 < A - σ * E.liftFun t x)
    (hA_lt : wienerSTNorm 0 E.toTimeCoeff < A) (t : TimeIcc) (m : ℤ) :
    HasSum (fun n : ℕ ↦ ((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) *
        (-σ) ^ n : ℝ) : ℂ) * realFourierCoeff ((E.pow n).eval t.1) m)
      (realFourierCoeff ((amplitudeFun k σ A E hA).eval t.1) m) := by
  have hA_pos : 0 < A := (wienerSTNorm_nonneg 0 E.toTimeCoeff).trans_lt hA_lt
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hr1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  let c : ℕ → ℝ := fun n ↦
    Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-σ) ^ n
  let F : ℕ → UnitCircle → ℂ := fun n x ↦ fourier (-m) x • ((c n * (E.eval t.1 x) ^ n : ℝ) : ℂ)
  have hF_int : ∀ n : ℕ, Integrable (F n) circleMeasure := fun n ↦
    ((fourier (-m)).continuous.smul (Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_eval_slice' E t.1).pow n)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_dom : Summable fun n : ℕ ↦ ∫ x : UnitCircle, ‖F n x‖ ∂circleMeasure := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg (wienerSTNorm_nonneg 0 E.toTimeCoeff) hA_pos.le)
        ((div_lt_one hA_pos).2 hA_lt)).mul_left (A ^ ((1 : ℝ) / (k : ℝ))))
    refine (integral_mono (hF_int n).norm (integrable_const _) fun x ↦ ?_).trans_eq (by
      rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul])
    dsimp only [F, c]; rw [smul_eq_mul, norm_mul, show ‖fourier (-m) x‖ = 1 by simp [fourier_apply],
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
      hσ_abs, one_pow, mul_one, abs_of_pos (Real.rpow_pos_of_pos hA_pos _), abs_pow,
      Real.rpow_sub hA_pos, Real.rpow_natCast, div_pow]
    have := abs_ringChoose_le_one (by positivity) hr1 n
    have := pow_le_pow_left₀ (abs_nonneg _) (E.abs_eval_le_wienerSTNorm_zero t x) n
    exact (by gcongr : |Ring.choose ((1 : ℝ) / (k : ℝ)) n| * (A ^ ((1 : ℝ) / (k : ℝ)) / A ^ n) *
      |E.eval t.1 x| ^ n ≤ 1 * (A ^ ((1 : ℝ) / (k : ℝ)) / A ^ n) *
        wienerSTNorm 0 E.toTimeCoeff ^ n).trans_eq (by ring)
  rw [show realFourierCoeff ((amplitudeFun k σ A E hA).eval t.1) m =
      ∑' n : ℕ, ∫ x : UnitCircle, F n x ∂circleMeasure by
    rw [integral_tsum_of_summable_integral_norm hF_int hF_dom, realFourierCoeff_apply, fourierCoeff]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      (((amplitudeFun_eval_hasSum k hσ hA hA_lt t x).map Complex.ofRealCLM
        Complex.ofRealCLM.continuous).mul_left (fourier (-m) x : ℂ)).tsum_eq.symm)]
  refine (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_integral_le_integral_norm (F n)) hF_dom)).hasSum.congr_fun fun n ↦ ?_
  dsimp only [F, c]; rw [realFourierCoeff_apply, fourierCoeff, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [smul_eq_mul, SmoothSpacetimeFun.pow_eval]; ring)

/-- Exact Fourier coefficient expansion of `stageIncrement` via the binomial series of
`amplitudeFun` (`gkdv.tex`, L2468–2472). -/
theorem stageIncrement_coeff_hasSum {k : ℕ} (hk : 1 ≤ k) (q N : ℕ) {σ A : ℝ} (hσ : σ ^ 2 = 1)
    {E : SmoothSpacetimeFun} (hA : ∀ t x, 0 < A - σ * E.liftFun t x)
    (hA_lt : wienerSTNorm 0 E.toTimeCoeff < A) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : TimeIcc)
    (η : ℤ) : HasSum (fun n : ℕ ↦ ∑' ξ : ℤ,
      ((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-σ) ^ n : ℝ) : ℂ) *
      ((stageLam q N ^ ((1 - epsParam (q + 1)) * ((1 : ℝ) / (k : ℝ) - 1)) *
        slabProfileHat k (stageLam q N ^ (epsParam (q + 1) - 1) * (ξ : ℝ)) : ℝ) : ℂ) *
      ((lpCutoffMult (stageNu q N) ((stageMu q N : ℤ) * ξ) : ℂ) *
        (lpCutoffMult (stageMuSqrt q N : ℝ) (η - (stageMu q N : ℤ) * ξ) : ℂ)) *
      ((h t.1 : ℂ) * realFourierCoeff ((E.pow n).eval t.1) (η - (stageMu q N : ℤ) * ξ)))
    (realFourierCoeff ((stageIncrement k q N (amplitudeFun k σ A E hA) h hh).eval t.1) η) := by
  let ρ := intermittentSlab k (stageLam q N) (stageMu q N)
    (stageMu_le_stageLam q N) (one_le_stageMu q N)
  let c : ℕ → ℂ := fun n ↦
    ((Ring.choose ((1 : ℝ) / (k : ℝ)) n * A ^ ((1 : ℝ) / (k : ℝ) - (n : ℝ)) * (-σ) ^ n : ℝ) : ℂ)
  rw [stageIncrement_def, realFourierCoeff_buildIncrement]
  have htot : HasSum (fun n : ℕ ↦ ∑ m ∈ lpCutoffSupport (stageMuSqrt q N : ℝ),
        (h t.1 : ℂ) * ((lpCutoffMult (stageMuSqrt q N : ℝ) m : ℂ) *
          (c n * realFourierCoeff ((E.pow n).eval t.1) m) *
          ((lpCutoffMult (stageNu q N) (η - m) : ℂ) * realFourierCoeff ρ.eval (η - m))))
      ((h t.1 : ℂ) * ∑ m ∈ lpCutoffSupport (stageMuSqrt q N : ℝ),
        (lpCutoffMult (stageMuSqrt q N : ℝ) m : ℂ) *
          realFourierCoeff ((amplitudeFun k σ A E hA).eval t.1) m *
          ((lpCutoffMult (stageNu q N) (η - m) : ℂ) * realFourierCoeff ρ.eval (η - m))) := by
    rw [Finset.mul_sum]; exact hasSum_sum fun m _ ↦ by
      simpa [mul_assoc, c] using
        (((realFourierCoeff_amplitudeFun_hasSum hk hσ hA hA_lt t m).mul_left
          (lpCutoffMult (stageMuSqrt q N : ℝ) m : ℂ)).mul_right
          ((lpCutoffMult (stageNu q N) (η - m) : ℂ) * realFourierCoeff ρ.eval (η - m))).mul_left _
  refine htot.congr_fun fun n ↦ ?_
  have hmu_ne : ((stageMu q N : ℕ) : ℤ) ≠ 0 := by have := one_le_stageMu q N; omega
  let g : ℤ → ℂ := fun m ↦ (h t.1 : ℂ) * ((lpCutoffMult (stageMuSqrt q N : ℝ) m : ℂ) *
      (c n * realFourierCoeff ((E.pow n).eval t.1) m) *
      ((lpCutoffMult (stageNu q N) (η - m) : ℂ) * realFourierCoeff ρ.eval (η - m)))
  symm; change ∑ m ∈ lpCutoffSupport (stageMuSqrt q N : ℝ), g m = _
  have hts : (∑' m : ℤ, g m) = ∑ m ∈ lpCutoffSupport (stageMuSqrt q N : ℝ), g m :=
    tsum_eq_sum fun m hm ↦ by dsimp only [g]; rw [lpCutoffMult_eq_zero_of_notMem_support hm]; simp
  rw [← hts, ← (Equiv.subLeft η).tsum_eq g,
    ((mul_right_injective₀ hmu_ne).tsum_eq (f := fun ζ ↦ g (Equiv.subLeft η ζ)) fun ζ hζ ↦ by
      by_contra hnot; have hρ0 := realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k
        (stageMu_le_stageLam q N) (one_le_stageMu q N) fun ⟨ξ, hξ⟩ ↦ hnot ⟨ξ, hξ.symm⟩
      exact hζ (by dsimp only [g, ρ]; rw [Equiv.subLeft_apply, sub_sub_cancel, hρ0]; simp)).symm]
  exact tsum_congr fun ξ ↦ by
    dsimp only [g, ρ, c]; rw [Equiv.subLeft_apply, sub_sub_cancel,
      realFourierCoeff_intermittentSlab_mul k (stageMu_le_stageLam q N) (one_le_stageMu q N) ξ,
      stageLam_div_stageMu, ← Real.rpow_mul (stageLam_pos q N).le, Real.rpow_sub (stageLam_pos q N),
      stageLam_rpow_epsParam, Real.rpow_one, show (ξ : ℝ) * (stageMu q N : ℝ) / stageLam q N =
        (stageMu q N : ℝ) / stageLam q N * (ξ : ℝ) by ring]; ring

/-! ### 3. Pure Error Coefficient `pureErrorCoeff` (`eq:E-coeff-pure-w`, `eq:E-coeff-bound`) -/

/-- Exact pure-increment $E_q$-coefficient $K_{q+1}$ (`\eqref{eq:E-coeff-pure-w}`, L3095). -/
def pureErrorCoeff (k q N : ℕ) : ℝ := ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = 0},
  ∏ i : Fin k, ‖realFourierCoeff (lpProj (stageNu q N) (intermittentSlab k (stageLam q N)
    (stageMu q N) (stageMu_le_stageLam q N) (one_le_stageMu q N)).eval) (ξ.1 i)‖
theorem pureErrorCoeff_def (k q N : ℕ) : pureErrorCoeff k q N =
    ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = 0}, ∏ i : Fin k, ‖realFourierCoeff (lpProj (stageNu q N)
      (intermittentSlab k (stageLam q N) (stageMu q N) (stageMu_le_stageLam q N)
        (one_le_stageMu q N)).eval) (ξ.1 i)‖ := by rfl
theorem pureErrorCoeff_nonneg (k q N : ℕ) : 0 ≤ pureErrorCoeff k q N :=
  tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
private def smoothPeriodicPow (f : SmoothPeriodicFun) (m : ℕ) : SmoothPeriodicFun :=
  ⟨fun x ↦ (f.liftFun x) ^ m, f.smooth.pow m, fun x ↦ by simp [f.periodic x]⟩
private theorem smoothPeriodicPow_eval (f : SmoothPeriodicFun) (m : ℕ) (x : UnitCircle) :
    (smoothPeriodicPow f m).eval x = (f.eval x) ^ m := by
  induction x using QuotientAddGroup.induction_on with
  | H _ => simp [smoothPeriodicPow, SmoothPeriodicFun.eval_coe]
private theorem realFourierCoeff_smoothPeriodicPow (f : SmoothPeriodicFun) (m : ℕ) (η : ℤ) :
    realFourierCoeff (fun x ↦ (f.eval x) ^ m) η =
      ∑' ξ : {ξ : Fin m → ℤ // ∑ i, ξ i = η}, ∏ i : Fin m, realFourierCoeff f.eval (ξ.1 i) := by
  induction m generalizing η with
  | zero =>
    simp only [_root_.pow_zero, realFourierCoeff_const]; by_cases hη : η = 0
    · subst hη; let : Unique {ξ : Fin 0 → ℤ // ∑ i, ξ i = (0 : ℤ)} :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
      rw [tsum_fintype]; simp
    · have : IsEmpty {ξ : Fin 0 → ℤ // ∑ i, ξ i = η} := ⟨fun ⟨_, h⟩ ↦ hη (by simpa using h.symm)⟩
      simp [hη, tsum_empty]
  | succ m ih =>
    have hf0 : Summable fun ζ : ℤ ↦ ‖realFourierCoeff f.eval ζ‖ := by
      simpa using (memWiener_def 0 (realFourierCoeff f.eval)).1 (f.memWiener 0)
    have hprod_sum : Summable fun ξ : Fin (m + 1) → ℤ ↦
        ∏ i : Fin (m + 1), realFourierCoeff f.eval (ξ i) := Summable.of_norm
      ((fin_prod_tsum_nonneg (fun _ ↦ norm_nonneg _) hf0).1.congr fun _ ↦ by simp [norm_prod])
    rw [show (fun x : UnitCircle ↦ (f.eval x) ^ (m + 1)) =
        fun x ↦ (smoothPeriodicPow f m).eval x * f.eval x from
      funext fun x ↦ by rw [smoothPeriodicPow_eval, _root_.pow_succ], realFourierCoeff_mul,
      fourierConv_def]
    simp_rw [show (smoothPeriodicPow f m).eval = fun x ↦ (f.eval x) ^ m from
      funext (smoothPeriodicPow_eval f m), ih]
    let e : (Σ ζ : ℤ, {ξ' : Fin m → ℤ // ∑ i, ξ' i = η - ζ}) ≃
        {ξ : Fin (m + 1) → ℤ // ∑ i, ξ i = η} :=
      ⟨fun ⟨ζ, ξ'⟩ ↦ ⟨Fin.snoc ξ'.1 ζ, by rw [Fin.sum_univ_castSucc]; simp [ξ'.2]⟩,
       fun ξ ↦ ⟨ξ.1 (Fin.last m), ⟨fun i ↦ ξ.1 i.castSucc, by
         have h := ξ.2; rw [Fin.sum_univ_castSucc] at h; linarith⟩⟩,
       fun ⟨_, ⟨_, _⟩⟩ ↦ by ext <;> simp,
       fun ⟨_, _⟩ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i⟩
    have he_term : ∀ p : Σ ζ : ℤ, {ξ' : Fin m → ℤ // ∑ i, ξ' i = η - ζ},
        (∏ i : Fin (m + 1), realFourierCoeff f.eval ((e p).1 i)) =
          (∏ i : Fin m, realFourierCoeff f.eval (p.2.1 i)) * realFourierCoeff f.eval p.1 := by
      rintro ⟨_, _⟩; rw [Fin.prod_univ_castSucc]; simp [e]
    have hsig := (e.summable_iff.2 (hprod_sum.subtype _)).congr he_term
    rw [← e.tsum_eq, tsum_congr he_term, hsig.tsum_sigma' (fun ζ ↦ hsig.sigma_factor ζ)]
    exact tsum_congr fun _ ↦ tsum_mul_right.symm

/-- Exact upper bound $K_{q+1} \le 1$ (`\eqref{eq:E-coeff-bound}`, L3115). -/
theorem pureErrorCoeff_le_one {k : ℕ} (hk : 2 ≤ k) (q N : ℕ) : pureErrorCoeff k q N ≤ 1 := by
  set ρ := intermittentSlab k (stageLam q N) (stageMu q N)
    (stageMu_le_stageLam q N) (one_le_stageMu q N)
  have hρ_nn : ∀ ζ : ℤ, (realFourierCoeff ρ.eval ζ).im = 0 ∧ 0 ≤ (realFourierCoeff ρ.eval ζ).re :=
    realFourierCoeff_intermittentSlab_nonneg k (stageMu_le_stageLam q N) (one_le_stageMu q N)
  have hρ_ofReal : ∀ ζ : ℤ, realFourierCoeff ρ.eval ζ = ((realFourierCoeff ρ.eval ζ).re : ℂ) :=
    fun ζ ↦ Complex.ext rfl (by simp [(hρ_nn ζ).1])
  have h0 : Summable fun ζ : ℤ ↦ (realFourierCoeff ρ.eval ζ).re :=
    ((by simpa using (memWiener_def 0 (realFourierCoeff ρ.eval)).1 (ρ.memWiener 0) :
      Summable fun ζ : ℤ ↦ ‖realFourierCoeff ρ.eval ζ‖)).congr fun ζ ↦ by
      rw [hρ_ofReal ζ, Complex.norm_real, Real.norm_of_nonneg (hρ_nn ζ).2]; simp
  have hsub_sum := (fin_prod_tsum_nonneg (m := k) (fun ζ ↦ (hρ_nn ζ).2) h0).1.subtype
    (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = 0)
  have hle : ∀ ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = 0},
      (∏ i : Fin k, ‖realFourierCoeff (lpProj (stageNu q N) ρ.eval) (ξ.1 i)‖) ≤
        ∏ i : Fin k, (realFourierCoeff ρ.eval (ξ.1 i)).re := fun ξ ↦ by
    gcongr with i _; rw [realFourierCoeff_lpProj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (lpCutoffMult_nonneg _ _), hρ_ofReal (ξ.1 i), Complex.norm_real,
      Real.norm_of_nonneg (hρ_nn (ξ.1 i)).2]
    exact mul_le_of_le_one_left (hρ_nn (ξ.1 i)).2 (lpCutoffMult_le_one _ _)
  have hconv := realFourierCoeff_smoothPeriodicPow ρ k 0; rw [realFourierCoeff_zero_freq,
    intermittentSlab_pow_integral_one hk (stageMu_le_stageLam q N) (one_le_stageMu q N),
    Complex.ofReal_one] at hconv
  rw [pureErrorCoeff_def]
  exact ((Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    hle hsub_sum).tsum_le_tsum hle hsub_sum).trans_eq (Complex.ofReal_injective <| by
    rw [Complex.ofReal_tsum]; refine (tsum_congr fun ξ ↦ ?_).trans hconv.symm
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ (hρ_ofReal (ξ.1 i)).symm)

/-! ### 4. Lemma `lem:horrible1` (Four-Case Bound and Simplified Bound on `AF(w_{q+1}, j)`) -/

private def freqBox (R : ℝ) : Finset ℤ := Finset.Icc (-⌈2 * max R 0⌉) ⌈2 * max R 0⌉
private abbrev boxNu (q N : ℕ) : Finset ℤ := freqBox (stageNu q N)
private abbrev boxMu (q N : ℕ) : Finset ℤ := freqBox (stageMuSqrt q N : ℝ)
private abbrev piBox (j : ℕ) (S : Finset ℤ) : Finset (Fin j → ℤ) := Fintype.piFinset fun _ ↦ S
private abbrev lamPow (k j q N : ℕ) : ℝ :=
  stageLam q N ^ ((1 - epsParam (q + 1)) * ((j : ℝ) / (k : ℝ) - 1))
private abbrev binomPow {j : ℕ} (k : ℕ) (A : ℝ) (n : Fin j → ℕ) : ℝ :=
  (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)|) *
    A ^ ((j : ℝ) / (k : ℝ) - ((∑ i, n i : ℕ) : ℝ))
private theorem zero_mem_freqBox (R : ℝ) : (0 : ℤ) ∈ freqBox R :=
  have h : (0 : ℤ) ≤ ⌈2 * max R 0⌉ := Int.ceil_nonneg (by positivity)
  Finset.mem_Icc.2 ⟨by omega, h⟩
private theorem two_mul_le_abs_of_notMem_freqBox {R : ℝ} (hR : 0 < R) {ξ : ℤ}
    (hξ : ξ ∉ freqBox R) : 2 * R ≤ |(ξ : ℝ)| := by
  simp only [freqBox, Finset.mem_Icc, not_and_or, not_le] at hξ
  have hceil : 2 * R ≤ (⌈2 * max R 0⌉ : ℝ) := by rw [max_eq_left hR.le]; exact Int.le_ceil _
  rcases hξ with h | h
  · have : (⌈2 * max R 0⌉ : ℝ) < -(ξ : ℝ) := by exact_mod_cast (by omega : ⌈2 * max R 0⌉ < -ξ)
    linarith [neg_le_abs (ξ : ℝ)]
  · have : (⌈2 * max R 0⌉ : ℝ) < (ξ : ℝ) := by exact_mod_cast h
    linarith [le_abs_self (ξ : ℝ)]
private def aTerm (q N : ℕ) (E : SmoothSpacetimeFun) (n : ℕ) (m : ℤ) : ℝ :=
  lpCutoffMult (stageMuSqrt q N : ℝ) m *
    if n = 0 then (if m = 0 then 1 else 0) else ‖(E.pow n).toTimeCoeff m‖
private def rhoTerm (k q N : ℕ) (ξ : ℤ) : ℝ :=
  lpCutoffMult (stageNu q N) ((stageMu q N : ℤ) * ξ) * (lamPow k 1 q N *
    slabProfileHat k (stageLam q N ^ (epsParam (q + 1) - 1) * (ξ : ℝ)))
private abbrev aProd {j : ℕ} (q N : ℕ) (E : SmoothSpacetimeFun) (n : Fin j → ℕ)
    (m : Fin j → ℤ) : ℝ := ∏ i : Fin j, aTerm q N E (n i) (m i)
private abbrev rProd {j : ℕ} (k q N : ℕ) (ξ : Fin j → ℤ) : ℝ := ∏ i : Fin j, rhoTerm k q N (ξ i)
private theorem aTerm_nonneg (q N : ℕ) (E : SmoothSpacetimeFun) (n : ℕ) (m : ℤ) :
    0 ≤ aTerm q N E n m := mul_nonneg (lpCutoffMult_nonneg _ _) (by split_ifs <;> positivity)
private theorem rhoTerm_nonneg (k q N : ℕ) (ξ : ℤ) : 0 ≤ rhoTerm k q N ξ :=
  mul_nonneg (lpCutoffMult_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg (stageLam_pos q N).le _) (slabProfileHat_nonneg k _))
private theorem aProd_nonneg {j : ℕ} (q N : ℕ) (E : SmoothSpacetimeFun) (n : Fin j → ℕ)
    (m : Fin j → ℤ) : 0 ≤ aProd q N E n m := Finset.prod_nonneg fun _ _ ↦ aTerm_nonneg ..
private theorem rProd_nonneg {j : ℕ} (k q N : ℕ) (ξ : Fin j → ℤ) :
    0 ≤ rProd k q N ξ := Finset.prod_nonneg fun _ _ ↦ rhoTerm_nonneg ..
private theorem ar_nn {j : ℕ} (k q N : ℕ) (E : SmoothSpacetimeFun) (n : Fin j → ℕ)
    (m ξ : Fin j → ℤ) : 0 ≤ aProd q N E n m * rProd k q N ξ :=
  mul_nonneg (aProd_nonneg ..) (rProd_nonneg ..)
private theorem aTerm_eq_zero_of_ge (q N : ℕ) (E : SmoothSpacetimeFun) (n : ℕ) {m : ℤ}
    (hm : 2 * (stageMuSqrt q N : ℝ) ≤ |(m : ℝ)|) : aTerm q N E n m = 0 := by
  unfold aTerm; rw [lpCutoffMult_eq_zero (stageMuSqrt_pos q N) hm, zero_mul]
private theorem aTerm_eq_zero_of_notMem (q N : ℕ) (E : SmoothSpacetimeFun) (n : ℕ) {m : ℤ}
    (hm : m ∉ boxMu q N) : aTerm q N E n m = 0 :=
  aTerm_eq_zero_of_ge q N E n (two_mul_le_abs_of_notMem_freqBox (stageMuSqrt_pos q N) hm)
private theorem lpCutoffMult_stageNu_mul_eq_zero (q N : ℕ) {ξ : ℤ} (hξ : ξ ∉ boxNu q N) :
    lpCutoffMult (stageNu q N) ((stageMu q N : ℤ) * ξ) = 0 :=
  lpCutoffMult_eq_zero (stageNu_pos q N) <| by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos (stageMu_pos q N)]
    exact (two_mul_le_abs_of_notMem_freqBox (stageNu_pos q N) hξ).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast one_le_stageMu q N))
private theorem rhoTerm_eq_zero_of_notMem (k q N : ℕ) {ξ : ℤ} (hξ : ξ ∉ boxNu q N) :
    rhoTerm k q N ξ = 0 := by unfold rhoTerm; rw [lpCutoffMult_stageNu_mul_eq_zero q N hξ, zero_mul]
private theorem sum_aTerm_le (q N : ℕ) (E : SmoothSpacetimeFun) (n : ℕ) :
    ∑ m ∈ boxMu q N, aTerm q N E n m ≤ wienerSTNorm 0 E.toTimeCoeff ^ n := by
  cases n with
  | zero =>
    rw [Finset.sum_eq_single (0 : ℤ) (fun _ _ hm ↦ by simp [aTerm, hm])
      (fun h ↦ absurd (zero_mem_freqBox _) h)]; simp [aTerm]
  | succ n =>
    have hmem : Summable fun m : ℤ ↦ ‖(E.pow (n + 1)).toTimeCoeff m‖ := by
      simpa using (memWienerST_def 0 (E.pow (n + 1)).toTimeCoeff).1 ((E.pow (n + 1)).memWienerST 0)
    exact ((Finset.sum_le_sum fun _ _ ↦ by
      simp only [aTerm, Nat.succ_ne_zero, ↓reduceIte]
      exact mul_le_of_le_one_left (norm_nonneg _) (lpCutoffMult_le_one _ _)).trans
      (hmem.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)).trans
      (by simpa [wienerSTNorm_def] using E.wienerSTNorm_zero_pow_le (n + 1))
private theorem sum_aProd_le {j : ℕ} (q N : ℕ) (E : SmoothSpacetimeFun) (n : Fin j → ℕ) :
    ∑ m ∈ piBox j (boxMu q N), aProd q N E n m ≤ wienerSTNorm 0 E.toTimeCoeff ^ (∑ i, n i) := by
  rw [Finset.sum_prod_piFinset, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ aTerm_nonneg ..)
    fun i _ ↦ sum_aTerm_le q N E (n i)
private theorem pureErrorCoeff_eq_sum_rhoTerm (k q N : ℕ) : pureErrorCoeff k q N =
    ∑ ξ ∈ piBox k (boxNu q N), if (∑ i, ξ i) = 0 then rProd k q N ξ else 0 := by
  set ρ := intermittentSlab k (stageLam q N) (stageMu q N)
    (stageMu_le_stageLam q N) (one_le_stageMu q N)
  have hmu_ne : ((stageMu q N : ℕ) : ℤ) ≠ 0 := by have := one_le_stageMu q N; omega
  have hlam_pos := stageLam_pos q N
  have hcoeff_mul : ∀ ξ : ℤ, ‖realFourierCoeff (lpProj (stageNu q N) ρ.eval)
      ((stageMu q N : ℤ) * ξ)‖ = rhoTerm k q N ξ := fun ξ ↦ by
    rw [realFourierCoeff_lpProj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (lpCutoffMult_nonneg _ _)]; dsimp only [ρ]
    rw [realFourierCoeff_intermittentSlab_mul k (stageMu_le_stageLam q N) (one_le_stageMu q N) ξ,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hlam_pos.le
        (stageMu_pos q N).le) _) (slabProfileHat_nonneg k _)), stageLam_div_stageMu,
      ← Real.rpow_mul hlam_pos.le, rhoTerm, Real.rpow_sub hlam_pos, stageLam_rpow_epsParam,
      Real.rpow_one, lamPow, Nat.cast_one,
      show (ξ : ℝ) * (stageMu q N : ℝ) / stageLam q N =
        (stageMu q N : ℝ) / stageLam q N * (ξ : ℝ) by ring]
  let φ : {ξ : Fin k → ℤ // ∑ i, ξ i = 0} → {ζ : Fin k → ℤ // ∑ i, ζ i = 0} :=
    fun ξ ↦ ⟨fun i ↦ (stageMu q N : ℤ) * ξ.1 i, by rw [← Finset.mul_sum, ξ.2, mul_zero]⟩
  have hφ_inj : Function.Injective φ := fun _ _ hab ↦ Subtype.ext (funext fun i ↦
    mul_left_cancel₀ hmu_ne (congrFun (congrArg Subtype.val hab) i))
  rw [pureErrorCoeff_def, ← hφ_inj.tsum_eq (fun ζ hζ ↦ by
    have hdvd : ∀ i : Fin k, ((stageMu q N : ℕ) : ℤ) ∣ ζ.1 i := fun i ↦ by
      by_contra hndvd; apply hζ; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [realFourierCoeff_lpProj, realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k
        (stageMu_le_stageLam q N) (one_le_stageMu q N) hndvd]; simp
    refine ⟨⟨fun i ↦ ζ.1 i / (stageMu q N : ℤ), (mul_eq_zero.1 ?_).resolve_left hmu_ne⟩,
      Subtype.ext (funext fun i ↦ Int.mul_ediv_cancel' (hdvd i))⟩
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ Int.mul_ediv_cancel' (hdvd i)).trans ζ.2),
    tsum_congr (fun ξ ↦ Finset.prod_congr rfl fun i _ ↦ hcoeff_mul (ξ.1 i)),
    show (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = 0}, rProd k q N ξ.1) = ∑' ξ : Fin k → ℤ,
      Set.indicator {ξ : Fin k → ℤ | ∑ i, ξ i = 0} (rProd k q N) ξ from
      tsum_subtype ({ξ : Fin k → ℤ | ∑ i, ξ i = 0}) (rProd k q N),
    tsum_eq_sum (s := piBox k (boxNu q N)) fun ξ hξ ↦ by simp [Set.indicator_apply,
        prod_eq_zero_of_notMem_pi (fun _ h ↦ rhoTerm_eq_zero_of_notMem k q N h) hξ]]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Set.indicator_apply]
private theorem rhoTerm_fiber_le {k j : ℕ} (hj : 1 ≤ j) : ∃ C > 0, ∀ (q N : ℕ) (Ξ : ℤ),
    (∑ ξ ∈ piBox j (boxNu q N), if (∑ i, ξ i) = Ξ then rProd k q N ξ else 0) ≤
      C * lamPow k j q N := by
  obtain ⟨C, hCpos, hconv⟩ := slabProfileHat_discrete_conv_le k hj
  refine ⟨C, hCpos, fun q N Ξ ↦ ?_⟩
  have hlam_pos := stageLam_pos q N; let h : ℝ := stageLam q N ^ (epsParam (q + 1) - 1)
  have hh0 : 0 < h := Real.rpow_pos_of_pos hlam_pos _; have hh1 : h ≤ 1 := by
    dsimp only [h]; rw [Real.rpow_sub hlam_pos, stageLam_rpow_epsParam, Real.rpow_one]
    exact (div_le_one hlam_pos).2 (stageMu_le_stageLam q N)
  have hLfac_nn : 0 ≤ lamPow k 1 q N := Real.rpow_nonneg hlam_pos.le _; let F : (Fin j → ℤ) → ℝ :=
    fun ξ ↦ lamPow k 1 q N ^ j * ∏ i : Fin j, slabProfileHat k (h * (ξ i : ℝ))
  have hsum_ind : Summable (Set.indicator {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ} F) :=
    summable_subtype_iff_indicator.1 ((slabProfileHat_discrete_conv_summable k hj hh0 Ξ).mul_left _)
  calc _ ≤ ∑ ξ ∈ piBox j (boxNu q N), Set.indicator {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ} F ξ :=
        Finset.sum_le_sum fun ξ _ ↦ by
          by_cases hsum : ∑ i, ξ i = Ξ
          · simp only [hsum, ↓reduceIte,
              Set.indicator_of_mem (show ξ ∈ {ξ | ∑ i, ξ i = Ξ} from hsum)]
            exact (Finset.prod_le_prod₀ (fun i _ ↦ rhoTerm_nonneg k q N (ξ i)) fun i _ ↦
              mul_le_of_le_one_left (mul_nonneg hLfac_nn (slabProfileHat_nonneg k _))
                (lpCutoffMult_le_one _ _)).trans_eq (by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          · simp [hsum]
    _ ≤ lamPow k 1 q N ^ j * ∑' ξ : {ξ : Fin j → ℤ // ∑ i, ξ i = Ξ},
          ∏ i : Fin j, slabProfileHat k (h * (ξ.1 i : ℝ)) :=
        (hsum_ind.sum_le_tsum _ fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg
          (pow_nonneg hLfac_nn j) (Finset.prod_nonneg fun _ _ ↦ slabProfileHat_nonneg k _)) _
          ).trans_eq (by rw [← tsum_subtype {ξ : Fin j → ℤ | ∑ i, ξ i = Ξ}, tsum_mul_left]; rfl)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hconv hh0 hh1 Ξ) (pow_nonneg hLfac_nn j)).trans_eq (by
        dsimp only [lamPow, h]; rw [← Real.rpow_natCast (stageLam q N ^ _),
          ← Real.rpow_mul hlam_pos.le, ← Real.rpow_mul hlam_pos.le, mul_left_comm,
          ← Real.rpow_add hlam_pos]; congr 2; rw [Nat.cast_sub hj, Nat.cast_one]; ring)
private theorem rhoTerm_ne_zero_sum_le {k j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : 1 < s) :
    ∃ C > 0, ∀ (q N : ℕ), (∑ ξ ∈ piBox j (boxNu q N),
        if (∑ i, ξ i) = 0 then (0 : ℝ) else rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) ≤
        C * lamPow k j q N := by
  obtain ⟨C₀, hC₀, hfib⟩ := rhoTerm_fiber_le (k := k) hj
  let Z : ℝ := ∑' Ξ : ℤ, if Ξ = 0 then (0 : ℝ) else |(Ξ : ℝ)| ^ (-s)
  have hZ_sum := summable_abs_int_rpow_neg hs; have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one (by
    simpa using hZ_sum.le_tsum (1 : ℤ) fun _ _ ↦ by split_ifs <;> positivity)
  refine ⟨C₀ * Z, mul_pos hC₀ hZ_pos, fun q N ↦ ?_⟩
  let Sξ := piBox j (boxNu q N); let Img : Finset ℤ := Sξ.image fun ξ ↦ ∑ i, ξ i
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ : Fin j → ℤ ↦ ∑ i, ξ i) (t := Img)
    fun _ hξ ↦ Finset.mem_image_of_mem _ hξ]
  refine (((Finset.sum_le_sum fun Ξ _ ↦ ?_).trans_eq (Finset.sum_mul ..).symm).trans
    (mul_le_mul_of_nonneg_right (hZ_sum.sum_le_tsum Img fun _ _ ↦ by split_ifs <;> positivity)
      (mul_nonneg hC₀.le (Real.rpow_nonneg (stageLam_pos q N).le _)))).trans_eq (by ring)
  by_cases hΞ : Ξ = 0
  · subst hΞ; simp only [↓reduceIte, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun _ hξ ↦ by simp [(Finset.mem_filter.1 hξ).2])
  · simp only [hΞ, ↓reduceIte]
    rw [show (∑ ξ ∈ Sξ with (∑ i, ξ i) = Ξ, if (∑ i, ξ i) = 0 then (0 : ℝ)
          else rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) =
        |(Ξ : ℝ)| ^ (-s) * ∑ ξ ∈ Sξ, if (∑ i, ξ i) = Ξ then rProd k q N ξ else 0 by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ξ _ ↦ by by_cases h : ∑ i, ξ i = Ξ <;> simp [h, hΞ, mul_comm]]
    exact mul_le_mul_of_nonneg_left (hfib q N Ξ) (by positivity)
private theorem shift_weight_le {j q N : ℕ} {s : ℝ} (hs : 0 < s) (hN : 4 * j ≤ 2 ^ N)
    {m ξ : Fin j → ℤ} (hm : ∀ i, |(m i : ℝ)| ≤ 2 * (stageMuSqrt q N : ℝ)) (hξ : (∑ i, ξ i) ≠ 0) :
    (if (∑ i, (m i + (stageMu q N : ℤ) * ξ i)) = 0 then (0 : ℝ)
     else |((∑ i, (m i + (stageMu q N : ℤ) * ξ i) : ℤ) : ℝ)| ^ (-s)) ≤
      (2 : ℝ) ^ s * stageLam q N ^ (-s * epsParam (q + 1)) * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) := by
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (stageLam_pos q N).le _))
      (by positivity)
  · have hΞ1 : (1 : ℝ) ≤ |((∑ i, ξ i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
    have hsum_m : |((∑ i, m i : ℤ) : ℝ)| ≤ 2 * (j : ℝ) * (stageMuSqrt q N : ℝ) := by
      rw [Int.cast_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hm i).trans_eq (by simp; ring))
    have hgap : 2 * (j : ℝ) * (stageMuSqrt q N : ℝ) ≤ (stageMu q N : ℝ) / 2 := by
      rw [← stageMuSqrt_sq q N, stageMuSqrt_eq q N, Nat.cast_pow, Nat.cast_ofNat]
      have : 4 * (j : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hN
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity]
    have hlb : ((stageMu q N : ℝ) / 2) * |((∑ i, ξ i : ℤ) : ℝ)| ≤
        |((∑ i, (m i + (stageMu q N : ℤ) * ξ i) : ℤ) : ℝ)| := by
      rw [show ((∑ i, (m i + (stageMu q N : ℤ) * ξ i) : ℤ) : ℝ) =
        ((stageMu q N : ℝ) * ((∑ i, ξ i : ℤ) : ℝ)) + ((∑ i, m i : ℤ) : ℝ) by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; ring]
      have htri := abs_sub_abs_le_abs_sub ((stageMu q N : ℝ) * ((∑ i, ξ i : ℤ) : ℝ))
        (-((∑ i, m i : ℤ) : ℝ))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (stageMu_pos q N)] at htri
      linarith [le_mul_of_one_le_right (show (0 : ℝ) ≤ (stageMu q N : ℝ) / 2 by positivity) hΞ1]
    exact (Real.rpow_le_rpow_of_nonpos
      (mul_pos (div_pos (stageMu_pos q N) zero_lt_two) (abs_pos.2 (Int.cast_ne_zero.2 hξ))) hlb
      (by linarith)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.div_rpow (stageMu_pos q N).le
          (by norm_num), ← stageLam_rpow_epsParam q N, ← Real.rpow_mul (stageLam_pos q N).le,
          mul_comm (epsParam (q + 1)), Real.rpow_neg zero_le_two, div_inv_eq_mul]; ring)
private theorem tsum_fin_half_pow (j : ℕ) :
    Summable (fun n : Fin j → ℕ ↦ (1 / 2 : ℝ) ^ (∑ i, n i)) ∧
      (∑' n : Fin j → ℕ, (1 / 2 : ℝ) ^ (∑ i, n i)) = (2 : ℝ) ^ j := by
  obtain ⟨hp, ht⟩ := fin_prod_tsum_nonneg (m := j) (fun _ ↦ by positivity)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht; norm_num at ht
  exact ⟨hp.congr fun n ↦ Finset.prod_pow_eq_pow_sum Finset.univ n _,
    (tsum_congr fun n ↦ (Finset.prod_pow_eq_pow_sum Finset.univ n _).symm).trans ht⟩
private theorem tsum_fin_pow_ge_two_le (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    Summable (fun n : Fin j → ℕ ↦ r ^ (∑ i, n i)) ∧
      (∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then r ^ (∑ i, n i) else 0) ≤ 4 * (2 : ℝ) ^ j * r ^ 2 := by
  obtain ⟨hhs, hht⟩ := tsum_fin_half_pow j
  refine ⟨(fin_prod_tsum_nonneg (m := j) (fun _ ↦ pow_nonneg hr0 _)
      (summable_geometric_of_lt_one hr0 (by linarith))).1.congr fun n ↦
        Finset.prod_pow_eq_pow_sum Finset.univ n r, ?_⟩
  have hle : ∀ n : Fin j → ℕ, (if 2 ≤ ∑ i, n i then r ^ (∑ i, n i) else 0) ≤
      (4 * r ^ 2) * (1 / 2 : ℝ) ^ (∑ i, n i) := fun n ↦ by
    split_ifs with h2
    · rw [show r ^ (∑ i, n i) = (2 * r) ^ (∑ i, n i) * (1 / 2 : ℝ) ^ (∑ i, n i) by
        rw [← mul_pow]; congr 1; ring]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) (by linarith) h2) (by positivity)).trans_eq (by ring)
    · positivity
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle
    (hhs.mul_left _)).tsum_le_tsum hle (hhs.mul_left _)).trans_eq (by rw [tsum_mul_left, hht]; ring)
private theorem tsum_fin_split_zero_one_ge_two {j : ℕ} {f : (Fin j → ℕ) → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hf : Summable f) :
    ∑' n : Fin j → ℕ, f n = f 0 + (∑ i₀ : Fin j, f (Pi.single i₀ 1)) +
      ∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then f n else 0 := by
  have hpart : ∀ n : Fin j → ℕ, f n = (if n = 0 then f n else 0) +
      (∑ i₀ : Fin j, if n = Pi.single i₀ 1 then f n else 0) +
      (if 2 ≤ ∑ i, n i then f n else 0) := fun n ↦ by
    by_cases h0 : ∑ i, n i = 0
    · have hn0 : n = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
      simp [hn0, show ∀ i₀ : Fin j, (0 : Fin j → ℕ) ≠ Pi.single i₀ 1 from fun i₀ h ↦ by
        simpa using congrFun h i₀]
    · by_cases h1 : ∑ i, n i = 1
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, n i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero fun i _ ↦ hall i)
        have hle1 : n i₀ ≤ 1 := h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ _)
        have hn_eq : n = Pi.single i₀ 1 := funext fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp; omega
          · have hp := Finset.sum_le_univ_sum_of_nonneg (f := n) (fun _ ↦ Nat.zero_le _)
              (s := {i, i₀}); rw [Finset.sum_pair hi] at hp; simp [Pi.single_eq_of_ne hi]; omega
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
          simp [show n ≠ Pi.single i 1 from fun heq ↦ by
            have := congrFun heq i₀; rw [Pi.single_eq_of_ne (Ne.symm hi)] at this; omega])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [hn_eq]
      · simp [show n ≠ 0 from fun h ↦ h0 (by simp [h]),
          show ∀ i₀ : Fin j, n ≠ Pi.single i₀ 1 from fun i₀ heq ↦ h1 (by simp [heq]),
          show 2 ≤ ∑ i, n i by omega]
  have hs0 : Summable fun n : Fin j → ℕ ↦ if n = 0 then f n else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun _ hn ↦ by simp [Finset.notMem_singleton.1 hn]
  have hs1 : ∀ i₀ : Fin j, Summable fun n : Fin j → ℕ ↦ if n = Pi.single i₀ 1 then f n else 0 :=
    fun i₀ ↦ summable_of_ne_finset_zero (s := {Pi.single i₀ 1}) fun _ hn ↦ by
      simp [Finset.notMem_singleton.1 hn]
  have hs2 : Summable fun n : Fin j → ℕ ↦ if 2 ≤ ∑ i, n i then f n else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact hf0 _; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hf0 _]) hf
  rw [tsum_congr hpart, (hs0.add (summable_sum fun i₀ _ ↦ hs1 i₀)).tsum_add hs2,
    hs0.tsum_add (summable_sum fun i₀ _ ↦ hs1 i₀), tsum_eq_single 0 (fun _ hn ↦ by simp [hn]),
    Summable.tsum_finsetSum (fun i₀ _ ↦ hs1 i₀)]; simp only [↓reduceIte]; congr 2
  exact Finset.sum_congr rfl fun i₀ _ ↦ by
    rw [tsum_eq_single (Pi.single i₀ 1) (fun _ hn ↦ by simp [hn])]; simp
private theorem stageIncrement_toTimeCoeff_eq_zero_of_notMem (k q N : ℕ) (a : SmoothSpacetimeFun)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) {ξ : ℤ} (hξ : ξ ∉ stageIncrementFreqBox q N) :
    (stageIncrement k q N a h hh).toTimeCoeff ξ = 0 := by
  ext t; simp only [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.zero_apply]
  exact stageIncrement_coeff_eq_zero_of_notMem_freqBox k q N a h hh t.1 hξ
private def prodDomTerm (k q N : ℕ) (A : ℝ) (E : SmoothSpacetimeFun) {j : ℕ}
    (W : (Fin j → ℤ) → ℝ) (n : Fin j → ℕ) : ℝ :=
  binomPow k A n * ∑ ξ ∈ piBox j (boxNu q N), ∑ m ∈ piBox j (boxMu q N),
    aProd q N E n m * rProd k q N ξ * W (fun i ↦ m i + (stageMu q N : ℤ) * ξ i)
private theorem prodDomTerm_nonneg {k j : ℕ} (q N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (E : SmoothSpacetimeFun) {W : (Fin j → ℤ) → ℝ} (hW : ∀ η, 0 ≤ W η) (n : Fin j → ℕ) :
    0 ≤ prodDomTerm k q N A E W n :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ar_nn ..) (hW _))
private theorem prodDomTerm_le {k j : ℕ} (hk : 1 ≤ k) (q N : ℕ) {A : ℝ} (hA : 0 < A)
    (E : SmoothSpacetimeFun) {W : (Fin j → ℤ) → ℝ} (hW : ∀ η, 0 ≤ W η) (n : Fin j → ℕ) {M : ℝ}
    (hM : ∑ ξ ∈ piBox j (boxNu q N), ∑ m ∈ piBox j (boxMu q N),
        aProd q N E n m * rProd k q N ξ * W (fun i ↦ m i + (stageMu q N : ℤ) * ξ i) ≤ M) :
    prodDomTerm k q N A E W n ≤ (A ^ ((j : ℝ) / (k : ℝ)) / A ^ (∑ i, n i)) * M := by
  have hr1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  have : ∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) (n i)| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦
      abs_ringChoose_le_one (by positivity) hr1 _
  have : 0 ≤ ∑ ξ ∈ piBox j (boxNu q N), ∑ m ∈ piBox j (boxMu q N),
      aProd q N E n m * rProd k q N ξ * W (fun i ↦ m i + (stageMu q N : ℤ) * ξ i) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ar_nn ..) (hW _)
  dsimp only [prodDomTerm, binomPow]; rw [Real.rpow_sub hA, Real.rpow_natCast]
  exact (by gcongr : _ ≤ 1 * (A ^ ((j : ℝ) / (k : ℝ)) / A ^ (∑ i, n i)) * M).trans_eq (by ring)
private theorem stageIncrement_weighted_sum_le {k j : ℕ} (hk : 1 ≤ k) (q N : ℕ) {σ A : ℝ}
    (hσ : σ ^ 2 = 1) {E : SmoothSpacetimeFun} (hA : ∀ t x, 0 < A - σ * E.liftFun t x)
    (hA_lt : wienerSTNorm 0 E.toTimeCoeff < A) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1)
    (hh_supp : ∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1)
    {W : (Fin j → ℤ) → ℝ} (hW : ∀ η, 0 ≤ W η) (hG_sum : Summable (prodDomTerm k q N A E W)) :
    let w := stageIncrement k q N (amplitudeFun k σ A E hA) h hh
    ∑' η : Fin j → ℤ, ‖∏ i : Fin j, w.toTimeCoeff (η i)‖ * W η ≤
      ∑' n : Fin j → ℕ, prodDomTerm k q N A E W n := by
  intro w; let Sη := piBox j (stageIncrementFreqBox q N); let Sξ := piBox j (boxNu q N)
  let Sm := piBox j (boxMu q N); let CE := wienerSTNorm 0 E.toTimeCoeff
  let μ : ℤ := stageMu q N; let r : ℝ := 1 / (k : ℝ); let jk : ℝ := (j : ℝ) / (k : ℝ)
  have hA_pos : 0 < A := (wienerSTNorm_nonneg 0 E.toTimeCoeff).trans_lt hA_lt
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  let B : ℤ → ℕ → ℝ := fun η₀ n ↦ |Ring.choose r n| * A ^ (r - (n : ℝ)) *
    ∑ ξ ∈ boxNu q N, aTerm q N E n (η₀ - μ * ξ) * rhoTerm k q N ξ
  have hB_nn : ∀ η₀ n, 0 ≤ B η₀ n := fun _ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg hA_pos.le _)) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (aTerm_nonneg ..) (rhoTerm_nonneg ..))
  have hB_sum : ∀ η₀ : ℤ, Summable (B η₀) := fun η₀ ↦ by
    let Mρ : ℝ := ∑ ξ ∈ boxNu q N, rhoTerm k q N ξ
    refine Summable.of_nonneg_of_le (hB_nn η₀) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (div_nonneg (wienerSTNorm_nonneg 0 _) hA_pos.le)
        ((div_lt_one hA_pos).2 hA_lt)).mul_left (A ^ r * Mρ))
    have hsum_le : ∑ ξ ∈ boxNu q N, aTerm q N E n (η₀ - μ * ξ) * rhoTerm k q N ξ ≤ CE ^ n * Mρ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ξ _ ↦
        mul_le_mul_of_nonneg_right ?_ (rhoTerm_nonneg k q N ξ)
      by_cases hm : η₀ - μ * ξ ∈ boxMu q N
      · exact (Finset.single_le_sum (fun x _ ↦ aTerm_nonneg q N E n x) hm).trans (sum_aTerm_le ..)
      · rw [aTerm_eq_zero_of_notMem q N E n hm]; exact pow_nonneg (wienerSTNorm_nonneg 0 _) n
    have : 0 ≤ ∑ ξ ∈ boxNu q N, aTerm q N E n (η₀ - μ * ξ) * rhoTerm k q N ξ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (aTerm_nonneg ..) (rhoTerm_nonneg ..)
    have := abs_ringChoose_le_one (by positivity) hr1 n
    dsimp only [B]; rw [Real.rpow_sub hA_pos, Real.rpow_natCast, div_pow]
    exact (by gcongr : |Ring.choose r n| * (A ^ r / A ^ n) * _ ≤
      1 * (A ^ r / A ^ n) * (CE ^ n * Mρ)).trans_eq (by ring)
  have hsingle : ∀ (η₀ : ℤ) (t : TimeIcc), ‖w.toTimeCoeff η₀ t‖ ≤ ∑' n : ℕ, B η₀ n := fun η₀ t ↦ by
    have hhs := stageIncrement_coeff_hasSum hk q N hσ hA hA_lt h hh t η₀
    set F : ℕ → ℂ := fun n ↦ ∑' ξ : ℤ, ((Ring.choose r n * A ^ (r - (n : ℝ)) * (-σ) ^ n : ℝ) : ℂ) *
      ((stageLam q N ^ ((1 - epsParam (q + 1)) * (r - 1)) *
        slabProfileHat k (stageLam q N ^ (epsParam (q + 1) - 1) * (ξ : ℝ)) : ℝ) : ℂ) *
      ((lpCutoffMult (stageNu q N) (μ * ξ) : ℂ) *
        (lpCutoffMult (stageMuSqrt q N : ℝ) (η₀ - μ * ξ) : ℂ)) *
      ((h t.1 : ℂ) * realFourierCoeff ((E.pow n).eval t.1) (η₀ - μ * ξ))
    have hterm_le : ∀ n : ℕ, ‖F n‖ ≤ B η₀ n := fun n ↦ by
      dsimp only [F]; rw [tsum_eq_sum (s := boxNu q N) fun _ hξ ↦ by
        rw [lpCutoffMult_stageNu_mul_eq_zero q N hξ]; simp]
      refine (norm_sum_le _ _).trans ?_; dsimp only [B]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
        hσ_abs, one_pow, mul_one, abs_of_pos (Real.rpow_pos_of_pos hA_pos _),
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (stageLam_pos q N).le _)
          (slabProfileHat_nonneg k _)), Real.norm_of_nonneg (lpCutoffMult_nonneg _ _),
        Real.norm_of_nonneg (lpCutoffMult_nonneg _ _)]
      have hEn : ‖(h t.1 : ℂ) * realFourierCoeff ((E.pow n).eval t.1) (η₀ - μ * ξ)‖ ≤
          if n = 0 then (if η₀ - μ * ξ = 0 then 1 else 0)
          else ‖(E.pow n).toTimeCoeff (η₀ - μ * ξ)‖ := by
        cases n with
        | zero =>
          simp only [↓reduceIte, show (E.pow 0).eval t.1 = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by
            simp, realFourierCoeff_const]; split_ifs
          · rw [Complex.ofReal_one, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (hh01 t.1 t.2).1]; exact (hh01 t.1 t.2).2
          · simp
        | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]; by_cases hE0 : E.eval t.1 = 0
          · rw [show (E.pow (n + 1)).eval t.1 = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by
              simp [hE0, zero_pow (Nat.succ_ne_zero n)], realFourierCoeff_const]; simp
          · rw [hh_supp t.1 t.2 hE0, Complex.ofReal_one, one_mul,
              ← SmoothSpacetimeFun.toTimeCoeff_apply]; exact ContinuousMap.norm_coe_le_norm _ t
      have := Real.rpow_nonneg (stageLam_pos q N).le ((1 - epsParam (q + 1)) * (r - 1))
      have := slabProfileHat_nonneg k (stageLam q N ^ (epsParam (q + 1) - 1) * (ξ : ℝ))
      have := lpCutoffMult_nonneg (stageNu q N) (μ * ξ)
      have := lpCutoffMult_nonneg (stageMuSqrt q N : ℝ) (η₀ - μ * ξ)
      exact (mul_le_mul_of_nonneg_left hEn (by positivity)).trans_eq
        (by simp only [aTerm, rhoTerm, lamPow, Nat.cast_one, r, μ]; ring)
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hB_sum η₀)
    rw [SmoothSpacetimeFun.toTimeCoeff_apply, ← hhs.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le (hB_sum η₀))
  let T : (Fin j → ℤ) → (Fin j → ℕ) → ℝ := fun η n ↦ (binomPow k A n *
    ∑ ξ ∈ Sξ, aProd q N E n (fun i ↦ η i - μ * ξ i) * rProd k q N ξ) * W η
  have hT_nn : ∀ η n, 0 ≤ T η n := fun η _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
    (Finset.sum_nonneg fun _ _ ↦ ar_nn ..)) (hW η)
  have hsumT_le : ∀ n : Fin j → ℕ, ∑ η ∈ Sη, T η n ≤ prodDomTerm k q N A E W n := fun n ↦ by
    dsimp only [prodDomTerm]; rw [show ∑ η ∈ Sη, T η n = binomPow k A n * ∑ ξ ∈ Sξ, ∑ η ∈ Sη,
        aProd q N E n (fun i ↦ η i - μ * ξ i) * rProd k q N ξ * W η by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [T]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ ?_)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.rpow_nonneg hA_pos.le _))
    let φ : (Fin j → ℤ) → (Fin j → ℤ) := fun η i ↦ η i - μ * ξ i
    have hφ_inj : Function.Injective φ := fun _ _ heq ↦ funext fun i ↦ by
      have := congrFun heq i; dsimp [φ] at this; omega
    let fM : (Fin j → ℤ) → ℝ := fun m ↦ aProd q N E n m * rProd k q N ξ * W (fun i ↦ m i + μ * ξ i)
    calc ∑ η ∈ Sη, _ = ∑ η ∈ Sη.filter (fun η ↦ φ η ∈ Sm), fM (φ η) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun η _ ↦ by
            by_cases hm : φ η ∈ Sm
            · simp only [hm, ↓reduceIte, fM, φ]; congr 2; ext i; ring
            · simp only [hm, ↓reduceIte]; rw [Fintype.mem_piFinset] at hm; push Not at hm
              obtain ⟨i₀, hi₀⟩ := hm
              simp [aProd, Finset.prod_eq_zero (f := fun i ↦ aTerm q N E (n i) (η i - μ * ξ i))
                (Finset.mem_univ i₀) (aTerm_eq_zero_of_notMem q N E (n i₀) hi₀)]
      _ ≤ ∑ m ∈ Sm, fM m := by
          rw [← Finset.sum_image fun _ _ _ _ heq ↦ hφ_inj heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ by
            rcases Finset.mem_image.1 hm with ⟨_, hη, rfl⟩; exact (Finset.mem_filter.1 hη).2)
            fun _ _ _ ↦ mul_nonneg (ar_nn ..) (hW _)
  have hT_sum : ∀ η ∈ Sη, Summable (T η) := fun η hη ↦ Summable.of_nonneg_of_le (hT_nn η)
    (fun n ↦ (Finset.single_le_sum (fun x _ ↦ hT_nn x n) hη).trans (hsumT_le n)) hG_sum
  have hprod_le : ∀ η, ‖∏ i : Fin j, w.toTimeCoeff (η i)‖ * W η ≤ ∑' n, T η n := fun η ↦ by
    obtain ⟨_, hprod_tsum⟩ := fin_prod_tsum_nonneg_indexed (g := fun i : Fin j ↦ B (η i))
      (fun i n ↦ hB_nn (η i) n) (fun i ↦ hB_sum (η i))
    rw [show ∑' n, T η n = (∏ i : Fin j, ∑' n : ℕ, B (η i) n) * W η by
      rw [← hprod_tsum, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
      dsimp only [T, B, binomPow, r]; congr 1; simp only [Finset.prod_mul_distrib]
      rw [← Real.rpow_sum_of_pos hA_pos, show ∑ i : Fin j, (1 / (k : ℝ) - (n i : ℝ)) =
        jk - ((∑ i, n i : ℕ) : ℝ) by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]; dsimp only [jk]; ring,
        ← Finset.sum_prod_piFinset (boxNu q N)
          (fun i ξ ↦ aTerm q N E (n i) (η i - μ * ξ) * rhoTerm k q N ξ)]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm]
    refine mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ (Finset.prod_nonneg fun i _ ↦
      tsum_nonneg (hB_nn (η i)))).2 fun t ↦ ?_) (hW η)
    rw [show (∏ i : Fin j, w.toTimeCoeff (η i)) t = ∏ i : Fin j, w.toTimeCoeff (η i) t by
      simp [Finset.prod_apply], norm_prod]; gcongr with i _; exact hsingle (η i) t
  rw [tsum_eq_sum (s := Sη) fun _ hη ↦ by
    have hw0 : ∀ z ∉ stageIncrementFreqBox q N, w.toTimeCoeff z = 0 :=
      fun _ hz ↦ stageIncrement_toTimeCoeff_eq_zero_of_notMem k q N _ h hh hz
    simp [prod_eq_zero_of_notMem_pi hw0 hη]]
  exact ((Finset.sum_le_sum fun η _ ↦ hprod_le η).trans_eq
    (Summable.tsum_finsetSum hT_sum).symm).trans
    ((summable_sum hT_sum).tsum_le_tsum hsumT_le hG_sum)
private theorem sum_aProd_single {j : ℕ} (q N : ℕ) (E : SmoothSpacetimeFun) (i₀ : Fin j)
    (F : (Fin j → ℤ) → ℝ) :
    ∑ m ∈ piBox j (boxMu q N), aProd q N E (Pi.single i₀ 1) m * F m =
      ∑ m₀ ∈ boxMu q N, aTerm q N E 1 m₀ * F (Pi.single i₀ m₀) := by
  have hsub : (boxMu q N).image (fun m₀ : ℤ ↦ (Pi.single i₀ m₀ : Fin j → ℤ)) ⊆
      piBox j (boxMu q N) := fun _ hm ↦ by
    rcases Finset.mem_image.1 hm with ⟨m₀, hm₀, rfl⟩; exact Fintype.mem_piFinset.2 fun i ↦ by
      by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*, zero_mem_freqBox]
  rw [← Finset.sum_subset hsub (fun m hm hm_not ↦ by
    obtain ⟨i₁, hi₁, hnz₁⟩ : ∃ i₁ ≠ i₀, m i₁ ≠ 0 := by
      by_contra hall; push Not at hall; apply hm_not
      refine Finset.mem_image.2 ⟨m i₀, (Fintype.mem_piFinset.1 hm) i₀, funext fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp
      · rw [Pi.single_eq_of_ne hi, hall i hi]
    simp [aProd, Finset.prod_eq_zero
      (f := fun i ↦ aTerm q N E ((Pi.single i₀ 1 : Fin j → ℕ) i) (m i))
      (Finset.mem_univ i₁) (by simp [Pi.single_eq_of_ne hi₁, aTerm, hnz₁])]),
    Finset.sum_image fun _ _ _ _ heq ↦ by simpa using congrFun heq i₀]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [aProd, Finset.prod_eq_single i₀ (fun _ _ hi ↦ by simp [Pi.single_eq_of_ne hi, aTerm])
      (fun h ↦ absurd (Finset.mem_univ i₀) h), Pi.single_eq_same, Pi.single_eq_same]
private theorem afSum_stageIncrement_master_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {s : ℝ}
    (hs : 1 < s) (E : SmoothSpacetimeFun) :
    ∃ C1 > 0, ∃ C3 > 0, ∃ C4 > 0, ∀ (q N : ℕ), 4 * j ≤ 2 ^ N →
      ∀ {σ A : ℝ}, σ ^ 2 = 1 → 0 < A → 2 * wienerSTNorm 0 E.toTimeCoeff ≤ A →
        ∀ (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
          let w := stageIncrement k q N (amplitudeFun k σ A E hA) h hh
          let K_j := ∑ ξ ∈ piBox j (boxNu q N), if (∑ i, ξ i) = 0 then rProd k q N ξ else 0
          afSum s j w.toTimeCoeff ≤ C1 * (lamPow k j q N * stageLam q N ^ (-s * epsParam (q + 1))) *
              A ^ ((j : ℝ) / (k : ℝ)) + ((j : ℝ) / (k : ℝ)) * K_j * A ^ ((j : ℝ) / (k : ℝ) - 1) *
              dotWienerSTNorm (-s) E.toTimeCoeff + C3 * (lamPow k j q N *
              stageLam q N ^ (-s * epsParam (q + 1))) * A ^ ((j : ℝ) / (k : ℝ) - 1) +
              C4 * lamPow k j q N * A ^ ((j : ℝ) / (k : ℝ) - 2) := by
  obtain ⟨Cfib, hCfib, hfib⟩ := rhoTerm_fiber_le (k := k) hj
  obtain ⟨Cnz, hCnz, hnz⟩ := rhoTerm_ne_zero_sum_le (k := k) hj hs
  let CE := wienerSTNorm 0 E.toTimeCoeff; have hCE0 : 0 ≤ CE := wienerSTNorm_nonneg 0 _
  let DE := dotWienerSTNorm (-s) E.toTimeCoeff; let jk : ℝ := (j : ℝ) / (k : ℝ)
  let C3 : ℝ := jk * (2 : ℝ) ^ s * Cnz * (CE + 1)
  let C4 : ℝ := 4 * (2 : ℝ) ^ j * (Cfib + (2 : ℝ) ^ s * Cnz) * (CE + 1) ^ 2
  refine ⟨Cnz, hCnz, C3, by positivity, C4, by positivity,
    fun q N hN σ A hσ hA_pos hA_ge hA h hh hh01 hh_supp ↦ ?_⟩
  intro w K_j; let Sξ := piBox j (boxNu q N); let Sm := piBox j (boxMu q N)
  let μ : ℤ := stageMu q N; let L := lamPow k j q N; let M := stageLam q N ^ (-s * epsParam (q + 1))
  have hs0 : 0 < s := zero_lt_one.trans hs; have hA_lt : CE < A := by linarith
  have hlam_pos := stageLam_pos q N; have hL_nn : 0 ≤ L := Real.rpow_nonneg hlam_pos.le _
  have hM_nn : 0 ≤ M := Real.rpow_nonneg hlam_pos.le _
  have hM_le1 : M ≤ 1 := (Real.one_rpow _).symm ▸ Real.rpow_le_rpow_of_nonpos zero_lt_one
    (one_le_stageLam q N) (mul_nonpos_of_nonpos_of_nonneg (by linarith) (epsParam_pos (q + 1)).le)
  let W : (Fin j → ℤ) → ℝ := fun η ↦
    if (∑ i, η i) = 0 then (0 : ℝ) else |((∑ i, η i : ℤ) : ℝ)| ^ (-s)
  have hW_nn : ∀ η, 0 ≤ W η := fun _ ↦ by dsimp [W]; split_ifs <;> positivity
  let G := prodDomTerm k q N A E W; have hG_nn := prodDomTerm_nonneg (k := k) q N hA_pos.le E hW_nn
  have hshift_nz : ∀ (n : Fin j → ℕ) (ξ : Fin j → ℤ), (∑ i, ξ i) ≠ 0 →
      (∑ m ∈ Sm, aProd q N E n m * rProd k q N ξ * W (fun i ↦ m i + μ * ξ i)) ≤
        CE ^ (∑ i, n i) * ((2 : ℝ) ^ s * M * (rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s))) :=
    fun n ξ hξ0 ↦ by
      have := rProd_nonneg k q N ξ
      refine (?_ : _ ≤ (∑ m ∈ Sm, aProd q N E n m) * ((2 : ℝ) ^ s * M *
          (rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)))).trans
        (mul_le_mul_of_nonneg_right (sum_aProd_le q N E n) (by positivity))
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hm_big : ∃ i, 2 * (stageMuSqrt q N : ℝ) ≤ |(m i : ℝ)|
      · obtain ⟨i₀, hi₀⟩ := hm_big; rw [aProd, Finset.prod_eq_zero (Finset.mem_univ i₀)
          (aTerm_eq_zero_of_ge q N E (n i₀) hi₀)]; simp
      · push Not at hm_big
        exact (mul_le_mul_of_nonneg_left (shift_weight_le hs0 hN (fun i ↦ (hm_big i).le) hξ0)
          (ar_nn ..)).trans_eq (by ring)
  have hG_raw : ∀ n : Fin j → ℕ,
      G n ≤ (Cfib + (2 : ℝ) ^ s * Cnz) * L * A ^ jk * (CE / A) ^ (∑ i, n i) := fun n ↦ by
    refine (prodDomTerm_le hk q N hA_pos E hW_nn n
      (M := (Cfib + (2 : ℝ) ^ s * Cnz) * L * CE ^ (∑ i, n i)) ?_).trans_eq (by rw [div_pow]; ring)
    calc _ ≤ ∑ ξ ∈ Sξ, CE ^ (∑ i, n i) * ((if (∑ i, ξ i) = 0 then rProd k q N ξ else 0) +
              (2 : ℝ) ^ s * (if (∑ i, ξ i) = 0 then (0 : ℝ) else
                rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s))) := Finset.sum_le_sum fun ξ _ ↦ by
          by_cases hξ0 : ∑ i, ξ i = 0
          · simp only [hξ0, ↓reduceIte, mul_zero, add_zero]
            exact ((Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right (ar_nn ..) (by
              dsimp only [W]; split_ifs with hz
              exacts [zero_le_one, (Real.one_rpow (-s)).symm ▸ Real.rpow_le_rpow_of_nonpos
                zero_lt_one (by exact_mod_cast Int.one_le_abs hz) (by linarith)])).trans_eq
              (Finset.sum_mul ..).symm).trans
              (mul_le_mul_of_nonneg_right (sum_aProd_le ..) (rProd_nonneg ..))
          · simp only [hξ0, ↓reduceIte, zero_add]; have := rProd_nonneg k q N ξ
            exact (hshift_nz n ξ hξ0).trans ((by gcongr : _ ≤ CE ^ (∑ i, n i) * ((2 : ℝ) ^ s * 1 *
              (rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)))).trans_eq (by ring))
      _ = CE ^ (∑ i, n i) * (K_j + (2 : ℝ) ^ s * ∑ ξ ∈ Sξ, if (∑ i, ξ i) = 0 then (0 : ℝ) else
            rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := ((by gcongr; exacts [hfib q N 0, hnz q N] : _ ≤ CE ^ (∑ i, n i) *
          (Cfib * L + (2 : ℝ) ^ s * (Cnz * L)))).trans_eq (by ring)
  obtain ⟨hr_sum, hr_ge2⟩ := tsum_fin_pow_ge_two_le j (div_nonneg hCE0 hA_pos.le)
    ((div_le_iff₀ hA_pos).2 (by linarith))
  have hG_sum : Summable G := Summable.of_nonneg_of_le hG_nn hG_raw (hr_sum.mul_left _)
  have haf_le_G : afSum s j w.toTimeCoeff ≤ G 0 + (∑ i₀ : Fin j, G (Pi.single i₀ 1)) +
      ∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then G n else 0 := by
    rw [← tsum_fin_split_zero_one_ge_two hG_nn hG_sum,
      show afSum s j w.toTimeCoeff = ∑' η : Fin j → ℤ, ‖∏ i : Fin j, w.toTimeCoeff (η i)‖ * W η by
        rw [afSum_def]; exact tsum_congr fun _ ↦ by dsimp only [W]; split_ifs <;> simp]
    exact stageIncrement_weighted_sum_le hk q N hσ hA hA_lt hh hh01 hh_supp hW_nn hG_sum
  have hCase1 : G 0 ≤ Cnz * (L * M) * A ^ jk := by
    dsimp only [G, prodDomTerm, binomPow]; simp only [Pi.zero_apply, Ring.choose_zero_right,
      abs_one, Finset.prod_const_one, Finset.sum_const_zero, Nat.cast_zero, sub_zero, one_mul]
    rw [show (∑ ξ ∈ Sξ, ∑ m ∈ Sm, aProd q N E 0 m * rProd k q N ξ * W (fun i ↦ m i + μ * ξ i)) =
        M * ∑ ξ ∈ Sξ, if (∑ i, ξ i) = 0 then (0 : ℝ) else
          rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin j → ℤ) (fun m _ hm ↦ by
            obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hm; simp only [Pi.zero_apply] at hi₀
            simp [aProd, Finset.prod_eq_zero (f := fun i ↦ aTerm q N E 0 (m i)) (Finset.mem_univ i₀)
              (by simp [aTerm, hi₀])])
          (fun h ↦ absurd (Fintype.mem_piFinset.2 fun _ ↦ zero_mem_freqBox _) h)]
      have hmu_ne : μ ≠ 0 := by dsimp [μ]; have := one_le_stageMu q N; omega
      have ha1 : aProd q N E 0 (0 : Fin j → ℤ) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp [aTerm]
      dsimp only [W]; simp only [Pi.zero_apply, zero_add, ← Finset.mul_sum, mul_eq_zero, hmu_ne,
        false_or]; rw [ha1, one_mul]; split_ifs
      · simp
      · dsimp only [μ, M]; rw [Int.cast_mul, Int.cast_natCast, abs_mul,
          abs_of_pos (stageMu_pos q N), Real.mul_rpow (stageMu_pos q N).le (abs_nonneg _),
          ← stageLam_rpow_epsParam q N, ← Real.rpow_mul hlam_pos.le,
          mul_comm (epsParam (q + 1))]; ring]
    exact (by gcongr; exact hnz q N : A ^ jk * (M * ∑ ξ ∈ Sξ, _) ≤
      A ^ jk * (M * (Cnz * L))).trans_eq (by ring)
  have hCase23 : (∑ i₀ : Fin j, G (Pi.single i₀ 1)) ≤
      jk * K_j * A ^ (jk - 1) * DE + C3 * (L * M) * A ^ (jk - 1) := by
    refine (Finset.sum_le_sum (g := fun _ : Fin j ↦ (1 / (k : ℝ)) * K_j * A ^ (jk - 1) * DE +
      (1 / (k : ℝ)) * (2 : ℝ) ^ s * Cnz * (CE + 1) * (L * M) * A ^ (jk - 1))
      fun i₀ _ ↦ ?_).trans_eq (by simp [nsmul_eq_mul, C3, jk]; ring)
    dsimp only [G, prodDomTerm, binomPow]
    rw [show (∏ i : Fin j, |Ring.choose ((1 : ℝ) / (k : ℝ)) ((Pi.single i₀ 1 : Fin j → ℕ) i)|) =
        1 / (k : ℝ) by rw [Finset.prod_eq_single i₀ (fun _ _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp,
      show ∑ i : Fin j, (Pi.single i₀ 1 : Fin j → ℕ) i = 1 by simp, Nat.cast_one]
    have hξ_split : ∀ ξ ∈ Sξ, (∑ m ∈ Sm, aProd q N E (Pi.single i₀ 1) m * rProd k q N ξ *
          W (fun i ↦ m i + μ * ξ i)) ≤
        (if (∑ i, ξ i) = 0 then rProd k q N ξ * DE else 0) +
        (if (∑ i, ξ i) = 0 then (0 : ℝ) else (2 : ℝ) ^ s * M * (CE + 1) *
          (rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s))) := fun ξ _ ↦ by
      by_cases hξ0 : ∑ i, ξ i = 0
      · simp only [hξ0, ↓reduceIte, add_zero]
        have hE_dot := (memDotWienerST_def (-s) E.toTimeCoeff).1 (E.memDotWienerST (-s))
        simp_rw [mul_assoc]; rw [sum_aProd_single q N E i₀]
        refine ((Finset.sum_le_sum fun m₀ _ ↦ ?_).trans_eq (Finset.mul_sum ..).symm).trans
          (mul_le_mul_of_nonneg_left (dotWienerSTNorm_def (-s) E.toTimeCoeff ▸
            hE_dot.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity) (rProd_nonneg ..))
        dsimp only [W]; rw [show ∑ i : Fin j, ((Pi.single i₀ m₀ : Fin j → ℤ) i + μ * ξ i) = m₀ by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hξ0]; simp]; split_ifs
        · simp
        · have hE1 : aTerm q N E 1 m₀ ≤ ‖E.toTimeCoeff m₀‖ := by
            simp only [aTerm, one_ne_zero, ↓reduceIte, show (E.pow 1).toTimeCoeff m₀ =
              E.toTimeCoeff m₀ by ext t; simp only [SmoothSpacetimeFun.toTimeCoeff_apply]; rw
                [show (E.pow 1).eval t.1 = E.eval t.1 from funext fun _ ↦ by simp]]
            exact mul_le_of_le_one_left (norm_nonneg _) (lpCutoffMult_le_one _ _)
          have := rProd_nonneg k q N ξ
          exact (by gcongr : _ ≤ ‖E.toTimeCoeff m₀‖ * (rProd k q N ξ * |(m₀ : ℝ)| ^ (-s))
            ).trans_eq (by ring)
      · simp only [hξ0, ↓reduceIte, zero_add]; have := rProd_nonneg k q N ξ
        have hsnz := hshift_nz (Pi.single i₀ 1) ξ hξ0
        simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, pow_one] at hsnz
        exact (hsnz.trans (mul_le_mul_of_nonneg_right (by linarith : CE ≤ CE + 1)
          (by positivity))).trans_eq (by ring)
    refine ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hξ_split).trans_eq (by
      rw [Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      : _ = K_j * DE + (2 : ℝ) ^ s * M * (CE + 1) * ∑ ξ ∈ Sξ, if (∑ i, ξ i) = 0 then (0 : ℝ) else
          rProd k q N ξ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)))
      (by positivity)).trans (by gcongr; exact hnz q N : _ ≤ (1 / (k : ℝ)) * A ^ (jk - 1) *
        (K_j * DE + (2 : ℝ) ^ s * M * (CE + 1) * (Cnz * L)))).trans_eq (by ring)
  have hCase4 : (∑' n : Fin j → ℕ, if 2 ≤ ∑ i, n i then G n else 0) ≤ C4 * L * A ^ (jk - 2) := by
    let P : ℝ := (Cfib + (2 : ℝ) ^ s * Cnz) * L * A ^ jk
    have hsum_lhs : Summable fun n : Fin j → ℕ ↦ if 2 ≤ ∑ i, n i then G n else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact hG_nn _; exact le_rfl])
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hG_nn _]) hG_sum
    have hsum_rhs : Summable fun n : Fin j → ℕ ↦
        if 2 ≤ ∑ i, n i then (CE / A) ^ (∑ i, n i) else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hr_sum
    exact (((hsum_lhs.tsum_le_tsum (fun n ↦ by split_ifs <;> [exact hG_raw n; simp])
        (hsum_rhs.mul_left P)).trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left hr_ge2 (by positivity)).trans
        (by gcongr; linarith : _ ≤ P * (4 * (2 : ℝ) ^ j * ((CE + 1) / A) ^ 2)))).trans_eq (by
          dsimp only [P, C4]; rw [Real.rpow_sub hA_pos,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]; ring)
  linarith

/-- **Lemma `lem:horrible1` (sharp 4-case bound at $j = k$, `gkdv.tex`, L3276–3288):**
keeps the exact Case 2 coefficient `pureErrorCoeff k q N` ($K_{q+1}$) explicit. -/
theorem afSum_stageIncrement_k_le {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 1 < s)
    (E : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (q N : ℕ), 4 * k ≤ 2 ^ N →
      ∀ {σ A : ℝ}, σ ^ 2 = 1 → 0 < A → 2 * wienerSTNorm 0 E.toTimeCoeff ≤ A →
        ∀ (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
          afSum s k (stageIncrement k q N (amplitudeFun k σ A E hA) h hh).toTimeCoeff ≤
            pureErrorCoeff k q N * dotWienerSTNorm (-s) E.toTimeCoeff +
              C * (stageLam q N ^ (-s * epsParam (q + 1)) * A +
                   stageLam q N ^ (-s * epsParam (q + 1)) + A⁻¹) := by
  obtain ⟨C1, hC1, C3, _, C4, _, hmaster⟩ := afSum_stageIncrement_master_le hk hk hs E
  refine ⟨max C1 (max C3 C4), hC1.trans_le (le_max_left _ _),
    fun q N hN σ A hσ hA_pos hA_ge hA h hh hh01 hh_supp ↦ ?_⟩
  have hmain := hmaster q N hN hσ hA_pos hA_ge hA h hh hh01 hh_supp; dsimp only [lamPow] at hmain
  rw [div_self (Nat.cast_ne_zero.2 (by omega) : (k : ℝ) ≠ 0), sub_self, mul_zero, Real.rpow_one,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← pureErrorCoeff_eq_sum_rhoTerm] at hmain
  simp only [Real.rpow_zero, one_mul, mul_one] at hmain
  have hM_nn := Real.rpow_nonneg (stageLam_pos q N).le (-s * epsParam (q + 1))
  linarith [mul_le_mul_of_nonneg_right (le_max_left C1 (max C3 C4)) (mul_nonneg hM_nn hA_pos.le),
    mul_le_mul_of_nonneg_right ((le_max_left C3 C4).trans (le_max_right C1 _)) hM_nn,
    mul_le_mul_of_nonneg_right ((le_max_right C3 C4).trans (le_max_right C1 _))
      (inv_nonneg.2 hA_pos.le)]

/-- **Lemma `lem:horrible1` (simplified bound for $1 \le j \le k$, `gkdv.tex`, L2500–2505):**
$AF(w_{q+1}, j) \lesssim_{k, j, s, E} \lambda_{q+1}^{(1-\epsilon_{q+1})(j/k - 1)} A^{j/k}$. -/
theorem afSum_stageIncrement_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {s : ℝ} (hs : 1 < s)
    (E : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (q N : ℕ), 4 * j ≤ 2 ^ N →
      ∀ {σ A : ℝ}, σ ^ 2 = 1 → max (2 * wienerSTNorm 0 E.toTimeCoeff) 1 ≤ A →
        ∀ (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
          afSum s j (stageIncrement k q N (amplitudeFun k σ A E hA) h hh).toTimeCoeff ≤
            C * stageLam q N ^ ((1 - epsParam (q + 1)) * ((j : ℝ) / (k : ℝ) - 1)) *
              A ^ ((j : ℝ) / (k : ℝ)) := by
  obtain ⟨C1, hC1, C3, hC3, C4, hC4, hmaster⟩ := afSum_stageIncrement_master_le hk hj hs E
  obtain ⟨Cfib, hCfib, hfib⟩ := rhoTerm_fiber_le (k := k) hj
  let C : ℝ := C1 + ((j : ℝ) / (k : ℝ)) * Cfib * dotWienerSTNorm (-s) E.toTimeCoeff + C3 + C4
  refine ⟨C, by have := dotWienerSTNorm_nonneg (-s) E.toTimeCoeff; positivity,
    fun q N hN σ A hσ hA_max hA h hh hh01 hh_supp ↦ ?_⟩
  let jk : ℝ := (j : ℝ) / (k : ℝ); have hA1 : 1 ≤ A := (le_max_right _ _).trans hA_max
  have hL_nn : 0 ≤ lamPow k j q N := Real.rpow_nonneg (stageLam_pos q N).le _
  have hM_le1 : stageLam q N ^ (-s * epsParam (q + 1)) ≤ 1 := (Real.one_rpow _).symm ▸
    Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_stageLam q N)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (epsParam_pos (q + 1)).le)
  have := mul_le_of_le_one_right hL_nn hM_le1
  have := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : jk - 1 ≤ jk)
  have := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : jk - 2 ≤ jk)
  have := hfib q N 0; have := dotWienerSTNorm_nonneg (-s) E.toTimeCoeff
  have : 0 ≤ ∑ ξ ∈ piBox j (boxNu q N), if (∑ i, ξ i) = 0 then rProd k q N ξ else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact rProd_nonneg ..; exact le_rfl]
  have := mul_nonneg hL_nn (Real.rpow_nonneg (stageLam_pos q N).le (-s * epsParam (q + 1)))
  exact ((hmaster q N hN hσ (zero_lt_one.trans_le hA1) ((le_max_left _ _).trans hA_max)
      hA h hh hh01 hh_supp).trans (by gcongr : _ ≤ C1 * lamPow k j q N * A ^ jk +
        jk * (Cfib * lamPow k j q N) * A ^ jk * dotWienerSTNorm (-s) E.toTimeCoeff +
        C3 * lamPow k j q N * A ^ jk + C4 * lamPow k j q N * A ^ jk)).trans_eq
    (by dsimp only [C, jk]; ring)

/-! ### 5. Lemma `lem:horrible2` (Bound on `ZF(w_{q+1}, j)`, `gkdv.tex`, L2838–3092) -/

/-- **Lemma `lem:horrible2` (`gkdv.tex`, L2838–3092):** for $1 \le j \le k$ and
$A \ge 2 \|E\|_{\mathbb{A}^0_{x,t}}$ ($A > 0$),
$ZF(w_{q+1}, j) \lesssim_{k, j} \lambda_{q+1}^{(1-\epsilon_{q+1})(j/k - 1)} A^{j/k}$. -/
theorem zfSum_stageIncrement_le {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (E : SmoothSpacetimeFun) :
    ∃ C > 0, ∀ (q N : ℕ) {σ A : ℝ}, σ ^ 2 = 1 → 0 < A →
      2 * wienerSTNorm 0 E.toTimeCoeff ≤ A →
      ∀ (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
        zfSum j (stageIncrement k q N (amplitudeFun k σ A E hA) h hh).toTimeCoeff ≤
          C * stageLam q N ^ ((1 - epsParam (q + 1)) * ((j : ℝ) / (k : ℝ) - 1)) *
            A ^ ((j : ℝ) / (k : ℝ)) := by
  obtain ⟨Cfib, hCfib, hfib⟩ := rhoTerm_fiber_le (k := k) hj
  refine ⟨(2 : ℝ) ^ j * Cfib, by positivity,
    fun q N σ A hσ hA_pos hA_ge hA h hh hh01 hh_supp ↦ ?_⟩
  let w := stageIncrement k q N (amplitudeFun k σ A E hA) h hh; let μ : ℤ := stageMu q N
  let L := lamPow k j q N; let jk : ℝ := (j : ℝ) / (k : ℝ)
  have hA_lt : wienerSTNorm 0 E.toTimeCoeff < A := by linarith [wienerSTNorm_nonneg 0 E.toTimeCoeff]
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (stageLam_pos q N).le _
  let W : (Fin j → ℤ) → ℝ := fun η ↦ if (∑ i, η i) = 0 then (1 : ℝ) else 0
  have hW_nn : ∀ η, 0 ≤ W η := fun _ ↦ by dsimp [W]; split_ifs <;> positivity
  have hH_le : ∀ n : Fin j → ℕ, prodDomTerm k q N A E W n ≤
      Cfib * L * A ^ jk * (1 / 2 : ℝ) ^ (∑ i, n i) := fun n ↦ by
    have hmu_ne : μ ≠ 0 := by dsimp [μ]; have := one_le_stageMu q N; omega
    have hξ_fib : ∀ m : Fin j → ℤ, (∑ ξ ∈ piBox j (boxNu q N),
        if (∑ i, (m i + μ * ξ i)) = 0 then rProd k q N ξ else 0) ≤ Cfib * L := fun m ↦ by
      by_cases hdvd : μ ∣ (∑ i, m i)
      · have hdiv := Int.mul_ediv_cancel' hdvd
        refine (Finset.sum_congr rfl fun ξ _ ↦ if_congr ?_ rfl rfl).trans_le
          (hfib q N (-((∑ i, m i) / μ)))
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact ⟨fun h0 ↦ mul_left_cancel₀ hmu_ne (by rw [mul_neg, hdiv]; linarith),
          fun hΞ ↦ by rw [hΞ, mul_neg, hdiv]; ring⟩
      · rw [Finset.sum_eq_zero fun ξ _ ↦ ite_eq_right_iff.2 fun hz ↦ False.elim (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hz
          exact hdvd ⟨-(∑ i, ξ i), by linarith⟩)]; exact mul_nonneg hCfib.le hL_nn
    refine (prodDomTerm_le hk q N hA_pos E hW_nn n
      (M := wienerSTNorm 0 E.toTimeCoeff ^ (∑ i, n i) * (Cfib * L)) (by
        rw [Finset.sum_comm]; exact ((Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
            dsimp [W]; split_ifs <;> simp).trans_le
          ((Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hξ_fib m) (aProd_nonneg ..)
            ).trans_eq (Finset.sum_mul ..).symm)).trans
          (mul_le_mul_of_nonneg_right (sum_aProd_le ..) (mul_nonneg hCfib.le hL_nn)))).trans ?_
    exact (le_of_eq (by rw [div_pow]; ring)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (wienerSTNorm_nonneg 0 _) hA_pos.le)
        ((div_le_iff₀ hA_pos).2 (by linarith)) _) (by positivity))
  obtain ⟨hhalf_s, hhalf_t⟩ := tsum_fin_half_pow j
  have hH_sum := Summable.of_nonneg_of_le (prodDomTerm_nonneg q N hA_pos.le E hW_nn) hH_le
    (hhalf_s.mul_left _)
  exact (((zfSum_def j _ ▸ tsum_congr fun _ ↦ by dsimp only [W]; split_ifs <;> simp :
      zfSum j w.toTimeCoeff = ∑' η : Fin j → ℤ, ‖∏ i : Fin j, w.toTimeCoeff (η i)‖ * W η).trans_le
    (stageIncrement_weighted_sum_le hk q N hσ hA hA_lt hh hh01 hh_supp hW_nn hH_sum)).trans
    (hH_sum.tsum_le_tsum hH_le (hhalf_s.mul_left _))).trans_eq
    (by rw [tsum_mul_left, hhalf_t]; ring)

/-! ### 6. Mixed Product Estimate (`eq:abs_sum_expansion`, `eq:mixed-prod-bound`, L3117–3272) -/

/-- Mixed $m$-fold $w$ and $r$-fold $u$ Fourier-product sum weighted by
$|\xi_1 + \cdots + \xi_m + \eta_1 + \cdots + \eta_r|^{-s}$. -/
def mixedProdSum (m r : ℕ) (s : ℝ) (w u : TimeCoeff) : ℝ :=
  ∑' p : (Fin m → ℤ) × (Fin r → ℤ),
    if (∑ i, p.1 i) + (∑ j, p.2 j) = 0 then (0 : ℝ)
    else ‖(∏ i : Fin m, w (p.1 i)) * (∏ j : Fin r, u (p.2 j))‖ *
      |(((∑ i, p.1 i) + (∑ j, p.2 j) : ℤ) : ℝ)| ^ (-s)

theorem mixedProdSum_def (m r : ℕ) (s : ℝ) (w u : TimeCoeff) :
    mixedProdSum m r s w u = ∑' p : (Fin m → ℤ) × (Fin r → ℤ),
      if (∑ i, p.1 i) + (∑ j, p.2 j) = 0 then (0 : ℝ)
      else ‖(∏ i : Fin m, w (p.1 i)) * (∏ j : Fin r, u (p.2 j))‖ *
        |(((∑ i, p.1 i) + (∑ j, p.2 j) : ℤ) : ℝ)| ^ (-s) := by rfl
theorem mixedProdSum_nonneg (m r : ℕ) (s : ℝ) (w u : TimeCoeff) : 0 ≤ mixedProdSum m r s w u :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private theorem finset_subset_split_sum {k : ℕ} (A : Finset (Fin k)) (s : ℝ)
    {u w : TimeCoeff} {Su Sw : Finset ℤ}
    (hu : ∀ ξ ∉ Su, u ξ = 0) (hw : ∀ ξ ∉ Sw, w ξ = 0) :
    (∑ ξ ∈ piBox k (Su ∪ Sw), if (∑ i, ξ i) = 0 then (0 : ℝ)
      else ‖(∏ i ∈ A, w (ξ i)) * (∏ i ∈ Aᶜ, u (ξ i))‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) =
      mixedProdSum A.card (k - A.card) s w u := by
  have hAc : Aᶜ.card = k - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  let e1 : Fin A.card ≃ ↥A := A.equivFin.symm
  let e2 : Fin (k - A.card) ≃ ↥(Aᶜ) := (Fin.castOrderIso hAc.symm).toEquiv.trans (Aᶜ).equivFin.symm
  let e : (Fin k → ℤ) ≃ (Fin A.card → ℤ) × (Fin (k - A.card) → ℤ) :=
    ⟨fun ξ ↦ (fun i ↦ ξ (e1 i).1, fun j ↦ ξ (e2 j).1),
     fun p x ↦ if hx : x ∈ A then p.1 (e1.symm ⟨x, hx⟩)
       else p.2 (e2.symm ⟨x, Finset.mem_compl.2 hx⟩),
     fun ξ ↦ funext fun x ↦ by dsimp only; split_ifs with hx <;> simp,
     fun p ↦ Prod.ext (funext fun i ↦ by dsimp only; simp [(e1 i).2])
       (funext fun j ↦ by dsimp only; simp [Finset.mem_compl.1 (e2 j).2])⟩
  have hsum_eq : ∀ ξ : Fin k → ℤ, (∑ i, ξ i) = (∑ i, (e ξ).1 i) + (∑ j, (e ξ).2 j) := fun ξ ↦ by
    rw [← Finset.sum_add_sum_compl A ξ, ← Finset.sum_attach A, ← Finset.sum_attach Aᶜ]
    exact congrArg₂ (· + ·) (e1.sum_comp (fun x : ↥A ↦ ξ x.1)).symm
      (e2.sum_comp (fun x : ↥(Aᶜ) ↦ ξ x.1)).symm
  have hprod_eq : ∀ ξ : Fin k → ℤ, (∏ i ∈ A, w (ξ i)) * (∏ i ∈ Aᶜ, u (ξ i)) =
      (∏ i : Fin A.card, w ((e ξ).1 i)) * (∏ j : Fin (k - A.card), u ((e ξ).2 j)) := fun ξ ↦ by
    rw [← Finset.prod_attach A (fun x ↦ w (ξ x)), ← Finset.prod_attach Aᶜ (fun x ↦ u (ξ x))]
    exact congrArg₂ (· * ·) (e1.prod_comp (fun x : ↥A ↦ w (ξ x.1))).symm
      (e2.prod_comp (fun x : ↥(Aᶜ) ↦ u (ξ x.1))).symm
  rw [mixedProdSum_def, ← e.tsum_eq, tsum_eq_sum (s := piBox k (Su ∪ Sw))]
  · exact Finset.sum_congr rfl fun ξ _ ↦ by rw [hsum_eq ξ, hprod_eq ξ]
  · intro ξ hξ; rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
    rw [Finset.mem_union, not_or] at hi₀; rw [← hprod_eq ξ]; by_cases hA : i₀ ∈ A
    · rw [Finset.prod_eq_zero hA (hw _ hi₀.2), zero_mul]; simp
    · rw [Finset.prod_eq_zero (Finset.mem_compl.2 hA) (hu _ hi₀.1), mul_zero]; simp
private theorem mixedProdSum_zero_left (k : ℕ) (s : ℝ) (w u : TimeCoeff) :
    mixedProdSum 0 k s w u = absSummableProductSum k (-s) (fun _ ↦ u) := by
  let e : (Fin k → ℤ) ≃ (Fin 0 → ℤ) × (Fin k → ℤ) :=
    ⟨fun η ↦ (Fin.elim0, η), Prod.snd, fun _ ↦ rfl, fun _ ↦ Prod.ext (funext fun i ↦ i.elim0) rfl⟩
  rw [mixedProdSum_def, absSummableProductSum_def, ← e.tsum_eq]
  exact tsum_congr fun _ ↦ by simp [e]
private theorem mixedProdSum_zero_right (k : ℕ) (s : ℝ) (w u : TimeCoeff) :
    mixedProdSum k 0 s w u = afSum s k w := by
  let e : (Fin k → ℤ) ≃ (Fin k → ℤ) × (Fin 0 → ℤ) :=
    ⟨fun ξ ↦ (ξ, Fin.elim0), Prod.fst, fun _ ↦ rfl, fun _ ↦ Prod.ext rfl (funext fun i ↦ i.elim0)⟩
  rw [mixedProdSum_def, afSum_def, ← e.tsum_eq]; exact tsum_congr fun _ ↦ by simp [e]

/-- **Binomial expansion of the $k$-fold sum (`eq:abs_sum_expansion`, `gkdv.tex`, L2434–2441):**
splits `absSummableProductSum k (-s) (u + w)` into the pure-$u$, mixed ($1 \le m \le k - 1$),
and pure-$w$ (`afSum s k w`) terms. -/
theorem absSummableProductSum_add_le {k : ℕ} (hk : 2 ≤ k) {s : ℝ} {u w : TimeCoeff}
    {Su Sw : Finset ℤ} (hu : ∀ ξ ∉ Su, u ξ = 0) (hw : ∀ ξ ∉ Sw, w ξ = 0) :
    absSummableProductSum k (-s) (fun _ ↦ fun ξ ↦ u ξ + w ξ) ≤
      absSummableProductSum k (-s) (fun _ ↦ u) +
      (∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ) * mixedProdSum m (k - m) s w u) +
      afSum s k w := by
  let S := piBox k (Su ∪ Sw); rw [absSummableProductSum_def, tsum_eq_sum (s := S) fun ξ hξ ↦ by
    rw [prod_eq_zero_of_notMem_pi (f := fun z ↦ u z + w z) (fun z h ↦ by
      rw [Finset.mem_union, not_or] at h; rw [hu _ h.1, hw _ h.2, add_zero]) hξ]; simp]
  calc _ ≤ ∑ ξ ∈ S, ∑ A : Finset (Fin k), if (∑ i, ξ i) = 0 then (0 : ℝ)
            else ‖(∏ i ∈ A, w (ξ i)) * (∏ i ∈ Aᶜ, u (ξ i))‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) :=
          Finset.sum_le_sum fun ξ _ ↦ by
            split_ifs
            · simp
            · rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [show (∏ i : Fin k, (u (ξ i) + w (ξ i))) = ∑ A : Finset (Fin k),
                  (∏ i ∈ A, w (ξ i)) * (∏ i ∈ Aᶜ, u (ξ i)) by
                rw [Finset.prod_congr rfl fun _ _ ↦ add_comm _ _, Finset.prod_add]
                exact Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]]; exact norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * mixedProdSum m (k - m) s w u := by
        rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
          (t := Finset.range (k + 1))
          (fun A _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using A.card_le_univ)))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show (Finset.univ.filter fun A : Finset (Fin k) ↦ A.card = m) =
          (Finset.univ : Finset (Fin k)).powersetCard m by ext; simp [Finset.mem_powersetCard],
          Finset.sum_congr rfl fun A hA ↦ by
            simpa [(Finset.mem_powersetCard.1 hA).2] using finset_subset_split_sum A s hu hw]
        simp [Finset.card_powersetCard]
    _ = _ := by
        rw [Finset.sum_range_succ, show Finset.range k = Finset.range ((k - 1) + 1) by
            congr 1; omega, Finset.sum_range_succ',
          show Finset.Icc 1 (k - 1) = Finset.Ico 1 k by ext; simp; omega,
          Finset.sum_Ico_eq_sum_range, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
          one_mul, one_mul, Nat.sub_zero, Nat.sub_self, mixedProdSum_zero_left,
          mixedProdSum_zero_right]
        simp_rw [Nat.add_comm 1]; ring

/-- **Mixed product splitting via Peetre's inequality (`gkdv.tex`, L3117–3251):**
splits `mixedProdSum m r s w u` according to whether $\xi_1 + \cdots + \xi_m \ne 0$
(Peetre's inequality + `AF(w, m)`) or $\xi_1 + \cdots + \xi_m = 0$ (`ZF(w, m) * AF(u, r)`). -/
theorem mixedProdSum_le_af_zf {m r : ℕ} {s : ℝ} (hs : 0 ≤ s) {w u : TimeCoeff}
    {Sw Su : Finset ℤ} (hw : ∀ ξ ∉ Sw, w ξ = 0) (hu : ∀ ξ ∉ Su, u ξ = 0) :
    mixedProdSum m r s w u ≤
      (2 : ℝ) ^ (s / 2) * afSum s m w *
        (∑ η ∈ Fintype.piFinset (fun _ : Fin r ↦ Su),
          ‖∏ j : Fin r, u (η j)‖ * japaneseBracket (∑ j, η j) ^ s) +
      zfSum m w * afSum s r u := by
  let Sm := piBox m Sw; let Sr := piBox r Su
  change _ ≤ _ * (∑ η ∈ Sr, ‖∏ j : Fin r, u (η j)‖ * japaneseBracket (∑ j, η j) ^ s) + _
  rw [mixedProdSum_def, tsum_eq_sum (s := Sm ×ˢ Sr) (fun _ hp ↦ (not_and_or.1
      (Finset.mem_product.not.1 hp)).elim (fun h ↦ by simp [prod_eq_zero_of_notMem_pi hw h])
      (fun h ↦ by simp [prod_eq_zero_of_notMem_pi hu h])), Finset.sum_product,
    afSum_def, tsum_eq_sum (s := Sm) (fun _ hξ ↦ by simp [prod_eq_zero_of_notMem_pi hw hξ]),
    zfSum_def, tsum_eq_sum (s := Sm) (fun _ hξ ↦ by simp [prod_eq_zero_of_notMem_pi hw hξ]),
    afSum_def, tsum_eq_sum (s := Sr) (fun _ hη ↦ by simp [prod_eq_zero_of_notMem_pi hu hη]),
    Finset.mul_sum Sm, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum Sr]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ ↦ ?_; by_cases hsum : (∑ i, ξ i) + (∑ j, η j) = 0
  · simp only [hsum, ↓reduceIte]; have := (japaneseBracket_pos (∑ j, η j)).le
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by split_ifs <;> positivity))
      (by positivity)) (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
  · simp only [hsum, ↓reduceIte]
    have hmul := norm_mul_le (∏ i : Fin m, w (ξ i)) (∏ j : Fin r, u (η j))
    by_cases hξ : ∑ i, ξ i = 0
    · simp only [hξ, zero_add, show ∑ j, η j ≠ 0 by omega, ↓reduceIte, mul_zero, zero_mul,
        zero_add]; exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
    · simp only [hξ, ↓reduceIte, zero_mul, add_zero]
      have hpeet := peetre_dot_ineq hs hsum hξ
      rw [show (∑ i, ξ i) + (∑ j, η j) - (∑ i, ξ i) = ∑ j, η j by ring] at hpeet
      exact (mul_le_mul hmul hpeet (by positivity) (by positivity)).trans_eq (by ring)

/-- **Mixed product estimate (`eq:mixed-prod-bound`, `gkdv.tex`, L3253–3266):**
for $1 \le m \le k - 1$ and smooth $u$ with finite Fourier support,
`mixedProdSum m (k - m) s w_{q+1} u ≲ λ_{q+1}^{(1-ε_{q+1})(m/k - 1)} A^{m/k}`. -/
theorem mixedProdSum_stageIncrement_le {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) {s : ℝ} (hs : 1 < s)
    (u E : SmoothSpacetimeFun)
    (hu_supp : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0) :
    ∃ C > 0, ∀ (q N : ℕ), 4 * m ≤ 2 ^ N →
      ∀ {σ A : ℝ}, σ ^ 2 = 1 → max (2 * wienerSTNorm 0 E.toTimeCoeff) 1 ≤ A →
        ∀ (hA : ∀ t x, 0 < A - σ * E.liftFun t x) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
          mixedProdSum m (k - m) s
              (stageIncrement k q N (amplitudeFun k σ A E hA) h hh).toTimeCoeff u.toTimeCoeff ≤
            C * stageLam q N ^ ((1 - epsParam (q + 1)) * ((m : ℝ) / (k : ℝ) - 1)) *
              A ^ ((m : ℝ) / (k : ℝ)) := by
  obtain ⟨Su, hSu⟩ := exists_freqBox_of_bound hu_supp
  obtain ⟨Caf, hCaf, haf⟩ := afSum_stageIncrement_le (by omega : 1 ≤ k) hm1 hs E
  obtain ⟨Czf, hCzf, hzf⟩ := zfSum_stageIncrement_le (by omega : 1 ≤ k) hm1 E
  let Bu : ℝ := ∑ η ∈ piBox (k - m) Su,
    ‖∏ j : Fin (k - m), u.toTimeCoeff (η j)‖ * japaneseBracket (∑ j, η j) ^ s
  have hBu0 : 0 ≤ Bu := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _)
  let C : ℝ := (2 : ℝ) ^ (s / 2) * Caf * (Bu + 1) + Czf * (afSum s (k - m) u.toTimeCoeff + 1)
  refine ⟨C, by have := afSum_nonneg s (k - m) u.toTimeCoeff; positivity,
    fun q N hN σ A hσ hA_max hA h hh hh01 hh_supp ↦ ?_⟩
  have hA_pos : 0 < A := zero_lt_one.trans_le ((le_max_right _ _).trans hA_max)
  have h1 := haf q N hN hσ hA_max hA h hh hh01 hh_supp
  have h2 := hzf q N hσ hA_pos ((le_max_left _ _).trans hA_max) hA h hh hh01 hh_supp
  have := Real.rpow_nonneg (stageLam_pos q N).le ((1 - epsParam (q + 1)) * ((m : ℝ) / (k : ℝ) - 1))
  have := Real.rpow_nonneg hA_pos.le ((m : ℝ) / (k : ℝ))
  exact ((mixedProdSum_le_af_zf (m := m) (r := k - m) (by linarith : 0 ≤ s)
      (fun _ hξ ↦ stageIncrement_toTimeCoeff_eq_zero_of_notMem k q N _ h hh hξ) hSu).trans
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
        (by linarith : Bu ≤ Bu + 1) hBu0 (by positivity))
      (mul_le_mul h2 (by linarith : afSum s (k - m) u.toTimeCoeff ≤
        afSum s (k - m) u.toTimeCoeff + 1) (afSum_nonneg s (k - m) u.toTimeCoeff)
        (by positivity)))).trans_eq (by dsimp only [C]; ring)

/-! ### 7. Main Item 5 Closure (`gkdv.tex`, L3273–3352) -/

private theorem exists_N_stageLam_rpow_lt (q : ℕ) {α M : ℝ} (hα : α < 0) (hM : 0 < M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, stageLam q N ^ α < M := by
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q (M ^ (1 / α)); exact ⟨N₀, fun N hN ↦ by
    have hlt := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hM _) (hN₀ N hN) hα
    rwa [← Real.rpow_mul hM.le, one_div_mul_cancel hα.ne, Real.rpow_one] at hlt⟩

/-- **Item 5 inductive closure (threshold form, `gkdv.tex`, L3273–3352):**
produces $A_0 \ge \max(2 \|E\|_{\mathbb{A}^0_{x,t}} + 1, 1)$ such that for ANY $A \ge A_0$ with
`∀ t x, 0 < A - σ * E.liftFun t x`, there exists $N_0 \in \mathbb{N}$ (chosen *after* $A$) so that
for all $N \ge N_0$ and all admissible time cutoffs $h$, $u + w_{q+1}$ satisfies Item 5. -/
theorem exists_A0_and_N_item5_step {k q : ℕ} (hk : 2 ≤ k) {σ s C : ℝ} (hσ : σ ^ 2 = 1)
    (hs : 1 < s) (u E : SmoothSpacetimeFun)
    (hu_supp : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0)
    (hE_err : dotWienerSTNorm (-s) E.toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200))
    (hC : absSummableProductSum k (-s) (fun _ ↦ u.toTimeCoeff) < C - (2 : ℝ) ^ (-(q : ℤ) - 100)) :
    ∃ A₀ : ℝ, max (2 * wienerSTNorm 0 E.toTimeCoeff + 1) 1 ≤ A₀ ∧
      ∀ (A : ℝ), A₀ ≤ A → ∀ (hA : ∀ t x, 0 < A - σ * E.liftFun t x),
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
          (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
          let w := stageIncrement k q N (amplitudeFun k σ A E hA) h hh
          IsAbsSummableProduct k (-s) (fun _ ↦ (u.add w).toTimeCoeff) ∧
            absSummableProductSum k (-s) (fun _ ↦ (u.add w).toTimeCoeff) <
              C - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
  obtain ⟨Su, hSu⟩ := exists_freqBox_of_bound hu_supp
  obtain ⟨Ck, hCk, hpure⟩ := afSum_stageIncrement_k_le (by omega : 1 ≤ k) hs E
  let cf : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m then (mixedProdSum_stageIncrement_le hk hm hs u E hu_supp).choose else 1
  have hcf_pos : ∀ m, 0 < cf m := fun m ↦ by
    dsimp only [cf]; split_ifs with hm
    exacts [(mixedProdSum_stageIncrement_le hk hm hs u E hu_supp).choose_spec.1, zero_lt_one]
  let Cm : ℝ := 1 + ∑ m ∈ Finset.Icc 1 (k - 1), cf m
  have hCm : 0 < Cm := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ (hcf_pos m).le))
  refine ⟨max (max (2 * wienerSTNorm 0 E.toTimeCoeff + 1) 1) (Ck * (2 : ℝ) ^ ((q : ℤ) + 105)),
    le_max_left _ _, fun A hA_ge₀ hA ↦ ?_⟩
  have hA_ge1 : 1 ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA_ge₀)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  have hA_2E : 2 * wienerSTNorm 0 E.toTimeCoeff ≤ A := by
    linarith [(le_max_left _ _).trans ((le_max_left _ _).trans hA_ge₀)]
  have hA_inv : Ck * A⁻¹ ≤ (2 : ℝ) ^ (-(q : ℤ) - 105) := by
    rw [show -(q : ℤ) - 105 = -((q : ℤ) + 105) by ring, zpow_neg, ← div_eq_mul_inv,
      div_le_iff₀ hA_pos, ← mul_le_mul_iff_right₀ (zpow_pos zero_lt_two ((q : ℤ) + 105)), mul_comm]
    have h2ne : ((2 : ℝ) ^ ((q : ℤ) + 105)) ≠ 0 := (zpow_pos zero_lt_two _).ne'
    exact ((le_max_right _ _).trans hA_ge₀).trans_eq (by field_simp [h2ne])
  obtain ⟨N₂, hN₂⟩ := exists_N_stageLam_rpow_lt q
    (mul_neg_of_neg_of_pos (by linarith) (epsParam_pos (q + 1)) : -s * epsParam (q + 1) < 0)
    (div_pos (zpow_pos zero_lt_two (-(q : ℤ) - 105)) (mul_pos hCk (by linarith : 0 < A + 1)))
  let α_mix : ℝ := (1 - epsParam (q + 1)) * (((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1)
  have hα_mix : α_mix < 0 := mul_neg_of_pos_of_neg (one_sub_epsParam_succ_pos q) <|
    sub_neg.2 ((div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : k - 1 < k)))
  let Bmix : ℝ := (∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ)) * Cm * A + 1
  have hBmix_pos : 0 < Bmix := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hCm.le) hA_pos.le))
  obtain ⟨N₃, hN₃⟩ := exists_N_stageLam_rpow_lt q hα_mix
    (div_pos (zpow_pos zero_lt_two (-(q : ℤ) - 103)) hBmix_pos)
  refine ⟨max (4 * k) (max N₂ N₃), fun N hN h hh hh01 hh_supp ↦ ?_⟩; intro w
  have hN_1 : 4 * k ≤ 2 ^ N := (le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hN))
  have hw_supp : ∀ ξ ∉ stageIncrementFreqBox q N, w.toTimeCoeff ξ = 0 :=
    fun _ hξ ↦ stageIncrement_toTimeCoeff_eq_zero_of_notMem k q N _ h hh hξ
  refine ⟨isAbsSummableProduct_of_finite_support (S := Su ∪ stageIncrementFreqBox q N) fun ξ hξ ↦ by
    rw [Finset.mem_union, not_or] at hξ
    rw [SmoothSpacetimeFun.toTimeCoeff_add_eq, hSu _ hξ.1, hw_supp _ hξ.2, add_zero], ?_⟩
  have hexp := absSummableProductSum_add_le hk (s := s) hSu hw_supp
  have hpure_le : afSum s k w.toTimeCoeff ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
    have := hpure q N hN_1 hσ hA_pos hA_2E hA h hh hh01 hh_supp
    have := (mul_le_of_le_one_left (dotWienerSTNorm_nonneg (-s) E.toTimeCoeff)
      (pureErrorCoeff_le_one hk q N)).trans hE_err.le
    have := (lt_div_iff₀ (mul_pos hCk (by linarith : 0 < A + 1))).1
      (hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    have : (2 : ℝ) ^ (-(q : ℤ) - 105) = (2 : ℝ) ^ (-(q : ℤ) - 103) / 4 := by
      rw [show -(q : ℤ) - 105 = (-(q : ℤ) - 103) - 2 by ring, zpow_sub₀ two_ne_zero]; norm_num
    linarith [zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega : -(q : ℤ) - 200 ≤ -q - 105),
      zpow_pos (zero_lt_two (α := ℝ)) (-(q : ℤ) - 103)]
  have hmix_le : (∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ) *
      mixedProdSum m (k - m) s w.toTimeCoeff u.toTimeCoeff) ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
    have hlt3 := (lt_div_iff₀ hBmix_pos).1
      (hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    calc _ ≤ ∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ) * (Cm * stageLam q N ^ α_mix * A) :=
            Finset.sum_le_sum fun m hm ↦ by
              rcases Finset.mem_Icc.1 hm with ⟨hm1, hmk⟩
              have h1 := (mixedProdSum_stageIncrement_le hk hm1 hs u E hu_supp).choose_spec.2
                q N (by omega) hσ (max_le hA_2E hA_ge1) hA h hh hh01 hh_supp
              have hcf_le : (mixedProdSum_stageIncrement_le hk hm1 hs u E hu_supp).choose ≤ Cm := by
                have := Finset.single_le_sum (f := cf) (fun i _ ↦ (hcf_pos i).le) hm
                simp only [cf, hm1, ↓reduceDIte] at this; dsimp only [Cm]; linarith
              have hlam_m : lamPow k m q N ≤ stageLam q N ^ α_mix :=
                Real.rpow_le_rpow_of_exponent_le (one_le_stageLam q N)
                  (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right
                    (by exact_mod_cast hmk) (by positivity)) 1) (one_sub_epsParam_succ_pos q).le)
              have hA_m : A ^ ((m : ℝ) / (k : ℝ)) ≤ A := (Real.rpow_le_rpow_of_exponent_le hA_ge1
                (div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ k)) (by positivity))).trans_eq
                (Real.rpow_one A)
              have := Real.rpow_nonneg (stageLam_pos q N).le
                ((1 - epsParam (q + 1)) * ((m : ℝ) / (k : ℝ) - 1))
              have := Real.rpow_nonneg (stageLam_pos q N).le α_mix
              have := Real.rpow_nonneg hA_pos.le ((m : ℝ) / (k : ℝ))
              exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (Nat.cast_nonneg _)
      _ = stageLam q N ^ α_mix * ((∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ)) * Cm * A) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := (mul_le_mul_of_nonneg_left (by dsimp only [Bmix]; linarith)
            (Real.rpow_nonneg (stageLam_pos q N).le _)).trans hlt3.le
  rw [show absSummableProductSum k (-s) (fun _ ↦ (u.add w).toTimeCoeff) =
      absSummableProductSum k (-s) (fun _ ↦ fun ξ ↦ u.toTimeCoeff ξ + w.toTimeCoeff ξ) by
    congr 1; funext _ ξ; exact SmoothSpacetimeFun.toTimeCoeff_add_eq u w ξ]
  have : (2 : ℝ) ^ (-(q : ℤ) - 103) = (2 : ℝ) ^ (-(q : ℤ) - 100) / 8 := by
    rw [show -(q : ℤ) - 103 = (-(q : ℤ) - 100) - 3 by ring, zpow_sub₀ two_ne_zero]; norm_num
  have : (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) = (2 : ℝ) ^ (-(q : ℤ) - 100) / 2 := by
    rw [show -((q + 1 : ℕ) : ℤ) - 100 = (-(q : ℤ) - 100) - 1 by push_cast; ring,
      zpow_sub₀ two_ne_zero]; norm_num
  linarith [zpow_pos (zero_lt_two (α := ℝ)) (-(q : ℤ) - 100)]

/-- **Item 5 inductive closure (`gkdv.tex`, Section 5.5, L3273–3352):**
given smooth $u, E$ with finite Fourier support of $u$, temporal support of $E$ in $[0, 1]$,
$\|E\|_{\dot{\mathbb{A}}^{-s}_{x,t}} < 2^{-q-200}$, and the Item 5 bound for $u$, there exist
$A \ge 2 \|E\|_{\mathbb{A}^0_{x,t}} + 1$ and $N_0 \in \mathbb{N}$ (chosen after $A$) so that
$u + w_{q+1}$ satisfies Item 5 at stage $q + 1$ for all $N \ge N_0$ and admissible $h$. -/
theorem exists_A_and_N_item5_step {k q : ℕ} (hk : 2 ≤ k) {σ s C : ℝ} (hσ : σ ^ 2 = 1)
    (hs : 1 < s) (u E : SmoothSpacetimeFun)
    (hu_supp : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0)
    (hE_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, E.eval t = 0)
    (hE_err : dotWienerSTNorm (-s) E.toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200))
    (hC : absSummableProductSum k (-s) (fun _ ↦ u.toTimeCoeff) < C - (2 : ℝ) ^ (-(q : ℤ) - 100)) :
    ∃ (A : ℝ) (hA : ∀ t x, 0 < A - σ * E.liftFun t x),
      2 * wienerSTNorm 0 E.toTimeCoeff + 1 ≤ A ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
        let w := stageIncrement k q N (amplitudeFun k σ A E hA) h hh
        IsAbsSummableProduct k (-s) (fun _ ↦ (u.add w).toTimeCoeff) ∧
          absSummableProductSum k (-s) (fun _ ↦ (u.add w).toTimeCoeff) <
            C - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
  obtain ⟨A₀, hA₀_ge, hstep⟩ := exists_A0_and_N_item5_step hk hσ hs u E hu_supp hE_err hC
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hA₀_pos : ∀ t x : ℝ, 0 < A₀ - σ * E.liftFun t x := fun t x ↦ by
    have hE_le : |E.liftFun t x| ≤ wienerSTNorm 0 E.toTimeCoeff := by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simpa [SmoothSpacetimeFun.eval_coe] using E.abs_eval_le_wienerSTNorm_zero ⟨t, ht⟩ x
      · rw [show E.liftFun t x = 0 by
          simpa [SmoothSpacetimeFun.eval_coe] using congrFun (hE_supp t ht) (x : UnitCircle),
          abs_zero]; exact wienerSTNorm_nonneg 0 E.toTimeCoeff
    have : |σ * E.liftFun t x| ≤ wienerSTNorm 0 E.toTimeCoeff := by
      rw [abs_mul, hσ_abs, one_mul]; exact hE_le
    linarith [le_abs_self (σ * E.liftFun t x), wienerSTNorm_nonneg 0 E.toTimeCoeff,
      (le_max_left _ _).trans hA₀_ge]
  exact ⟨A₀, hA₀_pos, (le_max_left _ _).trans hA₀_ge, hstep A₀ le_rfl hA₀_pos⟩

end Papers.arxiv_2606_06916

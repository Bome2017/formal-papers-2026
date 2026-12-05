module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, "Failure of
   Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II", arXiv:2610.06728v1,
   https://arxiv.org/abs/2610.06728v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06728.AuxiliaryIntegral
public import Papers.arxiv_2610_06728.BohrAndNehari
public import Papers.arxiv_2610_06728.HankelBlockNorm

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Main Theorem: Failure of Nehari's Theorem for $S^p$ Hankel Operators ($p > 4$)

This module completes the proof of Theorem 1 in Konstantinos Bampouras, *Failure of Nehari's
Theorem for Multiplicative Hankel Forms in Schatten Classes II* (`arXiv:2610.06728`), under
standard Lean axioms:

1. **Duality lower bound `\eqref{eq3}` (`integral_bampourasFt_ge`)**: pairing `bampourasPhitHardy`
   and `bampourasFtHardy` via `brevigPerfekt_duality_of_finite` gives
   `(1 + t^2) / (1 + t^(2p) + (2^m - 2)t^p)^(1/p) ≤ ∫ ‖F_t‖`.
2. **Mellin amplification and $m \to \infty$ (`integral_bampourasL_rpow_le`)**: combining
   `\eqref{eq3}` with `bampourasI_mul_moment_le` and `exists_eta_bampourasI_pos` yields
   `\eqref{eq8}`, `∫ ‖L‖^κ ≤ 2^(κ/p)` for `2 < κ < 4` and `1 ≤ N`.
3. **Limits $\kappa \to 4^-$ and $N \to \infty$ (`two_sub_inv_le_two_rpow`, `thm_main`,
   `thm_main_multiplicative`)**: dominated convergence with `integral_bampourasL_pow_four` gives
   `2 - 1 / N ≤ 2^(4/p)` for all `N ≥ 1`, contradicting `p > 4` as `N → ∞`. Both the Hardy-space
   Hankel operator theorem (`thm_main`) and its Bohr-equivalent multiplicative Hankel form
   corollary on $\ell^2(\mathbb{N}_+)$ (`thm_main_multiplicative`) are proved.

## Main declarations

- `Papers.«arxiv-2610.06728».integral_bampourasFt_ge`.
- `Papers.«arxiv-2610.06728».integral_bampourasL_rpow_le`.
- `Papers.«arxiv-2610.06728».two_sub_inv_le_two_rpow`.
- `Papers.«arxiv-2610.06728».thm_main`, `Papers.«arxiv-2610.06728».thm_main_multiplicative`.

## Source correspondence

- `TorusSchatten.tex` (`arXiv:2610.06728`, Section 1, lines 89–114
  and Theorem 1, lines 147–149; Section 2, lines 157–160, 187–189, and 227–236).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2610_06728

/-! ### 1. Duality Lower Bound `\eqref{eq3}` and Mellin Amplification `\eqref{eq8}` -/

/-- Dual $L^1$ lower bound `\eqref{eq3}` for the test function $F_t$ on $\mathbb{T}^{mN}$,
derived from the contradiction hypothesis that every $S^p$ Hankel operator on
$H^2(\mathbb{T}^\infty)$ admits a bounded symbol. -/
theorem integral_bampourasFt_ge {p : ℝ} (hp : 1 ≤ p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T → AdmitsBoundedSymbol T)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (η : ℝ) :
    (1 + t ^ 2) / (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (1 / p) ≤
      ∫ z : Fin m × Fin N → Circle, ‖bampourasFt m N t η z‖ ∂torusHaar (Fin m × Fin N) := by
  have hdual := brevigPerfekt_duality_of_finite hp hNehari
    (bampourasFtHardy m N t η) (bampourasPhitHardy m N t).val
    (hankelOfLInf (Fin m × Fin N) (bampourasPhitLInf m N t))
    (isHankelOperator_hankelOfLInf_bampourasPhit m N t)
    (isSchatten_hankelOfLInf_bampourasPhit m N hm hN ht hp)
  have hinner : ‖⟪(bampourasPhitHardy m N t).val, (bampourasFtHardy m N t η).val⟫_ℂ‖ =
      1 + t ^ 2 := by
    change ‖⟪bampourasPhitHardy m N t, bampourasFtHardy m N t η⟫_ℂ‖ = _
    rw [inner_bampourasPhitHardy_bampourasFtHardy m N hm hN t η, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hint : ∫ z : Fin m × Fin N → Circle,
        ‖((bampourasFtHardy m N t η).val : (Fin m × Fin N → Circle) → ℂ) z‖
        ∂torusHaar (Fin m × Fin N) =
      ∫ z : Fin m × Fin N → Circle, ‖bampourasFt m N t η z‖ ∂torusHaar (Fin m × Fin N) :=
    integral_congr_ae ((coeFn_bampourasFtHardy m N t η).mono fun _ hz ↦ congrArg norm hz)
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hden_pos : 0 < (1 + t ^ (2 * p) + ((2 : ℝ) ^ m - 2) * t ^ p) ^ (1 / p) := by
    refine Real.rpow_pos_of_pos ?_ (1 / p)
    have ht2p := Real.rpow_nonneg ht.le (2 * p)
    have htp := Real.rpow_nonneg ht.le p
    linarith [mul_nonneg (sub_nonneg.mpr h2m) htp]
  rw [hinner, gauge_schatten_hankelOfLInf_bampourasPhit_toReal m N hm hN ht hp, hint] at hdual
  exact (div_le_iff₀ hden_pos).mpr (by simpa only [mul_comm] using hdual)

/-- Moment bound `\eqref{eq8}`: for $p > 4$, $2 < \kappa < 4$, and $N \ge 1$, letting
$m \to \infty$ in the Mellin-amplified duality inequality gives
$\int_{\mathbb{T}^N} |L|^\kappa\,dm_N \le 2^{\kappa/p}$. -/
theorem integral_bampourasL_rpow_le {p : ℝ} (hp : 4 < p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p (by linarith) T → AdmitsBoundedSymbol T)
    {N : ℕ} (hN : 1 ≤ N) {κ : ℝ} (hκ₂ : 2 < κ) (hκ₄ : κ < 4) :
    ∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N) ≤ (2 : ℝ) ^ (κ / p) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨η, hη0, hη1, hI_pos⟩ := exists_eta_bampourasI_pos hκ₂ hκ₄
  let A : ℝ := ∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N)
  let B : ℝ := (2 : ℝ) ^ (κ / p)
  let C : ℝ := 4 / (p - κ) + 1 / κ + 1 / (κ - 2)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos two_pos _
  have hm_bound : ∀ m : ℕ, 1 ≤ m → bampourasI κ η * (A / B) ^ m ≤ C := fun m hm ↦ by
    have hmel := bampourasI_mul_moment_le hm hN hη0.le hη1 hp hκ₂ hκ₄
      (fun t ht ↦ integral_bampourasFt_ge hp1 hNehari hm hN ht η)
    have hBm : (2 : ℝ) ^ ((m : ℝ) * κ / p) = B ^ m := by
      dsimp [B]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (κ / p)) m, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [hBm] at hmel
    calc bampourasI κ η * (A / B) ^ m
        = bampourasI κ η * A ^ m / B ^ m := by rw [div_pow, mul_div_assoc']
      _ ≤ C * B ^ m / B ^ m := div_le_div_of_nonneg_right hmel (pow_pos hB_pos m).le
      _ = C := mul_div_cancel_right₀ C (pow_pos hB_pos m).ne'
  by_contra hlt
  push Not at hlt
  have hratio : 1 < A / B := (one_lt_div hB_pos).mpr hlt
  obtain ⟨m₀, hm₀⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_gt_atTop (C / bampourasI κ η)).exists
  have hlarge := hm_bound (max 1 m₀) (le_max_left 1 m₀)
  have hpow_gt : C / bampourasI κ η < (A / B) ^ max 1 m₀ :=
    lt_of_lt_of_le hm₀ (pow_le_pow_right₀ hratio.le (le_max_right 1 m₀))
  have hbad : C < bampourasI κ η * (A / B) ^ max 1 m₀ := by
    rwa [div_lt_iff₀ hI_pos, mul_comm] at hpow_gt
  linarith

/-! ### 2. Limits $\kappa \to 4^-$, $N \to \infty$, and Main Theorems -/

/-- Fourth-moment lower bound from letting $\kappa \to 4^-$ in `\eqref{eq8}`:
$2 - 1/N \le 2^{4/p}$ for all $N \ge 1$. -/
theorem two_sub_inv_le_two_rpow {p : ℝ} (hp : 4 < p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p (by linarith) T → AdmitsBoundedSymbol T)
    {N : ℕ} (hN : 1 ≤ N) :
    2 - 1 / (N : ℝ) ≤ (2 : ℝ) ^ (4 / p) := by
  have hL_le : ∀ w : Fin N → Circle, ‖bampourasL N w‖ ≤ Real.sqrt (N : ℝ) := fun w ↦ by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [bampourasL_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]
    calc ‖∑ r : Fin N, (w r : ℂ)‖
        ≤ ∑ r : Fin N, ‖(w r : ℂ)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp
      _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hNpos.le).symm
  let M : ℝ := max 1 (Real.sqrt (N : ℝ))
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hL_M : ∀ w : Fin N → Circle, ‖bampourasL N w‖ ≤ M := fun w ↦
    (hL_le w).trans (le_max_right 1 _)
  let l : Filter ℝ := nhdsWithin 4 (Iio 4)
  have hl_ne : l.NeBot := nhdsWithin_Iio_neBot (le_refl 4)
  have hIoo_mem : Ioo (2 : ℝ) 4 ∈ l :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
  have hF_meas : ∀ᶠ κ : ℝ in l,
      AEStronglyMeasurable (fun w : Fin N → Circle ↦ ‖bampourasL N w‖ ^ κ) (torusHaar (Fin N)) := by
    filter_upwards [hIoo_mem] with κ hκ
    exact ((continuous_bampourasL N).norm.rpow_const
      fun _ ↦ Or.inr (by linarith [hκ.1])).aestronglyMeasurable
  have h_bound : ∀ᶠ κ : ℝ in l, ∀ᵐ w ∂torusHaar (Fin N),
      ‖‖bampourasL N w‖ ^ κ‖ ≤ M ^ (4 : ℝ) := by
    filter_upwards [hIoo_mem] with κ hκ
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖bampourasL N w‖ ^ κ
        ≤ M ^ κ := Real.rpow_le_rpow (norm_nonneg _) (hL_M w) (by linarith [hκ.1])
      _ ≤ M ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hκ.2.le
  have h_lim : ∀ᵐ w ∂torusHaar (Fin N),
      Tendsto (fun κ : ℝ ↦ ‖bampourasL N w‖ ^ κ) l (𝓝 (‖bampourasL N w‖ ^ (4 : ℝ))) := by
    refine Eventually.of_forall fun w ↦ ?_
    rcases (norm_nonneg (bampourasL N w)).eq_or_lt with hw0 | hw_pos
    · rw [← hw0, Real.zero_rpow (by norm_num)]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hIoo_mem] with κ hκ
      exact Real.zero_rpow (by linarith [hκ.1])
    · exact ((Real.continuous_const_rpow hw_pos.ne').continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  have h_int_lim : Tendsto
      (fun κ : ℝ ↦ ∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N)) l
      (𝓝 (∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ (4 : ℝ) ∂torusHaar (Fin N))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ (4 : ℝ))
      hF_meas h_bound (integrable_const _) h_lim
  have h_rhs_lim : Tendsto (fun κ : ℝ ↦ (2 : ℝ) ^ (κ / p)) l (𝓝 ((2 : ℝ) ^ (4 / p))) :=
    ((Real.continuous_const_rpow two_ne_zero).comp
      (continuous_id.div_const p)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_ev_le : ∀ᶠ κ : ℝ in l,
      ∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ κ ∂torusHaar (Fin N) ≤ (2 : ℝ) ^ (κ / p) := by
    filter_upwards [hIoo_mem] with κ hκ
    exact integral_bampourasL_rpow_le hp hNehari hN hκ.1 hκ.2
  have h4_le : ∫ w : Fin N → Circle, ‖bampourasL N w‖ ^ (4 : ℝ) ∂torusHaar (Fin N) ≤
      (2 : ℝ) ^ (4 / p) :=
    le_of_tendsto_of_tendsto h_int_lim h_rhs_lim h_ev_le
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    integral_bampourasL_pow_four N hN] using h4_le

/-- **Theorem 1 (Failure of Nehari's theorem for $S^p$ Hankel operators, $p > 4$)**: for every
$p > 4$, there exists a symbol $\phi \in H^2(\mathbb{T}^\infty)$ and a Hankel operator
$T = \Ha_\phi \in S^p(H^2(\mathbb{T}^\infty))$ that does not admit a bounded symbol in
$L^\infty(\mathbb{T}^\infty)$. -/
theorem thm_main {p : ℝ} (hp : 4 < p) :
    ∃ (ϕ : HardySpace ℕ) (T : HardySpace ℕ →L[ℂ] HardySpace ℕ),
      IsHankelOperator T ϕ.val ∧
      TauCeti.IsSchatten p (by linarith) T ∧
      ¬ AdmitsBoundedSymbol T := by
  have hp1 : 1 ≤ p := by linarith
  by_contra hneg
  push Not at hneg
  have hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp1 T → AdmitsBoundedSymbol T := by
    intro T ϕ hT hTs
    let ϕH : HardySpace ℕ := (hardySubmodule ℕ).orthogonalProjectionOnto ϕ
    have hT' : IsHankelOperator T ϕH.val := by
      rw [isHankelOperator_iff] at hT ⊢
      intro α β
      rw [hT α β]
      have hlhs : lpFourierCoeff ϕ (natFinsuppToInt ℕ (α + β)) =
          ⟪(hardyBasis ℕ (α + β) : Lp ℂ 2 (torusHaar ℕ)), ϕ⟫_ℂ := by
        rw [coe_hardyBasis, ← PontryaginDual.coe_hilbertBasis,
          ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply,
          lpFourierCoeff_def, torusFourierCoeff_def, ← PontryaginDual.fourierCoeff_def]
      have hrhs : lpFourierCoeff ϕH.val (natFinsuppToInt ℕ (α + β)) =
          ⟪hardyBasis ℕ (α + β), ϕH⟫_ℂ := by
        rw [← hardyBasis_repr, HilbertBasis.repr_apply_apply]
      rw [hlhs, hrhs]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        (hardyBasis ℕ (α + β)) ϕ).symm
    exact hneg ϕH T hT' hTs
  have h_allN : ∀ N : ℕ, 1 ≤ N → 2 - 1 / (N : ℝ) ≤ (2 : ℝ) ^ (4 / p) :=
    fun N hN ↦ two_sub_inv_le_two_rpow hp hNehari hN
  have htend_N : Tendsto (fun N : ℕ ↦ 2 - 1 / (N : ℝ)) atTop (𝓝 2) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / p) :=
    le_of_tendsto_of_tendsto htend_N tendsto_const_nhds (eventually_atTop.mpr ⟨1, h_allN⟩)
  have h4p_lt : 4 / p < 1 := (div_lt_one (by linarith)).mpr hp
  have h_lt2 : (2 : ℝ) ^ (4 / p) < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two h4p_lt
  linarith

/-- **Multiplicative Hankel form corollary of Theorem 1**: for every $p > 4$, there exists a
sequence $\varrho \in \ell^2(\mathbb{N}_+)$ whose multiplicative Hankel form defines a bounded
Schatten-$p$ operator $M \in S^p(\ell^2(\mathbb{N}_+))$ that is not represented by any bounded
symbol $\psi \in L^\infty(\mathbb{T}^\infty)$ under the Bohr correspondence. -/
theorem thm_main_multiplicative {p : ℝ} (hp : 4 < p) :
    ∃ (ϱ : lp (fun _ : ℕ+ ↦ ℂ) 2)
      (M : lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2),
      TauCeti.IsSchatten p (by linarith) M ∧
      (∀ a b : ℕ+ →₀ ℂ,
        ⟪finitelySupportedToLp b, M (finitelySupportedToLp a)⟫_ℂ =
          multHankelForm (fun n ↦ ϱ n) a b) ∧
      ¬ ∃ ψ : Lp ℂ ∞ (torusHaar ℕ), ∀ a b : ℕ+ →₀ ℂ,
        multHankelForm (fun n ↦ ϱ n) a b =
          ⟪bohrIso (finitelySupportedToLp b),
            hankelOfLInf ℕ ψ (bohrIso (finitelySupportedToLp a))⟫_ℂ := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨ϕ, T, hT, hTs, hno⟩ := thm_main hp
  let ϱ : lp (fun _ : ℕ+ ↦ ℂ) 2 := bohrIso.symm ϕ
  let M : lp (fun _ : ℕ+ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ+ ↦ ℂ) 2 :=
    bohrIso.symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      bohrIso.toLinearIsometry.toContinuousLinearMap
  have hcoeff : ∀ n : ℕ+, lpFourierCoeff ϕ.val (natFinsuppToInt ℕ (bohrExponent n)) = ϱ n := by
    intro n
    dsimp only [ϱ]
    have h1 : bohrIso.symm ϕ n = ⟪lp.single 2 n (1 : ℂ), bohrIso.symm ϕ⟫_ℂ := by
      rw [lp.inner_single_left]
      simp
    rw [h1, ← bohrIso.inner_map_map (lp.single 2 n (1 : ℂ)) (bohrIso.symm ϕ),
      bohrIso.apply_symm_apply, bohrIso_single, one_smul, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr]
  have hM_schatten : TauCeti.IsSchatten p hp1 M := by
    refine TauCeti.OperatorGauge.mem_finiteSubmodule.mpr ?_
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply]
    have hcomp := (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge_comp_le
      bohrIso.symm.toLinearIsometry.toContinuousLinearMap T
      bohrIso.toLinearIsometry.toContinuousLinearMap
    have hlt : (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge T < ∞ := by
      simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
        TauCeti.OperatorGauge.mem_finiteSubmodule.mp hTs
    have hn1 : ‖bohrIso.symm.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr bohrIso.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    have hn2 : ‖bohrIso.toLinearIsometry.toContinuousLinearMap‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr bohrIso.toLinearIsometry.norm_toContinuousLinearMap_le
    calc (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge M
        ≤ ‖bohrIso.symm.toLinearIsometry.toContinuousLinearMap‖ₑ *
            (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge T *
            ‖bohrIso.toLinearIsometry.toContinuousLinearMap‖ₑ := hcomp
      _ ≤ 1 * (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge T * 1 := by gcongr
      _ = (TauCeti.OperatorIdealFamily.schatten ℂ p hp1).gauge T := by simp
      _ < ∞ := hlt
  refine ⟨ϱ, M, hM_schatten, ?_, ?_⟩
  · intro a b
    have hform := inner_hankel_bohrIso_eq_multHankelForm (fun n ↦ ϱ n) ϕ.val hcoeff T hT a b
    dsimp only [M]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
      ← bohrIso.inner_map_map (finitelySupportedToLp b)
        (bohrIso.symm (T (bohrIso (finitelySupportedToLp a)))),
      bohrIso.apply_symm_apply]
    exact hform
  · rintro ⟨ψ, hψ⟩
    apply hno
    rw [admitsBoundedSymbol_iff]
    refine ⟨ψ, ?_⟩
    refine HilbertBasis.ext_inner_apply (hardyBasis ℕ) (hardyBasis ℕ) fun α β ↦ ?_
    let m := bohrExponent.symm α
    let n := bohrExponent.symm β
    have hsingle (k : ℕ+) : finitelySupportedToLp (Finsupp.single k 1) = lp.single 2 k 1 := by
      ext j
      simp [finitelySupportedToLp_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hm : hardyBasis ℕ α = bohrIso (finitelySupportedToLp (Finsupp.single m 1)) := by
      rw [hsingle, bohrIso_single, one_smul]
      simp [m]
    have hn : hardyBasis ℕ β = bohrIso (finitelySupportedToLp (Finsupp.single n 1)) := by
      rw [hsingle, bohrIso_single, one_smul]
      simp [n]
    rw [hm, hn, inner_hankel_bohrIso_eq_multHankelForm (fun k ↦ ϱ k) ϕ.val hcoeff T hT,
      hψ (Finsupp.single n 1) (Finsupp.single m 1)]

end Papers.arxiv_2610_06728

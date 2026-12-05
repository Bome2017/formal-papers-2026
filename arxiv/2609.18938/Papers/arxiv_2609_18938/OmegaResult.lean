module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyu Yang, Shengbo Zhao, "An Omega result
   for partial sums of the Riemann zeta function", arXiv:2609.18938,
   https://arxiv.org/abs/2609.18938. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.Dickman
public import PaperLib.NumberTheory.SmoothNumbers.Laplace
public import Papers.arxiv_2609_18938.ResonanceIntegrals
public import Papers.arxiv_2609_18938.SmoothDirichletSum

import PaperLib.NumberTheory.SmoothNumbers.Asymptotics
import PaperLib.NumberTheory.SmoothNumbers.UniformAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Omega Results for Partial Sums of the Riemann Zeta Function

This module completes the formalization of Yang and Zhao (`arXiv:2609.18938`), proving:
* Lemma 1 (`lemma_1_smooth_counting`, ): Tenenbaum's uniform smooth counting
  formula $\Psi(x, y) = x \rho(\log x / \log y) + O(x / \log y)$ for $x \ge y \ge 2$.
* Resonance maximum inequality (`sSup_norm_zetaPartialSum_ge_of_resonance`, `\eqref{max}`):
  combining the truncated and full-line resonance integrals $M_1, M_2, I_1, I_2$.
* Theorem 1 (`omega_zetaPartialSum_one_line` and `omega_zetaPartialSum_one_line_sSup`,
  ): the uniform $1$-line Omega result for
  $\max_{T^\theta \le t \le T} |\zeta_N(1+it)|$.
* Large-$B$ and $B = 1$ corollaries (`omega_zetaPartialSum_one_line_large_B`,
  `omega_zetaPartialSum_one_line_B_one`): approaching
  $(e^\gamma - \varepsilon)(\log_2 T + \log_3 T)$ and reducing to $\log N - C_\theta$ for
  $N \in [2, \log T \log_2 T]$.
* Critical-strip analogue (`omega_zetaPartialSum_critical_strip` and
  `omega_zetaPartialSum_critical_strip_sSup`): the Section 4 lower bound for $\sigma \in (0, 1)$.
* Non-vacuity (`omega_zetaPartialSum_nonvacuous`): joint satisfiability of the hypotheses and
  nonemptiness of the $N$- and $t$-intervals.

## Main declarations

* `lemma_1_smooth_counting`
* `sSup_norm_zetaPartialSum_ge_of_resonance`
* `omega_zetaPartialSum_one_line_sSup`, `omega_zetaPartialSum_one_line`
* `omega_zetaPartialSum_one_line_large_B`, `omega_zetaPartialSum_one_line_B_one`
* `omega_zetaPartialSum_critical_strip_sSup`, `omega_zetaPartialSum_critical_strip`
* `omega_zetaPartialSum_nonvacuous`

## Source correspondence

* Section 1 (`main.tex`, , lines 191--218): `omega_zetaPartialSum_one_line`,
  `omega_zetaPartialSum_one_line_sSup`, `omega_zetaPartialSum_one_line_large_B`,
  `omega_zetaPartialSum_one_line_B_one`.
* Section 2 (, , lines 232--243): `lemma_1_smooth_counting`.
* Section 3 (, `\eqref{max}`, lines 281, 319--322, 469--480):
  `sSup_norm_zetaPartialSum_ge_of_resonance`, `omega_zetaPartialSum_one_line`.
* Section 4 (, lines 485--492): `omega_zetaPartialSum_critical_strip`,
  `omega_zetaPartialSum_critical_strip_sSup`.
  Note: in Section 3, `\eqref{M2I2}` writes `2 M_2 = I_2 + O(...)` whereas conjugate symmetry
  gives `2 Re(M_2) = I_2 + O(...)`, which suffices verbatim via `Re(M_2) ≤ |M_2|`; similarly,
  line 474 writes $N \le X^B$ whereas $X = \eta \log T \log_2 T$ with $\eta < 1/4$ is handled by
  applying `exists_abs_resonatorDirichletSum_sub_log_mul_integral_le` at exponent $2B$ for
  large $T$.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2609_18938

/-! ### 1. Lemma 1 and Resonance Maximum-Principle Inequality -/

/-- Tenenbaum's uniform smooth counting estimate: there exists $C > 0$ such that for all
$x \ge y \ge 2$,
$\lvert \lvert \mathcal{S}(x, y) \rvert - x \rho(\log x / \log y) \rvert \le C (x / \log y)$. -/
theorem lemma_1_smooth_counting :
    ∃ C > 0, ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      |((Nat.smoothUpToReal x y).card : ℝ) - x * dickmanRho (Real.log x / Real.log y)| ≤
        C * (x / Real.log y) :=
  Nat.exists_abs_card_smoothUpToReal_sub_mul_dickmanRho_le_div_log

/-- General resonance maximum-principle inequality comparing $\mathrm{Re}(I_2) / I_1$ with
$\mathrm{Re}(M_2) / M_1 \le \sup_{T^\theta \le t \le T} \lVert \zeta_N(\sigma + i t) \rVert$. -/
theorem sSup_norm_zetaPartialSum_ge_of_resonance {θ ε T σ N K : ℝ}
    (hθ1 : θ < 1) (hε1 : 2 * ((1 - θ) / 4) + ε ≤ 1) (hT : Real.exp 12 ≤ T)
    (hR : ∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε))
    (hK0 : 0 ≤ K) (hZ : ∀ t : ℝ, ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K)
    (hE : 2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 ≤ resonanceFullDenomInt θ T / 2) :
    (resonanceFullNumInt θ T σ N).re / resonanceFullDenomInt θ T -
        4 * K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2) / resonanceFullDenomInt θ T ≤
      sSup ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) ''
        Set.Icc (T ^ θ) T) := by
  have hT_gt1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  set M₁ : ℝ := resonanceDenomInt θ T
  set M₂ : ℂ := resonanceNumInt θ T σ N
  set I₁ : ℝ := resonanceFullDenomInt θ T
  set I₂ : ℂ := resonanceFullNumInt θ T σ N
  set E : ℝ := 2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2
  have hE_nonneg : 0 ≤ E := by
    have : 0 ≤ T ^ (θ + 2 * ((1 - θ) / 4) + ε) := Real.rpow_nonneg hT_pos.le _
    dsimp [E]; linarith
  have hM₁_pos : 0 < M₁ := resonanceDenomInt_pos hθ1 hT_gt1
  have hI₁_pos : 0 < I₁ := resonanceFullDenomInt_pos θ hT_gt1
  have hS_ge : M₂.re / M₁ ≤ sSup
      ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) '' Set.Icc (T ^ θ) T) :=
    ((div_le_div_iff_of_pos_right hM₁_pos).mpr (Complex.re_le_norm M₂)).trans
      (norm_resonanceNumInt_div_le_sSup hθ1 hT_gt1 σ N)
  have hE₁ : |I₁ - 2 * M₁| ≤ E :=
    abs_resonanceFullDenomInt_sub_two_mul_le hε1 hT hR
  have hE₂_norm : ‖I₂ - ((2 * M₂.re : ℝ) : ℂ)‖ ≤ K * E := by
    have h := norm_resonanceFullNumInt_sub_two_mul_re_le hε1 hT hR hK0 hZ
    have hrhs : 2 * K * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 * K = K * E := by dsimp [E]; ring
    exact h.trans_eq hrhs
  have hE₂ : |I₂.re - 2 * M₂.re| ≤ K * E := by
    have hre : I₂.re - 2 * M₂.re = (I₂ - ((2 * M₂.re : ℝ) : ℂ)).re := by simp
    rw [hre]; exact (Complex.abs_re_le_norm _).trans hE₂_norm
  have hI₂_le : |I₂.re / I₁| ≤ K := by
    rw [abs_div, abs_of_pos hI₁_pos, div_le_iff₀ hI₁_pos]
    exact (Complex.abs_re_le_norm I₂).trans (norm_resonanceFullNumInt_le_mul hT_gt1 hZ)
  have h2M₁_ge : I₁ / 2 ≤ 2 * M₁ := by
    have h1 : I₁ - 2 * M₁ ≤ E := (le_abs_self _).trans hE₁
    linarith
  have hdiff_eq : I₂.re / I₁ - M₂.re / M₁ =
      ((I₂.re - 2 * M₂.re) - (I₁ - 2 * M₁) * (I₂.re / I₁)) / (2 * M₁) := by
    field_simp [hI₁_pos.ne', hM₁_pos.ne']; ring
  have hdiff_le : |I₂.re / I₁ - M₂.re / M₁| ≤ 4 * K * E / I₁ := by
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos two_pos hM₁_pos)]
    have hnum : |(I₂.re - 2 * M₂.re) - (I₁ - 2 * M₁) * (I₂.re / I₁)| ≤ 2 * K * E := by
      calc |(I₂.re - 2 * M₂.re) - (I₁ - 2 * M₁) * (I₂.re / I₁)|
          ≤ |I₂.re - 2 * M₂.re| + |(I₁ - 2 * M₁) * (I₂.re / I₁)| := abs_sub _ _
        _ = |I₂.re - 2 * M₂.re| + |I₁ - 2 * M₁| * |I₂.re / I₁| := by rw [abs_mul]
        _ ≤ K * E + E * K := add_le_add hE₂ (mul_le_mul hE₁ hI₂_le (abs_nonneg _) hE_nonneg)
        _ = 2 * K * E := by ring
    calc |(I₂.re - 2 * M₂.re) - (I₁ - 2 * M₁) * (I₂.re / I₁)| / (2 * M₁)
        ≤ (2 * K * E) / (2 * M₁) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * K * E) / (I₁ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2M₁_ge
      _ = 4 * K * E / I₁ := by ring
  have hsub : I₂.re / I₁ - 4 * K * E / I₁ ≤ M₂.re / M₁ := by
    linarith [(abs_le.mp hdiff_le).2]
  exact hsub.trans hS_ge

/-! ### 2. Large-$T$ Resonance and Iterated-Logarithm Technical Lemmas -/

private lemma exists_norm_zetaPartialSum_eq_sSup {θ T σ N : ℝ} (hθ1 : θ < 1) (hT : 1 < T) :
    ∃ t ∈ Set.Icc (T ^ θ) T,
      sSup ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) ''
          Set.Icc (T ^ θ) T) =
        ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ := by
  have hle : T ^ θ ≤ T := (Real.rpow_lt_rpow_of_exponent_lt hT hθ1).le.trans_eq (Real.rpow_one T)
  have hne : (Set.Icc (T ^ θ) T).Nonempty := ⟨T, hle, le_rfl⟩
  obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_norm_zetaPartialSum_vertical N (σ : ℂ)).continuousOn
  have hbdd : BddAbove ((fun x : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (x : ℂ))‖) ''
      Set.Icc (T ^ θ) T) :=
    (isCompact_Icc.image (continuous_norm_zetaPartialSum_vertical N (σ : ℂ))).bddAbove
  refine ⟨t, ht, le_antisymm ?_ (le_csSup hbdd (Set.mem_image_of_mem _ ht))⟩
  exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact htmax hx)

private lemma exists_iterated_log_threshold (θ B : ℝ) (hθ1 : θ < 1) (hB : 1 ≤ B) :
    ∃ T₁ ≥ Real.exp 12, ∀ T ≥ T₁,
      let η : ℝ := (1 - θ) / 4
      let L : ℝ := Real.log (Real.log T) + Real.log (Real.log (Real.log T))
      let X : ℝ := resonatorCutoff θ T
      1 < T ∧ 0 < Real.log T ∧ 0 < Real.log (Real.log T) ∧ 0 < Real.log (Real.log (Real.log T)) ∧
        0 < L ∧ 2 ≤ X ∧ Real.log (Real.log T) ≤ Real.log X ∧ L / 2 ≤ Real.log X ∧
        Real.log X = Real.log η + L ∧
        Real.log (Real.log T * Real.log (Real.log T)) = L ∧
        Real.log T * Real.log (Real.log T) ≤ (Real.log T) ^ 2 ∧
        2 ≤ (Real.log T * Real.log (Real.log T)) ^ B ∧
        (Real.log T * Real.log (Real.log T)) ^ B ≤ X ^ (2 * B) := by
  set η : ℝ := (1 - θ) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set a : ℝ := max 1 |Real.log η|
  set T₁ : ℝ := max (Real.exp 12) (Real.exp (Real.exp (Real.exp a)))
  refine ⟨T₁, le_max_left _ _, fun T hT ↦ ?_⟩
  have hT12 : Real.exp 12 ≤ T := (le_max_left _ _).trans hT
  have hTa : Real.exp (Real.exp (Real.exp a)) ≤ T := (le_max_right _ _).trans hT
  have hT_gt1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT12
  have hlogT_ge : Real.exp (Real.exp a) ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos _) hTa; rwa [Real.log_exp] at h
  have hllT_ge : Real.exp a ≤ Real.log (Real.log T) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogT_ge; rwa [Real.log_exp] at h
  have hlllT_ge : a ≤ Real.log (Real.log (Real.log T)) := by
    have h := Real.log_le_log (Real.exp_pos _) hllT_ge; rwa [Real.log_exp] at h
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha_abs : |Real.log η| ≤ a := le_max_right _ _
  have hlllT_pos : 0 < Real.log (Real.log (Real.log T)) := by linarith
  have hllT_gt2 : 2 < Real.log (Real.log T) := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have h2 : Real.exp 1 ≤ Real.exp a := Real.exp_le_exp.mpr ha1
    linarith
  have hllT_pos : 0 < Real.log (Real.log T) := by linarith
  have hlogT_gt2 : 2 < Real.log T := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp a) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp a])
    linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlll_le_ll : Real.log (Real.log (Real.log T)) ≤ Real.log (Real.log T) := by
    linarith [Real.log_le_sub_one_of_pos hllT_pos]
  have hll_le_l : Real.log (Real.log T) ≤ Real.log T := by
    linarith [Real.log_le_sub_one_of_pos hlogT_pos]
  set L : ℝ := Real.log (Real.log T) + Real.log (Real.log (Real.log T))
  set X : ℝ := resonatorCutoff θ T
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hlog_prod : Real.log (Real.log T * Real.log (Real.log T)) = L := by
    rw [Real.log_mul hlogT_pos.ne' hllT_pos.ne']
  have hX_eq : X = η * (Real.log T * Real.log (Real.log T)) := by
    dsimp [X]; rw [resonatorCutoff_def, mul_assoc]
  have hX_pos : 0 < X := by rw [hX_eq]; positivity
  have hlogX_eq : Real.log X = Real.log η + L := by
    rw [hX_eq, Real.log_mul hη_pos.ne' (mul_pos hlogT_pos hllT_pos).ne', hlog_prod]
  have hlogη_lb : -|Real.log η| ≤ Real.log η := neg_abs_le (Real.log η)
  have hllT_le_logX : Real.log (Real.log T) ≤ Real.log X := by
    rw [hlogX_eq]; dsimp [L]; linarith
  have hL_half_le_logX : L / 2 ≤ Real.log X := by
    have h2abs : 2 * |Real.log η| ≤ L := by dsimp [L]; linarith
    rw [hlogX_eq]; linarith
  have hX_ge2 : 2 ≤ X := by
    have h1 : Real.log 2 < Real.log X := by
      have hlog2_lt : Real.log 2 < 2 := by
        linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    exact ((Real.log_lt_log_iff two_pos hX_pos).mp h1).le
  have hprod_le_sq : Real.log T * Real.log (Real.log T) ≤ (Real.log T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hll_le_l hlogT_pos.le
  have hprod_ge2 : 2 ≤ Real.log T * Real.log (Real.log T) := by nlinarith
  have hpow_ge2 : 2 ≤ (Real.log T * Real.log (Real.log T)) ^ B := by
    calc (2 : ℝ) ≤ Real.log T * Real.log (Real.log T) := hprod_ge2
      _ = (Real.log T * Real.log (Real.log T)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log T * Real.log (Real.log T)) ^ B :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  have hpow_le_X : (Real.log T * Real.log (Real.log T)) ^ B ≤ X ^ (2 * B) := by
    have hB_nn : 0 ≤ B := by linarith
    have hexp_le : B * Real.log (Real.log T * Real.log (Real.log T)) ≤ (2 * B) * Real.log X := by
      rw [hlog_prod]
      calc B * L = (2 * B) * (L / 2) := by ring
        _ ≤ (2 * B) * Real.log X := mul_le_mul_of_nonneg_left hL_half_le_logX (by positivity)
    rw [Real.rpow_def_of_pos (mul_pos hlogT_pos hllT_pos), Real.rpow_def_of_pos hX_pos,
      mul_comm _ B, mul_comm _ (2 * B)]
    exact Real.exp_le_exp.mpr hexp_le
  exact ⟨hT_gt1, hlogT_pos, hllT_pos, hlllT_pos, hL_pos, hX_ge2, hllT_le_logX, hL_half_le_logX,
    hlogX_eq, hlog_prod, hprod_le_sq, hpow_ge2, hpow_le_X⟩

private lemma exists_resonance_large_T_bounds {θ p C_K : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hCK : 0 < C_K) :
    ∃ T₂ ≥ Real.exp 12, ∀ T ≥ T₂,
      let ε : ℝ := (1 - θ) / 8
      (2 * ((1 - θ) / 4) + ε ≤ 1) ∧
      (∀ t : ℝ, ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε)) ∧
      2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 ≤ resonanceFullDenomInt θ T / 2 ∧
      ∀ K : ℝ, 0 ≤ K → K ≤ C_K * (Real.log T) ^ p →
        4 * K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2) / resonanceFullDenomInt θ T ≤ 1 := by
  set ε : ℝ := (1 - θ) / 8
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : 2 * ((1 - θ) / 4) + ε ≤ 1 := by dsimp [ε]; linarith
  set δ : ℝ := 3 * (1 - θ) / 8
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have h1δ_pos : 0 < 1 - δ := by dsimp [δ]; linarith
  have hexp_eq : θ + 2 * ((1 - θ) / 4) + ε = 1 - δ := by dsimp [ε, δ]; ring
  obtain ⟨T_R, _, hR⟩ := exists_norm_resonator_sq_le_rpow hθ0 hθ1 hε0
  have hlim1 : Tendsto (fun T : ℝ ↦ Real.log T / T ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hδ0).tendsto_div_nhds_zero.congr fun T ↦ by
      rw [Real.rpow_one]
  have hlim2 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (p + 1) / T ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (p + 1) hδ0).tendsto_div_nhds_zero
  obtain ⟨T_e1, hT_e1⟩ := Metric.tendsto_atTop.mp hlim1 (Real.sqrt (2 * Real.pi) / 8)
    (by positivity)
  obtain ⟨T_e2, hT_e2⟩ := Metric.tendsto_atTop.mp hlim2
    (Real.sqrt (2 * Real.pi) / (16 * C_K)) (by positivity)
  refine ⟨max (max (Real.exp 12) T_R) (max T_e1 T_e2),
    (le_max_left _ _).trans (le_max_left _ _), fun T hT ↦ ?_⟩
  have hT12 : Real.exp 12 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_R : T_R ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_e1_le : T_e1 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT_e2_le : T_e2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT_gt1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT12
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hTδ_pos : 0 < T ^ δ := Real.rpow_pos_of_pos hT_pos δ
  have hpow_ge1 : 1 ≤ T ^ (1 - δ) := Real.one_le_rpow hT_gt1.le h1δ_pos.le
  have hE_ub : 2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 ≤ 4 * T ^ (1 - δ) := by
    rw [hexp_eq]; linarith
  have hI₁_lb : Real.sqrt (2 * Real.pi) * (T / Real.log T) ≤ resonanceFullDenomInt θ T :=
    resonanceFullDenomInt_ge θ hT_gt1
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsub1 : Real.log T / T ^ δ ≤ Real.sqrt (2 * Real.pi) / 8 := by
    have hd := hT_e1 T hT_e1_le; rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have hsub2 : (Real.log T) ^ (p + 1) / T ^ δ ≤ Real.sqrt (2 * Real.pi) / (16 * C_K) := by
    have hd := hT_e2 T hT_e2_le; rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have hT_split : T ^ (1 - δ) / (T / Real.log T) = Real.log T / T ^ δ := by
    have h1 : T ^ (1 - δ) = T * (T ^ δ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hT_pos, Real.rpow_one, Real.rpow_neg hT_pos.le]
    rw [h1]; field_simp [hT_pos.ne', hlogT_pos.ne', hTδ_pos.ne']
  have hE_le : 2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2 ≤ resonanceFullDenomInt θ T / 2 := by
    have h4 : 4 * T ^ (1 - δ) ≤ (Real.sqrt (2 * Real.pi) / 2) * (T / Real.log T) := by
      rw [← div_le_iff₀ (div_pos hT_pos hlogT_pos), mul_div_assoc, hT_split]
      linarith
    linarith
  refine ⟨hε1, hR T hT_R, hE_le, fun K hK0 hK_le ↦ ?_⟩
  have hI₁_pos : 0 < resonanceFullDenomInt θ T := resonanceFullDenomInt_pos θ hT_gt1
  have hrpow_mul : (Real.log T) ^ p * Real.log T = (Real.log T) ^ (p + 1) := by
    rw [Real.rpow_add hlogT_pos, Real.rpow_one]
  calc 4 * K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + ε) + 2) / resonanceFullDenomInt θ T
      ≤ 4 * (C_K * (Real.log T) ^ p) * (4 * T ^ (1 - δ)) /
          (Real.sqrt (2 * Real.pi) * (T / Real.log T)) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hE_ub
            (by positivity) (by positivity))
          (mul_pos hpi_pos (div_pos hT_pos hlogT_pos)) hI₁_lb
    _ = (16 * C_K / Real.sqrt (2 * Real.pi)) *
          ((Real.log T) ^ p * (T ^ (1 - δ) / (T / Real.log T))) := by ring
    _ = (16 * C_K / Real.sqrt (2 * Real.pi)) * ((Real.log T) ^ (p + 1) / T ^ δ) := by
        rw [hT_split, mul_div_assoc', hrpow_mul]
    _ ≤ (16 * C_K / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) / (16 * C_K)) :=
        mul_le_mul_of_nonneg_left hsub2 (by positivity)
    _ = 1 := by field_simp [hpi_pos.ne', hCK.ne']

/-! ### 3. Theorem 1 and Its Corollaries (`1`-Line Omega Results) -/

/-- Uniform $1$-line $\Omega$-lower bound ($\sup$-form): for fixed $0 < \theta < 1$ and
$B \ge 1$, there exist $C_{\theta, B} > 0$ and $T_0 > 1$ such that for all $T \ge T_0$ and all
$2 \le N \le (\log T \log_2 T)^B$,
$$\sup_{T^\theta \le t \le T} \lVert \zeta_N(1 + i t) \rVert \ge
  (\log_2 T + \log_3 T) \int_0^{\frac{\log N}{\log_2 T + \log_3 T}} \rho(u)\,\mathrm{d}u
  - C_{\theta, B}.$$ -/
theorem omega_zetaPartialSum_one_line_sSup {θ B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 ≤ B) :
    ∃ C > 0, ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀, ∀ N : ℝ,
      2 ≤ N → N ≤ (Real.log T * Real.log (Real.log T)) ^ B →
      (Real.log (Real.log T) + Real.log (Real.log (Real.log T))) *
          (∫ u in (0 : ℝ)..(Real.log N /
            (Real.log (Real.log T) + Real.log (Real.log (Real.log T)))), dickmanRho u) -
          C ≤
        sSup ((fun t : ℝ ↦ ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖) ''
          Set.Icc (T ^ θ) T) := by
  set η : ℝ := (1 - θ) / 4
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_abs_resonatorDirichletSum_sub_log_mul_integral_le (B := 2 * B) (by linarith)
  obtain ⟨T₁, hT₁_12, hT₁⟩ := exists_iterated_log_threshold θ B hθ1 hB
  obtain ⟨T₂, _, hT₂⟩ := exists_resonance_large_T_bounds (p := 1) (C_K := 1 + 2 * B) hθ0 hθ1
    (by linarith)
  set C : ℝ := C₁ + 4 * B * |Real.log η| + 1
  have hC_pos : 0 < C := by positivity
  have hT₀_gt1 : 1 < max T₁ T₂ := lt_of_lt_of_le
    (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT₁_12) (le_max_left T₁ T₂)
  refine ⟨C, hC_pos, max T₁ T₂, hT₀_gt1, fun T hT N hN2 hNB ↦ ?_⟩
  obtain ⟨hT_gt1, hlogT_pos, hllT_pos, _, hL_pos, hX_ge2, _, hL_half, hlogX_eq, hlog_prod,
    hprod_sq, _, hpow_X⟩ := hT₁ T ((le_max_left T₁ T₂).trans hT)
  obtain ⟨hε1, hR, hE_le, hres_err⟩ := hT₂ T ((le_max_right T₁ T₂).trans hT)
  have hT12 : Real.exp 12 ≤ T := hT₁_12.trans ((le_max_left T₁ T₂).trans hT)
  set L : ℝ := Real.log (Real.log T) + Real.log (Real.log (Real.log T))
  set X : ℝ := resonatorCutoff θ T
  have hX_gt1 : 1 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := (Real.log_pos (by linarith)).le
  set K : ℝ := 1 + Real.log N
  have hK0 : 0 ≤ K := by dsimp [K]; linarith
  have hZ : ∀ t : ℝ, ‖zetaPartialSum N ((1 : ℝ) + Complex.I * (t : ℂ))‖ ≤ K := fun t ↦
    norm_zetaPartialSum_one_add_mul_I_le hN1 t
  have hN_sq : N ≤ (Real.log T ^ 2) ^ B :=
    hNB.trans (Real.rpow_le_rpow (mul_pos hlogT_pos hllT_pos).le hprod_sq (by linarith))
  have hN_rpow : N ≤ (Real.log T) ^ (2 * B) := by
    have hrpow : (Real.log T ^ 2) ^ B = (Real.log T) ^ (2 * B) := by
      rw [← Real.rpow_natCast (Real.log T) 2, ← Real.rpow_mul hlogT_pos.le, Nat.cast_ofNat]
    exact hN_sq.trans_eq hrpow
  have hlogN_le_sq : Real.log N ≤ 2 * B * Real.log T := by
    have h1 : Real.log N ≤ Real.log ((Real.log T) ^ (2 * B)) := Real.log_le_log hN_pos hN_rpow
    rw [Real.log_rpow hlogT_pos] at h1
    have hll_le : Real.log (Real.log T) ≤ Real.log T := by
      linarith [Real.log_le_sub_one_of_pos hlogT_pos]
    calc Real.log N ≤ 2 * B * Real.log (Real.log T) := h1
      _ ≤ 2 * B * Real.log T := mul_le_mul_of_nonneg_left hll_le (by positivity)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 12) hT12; rw [Real.log_exp] at h; linarith
  have hK_le : K ≤ (1 + 2 * B) * (Real.log T) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; dsimp [K]; linarith
  have hmax_bd := sSup_norm_zetaPartialSum_ge_of_resonance hθ1 hε1 hT12 hR hK0 hZ hE_le
  simp only [Complex.ofReal_one] at hmax_bd
  have herr_le : 4 * K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + (1 - θ) / 8) + 2) /
      resonanceFullDenomInt θ T ≤ 1 := hres_err K hK0 hK_le
  have hI2_ge : resonatorDirichletSum X N ≤
      (resonanceFullNumInt θ T 1 N).re / resonanceFullDenomInt θ T := by
    have h := re_resonanceFullNumInt_div_ge θ hT_gt1 1 N
    rwa [← resonatorDirichletSumSigma_def, resonatorDirichletSumSigma_one] at h
  set uX : ℝ := Real.log N / Real.log X
  set uL : ℝ := Real.log N / L
  have hD_ge : Real.log X * (∫ u in (0 : ℝ)..uX, dickmanRho u) - C₁ ≤
      resonatorDirichletSum X N := by
    have h := (abs_le.mp (hC₁ X hX_ge2 N hN1 (hNB.trans hpow_X))).1
    linarith
  have huX_nn : 0 ≤ uX := div_nonneg hlogN_nn hlogX_pos.le
  have huL_le_B : uL ≤ B := by
    rw [div_le_iff₀ hL_pos, ← hlog_prod, ← Real.log_rpow (mul_pos hlogT_pos hllT_pos)]
    exact Real.log_le_log hN_pos hNB
  have huX_le_2B : uX ≤ 2 * B := by
    have h1 : Real.log N ≤ B * L := by
      have := (div_le_iff₀ hL_pos).mp huL_le_B; linarith
    rw [div_le_iff₀ hlogX_pos]
    calc Real.log N ≤ B * L := h1
      _ = (2 * B) * (L / 2) := by ring
      _ ≤ (2 * B) * Real.log X := mul_le_mul_of_nonneg_left hL_half (by positivity)
  have hint_pos : 0 ≤ ∫ u in (0 : ℝ)..uX, dickmanRho u :=
    intervalIntegral.integral_nonneg huX_nn fun u _ ↦ dickmanRho_nonneg u
  have hint_le_2B : ∫ u in (0 : ℝ)..uX, dickmanRho u ≤ 2 * B := by
    have h1 : ∫ u in (0 : ℝ)..uX, dickmanRho u ≤ ∫ _u in (0 : ℝ)..uX, (1 : ℝ) :=
      intervalIntegral.integral_mono_on huX_nn (continuous_dickmanRho.intervalIntegrable 0 uX)
        intervalIntegrable_const fun u _ ↦ dickmanRho_le_one u
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    exact h1.trans huX_le_2B
  have hshift1 : |(Real.log X - L) * ∫ u in (0 : ℝ)..uX, dickmanRho u| ≤ 2 * B * |Real.log η| := by
    rw [abs_mul, show Real.log X - L = Real.log η by linarith,
      abs_of_nonneg hint_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hint_le_2B (abs_nonneg _)
  have hsub_int : (∫ u in (0 : ℝ)..uX, dickmanRho u) - (∫ u in (0 : ℝ)..uL, dickmanRho u) =
      ∫ u in uL..uX, dickmanRho u := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (continuous_dickmanRho.intervalIntegrable 0 uL)
      (continuous_dickmanRho.intervalIntegrable uL uX)
    linarith
  have hnorm_sub : |∫ u in uL..uX, dickmanRho u| ≤ |uX - uL| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := uL) (b := uX) (C := 1)
      fun u _ ↦ by rw [Real.norm_of_nonneg (dickmanRho_nonneg u)]; exact dickmanRho_le_one u
    rwa [Real.norm_eq_abs, one_mul] at h
  have hL_diff : L * |uX - uL| ≤ 2 * B * |Real.log η| := by
    have heq : uX - uL = uX * ((L - Real.log X) / L) := by
      dsimp [uX, uL]; field_simp [hlogX_pos.ne', hL_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg huX_nn, abs_div, abs_of_pos hL_pos,
      show L - Real.log X = -Real.log η by linarith, abs_neg]
    calc L * (uX * (|Real.log η| / L)) = uX * |Real.log η| := by field_simp [hL_pos.ne']
      _ ≤ (2 * B) * |Real.log η| := mul_le_mul_of_nonneg_right huX_le_2B (abs_nonneg _)
  have hshift2 : |L * ((∫ u in (0 : ℝ)..uX, dickmanRho u) - ∫ u in (0 : ℝ)..uL, dickmanRho u)| ≤
      2 * B * |Real.log η| := by
    rw [hsub_int, abs_mul, abs_of_pos hL_pos]
    exact (mul_le_mul_of_nonneg_left hnorm_sub hL_pos.le).trans hL_diff
  have hmain_eq : Real.log X * (∫ u in (0 : ℝ)..uX, dickmanRho u) -
        L * (∫ u in (0 : ℝ)..uL, dickmanRho u) =
      (Real.log X - L) * (∫ u in (0 : ℝ)..uX, dickmanRho u) +
        L * ((∫ u in (0 : ℝ)..uX, dickmanRho u) - ∫ u in (0 : ℝ)..uL, dickmanRho u) := by
    ring
  have hmain_diff : |Real.log X * (∫ u in (0 : ℝ)..uX, dickmanRho u) -
        L * (∫ u in (0 : ℝ)..uL, dickmanRho u)| ≤ 4 * B * |Real.log η| := by
    rw [hmain_eq]
    exact (abs_add_le _ _).trans (by linarith)
  have hmain_ge : L * (∫ u in (0 : ℝ)..uL, dickmanRho u) - 4 * B * |Real.log η| ≤
      Real.log X * (∫ u in (0 : ℝ)..uX, dickmanRho u) := by
    linarith [(abs_le.mp hmain_diff).1]
  calc L * (∫ u in (0 : ℝ)..uL, dickmanRho u) - C
      ≤ Real.log X * (∫ u in (0 : ℝ)..uX, dickmanRho u) - C₁ - 1 := by
        dsimp [C]; linarith [hmain_ge]
    _ ≤ resonatorDirichletSum X N - 1 := by linarith [hD_ge]
    _ ≤ (resonanceFullNumInt θ T 1 N).re / resonanceFullDenomInt θ T -
          4 * K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + (1 - θ) / 8) + 2) /
            resonanceFullDenomInt θ T := by linarith [hI2_ge, herr_le]
    _ ≤ sSup ((fun t : ℝ ↦ ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖) ''
          Set.Icc (T ^ θ) T) := hmax_bd

/-- Uniform $1$-line $\Omega$-lower bound (attained maximum form): for $0 < \theta < 1$ and
$B \ge 1$, there exist $C_{\theta, B} > 0$ and $T_0 > 1$ such that for all $T \ge T_0$ and
$2 \le N \le (\log T \log_2 T)^B$, there exists $t \in [T^\theta, T]$ with
$\lVert \zeta_N(1 + i t) \rVert \ge
(\log_2 T + \log_3 T) \int_0^{\frac{\log N}{\log_2 T + \log_3 T}} \rho(u)\,\mathrm{d}u
- C_{\theta, B}$. -/
theorem omega_zetaPartialSum_one_line {θ B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 ≤ B) :
    ∃ C > 0, ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀, ∀ N : ℝ,
      2 ≤ N → N ≤ (Real.log T * Real.log (Real.log T)) ^ B →
      ∃ t ∈ Set.Icc (T ^ θ) T,
        (Real.log (Real.log T) + Real.log (Real.log (Real.log T))) *
            (∫ u in (0 : ℝ)..(Real.log N /
              (Real.log (Real.log T) + Real.log (Real.log (Real.log T)))), dickmanRho u) -
            C ≤
          ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖ := by
  obtain ⟨C, hC, T₀, hT₀, hsSup⟩ := omega_zetaPartialSum_one_line_sSup hθ0 hθ1 hB
  refine ⟨C, hC, T₀, hT₀, fun T hT N hN2 hNB ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := exists_norm_zetaPartialSum_eq_sSup (σ := 1) (N := N) hθ1
    (lt_of_lt_of_le hT₀ hT)
  rw [Complex.ofReal_one] at hts
  exact ⟨t, ht, by rw [← hts]; exact hsSup T hT N hN2 hNB⟩

/-- Large-$B$ specialization on the $1$-line: for any $0 < \theta < 1$ and $\varepsilon > 0$,
choosing $B$ sufficiently large yields $\lVert \zeta_N(1 + i t) \rVert \ge
(e^\gamma - \varepsilon)(\log_2 T + \log_3 T) - C_{\theta, B}$ at some $t \in [T^\theta, T]$
for $N = (\log T \log_2 T)^B$ and sufficiently large $T$. -/
theorem omega_zetaPartialSum_one_line_large_B {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) :
    ∃ B₀ ≥ (1 : ℝ), ∀ B ≥ B₀, ∃ C > 0, ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀,
      let N : ℝ := (Real.log T * Real.log (Real.log T)) ^ B
      2 ≤ N ∧ ∃ t ∈ Set.Icc (T ^ θ) T,
        (Real.exp Real.eulerMascheroniConstant - ε) *
          (Real.log (Real.log T) + Real.log (Real.log (Real.log T))) - C ≤
          ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖ := by
  obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.mp
    PaperLib.SmoothNumbers.tendsto_intervalIntegral_dickmanRho_atTop ε hε
  refine ⟨max 1 B₁, le_max_left _ _, fun B hB ↦ ?_⟩
  have hB1 : 1 ≤ B := (le_max_left 1 B₁).trans hB
  have hint_ge : Real.exp Real.eulerMascheroniConstant - ε ≤ ∫ u in (0 : ℝ)..B, dickmanRho u := by
    have hd := hB₁ B ((le_max_right 1 B₁).trans hB)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  obtain ⟨C, hC, T₀, hT₀, hthm⟩ := omega_zetaPartialSum_one_line hθ0 hθ1 hB1
  obtain ⟨T₁, _, hT₁⟩ := exists_iterated_log_threshold θ B hθ1 hB1
  refine ⟨C, hC, max T₀ T₁, lt_of_lt_of_le hT₀ (le_max_left _ _), fun T hT ↦ ?_⟩
  obtain ⟨_, hlogT_pos, hllT_pos, _, hL_pos, _, _, _, _, hlog_prod, _, hpow_ge2, _⟩ :=
    hT₁ T ((le_max_right T₀ T₁).trans hT)
  set N : ℝ := (Real.log T * Real.log (Real.log T)) ^ B
  set L : ℝ := Real.log (Real.log T) + Real.log (Real.log (Real.log T))
  have hprod_pos : 0 < Real.log T * Real.log (Real.log T) := mul_pos hlogT_pos hllT_pos
  have hu_eq : Real.log N / L = B := by
    dsimp [N]
    rw [Real.log_rpow hprod_pos, hlog_prod]
    field_simp [hL_pos.ne']
  obtain ⟨t, ht, hbd⟩ := hthm T ((le_max_left T₀ T₁).trans hT) N hpow_ge2 le_rfl
  rw [hu_eq] at hbd
  have hmul : (Real.exp Real.eulerMascheroniConstant - ε) * L ≤
      L * ∫ u in (0 : ℝ)..B, dickmanRho u := by
    rw [mul_comm L _]
    exact mul_le_mul_of_nonneg_right hint_ge hL_pos.le
  dsimp only [L] at hmul ⊢
  exact ⟨hpow_ge2, t, ht, by linarith⟩

/-- Specialization to $B = 1$ on the $1$-line: uniformly for $N \in [2, \log T \log_2 T]$ and
sufficiently large $T$, there exists $t \in [T^\theta, T]$ with
$\lVert \zeta_N(1 + i t) \rVert \ge \log N - C_\theta$. -/
theorem omega_zetaPartialSum_one_line_B_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀, ∀ N : ℝ,
      2 ≤ N → N ≤ Real.log T * Real.log (Real.log T) →
      ∃ t ∈ Set.Icc (T ^ θ) T,
        Real.log N - C ≤ ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖ := by
  obtain ⟨C, hC, T₀, hT₀, hthm⟩ := omega_zetaPartialSum_one_line hθ0 hθ1 (le_rfl : (1 : ℝ) ≤ 1)
  obtain ⟨T₁, _, hT₁⟩ := exists_iterated_log_threshold θ 1 hθ1 le_rfl
  refine ⟨C, hC, max T₀ T₁, lt_of_lt_of_le hT₀ (le_max_left _ _), fun T hT N hN2 hNB ↦ ?_⟩
  obtain ⟨_, hlogT_pos, hllT_pos, _, hL_pos, _, _, _, _, hlog_prod, _, _, _⟩ :=
    hT₁ T ((le_max_right T₀ T₁).trans hT)
  have hNB1 : N ≤ (Real.log T * Real.log (Real.log T)) ^ (1 : ℝ) := by simpa using hNB
  obtain ⟨t, ht, hbd⟩ := hthm T ((le_max_left T₀ T₁).trans hT) N hN2 hNB1
  set L : ℝ := Real.log (Real.log T) + Real.log (Real.log (Real.log T))
  have hlogN_nn : 0 ≤ Real.log N := (Real.log_pos (by linarith)).le
  have hu_le1 : Real.log N / L ≤ 1 := by
    rw [div_le_one hL_pos, ← hlog_prod]
    exact Real.log_le_log (by linarith) hNB
  have hint_eq : ∫ u in (0 : ℝ)..(Real.log N / L), dickmanRho u = Real.log N / L := by
    have hcongr : ∫ u in (0 : ℝ)..(Real.log N / L), dickmanRho u =
        ∫ _u in (0 : ℝ)..(Real.log N / L), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (div_nonneg hlogN_nn hL_pos.le)] at hu
      exact dickmanRho_of_le_one (hu.2.trans hu_le1)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hbd' : L * (∫ u in (0 : ℝ)..(Real.log N / L), dickmanRho u) - C ≤
      ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖ := hbd
  rw [hint_eq, mul_div_cancel₀ _ hL_pos.ne'] at hbd'
  exact ⟨t, ht, hbd'⟩

/-! ### 4. Critical-Strip Analogue (`0 < σ < 1`) and Non-Vacuity -/

/-- Critical-strip $\Omega$-lower bound ($\sup$-form): for fixed $\sigma \in (0, 1)$,
$0 < \theta < 1$, and $B \ge 1$, there exist $C_{\sigma, \theta, B} > 0$ and $T_0 > 1$ such
that for all $T \ge T_0$ and $2 \le N \le (\log T \log_2 T)^B$,
$$\sup_{T^\theta \le t \le T} \lVert \zeta_N(\sigma + i t) \rVert \ge
  \frac{N^{1 - \sigma}}{1 - \sigma} \rho\!\left(\frac{\log N}{\log_2 T + \log_3 T}\right)
  - C_{\sigma, \theta, B}\left(\frac{N^{1 - \sigma}}{\log_2 T} + 1\right).$$ -/
theorem omega_zetaPartialSum_critical_strip_sSup {σ θ B : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 ≤ B) :
    ∃ C > 0, ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀, ∀ N : ℝ,
      2 ≤ N → N ≤ (Real.log T * Real.log (Real.log T)) ^ B →
      (N ^ (1 - σ) / (1 - σ)) *
          dickmanRho (Real.log N / (Real.log (Real.log T) + Real.log (Real.log (Real.log T)))) -
          C * (N ^ (1 - σ) / Real.log (Real.log T) + 1) ≤
        sSup ((fun t : ℝ ↦ ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖) ''
          Set.Icc (T ^ θ) T) := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  set η : ℝ := (1 - θ) / 4
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_resonatorDirichletSumSigma_sub_le hσ0 hσ1
  obtain ⟨T₁, hT₁_12, hT₁⟩ := exists_iterated_log_threshold θ B hθ1 hB
  obtain ⟨T₂, _, hT₂⟩ := exists_resonance_large_T_bounds (p := 2 * B * (1 - σ))
    (C_K := 1 / (1 - σ) + 1) hθ0 hθ1 (by positivity)
  set C : ℝ := C₁ + B * |Real.log η| / (1 - σ) + 1
  have hC_pos : 0 < C := by positivity
  have hT₀_gt1 : 1 < max T₁ T₂ := lt_of_lt_of_le
    (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT₁_12) (le_max_left T₁ T₂)
  refine ⟨C, hC_pos, max T₁ T₂, hT₀_gt1, fun T hT N hN2 hNB ↦ ?_⟩
  obtain ⟨hT_gt1, hlogT_pos, hllT_pos, _, hL_pos, hX_ge2, hllT_le_logX, _, hlogX_eq, hlog_prod,
    hprod_sq, _, _⟩ := hT₁ T ((le_max_left T₁ T₂).trans hT)
  obtain ⟨hε1, hR, hE_le, hres_err⟩ := hT₂ T ((le_max_right T₁ T₂).trans hT)
  have hT12 : Real.exp 12 ≤ T := hT₁_12.trans ((le_max_left T₁ T₂).trans hT)
  set L : ℝ := Real.log (Real.log T) + Real.log (Real.log (Real.log T))
  set X : ℝ := resonatorCutoff θ T
  have hX_gt1 : 1 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := (Real.log_pos (by linarith)).le
  set K : ℝ := N ^ (1 - σ) / (1 - σ) + 1
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hZ : ∀ t : ℝ, ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ K := fun t ↦
    norm_zetaPartialSum_sigma_add_mul_I_le hσ0 hσ1 hN1 t
  have hN_sq : N ≤ (Real.log T ^ 2) ^ B :=
    hNB.trans (Real.rpow_le_rpow (mul_pos hlogT_pos hllT_pos).le hprod_sq (by linarith))
  have hN_rpow : N ≤ (Real.log T) ^ (2 * B) := by
    have hrpow : (Real.log T ^ 2) ^ B = (Real.log T) ^ (2 * B) := by
      rw [← Real.rpow_natCast (Real.log T) 2, ← Real.rpow_mul hlogT_pos.le, Nat.cast_ofNat]
    exact hN_sq.trans_eq hrpow
  have hN1σ_le : N ^ (1 - σ) ≤ (Real.log T) ^ (2 * B * (1 - σ)) := by
    calc N ^ (1 - σ) ≤ ((Real.log T) ^ (2 * B)) ^ (1 - σ) :=
          Real.rpow_le_rpow hN_pos.le hN_rpow h1σ.le
      _ = (Real.log T) ^ (2 * B * (1 - σ)) := by rw [← Real.rpow_mul hlogT_pos.le]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos 12) hT12; rw [Real.log_exp] at h; linarith
  have hlogT_pow_ge1 : 1 ≤ (Real.log T) ^ (2 * B * (1 - σ)) :=
    Real.one_le_rpow hlogT_ge1 (by positivity)
  have hK_le : K ≤ (1 / (1 - σ) + 1) * (Real.log T) ^ (2 * B * (1 - σ)) := by
    dsimp [K]
    calc N ^ (1 - σ) / (1 - σ) + 1
        ≤ (Real.log T) ^ (2 * B * (1 - σ)) / (1 - σ) + (Real.log T) ^ (2 * B * (1 - σ)) := by
          gcongr
      _ = (1 / (1 - σ) + 1) * (Real.log T) ^ (2 * B * (1 - σ)) := by ring
  have hmax_bd := sSup_norm_zetaPartialSum_ge_of_resonance hθ1 hε1 hT12 hR hK0 hZ hE_le
  have herr_le : 4 * K * (2 * T ^ (θ + 2 * ((1 - θ) / 4) + (1 - θ) / 8) + 2) /
      resonanceFullDenomInt θ T ≤ 1 := hres_err K hK0 hK_le
  have hI2_ge : resonatorDirichletSumSigma X σ N ≤
      (resonanceFullNumInt θ T σ N).re / resonanceFullDenomInt θ T := by
    have h := re_resonanceFullNumInt_div_ge θ hT_gt1 σ N
    rwa [← resonatorDirichletSumSigma_def] at h
  have hD_ge : (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X) -
        C₁ * (N ^ (1 - σ) / Real.log X + 1) ≤ resonatorDirichletSumSigma X σ N := by
    have h := hC₁ X hX_ge2 N hN1
    linarith [(abs_le.mp h).1]
  have hdiv_le : N ^ (1 - σ) / Real.log X ≤ N ^ (1 - σ) / Real.log (Real.log T) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) hllT_pos hllT_le_logX
  have huL_le_B : Real.log N / L ≤ B := by
    rw [div_le_iff₀ hL_pos, ← hlog_prod, ← Real.log_rpow (mul_pos hlogT_pos hllT_pos)]
    exact Real.log_le_log hN_pos hNB
  have hlip : |dickmanRho (Real.log N / Real.log X) - dickmanRho (Real.log N / L)| ≤
      B * |Real.log η| / Real.log (Real.log T) := by
    have heq : Real.log N / Real.log X - Real.log N / L =
        (Real.log N / L) * (-Real.log η / Real.log X) := by
      have hsub : L - Real.log X = -Real.log η := by linarith
      calc Real.log N / Real.log X - Real.log N / L
          = (Real.log N / L) * ((L - Real.log X) / Real.log X) := by
            field_simp [hlogX_pos.ne', hL_pos.ne']
        _ = (Real.log N / L) * (-Real.log η / Real.log X) := by rw [hsub]
    calc |dickmanRho (Real.log N / Real.log X) - dickmanRho (Real.log N / L)|
        ≤ |Real.log N / Real.log X - Real.log N / L| := abs_dickmanRho_sub_le _ _
      _ = (Real.log N / L) * (|Real.log η| / Real.log X) := by
          rw [heq, abs_mul, abs_of_nonneg (div_nonneg hlogN_nn hL_pos.le), abs_div, abs_neg,
            abs_of_pos hlogX_pos]
      _ ≤ B * (|Real.log η| / Real.log (Real.log T)) := by
          exact mul_le_mul huL_le_B
            (div_le_div_of_nonneg_left (abs_nonneg _) hllT_pos hllT_le_logX)
            (by positivity) (by linarith)
      _ = B * |Real.log η| / Real.log (Real.log T) := by ring
  have hrho_ge : (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / L) -
        (B * |Real.log η| / (1 - σ)) * (N ^ (1 - σ) / Real.log (Real.log T)) ≤
      (N ^ (1 - σ) / (1 - σ)) * dickmanRho (Real.log N / Real.log X) := by
    have hdiff_ge : dickmanRho (Real.log N / L) - B * |Real.log η| / Real.log (Real.log T) ≤
        dickmanRho (Real.log N / Real.log X) := by linarith [(abs_le.mp hlip).1]
    have hmul := mul_le_mul_of_nonneg_left hdiff_ge
      (div_nonneg (Real.rpow_nonneg hN_pos.le (1 - σ)) h1σ.le)
    have hsimp : (N ^ (1 - σ) / (1 - σ)) * (B * |Real.log η| / Real.log (Real.log T)) =
        (B * |Real.log η| / (1 - σ)) * (N ^ (1 - σ) / Real.log (Real.log T)) := by ring
    linarith [mul_sub (N ^ (1 - σ) / (1 - σ)) (dickmanRho (Real.log N / L))
      (B * |Real.log η| / Real.log (Real.log T))]
  have hnn_term : 0 ≤ N ^ (1 - σ) / Real.log (Real.log T) :=
    div_nonneg (Real.rpow_nonneg hN_pos.le _) hllT_pos.le
  have hC₁_step : C₁ * (N ^ (1 - σ) / Real.log X + 1) ≤
      C₁ * (N ^ (1 - σ) / Real.log (Real.log T) + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hdiv_le 1) hC₁_pos.le
  have h1_step : 1 ≤ 1 * (N ^ (1 - σ) / Real.log (Real.log T) + 1) := by linarith
  have hB_step : (B * |Real.log η| / (1 - σ)) * (N ^ (1 - σ) / Real.log (Real.log T)) ≤
      (B * |Real.log η| / (1 - σ)) * (N ^ (1 - σ) / Real.log (Real.log T) + 1) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  dsimp [C]
  linarith

/-- Critical-strip $\Omega$-lower bound (attained maximum form): for fixed $\sigma \in (0, 1)$,
$0 < \theta < 1$, and $B \ge 1$, there exist $C_{\sigma, \theta, B} > 0$ and $T_0 > 1$ such
that for all $T \ge T_0$ and $2 \le N \le (\log T \log_2 T)^B$, there exists $t \in [T^\theta, T]$
with
$$\lVert \zeta_N(\sigma + i t) \rVert \ge
  \frac{N^{1 - \sigma}}{1 - \sigma} \rho\!\left(\frac{\log N}{\log_2 T + \log_3 T}\right)
  - C_{\sigma, \theta, B}\left(\frac{N^{1 - \sigma}}{\log_2 T} + 1\right).$$ -/
theorem omega_zetaPartialSum_critical_strip {σ θ B : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 1 ≤ B) :
    ∃ C > 0, ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀, ∀ N : ℝ,
      2 ≤ N → N ≤ (Real.log T * Real.log (Real.log T)) ^ B →
      ∃ t ∈ Set.Icc (T ^ θ) T,
        (N ^ (1 - σ) / (1 - σ)) *
            dickmanRho (Real.log N / (Real.log (Real.log T) + Real.log (Real.log (Real.log T)))) -
            C * (N ^ (1 - σ) / Real.log (Real.log T) + 1) ≤
          ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ := by
  obtain ⟨C, hC, T₀, hT₀, hsSup⟩ := omega_zetaPartialSum_critical_strip_sSup hσ0 hσ1 hθ0 hθ1 hB
  refine ⟨C, hC, T₀, hT₀, fun T hT N hN2 hNB ↦ ?_⟩
  obtain ⟨t, ht, hts⟩ := exists_norm_zetaPartialSum_eq_sSup (σ := σ) (N := N) hθ1
    (lt_of_lt_of_le hT₀ hT)
  exact ⟨t, ht, by rw [← hts]; exact hsSup T hT N hN2 hNB⟩

/-- Non-vacuity witness: the standing hypotheses of the $1$-line and critical-strip $\Omega$
theorems are jointly satisfied with nonempty $N$- and $t$-intervals for all sufficiently large
$T$. -/
theorem omega_zetaPartialSum_nonvacuous :
    ∃ σ θ B : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 1 ≤ B ∧
      ∃ T₀ > (1 : ℝ), ∀ T ≥ T₀,
        2 ≤ (Real.log T * Real.log (Real.log T)) ^ B ∧ T ^ θ ≤ T := by
  refine ⟨3 / 4, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩
  obtain ⟨T₁, hT₁_12, hT₁⟩ :=
    exists_iterated_log_threshold (1 / 2) 1 (by norm_num) le_rfl
  refine ⟨T₁, lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hT₁_12, fun T hT ↦ ?_⟩
  obtain ⟨hT_gt1, _, _, _, _, _, _, _, _, _, _, hpow_ge2, _⟩ := hT₁ T hT
  have hle : (T ^ (1 / 2 : ℝ)) ≤ T :=
    (Real.rpow_lt_rpow_of_exponent_lt hT_gt1 (by norm_num : (1 / 2 : ℝ) < 1)).le.trans_eq
      (Real.rpow_one T)
  exact ⟨hpow_ge2, hle⟩

end Papers.arxiv_2609_18938

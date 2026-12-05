module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Liang and Luo Luo,
   "On the Complexity of Finding Stationary Points in Stochastic (L_0, L_1)-Smooth Nonconvex
   Optimization", arXiv:2610.21692 (v1), https://arxiv.org/abs/2610.21692.
   Original paper copyright (c) 2026 Yanpeng Liang, Luo Luo (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode (Sec. 5 disclaimer of warranties;
   provided without warranties). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2610_21692.RandomizedHardness
public import Papers.arxiv_2610_21692.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Minimax Distributional SFO Lower Complexity Bounds and Sharp Rate Tightness

Formalization of the $L_1$-dependent lower bound, the standard $(L_0, 0)$-smooth $p$-BCM lower
bound, the joint $(L_0, L_1)$-smooth minimax SFO complexity lower bound, its deterministic and
standard-smooth specializations, and two-sided minimax tightness matching Smoothed Mini-Batch
Normalized SGD from Section 4 (`\label{sec:lower-bound}`) and Appendices B.4–B.5
(`\label{app:L1-lower-bound}`, `\label{app:L0-L1-lower-bound}`) of Yanpeng Liang and Luo Luo,
*On the Complexity of Finding Stationary Points in Stochastic $(L_0, L_1)$-Smooth Nonconvex
Optimization* (`arXiv:2610.21692v1`), proved under standard Lean axioms:

1. **$L_1$-dependent minimax SFO lower bound**: calibrated chain length $T = \lfloor \Delta /
   (2 a) \rfloor \ge 8$ and query limit $N = \lfloor (T - \log 4) / (2 q) \rfloor$ establishing
   $m_\varepsilon^{\mathrm{rand}}(L_0, L_1, \Delta, \sigma, p) > N \ge \hat{c}_p
   ((\sigma / \varepsilon)^{p/(p-1)} + 1) (L_1 \Delta / \varepsilon)$ whenever
   $\varepsilon \le (1 / 122880) L_1 \Delta$.
2. **Standard $(L_0, 0)$-smooth $p$-BCM minimax SFO lower bound**: direct calibration of
   `smoothDistSFO` establishing $m_\varepsilon^{\mathrm{rand}}(L_0, 0, \Delta, \sigma, p) > N_0 \ge
   \tilde{c}_p ((\sigma / \varepsilon)^{p/(p-1)} + 1) (L_0 \Delta / \varepsilon^2)$ whenever
   $\varepsilon \le (1 / 500) \sqrt{L_0 \Delta}$ without external axioms.
3. **Joint $(L_0, L_1)$-smooth lower bound, specializations, minimax tightness, and witness**:
   joint lower bound combining the $(L_0, L_1)$ and $(L_0, 0)$ constructions, exact-oracle
   deterministic specialization ($\sigma = 0$), hard-function witness extraction, two-sided
   minimax rate sandwich (`minimax_distComplexity_tight`), and concrete intended-domain witness
   (`exists_joint_minimax_witness`).

## Main declarations

- **$L_1$-dependent lower bound**: `l1LowerThreshold`, `l1LowerFactor`,
  `L1_distComplexity_lower_bound`, `L1_distComplexity_lower_bound_of_sigma_pos`,
  `L1_distComplexity_lower_bound_toENNReal`.
- **Standard $(L_0, 0)$-smooth lower bound**: `smoothLowerThreshold`, `smoothLowerFactor`,
  `smooth_distComplexity_lower_bound`, `smooth_distComplexity_lower_bound_mono_L1`,
  `smooth_distComplexity_lower_bound_toENNReal`.
- **Joint $(L_0, L_1)$-smooth lower bound & tightness**: `jointLowerThreshold`,
  `jointLowerFactor`, `joint_distComplexity_lower_bound`,
  `joint_distComplexity_lower_bound_of_sigma_pos`, `joint_distComplexity_lower_bound_toENNReal`,
  `exists_hard_instance_joint_lower_bound`, `joint_distComplexity_lower_bound_deterministic`,
  `minimax_distComplexity_tight`, `exists_joint_minimax_witness`.

## Source correspondence

- `\label{thm:L1-lower-bound}`, `\eqref{eq:L1-lower-bound}`, `\eqref{eq:calibrated-chain-length}`,
  `\eqref{eq:calibrated-query-limit}`, `\eqref{eq:lower-via-N}`, `\eqref{eq:calibrated-N-lower}`,
  `\eqref{eq:calibrated-T-lower}`: `l1LowerThreshold`, `l1LowerFactor`,
  `L1_distComplexity_lower_bound`, `L1_distComplexity_lower_bound_of_sigma_pos`,
  `L1_distComplexity_lower_bound_toENNReal`.
- Standard $(L_0, 0)$-smooth $p$-BCM specialization (`main.tex:552-556`, `main.tex:2483-2493`):
  `smoothLowerThreshold`, `smoothLowerFactor`, `smooth_distComplexity_lower_bound`,
  `smooth_distComplexity_lower_bound_mono_L1`, `smooth_distComplexity_lower_bound_toENNReal`.
- `\label{cor:joint-lower-bound}`, `\eqref{eq:joint-lower-bound}`, deterministic specialization
  (`main.tex:558-563`), and minimax rate optimality with `\label{thm:nsgd}`:
  `jointLowerThreshold`, `jointLowerFactor`, `joint_distComplexity_lower_bound`,
  `joint_distComplexity_lower_bound_of_sigma_pos`, `joint_distComplexity_lower_bound_toENNReal`,
  `exists_hard_instance_joint_lower_bound`, `joint_distComplexity_lower_bound_deterministic`,
  `minimax_distComplexity_tight`, `exists_joint_minimax_witness`.
-/

public section

namespace Papers.arxiv_2610_21692

open MeasureTheory Optimization Set
open scoped ENNReal Gradient

attribute [local instance] DistributionalSFO.measurableIdx DistributionalSFO.isProbIdx
  DistributionalSFO.measurableSample DistributionalSFO.isProbSample

/-! ### 1. Calibrated horizon arithmetic and $L_1$-dependent minimax SFO lower bound -/

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by simp [← Real.exp_nat_mul]]
    exact lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  exact (Real.log_lt_log (by norm_num) he2).trans_eq (Real.log_exp 2)

private lemma calibrated_chain_floor_bounds {x : ℝ} (hx : 8 ≤ x) :
    let T := Nat.floor x
    8 ≤ T ∧ 1 ≤ T ∧ (T : ℝ) ≤ x ∧ x / 2 ≤ (T : ℝ) := by
  dsimp only
  set T := Nat.floor x
  have hT8 : 8 ≤ T := Nat.le_floor hx
  have hT1 : 1 ≤ T := by omega
  have hT_le : (T : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hT_gt : x - 1 < (T : ℝ) := Nat.sub_one_lt_floor x
  exact ⟨hT8, hT1, hT_le, by linarith⟩

private lemma calibrated_query_floor_bounds {T : ℕ} {q : ℝ}
    (hT8 : 8 ≤ T) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    let N := Nat.floor (((T : ℝ) - Real.log 4) / (2 * q))
    1 ≤ N ∧
      (N : ℝ) ≤ ((T : ℝ) - Real.log 4) / (2 * q) ∧
      (T : ℝ) / 4 * (1 / q) ≤ (N : ℝ) := by
  dsimp only
  have hT_real : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT8
  have hlog4 := log_four_lt_two
  set X := ((T : ℝ) - Real.log 4) / (2 * q)
  have hX_ge_three : 3 ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ (by positivity : 0 < 2 * q)]
    linarith
  set N := Nat.floor X
  have hN3 : 3 ≤ N := Nat.le_floor hX_ge_three
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hN_gt : X - 1 < (N : ℝ) := Nat.sub_one_lt_floor X
  have hX_sub_ge : (T : ℝ) / 4 * (1 / q) ≤ X - 1 := by
    dsimp only [X]
    have hnum : (T : ℝ) / 2 ≤ (T : ℝ) - Real.log 4 - 2 * q := by linarith
    calc (T : ℝ) / 4 * (1 / q)
        = ((T : ℝ) / 2) / (2 * q) := by field_simp [hq₀.ne']; ring
      _ ≤ ((T : ℝ) - Real.log 4 - 2 * q) / (2 * q) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((T : ℝ) - Real.log 4) / (2 * q) - 1 := by
          field_simp [hq₀.ne']
  exact ⟨hN1, hN_le, hX_sub_ge.trans hN_gt.le⟩

/-- Accuracy threshold constant $\hat{c} = 1 / 122880$ for the $L_1$-dependent minimax SFO
complexity lower bound. -/
noncomputable def l1LowerThreshold : ℝ := 1 / 122880

/-- Definitional unfolding of `l1LowerThreshold`. -/
theorem l1LowerThreshold_def : l1LowerThreshold = 1 / 122880 := by rfl

/-- Strict positivity of `l1LowerThreshold`. -/
theorem l1LowerThreshold_pos : 0 < l1LowerThreshold := by
  rw [l1LowerThreshold_def]; norm_num

/-- Numerical rate constant
$\hat{c}_p = 2^{-1 / (p - 1)} \cdot 3984^{-p / (p - 1)} / 245760$ for the $L_1$-dependent minimax
SFO complexity lower bound. -/
noncomputable def l1LowerFactor (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1))) / 245760

/-- Definitional unfolding of `l1LowerFactor`. -/
theorem l1LowerFactor_def (p : ℝ) :
    l1LowerFactor p =
      (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1))) / 245760 := by
  rfl

/-- Strict positivity of `l1LowerFactor p` for every `p : ℝ`. -/
theorem l1LowerFactor_pos (p : ℝ) : 0 < l1LowerFactor p := by
  rw [l1LowerFactor_def]; positivity

/-- **$L_1$-dependent minimax distributional SFO complexity lower bound** (`0 ≤ σ`): for
$1 < p \le 2$, $L_0, L_1, \Delta > 0$, $\sigma \ge 0$, and $0 < \varepsilon \le (1 / 122880)
L_1 \Delta$, there exists an integer query count $N \ge 1$ bounded below by
`l1LowerFactor p * ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₁ * Δ / ε))` such that
`(N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε`. -/
theorem L1_distComplexity_lower_bound {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hε_le : ε ≤ l1LowerThreshold * (L₁ * Δ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      l1LowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₁ * Δ / ε)) ≤ (N : ℝ) ∧
      (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε := by
  set a := hardScaleA L₁ ε
  have ha_pos : 0 < a := hardScaleA_pos hL₁ hε
  have hquot_eq : Δ / (2 * a) = L₁ * Δ / (15360 * ε) := by
    dsimp only [a]; rw [hardScaleA_def]; field_simp [hL₁.ne', hε.ne']; ring
  have hquot_ge8 : 8 ≤ Δ / (2 * a) := by
    rw [hquot_eq, le_div_iff₀ (by positivity : 0 < 15360 * ε)]
    rw [l1LowerThreshold_def] at hε_le
    linarith
  set T := Nat.floor (Δ / (2 * a))
  obtain ⟨hT8, hT1, hT_le, hT_ge⟩ := calibrated_chain_floor_bounds hquot_ge8
  have hgap : 2 * a * (T : ℝ) ≤ Δ := by
    calc 2 * a * (T : ℝ) ≤ 2 * a * (Δ / (2 * a)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = Δ := mul_div_cancel₀ Δ (by positivity)
  set q := revelationProb p ε σ
  have hq₀ : 0 < q := revelationProb_pos p hε hσ
  have hq₁ : q ≤ 1 := revelationProb_le_one p ε σ
  set N := Nat.floor (((T : ℝ) - Real.log 4) / (2 * q))
  obtain ⟨hN1, hN_le, hN_ge⟩ := calibrated_query_floor_bounds hT8 hq₀ hq₁
  let d := Nat.ceil ((T : ℝ) + 32 * globalHardRadius T (hardMu L₀ L₁ ε) ^ 2 *
    Real.log (4 * (T : ℝ) ^ 2 / q))
  have hTd : T ≤ d :=
    le_of_rotation_dim_bound (globalHardRadius T (hardMu L₀ L₁ ε)) hT1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hq₀ hq₁
      (by rw [show 2 * (T : ℝ) ^ 2 / (q * (1 / 2)) = 4 * (T : ℝ) ^ 2 / q by ring])
  have hlt : (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε :=
    lt_distComplexity_of_forall_alg (d := d)
      ⟨hardDistSFO hTd hT1 hL₀ hL₁ hε hgap hp₁ hp₂ hσ, fun alg t htN ↦
        not_achievesStationarity_hardDistSFO hT1 hL₀ hL₁ hε hgap hp₁ hp₂ hσ le_rfl hN_le alg htN⟩
  have hT_rate : L₁ * Δ / (30720 * ε) ≤ (T : ℝ) := by
    calc L₁ * Δ / (30720 * ε) = (L₁ * Δ / (15360 * ε)) / 2 := by ring
      _ = (Δ / (2 * a)) / 2 := by rw [hquot_eq]
      _ ≤ (T : ℝ) := hT_ge
  have hq_inv := inv_revelationProb_ge hp₁ hε hσ
  have hN_rate :
      l1LowerFactor p *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₁ * Δ / ε)) ≤ (N : ℝ) := by
    have hprod := mul_le_mul (div_le_div_of_nonneg_right hT_rate (by norm_num : (0 : ℝ) ≤ 4))
      hq_inv (by positivity) (by positivity)
    refine le_trans ?_ (hprod.trans hN_ge)
    rw [l1LowerFactor_def]
    ring_nf
    exact le_rfl
  exact ⟨N, hN1, hN_rate, hlt⟩

/-- **$L_1$-dependent minimax distributional SFO complexity lower bound under $\sigma > 0$.** -/
theorem L1_distComplexity_lower_bound_of_sigma_pos {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 < σ) (hε : 0 < ε) (hε_le : ε ≤ l1LowerThreshold * (L₁ * Δ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      l1LowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₁ * Δ / ε)) ≤ (N : ℝ) ∧
      (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε :=
  L1_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ.le hε hε_le

/-- `ℝ≥0∞`-valued form of the $L_1$-dependent minimax SFO complexity lower bound via
`ENat.toENNReal`. -/
theorem L1_distComplexity_lower_bound_toENNReal {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hε_le : ε ≤ l1LowerThreshold * (L₁ * Δ)) :
    ENNReal.ofReal
      (l1LowerFactor p *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₁ * Δ / ε))) ≤
      (distComplexity L₀ L₁ Δ σ p ε).toENNReal := by
  obtain ⟨N, _, hN_rate, hlt⟩ :=
    L1_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ hε hε_le
  calc ENNReal.ofReal
        (l1LowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₁ * Δ / ε)))
      ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal hN_rate
    _ = ((N : ℕ∞)).toENNReal := by simp
    _ ≤ (distComplexity L₀ L₁ Δ σ p ε).toENNReal := ENat.toENNReal_mono hlt.le

/-! ### 2. Standard $(L_0, 0)$-smooth $p$-BCM minimax SFO lower bound -/

/-- Accuracy threshold constant $\tilde{c} = 1 / 500$ for the standard $(L_0, 0)$-smooth $p$-BCM
minimax SFO complexity lower bound. -/
noncomputable def smoothLowerThreshold : ℝ := 1 / 500

/-- Definitional unfolding of `smoothLowerThreshold`. -/
theorem smoothLowerThreshold_def : smoothLowerThreshold = 1 / 500 := by rfl

/-- Strict positivity of `smoothLowerThreshold`. -/
theorem smoothLowerThreshold_pos : 0 < smoothLowerThreshold := by
  rw [smoothLowerThreshold_def]; norm_num

/-- Numerical rate constant
$\tilde{c}_p = 2^{-1 / (p - 1)} \cdot 3984^{-p / (p - 1)} / 483328$ for the standard
$(L_0, 0)$-smooth $p$-BCM minimax SFO complexity lower bound. -/
noncomputable def smoothLowerFactor (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1))) / 483328

/-- Definitional unfolding of `smoothLowerFactor`. -/
theorem smoothLowerFactor_def (p : ℝ) :
    smoothLowerFactor p =
      (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1))) / 483328 := by
  rfl

/-- Strict positivity of `smoothLowerFactor p` for every `p : ℝ`. -/
theorem smoothLowerFactor_pos (p : ℝ) : 0 < smoothLowerFactor p := by
  rw [smoothLowerFactor_def]; positivity

/-- **Standard $(L_0, 0)$-smooth $p$-BCM minimax distributional SFO complexity lower bound**: for
$1 < p \le 2$, $L_0, \Delta > 0$, $\sigma \ge 0$, and
$0 < \varepsilon \le (1 / 500) \sqrt{L_0 \Delta}$, there exists an integer query count $N_0 \ge 1$
bounded below by
`smoothLowerFactor p * ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2))` such that
`(N₀ : ℕ∞) < distComplexity L₀ 0 Δ σ p ε`. -/
theorem smooth_distComplexity_lower_bound {L₀ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hε_le : ε ≤ smoothLowerThreshold * Real.sqrt (L₀ * Δ)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      smoothLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2)) ≤ (N₀ : ℝ) ∧
      (N₀ : ℕ∞) < distComplexity L₀ 0 Δ σ p ε := by
  set a := smoothScaleA L₀ ε
  have ha_pos : 0 < a := smoothScaleA_pos hL₀ hε
  have hquot_eq : Δ / (2 * a) = L₀ * Δ / (30208 * ε ^ 2) := by
    dsimp only [a]; rw [smoothScaleA_def]; field_simp [hL₀.ne', hε.ne']; ring
  have hsq_le : 250000 * ε ^ 2 ≤ L₀ * Δ := by
    have hsq := pow_le_pow_left₀ hε.le hε_le 2
    rw [smoothLowerThreshold_def, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hquot_ge8 : 8 ≤ Δ / (2 * a) := by
    rw [hquot_eq, le_div_iff₀ (by positivity : 0 < 30208 * ε ^ 2)]
    nlinarith [sq_nonneg ε]
  set T := Nat.floor (Δ / (2 * a))
  obtain ⟨hT8, hT1, hT_le, hT_ge⟩ := calibrated_chain_floor_bounds hquot_ge8
  have hgap : 2 * a * (T : ℝ) ≤ Δ := by
    calc 2 * a * (T : ℝ) ≤ 2 * a * (Δ / (2 * a)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = Δ := mul_div_cancel₀ Δ (by positivity)
  set q := revelationProb p ε σ
  have hq₀ : 0 < q := revelationProb_pos p hε hσ
  have hq₁ : q ≤ 1 := revelationProb_le_one p ε σ
  set N₀ := Nat.floor (((T : ℝ) - Real.log 4) / (2 * q))
  obtain ⟨hN1, hN_le, hN_ge⟩ := calibrated_query_floor_bounds hT8 hq₀ hq₁
  let d := Nat.ceil ((T : ℝ) + 32 * globalHardRadius T (1 / 100) ^ 2 *
    Real.log (4 * (T : ℝ) ^ 2 / q))
  have hTd : T ≤ d :=
    le_of_rotation_dim_bound (globalHardRadius T (1 / 100)) hT1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hq₀ hq₁
      (by rw [show 2 * (T : ℝ) ^ 2 / (q * (1 / 2)) = 4 * (T : ℝ) ^ 2 / q by ring])
  have hlt : (N₀ : ℕ∞) < distComplexity L₀ 0 Δ σ p ε :=
    lt_distComplexity_of_forall_alg (d := d)
      ⟨smoothDistSFO hTd hT1 hL₀ hε hgap hp₁ hp₂ hσ, fun alg t htN ↦
        not_achievesStationarity_smoothDistSFO hT1 hL₀ hε hgap hp₁ hp₂ hσ le_rfl hN_le alg htN⟩
  have hT_rate : L₀ * Δ / (60416 * ε ^ 2) ≤ (T : ℝ) := by
    calc L₀ * Δ / (60416 * ε ^ 2) = (L₀ * Δ / (30208 * ε ^ 2)) / 2 := by ring
      _ = (Δ / (2 * a)) / 2 := by rw [hquot_eq]
      _ ≤ (T : ℝ) := hT_ge
  have hq_inv := inv_revelationProb_ge hp₁ hε hσ
  have hN_rate :
      smoothLowerFactor p *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2)) ≤ (N₀ : ℝ) := by
    have hprod := mul_le_mul (div_le_div_of_nonneg_right hT_rate (by norm_num : (0 : ℝ) ≤ 4))
      hq_inv (by positivity) (by positivity)
    refine le_trans ?_ (hprod.trans hN_ge)
    rw [smoothLowerFactor_def]
    ring_nf
    exact le_rfl
  exact ⟨N₀, hN1, hN_rate, hlt⟩

/-- Monotone extension of `smooth_distComplexity_lower_bound` to any $L_1 \ge 0$ via
$\mathcal{F}(L_0, 0, \Delta) \subseteq \mathcal{F}(L_0, L_1, \Delta)$. -/
theorem smooth_distComplexity_lower_bound_mono_L1 {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hε_le : ε ≤ smoothLowerThreshold * Real.sqrt (L₀ * Δ)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      smoothLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2)) ≤ (N₀ : ℝ) ∧
      (N₀ : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε := by
  obtain ⟨N₀, hN1, hN_rate, hlt⟩ :=
    smooth_distComplexity_lower_bound hp₁ hp₂ hL₀ hΔ hσ hε hε_le
  exact ⟨N₀, hN1, hN_rate, hlt.trans_le (distComplexity_mono_L1 hL₁)⟩

/-- `ℝ≥0∞`-valued form of `smooth_distComplexity_lower_bound` via `ENat.toENNReal`. -/
theorem smooth_distComplexity_lower_bound_toENNReal {L₀ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε) (hε_le : ε ≤ smoothLowerThreshold * Real.sqrt (L₀ * Δ)) :
    ENNReal.ofReal
      (smoothLowerFactor p *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2))) ≤
      (distComplexity L₀ 0 Δ σ p ε).toENNReal := by
  obtain ⟨N₀, _, hN_rate, hlt⟩ :=
    smooth_distComplexity_lower_bound hp₁ hp₂ hL₀ hΔ hσ hε hε_le
  calc ENNReal.ofReal
        (smoothLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2)))
      ≤ ENNReal.ofReal (N₀ : ℝ) := ENNReal.ofReal_le_ofReal hN_rate
    _ = ((N₀ : ℕ∞)).toENNReal := by simp
    _ ≤ (distComplexity L₀ 0 Δ σ p ε).toENNReal := ENat.toENNReal_mono hlt.le

/-! ### 3. Joint $(L_0, L_1)$-smooth minimax SFO lower bound, tightness, and witness -/

/-- Joint accuracy threshold constant $c = \min(\hat{c}, \tilde{c}) = 1 / 122880$. -/
noncomputable def jointLowerThreshold : ℝ := min l1LowerThreshold smoothLowerThreshold

/-- Definitional unfolding of `jointLowerThreshold`. -/
theorem jointLowerThreshold_def :
    jointLowerThreshold = min l1LowerThreshold smoothLowerThreshold := by rfl

/-- Explicit numerical evaluation `jointLowerThreshold = 1 / 122880`. -/
theorem jointLowerThreshold_eq : jointLowerThreshold = 1 / 122880 := by
  rw [jointLowerThreshold_def, l1LowerThreshold_def, smoothLowerThreshold_def]
  norm_num

/-- Strict positivity of `jointLowerThreshold`. -/
theorem jointLowerThreshold_pos : 0 < jointLowerThreshold := by
  rw [jointLowerThreshold_eq]; norm_num

/-- Joint numerical rate constant
$c_p = \min(\hat{c}_p, \tilde{c}_p) / 2 =
2^{-1 / (p - 1)} \cdot 3984^{-p / (p - 1)} / 966656$. -/
noncomputable def jointLowerFactor (p : ℝ) : ℝ :=
  min (l1LowerFactor p) (smoothLowerFactor p) / 2

/-- Definitional unfolding of `jointLowerFactor`. -/
theorem jointLowerFactor_def (p : ℝ) :
    jointLowerFactor p = min (l1LowerFactor p) (smoothLowerFactor p) / 2 := by rfl

/-- Explicit formula for `jointLowerFactor p`. -/
theorem jointLowerFactor_eq (p : ℝ) :
    jointLowerFactor p =
      (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1))) / 966656 := by
  rw [jointLowerFactor_def, l1LowerFactor_def, smoothLowerFactor_def]
  set num := (2 : ℝ) ^ (-(1 / (p - 1))) * (3984 : ℝ) ^ (-(p / (p - 1)))
  have hnum_pos : 0 < num := by positivity
  have hle : num / 483328 ≤ num / 245760 := by linarith
  rw [min_eq_right hle]
  ring

/-- Strict positivity of `jointLowerFactor p` for every `p : ℝ`. -/
theorem jointLowerFactor_pos (p : ℝ) : 0 < jointLowerFactor p := by
  rw [jointLowerFactor_eq]; positivity

/-- **Joint $(L_0, L_1)$-smooth minimax distributional SFO complexity lower bound** (`0 ≤ σ`): for
$1 < p \le 2$, $L_0, L_1, \Delta > 0$, $\sigma \ge 0$, and
$0 < \varepsilon \le \mathrm{jointLowerThreshold} \cdot \min(\sqrt{L_0 \Delta}, L_1 \Delta)$,
there exists an integer query count $N \ge 1$ bounded below by
`jointLowerFactor p * ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε))`
such that `(N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε`. -/
theorem joint_distComplexity_lower_bound {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hε_le : ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      jointLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
            (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) ≤ (N : ℝ) ∧
      (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε := by
  have hmin_nn : 0 ≤ min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) :=
    le_min (Real.sqrt_nonneg _) (by positivity)
  have hε_l1 : ε ≤ l1LowerThreshold * (L₁ * Δ) := by
    calc ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) := hε_le
      _ ≤ l1LowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hmin_nn
      _ ≤ l1LowerThreshold * (L₁ * Δ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) l1LowerThreshold_pos.le
  have hε_sm : ε ≤ smoothLowerThreshold * Real.sqrt (L₀ * Δ) := by
    calc ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) := hε_le
      _ ≤ smoothLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hmin_nn
      _ ≤ smoothLowerThreshold * Real.sqrt (L₀ * Δ) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) smoothLowerThreshold_pos.le
  obtain ⟨N₁, hN₁_pos, hN₁_rate, hN₁_lt⟩ :=
    L1_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ hε hε_l1
  obtain ⟨N₀, hN₀_pos, hN₀_rate, hN₀_lt⟩ :=
    smooth_distComplexity_lower_bound_mono_L1 hp₁ hp₂ hL₀ hL₁.le hΔ hσ hε hε_sm
  let N := max N₀ N₁
  have hN_pos : 1 ≤ N := hN₀_pos.trans (le_max_left N₀ N₁)
  have hN_lt : (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε :=
    max_lt hN₀_lt hN₁_lt
  set M := σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1
  have hM_pos : 0 < M := by positivity
  set c_min := min (l1LowerFactor p) (smoothLowerFactor p)
  have hc0 : c_min * (M * (L₀ * Δ / ε ^ 2)) ≤ (N : ℝ) := by
    calc c_min * (M * (L₀ * Δ / ε ^ 2))
        ≤ smoothLowerFactor p * (M * (L₀ * Δ / ε ^ 2)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (N₀ : ℝ) := hN₀_rate
      _ ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ N₁
  have hc1 : c_min * (M * (L₁ * Δ / ε)) ≤ (N : ℝ) := by
    calc c_min * (M * (L₁ * Δ / ε))
        ≤ l1LowerFactor p * (M * (L₁ * Δ / ε)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (N₁ : ℝ) := hN₁_rate
      _ ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ N₁
  have hN_rate :
      jointLowerFactor p * (M * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) ≤ (N : ℝ) := by
    rw [jointLowerFactor_def]
    change (c_min / 2) * (M * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) ≤ (N : ℝ)
    linarith
  exact ⟨N, hN_pos, hN_rate, hN_lt⟩

/-- **Joint $(L_0, L_1)$-smooth minimax distributional SFO complexity lower bound under
$\sigma > 0$.** -/
theorem joint_distComplexity_lower_bound_of_sigma_pos {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 < σ) (hε : 0 < ε)
    (hε_le : ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      jointLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
            (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) ≤ (N : ℝ) ∧
      (N : ℕ∞) < distComplexity L₀ L₁ Δ σ p ε :=
  joint_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ.le hε hε_le

/-- `ℝ≥0∞`-valued form of `joint_distComplexity_lower_bound` via `ENat.toENNReal`. -/
theorem joint_distComplexity_lower_bound_toENNReal {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hε_le : ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ)) :
    ENNReal.ofReal
      (jointLowerFactor p *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
          (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε))) ≤
      (distComplexity L₀ L₁ Δ σ p ε).toENNReal := by
  obtain ⟨N, _, hN_rate, hlt⟩ :=
    joint_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ hε hε_le
  calc ENNReal.ofReal
        (jointLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
            (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)))
      ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal hN_rate
    _ = ((N : ℕ∞)).toENNReal := by simp
    _ ≤ (distComplexity L₀ L₁ Δ σ p ε).toENNReal := ENat.toENNReal_mono hlt.le

/-- **Hard-instance and per-algorithm function witness for the joint $(L_0, L_1)$-smooth lower
bound.** Under the hypotheses of `joint_distComplexity_lower_bound`, there exist an integer horizon
$N \ge 1$ achieving the joint lower rate, a dimension $d \in \mathbb{N}$, and a distributional SFO
instance `prob` on $\mathbb{R}^d$ against which every randomized first-order algorithm `alg` fails
$\varepsilon$-stationarity at step $N$ and suffers expected gradient norm strictly above
$\varepsilon$ on some hard function `prob.obj θ ∈ funcClass d L₀ L₁ Δ`. -/
theorem exists_hard_instance_joint_lower_bound {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hε_le : ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ)) :
    ∃ (N d : ℕ) (hN : 1 ≤ N) (prob : DistributionalSFO d L₀ L₁ Δ σ p),
      jointLowerFactor p *
          ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
            (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) ≤ (N : ℝ) ∧
      (∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ¬ AchievesStationarity prob alg ε N) ∧
      (∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ∃ θ : prob.Idx,
          prob.obj θ ∈ funcClass d L₀ L₁ Δ ∧
          IsPBCMOracle p σ prob.sampleMeasure (prob.obj θ) (prob.oracle θ) ∧
          ENNReal.ofReal ε <
            ∫⁻ q : alg.Seed × (Fin N → prob.Sample),
              ENNReal.ofReal ‖gradient (prob.obj θ)
                (algQueryFin alg (prob.oracle θ) q.1 q.2 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)‖
              ∂(alg.seedMeasure.prod (Measure.pi fun _ : Fin N ↦ prob.sampleMeasure))) := by
  obtain ⟨N, hN, hN_rate, hlt⟩ :=
    joint_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ hε hε_le
  obtain ⟨d, prob, hnot, hwit⟩ := exists_hard_instance_of_lt_distComplexity hN hlt
  exact ⟨N, d, hN, prob, hN_rate, hnot, hwit⟩

/-- **Deterministic exact-oracle specialization ($\sigma = 0$)**: for $1 < p \le 2$,
$L_0, L_1, \Delta > 0$, and
$0 < \varepsilon \le \mathrm{jointLowerThreshold} \cdot \min(\sqrt{L_0 \Delta}, L_1 \Delta)$,
`distComplexity L₀ L₁ Δ 0 p ε` exceeds an integer $N \ge 1$ satisfying
`jointLowerFactor p * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) ≤ (N : ℝ)`. -/
theorem joint_distComplexity_lower_bound_deterministic {L₀ L₁ Δ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hε : 0 < ε)
    (hε_le : ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ)) :
    ∃ N : ℕ, 1 ≤ N ∧
      jointLowerFactor p * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) ≤ (N : ℝ) ∧
      (N : ℕ∞) < distComplexity L₀ L₁ Δ 0 p ε := by
  obtain ⟨N, hN1, hN_rate, hlt⟩ :=
    joint_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ le_rfl hε hε_le
  have hp_div_ne : p / (p - 1) ≠ 0 :=
    div_ne_zero (zero_lt_one.trans hp₁).ne' (sub_pos.mpr hp₁).ne'
  rw [Real.zero_rpow hp_div_ne, zero_div, zero_add, one_mul] at hN_rate
  exact ⟨N, hN1, hN_rate, hlt⟩

/-- **Two-sided minimax tightness of distributional SFO complexity for $(L_0, L_1)$-smooth
nonconvex optimization under $(p, \sigma)$-BCM noise**: for all $1 < p \le 2$,
$L_0, L_1, \Delta > 0$, $\sigma \ge 0$, and
$0 < \varepsilon \le \mathrm{jointLowerThreshold} \cdot \min(\sqrt{L_0 \Delta}, L_1 \Delta)$,
`distComplexity L₀ L₁ Δ σ p ε` is finite and its real value is sandwiched up to universal
$p$-dependent constants around
$((\sigma / \varepsilon)^{p / (p - 1)} + 1) (L_0 \Delta / \varepsilon^2 +
L_1 \Delta / \varepsilon)$. -/
theorem minimax_distComplexity_tight {L₀ L₁ Δ σ p ε : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hΔ : 0 < Δ)
    (hσ : 0 ≤ σ) (hε : 0 < ε)
    (hε_le : ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ)) :
    distComplexity L₀ L₁ Δ σ p ε ≠ ⊤ ∧
    jointLowerFactor p *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
          (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) <
      (distComplexity L₀ L₁ Δ σ p ε).toENNReal.toReal ∧
    (distComplexity L₀ L₁ Δ σ p ε).toENNReal.toReal ≤
      (32 * (32 * Real.sqrt 2) ^ (p / (p - 1)) + 65) *
        ((σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) *
          (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)) := by
  have hL_sum : 0 < L₀ + L₁ := add_pos hL₀ hL₁
  set b := nsgdBatchSize p σ ε
  set K := nsgdHorizon Δ (nsgdStepsize L₀ L₁ ε) ε
  have hup_enat : distComplexity L₀ L₁ Δ σ p ε ≤ ((b * K + 1 : ℕ) : ℕ∞) :=
    distComplexity_le_nsgd hp₁ hp₂ hσ hΔ hε hL₀.le hL₁.le hL_sum
  have hne_top : distComplexity L₀ L₁ Δ σ p ε ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (b * K + 1)) hup_enat
  obtain ⟨M, hM_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have htoReal_eq : (distComplexity L₀ L₁ Δ σ p ε).toENNReal.toReal = (M : ℝ) := by
    rw [← hM_eq]; simp
  obtain ⟨N, _, hN_rate, hN_lt⟩ :=
    joint_distComplexity_lower_bound hp₁ hp₂ hL₀ hL₁ hΔ hσ hε hε_le
  have hNM : N < M := by
    rw [← hM_eq] at hN_lt
    exact Nat.cast_lt.mp hN_lt
  have hNM_real : (N : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hNM
  have hM_le_nat : M ≤ b * K + 1 := by
    rw [← hM_eq] at hup_enat
    exact Nat.cast_le.mp hup_enat
  have hM_le_real : (M : ℝ) ≤ ((b * K : ℕ) : ℝ) + 1 := by exact_mod_cast hM_le_nat
  have hε_l1 : ε ≤ (1 / 122880) * (L₁ * Δ) := by
    calc ε ≤ jointLowerThreshold * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) := hε_le
      _ = (1 / 122880) * min (Real.sqrt (L₀ * Δ)) (L₁ * Δ) := by rw [jointLowerThreshold_eq]
      _ ≤ (1 / 122880) * (L₁ * Δ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hl1_ge : 122880 ≤ L₁ * Δ / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hsum_ge_one : 1 ≤ L₀ * Δ / ε ^ 2 + L₁ * Δ / ε := by
    have h0 : 0 ≤ L₀ * Δ / ε ^ 2 := by positivity
    linarith
  have hdom : 1 ≤ 16 * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε) := by linarith
  have hbk_le := nsgd_oracle_complexity_le_dominant p hσ hΔ hε hL₀.le hL₁.le hL_sum hdom
  set Rate := (σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1) * (L₀ * Δ / ε ^ 2 + L₁ * Δ / ε)
  have hRate_ge_one : 1 ≤ Rate := by
    dsimp only [Rate]
    have hfac1 : 1 ≤ σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) + 1 := by
      have : 0 ≤ σ ^ (p / (p - 1)) / ε ^ (p / (p - 1)) := by positivity
      linarith
    nlinarith
  refine ⟨hne_top, ?_, ?_⟩
  · rw [htoReal_eq]
    exact hN_rate.trans_lt hNM_real
  · rw [htoReal_eq]
    dsimp only [b, K] at hM_le_real
    linarith

/-- **Intended-domain joint non-vacuity witness** at
$(p, L_0, L_1, \Delta, \sigma, \varepsilon) = (2, 1, 1, 122880^2, 1, 1)$: simultaneously
instantiates all standing positivity and small-accuracy hypotheses (`1 < p ≤ 2`, `0 < L₀`,
`0 < L₁`, `0 < Δ`, `0 < σ`, `0 < ε`, and `ε ≤ jointLowerThreshold * min √(L₀ Δ) (L₁ Δ)`) and
exhibits concrete dimension $d \ge 1$, distributional problem instance `prob`, and finite integer
bounds $1 \le N_{\mathrm{low}} < N_{\mathrm{up}}$ sandwiching `distComplexityDim` and
`distComplexity`. -/
theorem exists_joint_minimax_witness :
    let Δ₀ : ℝ := 122880 ^ 2
    (1 : ℝ) ≤ jointLowerThreshold * min (Real.sqrt (1 * Δ₀)) (1 * Δ₀) ∧
    ∃ (d N_low N_up : ℕ) (prob : DistributionalSFO d 1 1 Δ₀ 1 2),
      1 ≤ d ∧ 1 ≤ N_low ∧ N_low < N_up ∧
      (∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
        ∀ t : ℕ, t ≤ N_low → ¬ AchievesStationarity prob alg 1 t) ∧
      (N_low : ℕ∞) < distComplexityDim d 1 1 Δ₀ 1 2 1 ∧
      distComplexityDim d 1 1 Δ₀ 1 2 1 ≤ distComplexity 1 1 Δ₀ 1 2 1 ∧
      distComplexity 1 1 Δ₀ 1 2 1 ≤ (N_up : ℕ∞) := by
  dsimp only
  set Δ₀ : ℝ := 122880 ^ 2
  have hthresh : (1 : ℝ) ≤ jointLowerThreshold * min (Real.sqrt (1 * Δ₀)) (1 * Δ₀) := by
    rw [jointLowerThreshold_eq]
    have hsqrt : Real.sqrt (1 * Δ₀) = 122880 := by
      dsimp only [Δ₀]; rw [one_mul, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hmin : min (122880 : ℝ) (1 * Δ₀) = 122880 :=
      min_eq_left (by dsimp only [Δ₀]; norm_num)
    rw [hmin]
    norm_num
  set a := hardScaleA 1 1
  have hquot_ge8 : 8 ≤ Δ₀ / (2 * a) := by
    dsimp only [Δ₀, a]
    rw [hardScaleA_def]
    norm_num
  set T := Nat.floor (Δ₀ / (2 * a))
  obtain ⟨hT8, hT1, hT_le, _⟩ := calibrated_chain_floor_bounds hquot_ge8
  have hgap : 2 * a * (T : ℝ) ≤ Δ₀ := by
    have ha_pos : 0 < a := hardScaleA_pos zero_lt_one zero_lt_one
    calc 2 * a * (T : ℝ) ≤ 2 * a * (Δ₀ / (2 * a)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = Δ₀ := mul_div_cancel₀ Δ₀ (by positivity)
  set q := revelationProb 2 1 1
  have hq₀ : 0 < q := revelationProb_pos 2 zero_lt_one zero_le_one
  have hq₁ : q ≤ 1 := revelationProb_le_one 2 1 1
  set N_low := Nat.floor (((T : ℝ) - Real.log 4) / (2 * q))
  obtain ⟨hN_low1, hN_low_le, _⟩ := calibrated_query_floor_bounds hT8 hq₀ hq₁
  let d := Nat.ceil ((T : ℝ) + 32 * globalHardRadius T (hardMu 1 1 1) ^ 2 *
    Real.log (4 * (T : ℝ) ^ 2 / q))
  have hTd : T ≤ d :=
    le_of_rotation_dim_bound (globalHardRadius T (hardMu 1 1 1)) hT1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hq₀ hq₁
      (by rw [show 2 * (T : ℝ) ^ 2 / (q * (1 / 2)) = 4 * (T : ℝ) ^ 2 / q by ring])
  have hd1 : 1 ≤ d := hT1.trans hTd
  let prob := hardDistSFO hTd hT1 zero_lt_one zero_lt_one zero_lt_one hgap
    one_lt_two le_rfl zero_le_one
  have hnot_stat : ∀ alg : RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)),
      ∀ t : ℕ, t ≤ N_low → ¬ AchievesStationarity prob alg 1 t := fun alg t ht ↦
    not_achievesStationarity_hardDistSFO hT1 zero_lt_one zero_lt_one zero_lt_one hgap
      one_lt_two le_rfl zero_le_one le_rfl hN_low_le alg ht
  have hdim_gt : (N_low : ℕ∞) < distComplexityDim d 1 1 Δ₀ 1 2 1 :=
    lt_distComplexityDim_of_forall_alg ⟨prob, hnot_stat⟩
  have hdim_le : distComplexityDim d 1 1 Δ₀ 1 2 1 ≤ distComplexity 1 1 Δ₀ 1 2 1 :=
    le_distComplexity_of_dim d 1 1 Δ₀ 1 2 1
  let N_up := nsgdBatchSize 2 1 1 * nsgdHorizon Δ₀ (nsgdStepsize 1 1 1) 1 + 1
  have hup : distComplexity 1 1 Δ₀ 1 2 1 ≤ (N_up : ℕ∞) :=
    distComplexity_le_nsgd one_lt_two le_rfl zero_le_one (by dsimp only [Δ₀]; positivity)
      zero_lt_one zero_le_one zero_le_one (by norm_num)
  have hlt_nat : N_low < N_up := Nat.cast_lt.mp ((hdim_gt.trans_le hdim_le).trans_le hup)
  exact ⟨hthresh, d, N_low, N_up, prob, hd1, hN_low1, hlt_nat, hnot_stat, hdim_gt, hdim_le, hup⟩

end Papers.arxiv_2610_21692

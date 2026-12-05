module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.ResLinBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Random Graphs) & Theorem 1.2: Average-Case `Res(⊕)` Lower Bounds

This module derives the random-graph `Res(⊕)` lower bounds of Section 5
(`sec-binCliqueResLin.tex:9-76`) and Theorem 1.2 (`thm:ResLin-informal`,
`sec-introduction.tex:75-78`) from Lemma 3.4 (`lemma_neighbor_concentrates`) and
Theorem 5.2 (`thm_reslin_bound_bcn_block`).

## Main results

* `Papers.arxiv_2605_10941.thm_reslin_bound_random_graph_low`
  (`thm:reslin-bound-random-graph`, regime `0 < γ < 1/2`): a.a.s. `D * √(log S) ≥ c * n^(3γ/2)`.
* `Papers.arxiv_2605_10941.thm_reslin_bound_random_graph_mid`
  (`thm:reslin-bound-random-graph`, regime `1/2 ≤ γ < 1`): a.a.s.
  `D * √(log S) ≥ c * n^((1+γ)/2) / √(log(k * n))`.
* `Papers.arxiv_2605_10941.thm_reslin_bound_random_graph_high`
  (`thm:reslin-bound-random-graph`, regime `γ ≥ 1`): a.a.s. `D * √(log S) ≥ c * n^(1 - ε)`.
* `Papers.arxiv_2605_10941.thm_ResLin_informal` (`thm:ResLin-informal`): a.a.s. unsatisfiability
  and `exp(Ω(N^η))` size lower bound for `Res(⊕)` refutations of `bCliqueCNF G` of depth at most
  `m^(3/2 - ε)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators
open Filter

/-! ### Theorem 5.1 (`thm:reslin-bound-random-graph`) and Theorem 1.2 (`thm:ResLin-informal`) -/

section RandomGraphResLin

/-- **Theorem 5.1 (`thm:reslin-bound-random-graph`, `sec-binCliqueResLin.tex:9-22, 44-76`)**:
Let `γ > 0`, `p(b) ∈ [1 - n^(-γ), 1]` (`n = 2^b`), and `k(b) ≥ 1` with `log k(b) = o(n^η)` for
every `η > 0`. Then asymptotically almost surely for `G ~ G(n, p, k)`, every `Res(⊕)` refutation
`π` of `bCliqueBlockCNF G` (and hence of `bCliqueCNF G`) satisfies:
1. If `0 < γ < 1/2`: `D * √(log S) ≥ c * n^(3γ/2)`;
2. If `1/2 ≤ γ < 1`: `D * √(log S) ≥ c * n^((1+γ)/2) / √(log(k * n))`;
3. If `γ ≥ 1` and `ε > 0`: `D * √(log S) ≥ c * n^(1 - ε)`. -/
theorem thm_reslin_bound_random_graph_low {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (k : ℕ → ℕ) (hk1 : ∀ b, 1 ≤ k b)
    (hk_sub : ∀ η : ℝ, 0 < η →
      Tendsto (fun b : ℕ ↦ Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ η) atTop (nhds 0))
    (p : ℕ → unitInterval)
    (hp : ∀ b, 1 - (2 ^ b : ℝ) ^ (-γ) ≤ (p b : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun b : ℕ ↦
        ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure
          {G | ∀ π : ResLinRefutation (bCliqueBlockCNF G),
            c * (2 ^ b : ℝ) ^ (3 * γ / 2) ≤
              (π.depth : ℝ) * Real.sqrt (Real.log (π.length : ℝ))}).toReal)
        atTop (nhds 1) := by
  refine ⟨1 / 15000000, by norm_num, ?_⟩
  let β : ℕ → ℝ := fun b ↦
    Real.sqrt (18 * Real.log ((k b : ℝ) * (2 ^ b : ℝ)) / (2 ^ b : ℝ) ^ (1 - γ))
  have hconc := lemma_neighbor_concentrates hγ0 (by linarith : γ < 1) k hk1 p hp β (fun _ ↦ le_rfl)
  have ht_n : Tendsto (fun b : ℕ ↦ (2 ^ b : ℝ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hgap_pos : 0 < 1 - 2 * γ := by linarith
  have hlogk_o := hk_sub (1 - 2 * γ) hgap_pos
  have hlogn_o : Tendsto (fun b : ℕ ↦ Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ (1 - 2 * γ))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hgap_pos).tendsto_div_nhds_zero.comp ht_n
  have hev_k : ∀ᶠ b : ℕ in atTop,
      Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ (1 - 2 * γ) ≤ 1 / 10000000 :=
    hlogk_o.eventually (Iic_mem_nhds (by norm_num))
  have hev_n : ∀ᶠ b : ℕ in atTop,
      Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ (1 - 2 * γ) ≤ 1 / 10000000 :=
    hlogn_o.eventually (Iic_mem_nhds (by norm_num))
  have hev_nd : ∀ᶠ b : ℕ in atTop, (200 : ℝ) ≤ (2 ^ b : ℝ) ^ γ :=
    ((tendsto_rpow_atTop hγ0).comp ht_n).eventually_ge_atTop 200
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_k, hev_n, hev_nd, Filter.eventually_ge_atTop 2] with b hbk hbn hnd hb2
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure.mono fun G hG π ↦ ?_)
    set n : ℝ := (2 ^ b : ℝ)
    have hn_pos : 0 < n := by positivity
    have hn_ge2 : (2 : ℝ) ≤ n := by
      have h2 : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      change (2 : ℝ) ≤ (2 ^ b : ℝ)
      exact_mod_cast h2
    have hk_ge1 : (1 : ℝ) ≤ (k b : ℝ) := by exact_mod_cast hk1 b
    have hlog_pos : 0 < Real.log ((k b : ℝ) * n) := Real.log_pos (by nlinarith)
    have hlog_add : Real.log ((k b : ℝ) * n) = Real.log (k b : ℝ) + Real.log n :=
      Real.log_mul (by positivity) hn_pos.ne'
    have hgap_pow : 0 < n ^ (1 - 2 * γ) := Real.rpow_pos_of_pos hn_pos _
    have hlog_le : Real.log ((k b : ℝ) * n) ≤ (2 / 10000000 : ℝ) * n ^ (1 - 2 * γ) := by
      have h1 := (div_le_iff₀ hgap_pow).1 hbk
      have h2 := (div_le_iff₀ hgap_pow).1 hbn
      linarith
    have hβ0 : 0 < β b := Real.sqrt_pos.2 (div_pos (by linarith) (Real.rpow_pos_of_pos hn_pos _))
    have hβ_sq : (β b) ^ 2 ≤ (36 / 10000000 : ℝ) * n ^ (-γ) := by
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      have hmul : n ^ (-γ) * n ^ (1 - γ) = n ^ (1 - 2 * γ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      nlinarith [hmul]
    have hβ_lt : β b < 1 / 300 := by
      have hng_le : n ^ (-γ) ≤ 1 := by
        rw [Real.rpow_neg hn_pos.le, inv_le_one₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith
      have hsq : (β b) ^ 2 < (1 / 300 : ℝ) ^ 2 := by nlinarith
      nlinarith [hβ0]
    set R : ℕ := Nat.floor (n ^ γ / 100)
    have hR1 : 1 ≤ R := by rw [Nat.one_le_floor_iff]; linarith
    have hR_le_nd : (R : ℝ) ≤ n ^ γ / 100 := Nat.floor_le (by positivity)
    have hR_ge : n ^ γ / 200 ≤ (R : ℝ) := by
      have hlt := Nat.lt_floor_add_one (n ^ γ / 100)
      change n ^ γ / 100 < (R : ℝ) + 1 at hlt
      have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    have hR_le_pow : (R : ℝ) ≤ n ^ γ := by linarith
    have hGR : HasBoundedCommonNeighbors G (p b : ℝ) (β b) (R : ℝ) := hG.mono_R hR_le_pow
    have hα0 : 0 < (p b : ℝ) := by
      have h1 : n ^ (-γ) ≤ 1 / 200 := by
        rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith
      linarith [hp b]
    have hRα : (R : ℝ) * (100 * (1 - (p b : ℝ))) ≤ 1 := by
      have h1 : 1 - (p b : ℝ) ≤ n ^ (-γ) := by linarith [hp b]
      have hnn : 0 ≤ 100 * (1 - (p b : ℝ)) := by linarith [(p b).2.2]
      have hmul : (R : ℝ) * (100 * (1 - (p b : ℝ))) ≤ (n ^ γ / 100) * (100 * n ^ (-γ)) :=
        mul_le_mul hR_le_nd (by linarith) hnn (by positivity)
      have hcan : (n ^ γ / 100) * (100 * n ^ (-γ)) = 1 := by
        rw [show (n ^ γ / 100) * (100 * n ^ (-γ)) = n ^ γ * n ^ (-γ) by ring,
          ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      linarith
    have hbd := thm_reslin_bound_bcn_block hGR hα0 (p b).2.2 hβ0 hβ_lt hRα hR1 π
    -- Show `√R ≤ 1 / β b`, hence `min(√R, 1/β) = √R`.
    have hsqrtR_le_invβ : Real.sqrt (R : ℝ) ≤ 1 / β b := by
      rw [le_div_iff₀ hβ0]
      have hsq : (Real.sqrt (R : ℝ) * β b) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg R)]
        have hcan : n ^ γ * n ^ (-γ) = 1 := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        have h1 : (R : ℝ) * (β b) ^ 2 ≤ (n ^ γ / 100) * ((36 / 10000000 : ℝ) * n ^ (-γ)) :=
          mul_le_mul hR_le_nd hβ_sq (sq_nonneg _) (by positivity)
        have h2 : (n ^ γ / 100) * ((36 / 10000000 : ℝ) * n ^ (-γ)) = 36 / 1000000000 := by
          calc _ = (36 / 1000000000 : ℝ) * (n ^ γ * n ^ (-γ)) := by ring
            _ = 36 / 1000000000 := by rw [hcan, mul_one]
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (R : ℝ)) hβ0.le]
    rw [min_eq_left hsqrtR_le_invβ] at hbd
    have hR_32 : (1 / 3000 : ℝ) * n ^ (3 * γ / 2) ≤ (R : ℝ) * Real.sqrt (R : ℝ) := by
      have hsq : ((1 / 3000 : ℝ) * n ^ (3 * γ / 2)) ^ 2 ≤ ((R : ℝ) * Real.sqrt (R : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg R),
          ← Real.rpow_natCast (n ^ (3 * γ / 2)), ← Real.rpow_mul hn_pos.le,
          show (3 * γ / 2) * (2 : ℕ) = 3 * γ by push_cast; ring]
        have hR3 : (n ^ γ / 200) ^ 3 ≤ (R : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hR_ge 3
        have hn3 : (n ^ γ) ^ (3 : ℕ) = n ^ (3 * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
        have h200 : (n ^ γ / 200) ^ 3 = (1 / 8000000 : ℝ) * n ^ (3 * γ) := by
          rw [div_pow, hn3]; ring
        have hRsq : (R : ℝ) ^ 2 * (R : ℝ) = (R : ℝ) ^ 3 := by ring
        rw [hRsq]
        have hpow_nn : 0 ≤ n ^ (3 * γ) := (Real.rpow_pos_of_pos hn_pos _).le
        nlinarith
      nlinarith [mul_nonneg (Nat.cast_nonneg R) (Real.sqrt_nonneg (R : ℝ)),
        Real.rpow_pos_of_pos hn_pos (3 * γ / 2)]
    linarith
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

/-- **Theorem 5.1, middle regime (`1/2 ≤ γ < 1`)**. -/
theorem thm_reslin_bound_random_graph_mid {γ : ℝ} (hγ_lo : 1 / 2 ≤ γ) (hγ_hi : γ < 1)
    (k : ℕ → ℕ) (hk1 : ∀ b, 1 ≤ k b)
    (hk_sub : ∀ η : ℝ, 0 < η →
      Tendsto (fun b : ℕ ↦ Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ η) atTop (nhds 0))
    (p : ℕ → unitInterval)
    (hp : ∀ b, 1 - (2 ^ b : ℝ) ^ (-γ) ≤ (p b : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun b : ℕ ↦
        ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure
          {G | ∀ π : ResLinRefutation (bCliqueBlockCNF G),
            c * (2 ^ b : ℝ) ^ ((1 + γ) / 2) / Real.sqrt (Real.log ((k b : ℝ) * (2 ^ b : ℝ))) ≤
              (π.depth : ℝ) * Real.sqrt (Real.log (π.length : ℝ))}).toReal)
        atTop (nhds 1) := by
  refine ⟨1 / 100000000, by norm_num, ?_⟩
  let β : ℕ → ℝ := fun b ↦
    Real.sqrt (18 * Real.log ((k b : ℝ) * (2 ^ b : ℝ)) / (2 ^ b : ℝ) ^ (1 - γ))
  have hconc :=
    lemma_neighbor_concentrates (by linarith : 0 < γ) hγ_hi k hk1 p hp β (fun _ ↦ le_rfl)
  have ht_n : Tendsto (fun b : ℕ ↦ (2 ^ b : ℝ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hev_k : ∀ᶠ b : ℕ in atTop,
      Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ (1 - γ) ≤ 1 / 10000000 :=
    (hk_sub (1 - γ) h1γ_pos).eventually (Iic_mem_nhds (by norm_num))
  have hev_n : ∀ᶠ b : ℕ in atTop,
      Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ (1 - γ) ≤ 1 / 10000000 :=
    ((isLittleO_log_rpow_atTop h1γ_pos).tendsto_div_nhds_zero.comp ht_n).eventually
      (Iic_mem_nhds (by norm_num))
  have hev_nd : ∀ᶠ b : ℕ in atTop, (200 : ℝ) ≤ (2 ^ b : ℝ) ^ γ :=
    ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp ht_n).eventually_ge_atTop 200
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_k, hev_n, hev_nd, Filter.eventually_ge_atTop 12] with b hbk hbn hnd hb12
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure.mono fun G hG π ↦ ?_)
    set n : ℝ := (2 ^ b : ℝ)
    have hn_pos : 0 < n := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k b : ℝ) := by exact_mod_cast hk1 b
    have hlog_ge : (6 : ℝ) ≤ Real.log ((k b : ℝ) * n) := by
      have h1 : (12 : ℝ) * Real.log 2 ≤ Real.log n := by
        dsimp only [n]; rw [Real.log_pow]
        have hb12r : (12 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb12
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have h2 : Real.log n ≤ Real.log ((k b : ℝ) * n) :=
        Real.log_le_log hn_pos (by nlinarith)
      linarith [Real.log_two_gt_d9]
    have hlog_pos : 0 < Real.log ((k b : ℝ) * n) := by linarith
    have hlog_add : Real.log ((k b : ℝ) * n) = Real.log (k b : ℝ) + Real.log n :=
      Real.log_mul (by positivity) hn_pos.ne'
    have h1γ_pow : 0 < n ^ (1 - γ) := Real.rpow_pos_of_pos hn_pos _
    have hlog_le : Real.log ((k b : ℝ) * n) ≤ (2 / 10000000 : ℝ) * n ^ (1 - γ) := by
      have h1 := (div_le_iff₀ h1γ_pow).1 hbk
      have h2 := (div_le_iff₀ h1γ_pow).1 hbn
      linarith
    have hβ0 : 0 < β b := Real.sqrt_pos.2 (div_pos (by linarith) h1γ_pow)
    have hβ_lt : β b < 1 / 300 := by
      have hsq : (β b) ^ 2 < (1 / 300 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), div_lt_iff₀ h1γ_pow]
        nlinarith
      nlinarith [hβ0]
    set R : ℕ := Nat.floor (n ^ γ / 100)
    have hR1 : 1 ≤ R := by rw [Nat.one_le_floor_iff]; linarith
    have hR_le_nd : (R : ℝ) ≤ n ^ γ / 100 := Nat.floor_le (by positivity)
    have hR_ge : n ^ γ / 200 ≤ (R : ℝ) := by
      have hlt := Nat.lt_floor_add_one (n ^ γ / 100)
      change n ^ γ / 100 < (R : ℝ) + 1 at hlt
      have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    have hGR : HasBoundedCommonNeighbors G (p b : ℝ) (β b) (R : ℝ) := hG.mono_R (by linarith)
    have hα0 : 0 < (p b : ℝ) := by
      have h1 : n ^ (-γ) ≤ 1 / 200 := by
        rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        linarith
      linarith [hp b]
    have hRα : (R : ℝ) * (100 * (1 - (p b : ℝ))) ≤ 1 := by
      have h1 : 1 - (p b : ℝ) ≤ n ^ (-γ) := by linarith [hp b]
      have hnn : 0 ≤ 100 * (1 - (p b : ℝ)) := by linarith [(p b).2.2]
      have hmul : (R : ℝ) * (100 * (1 - (p b : ℝ))) ≤ (n ^ γ / 100) * (100 * n ^ (-γ)) :=
        mul_le_mul hR_le_nd (by linarith) hnn (by positivity)
      have hcan : (n ^ γ / 100) * (100 * n ^ (-γ)) = 1 := by
        rw [show (n ^ γ / 100) * (100 * n ^ (-γ)) = n ^ γ * n ^ (-γ) by ring,
          ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      linarith
    have hbd := thm_reslin_bound_bcn_block hGR hα0 (p b).2.2 hβ0 hβ_lt hRα hR1 π
    -- Show `1 / (10 * β b) ≤ √R`, so `min(√R, 1/β) ≥ 1 / (10 * β b)`.
    have hinv_le : 1 / (10 * β b) ≤ min (Real.sqrt (R : ℝ)) (1 / β b) := by
      rw [le_min_iff]
      refine ⟨?_, ?_⟩
      · have hsq : (1 / (10 * β b)) ^ 2 ≤ (R : ℝ) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity),
            div_le_iff₀ (by positivity)]
          have h100 : (10 : ℝ) ^ 2 * (18 * Real.log ((k b : ℝ) * n) / n ^ (1 - γ)) =
              1800 * Real.log ((k b : ℝ) * n) / n ^ (1 - γ) := by ring
          rw [h100]
          have h1 : (1 : ℝ) ≤ (R : ℝ) * (1800 * Real.log ((k b : ℝ) * n) / n ^ (1 - γ)) := by
            rw [mul_div_assoc', le_div_iff₀ h1γ_pow, one_mul]
            have hpow_le : n ^ (1 - γ) ≤ n ^ γ :=
              Real.rpow_le_rpow_of_exponent_le (by
                have : (1 : ℝ) ≤ 2 ^ b := by exact_mod_cast Nat.one_le_two_pow
                exact this) (by linarith)
            nlinarith
          exact h1
        calc 1 / (10 * β b) = Real.sqrt ((1 / (10 * β b)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt hsq
      · rw [div_le_div_iff₀ (by positivity) hβ0]; linarith
    have hinv_eq : 1 / β b = n ^ ((1 - γ) / 2) / Real.sqrt (18 * Real.log ((k b : ℝ) * n)) := by
      dsimp only [β]
      rw [Real.sqrt_div (by positivity), one_div_div, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    have hsqrt18 : Real.sqrt (18 * Real.log ((k b : ℝ) * n)) ≤
        5 * Real.sqrt (Real.log ((k b : ℝ) * n)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h18 : Real.sqrt 18 ≤ 5 := by
        calc Real.sqrt 18 ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 5 := Real.sqrt_sq (by norm_num)
      exact mul_le_mul_of_nonneg_right h18 (Real.sqrt_nonneg _)
    have hmin_lb : n ^ ((1 - γ) / 2) / (50 * Real.sqrt (Real.log ((k b : ℝ) * n))) ≤
        min (Real.sqrt (R : ℝ)) (1 / β b) := by
      refine le_trans ?_ hinv_le
      have heq : 1 / (10 * β b) = (1 / 10 : ℝ) * (1 / β b) := by ring
      rw [heq, hinv_eq]
      rw [div_le_iff₀ (by positivity)]
      have hden_pos : 0 < Real.sqrt (18 * Real.log ((k b : ℝ) * n)) :=
        Real.sqrt_pos.2 (by positivity)
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      have hpow_nn : 0 ≤ n ^ ((1 - γ) / 2) := (Real.rpow_pos_of_pos hn_pos _).le
      nlinarith
    have hcomb : (1 / 100000000 : ℝ) * n ^ ((1 + γ) / 2) /
        Real.sqrt (Real.log ((k b : ℝ) * n)) ≤
        (1 / 5000 : ℝ) * (R : ℝ) * min (Real.sqrt (R : ℝ)) (1 / β b) := by
      have h1 : (1 / 5000 : ℝ) * (n ^ γ / 200) *
          (n ^ ((1 - γ) / 2) / (50 * Real.sqrt (Real.log ((k b : ℝ) * n)))) ≤
          (1 / 5000 : ℝ) * (R : ℝ) * min (Real.sqrt (R : ℝ)) (1 / β b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR_ge (by norm_num)) hmin_lb
          (by positivity) (by positivity)
      have hpow_comb : n ^ γ * n ^ ((1 - γ) / 2) = n ^ ((1 + γ) / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have heq : (1 / 5000 : ℝ) * (n ^ γ / 200) *
          (n ^ ((1 - γ) / 2) / (50 * Real.sqrt (Real.log ((k b : ℝ) * n)))) =
          (1 / 50000000 : ℝ) * n ^ ((1 + γ) / 2) / Real.sqrt (Real.log ((k b : ℝ) * n)) := by
        calc _ = (1 / 50000000 : ℝ) * (n ^ γ * n ^ ((1 - γ) / 2)) /
              Real.sqrt (Real.log ((k b : ℝ) * n)) := by ring
          _ = _ := by rw [hpow_comb]
      rw [heq] at h1
      have hle' : (1 / 100000000 : ℝ) * n ^ ((1 + γ) / 2) /
          Real.sqrt (Real.log ((k b : ℝ) * n)) ≤
          (1 / 50000000 : ℝ) * n ^ ((1 + γ) / 2) / Real.sqrt (Real.log ((k b : ℝ) * n)) := by
        have hnn : 0 ≤ n ^ ((1 + γ) / 2) := (Real.rpow_pos_of_pos hn_pos _).le
        exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      exact hle'.trans h1
    exact hcomb.trans hbd
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

/-- **Theorem 5.1, high regime (`γ ≥ 1`, any `ε > 0`)**. -/
theorem thm_reslin_bound_random_graph_high {γ ε : ℝ} (hγ1 : 1 ≤ γ) (hε0 : 0 < ε)
    (k : ℕ → ℕ) (hk1 : ∀ b, 1 ≤ k b)
    (hk_sub : ∀ η : ℝ, 0 < η →
      Tendsto (fun b : ℕ ↦ Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ η) atTop (nhds 0))
    (p : ℕ → unitInterval)
    (hp : ∀ b, 1 - (2 ^ b : ℝ) ^ (-γ) ≤ (p b : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun b : ℕ ↦
        ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure
          {G | ∀ π : ResLinRefutation (bCliqueBlockCNF G),
            c * (2 ^ b : ℝ) ^ (1 - ε) ≤
              (π.depth : ℝ) * Real.sqrt (Real.log (π.length : ℝ))}).toReal)
        atTop (nhds 1) := by
  let δ : ℝ := max (1 / 2) (1 - ε)
  have hδ_lo : 1 / 2 ≤ δ := le_max_left _ _
  have hδ_hi : δ < 1 := max_lt (by norm_num) (by linarith)
  have hδ_ge : 1 - ε ≤ δ := le_max_right _ _
  have hpδ : ∀ b, 1 - (2 ^ b : ℝ) ^ (-δ) ≤ (p b : ℝ) := fun b ↦ by
    have hpow : (2 ^ b : ℝ) ^ (-γ) ≤ (2 ^ b : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) (by linarith)
    linarith [hp b]
  obtain ⟨c, hc_pos, hmid⟩ := thm_reslin_bound_random_graph_mid hδ_lo hδ_hi k hk1 hk_sub p hpδ
  refine ⟨c, hc_pos, ?_⟩
  have ht_n : Tendsto (fun b : ℕ ↦ (2 ^ b : ℝ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hη : 0 < 1 - δ := by linarith
  have hev_k : ∀ᶠ b : ℕ in atTop, Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ (1 - δ) ≤ 1 / 2 :=
    (hk_sub (1 - δ) hη).eventually (Iic_mem_nhds (by norm_num))
  have hev_n : ∀ᶠ b : ℕ in atTop, Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ (1 - δ) ≤ 1 / 2 :=
    ((isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp ht_n).eventually
      (Iic_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmid tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_k, hev_n, Filter.eventually_ge_atTop 2] with b hbk hbn hb2
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure.mono fun G hG π ↦ ?_)
    set n : ℝ := (2 ^ b : ℝ)
    have hn_pos : 0 < n := by positivity
    have hn_ge2 : (2 : ℝ) ≤ n := by
      have h2 : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      change (2 : ℝ) ≤ (2 ^ b : ℝ)
      exact_mod_cast h2
    have hk_ge1 : (1 : ℝ) ≤ (k b : ℝ) := by exact_mod_cast hk1 b
    have hlog_pos : 0 < Real.log ((k b : ℝ) * n) := Real.log_pos (by nlinarith)
    have hlog_add : Real.log ((k b : ℝ) * n) = Real.log (k b : ℝ) + Real.log n :=
      Real.log_mul (by positivity) hn_pos.ne'
    have h1δ_pow : 0 < n ^ (1 - δ) := Real.rpow_pos_of_pos hn_pos _
    have hlog_le : Real.log ((k b : ℝ) * n) ≤ n ^ (1 - δ) := by
      have h1 := (div_le_iff₀ h1δ_pow).1 hbk
      have h2 := (div_le_iff₀ h1δ_pow).1 hbn
      linarith
    have hsqrt_le : Real.sqrt (Real.log ((k b : ℝ) * n)) ≤ n ^ ((1 - δ) / 2) := by
      calc Real.sqrt (Real.log ((k b : ℝ) * n))
          ≤ Real.sqrt (n ^ (1 - δ)) := Real.sqrt_le_sqrt hlog_le
        _ = n ^ ((1 - δ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hfrac : n ^ (1 - ε) ≤ n ^ ((1 + δ) / 2) / Real.sqrt (Real.log ((k b : ℝ) * n)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hlog_pos)]
      calc n ^ (1 - ε) * Real.sqrt (Real.log ((k b : ℝ) * n))
          ≤ n ^ δ * n ^ ((1 - δ) / 2) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_ge)
              hsqrt_le (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hn_pos _).le
        _ = n ^ ((1 + δ) / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc c * n ^ (1 - ε)
        ≤ c * (n ^ ((1 + δ) / 2) / Real.sqrt (Real.log ((k b : ℝ) * n))) :=
          mul_le_mul_of_nonneg_left hfrac hc_pos.le
      _ = c * n ^ ((1 + δ) / 2) / Real.sqrt (Real.log ((k b : ℝ) * n)) := by ring
      _ ≤ (π.depth : ℝ) * Real.sqrt (Real.log (π.length : ℝ)) := hG π
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

/-- **Theorem 1.2 (`thm:ResLin-informal`, `sec-introduction.tex:75-78`,
`sec-binCliqueResLin.tex:23-30`)**:
For every `0 < ε < 1/2`, taking `p = 1 - n^(-1/3)` and `k = ⌊n^(1/3 + ε/100)⌋` (`n = 2^b`,
`N = k * n`, `m = Fintype.card (FullVar k b)` variables), a random graph `G ~ G(N, p)`
asymptotically almost surely makes `bCliqueCNF G` unsatisfiable AND forces every `Res(⊕)`
refutation of `bCliqueCNF G` of depth `D ≤ m^(3/2 - ε)` to have size `S ≥ exp(c * N^η)` for
explicit constants `c, η > 0`. -/
theorem thm_ResLin_informal {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    let k : ℕ → ℕ := fun b ↦ max 1 (Nat.floor ((2 ^ b : ℝ) ^ (1 / 3 + ε / 100)))
    let p : ℕ → unitInterval := fun b ↦
      ⟨1 - (2 ^ b : ℝ) ^ (-(1 / 3 : ℝ)), by
        have hn1 : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hle1 : (2 ^ b : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity),
            inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
          exact Real.one_le_rpow hn1 (by norm_num)
        have hpos : (0 : ℝ) < (2 ^ b : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_pos_of_pos (by positivity) _
        exact ⟨by linarith, by linarith⟩⟩
    Tendsto (fun b : ℕ ↦
      ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure
        {G | ¬ (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1) ∧
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
      Tendsto (fun b : ℕ ↦
        let N : ℝ := ((k b * 2 ^ b : ℕ) : ℝ)
        let m : ℝ := (Fintype.card (FullVar (k b) b) : ℝ)
        ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure
          {G | ∀ π : ResLinRefutation (bCliqueCNF G),
            (π.depth : ℝ) ≤ m ^ ((3 / 2 : ℝ) - ε) →
            Real.exp (c * N ^ η) ≤ (π.length : ℝ)}).toReal)
        atTop (nhds 1) := by
  intro k p
  have ht_n : Tendsto (fun b : ℕ ↦ (2 ^ b : ℝ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hk1 : ∀ b, 1 ≤ k b := fun _ ↦ le_max_left _ _
  have hαk_pos : 0 < 1 / 3 + ε / 100 := by linarith
  have hk_asymp : ∀ᶠ b : ℕ in atTop,
      ((2 ^ b : ℝ) ^ (1 / 3 + ε / 100)) / 2 ≤ (k b : ℝ) ∧
      (k b : ℝ) ≤ (2 ^ b : ℝ) ^ (1 / 3 + ε / 100) := by
    have hev := ((tendsto_rpow_atTop hαk_pos).comp ht_n).eventually_ge_atTop 2
    filter_upwards [hev] with b hb
    set x : ℝ := (2 ^ b : ℝ) ^ (1 / 3 + ε / 100)
    dsimp only [Function.comp_apply] at hb
    have hfl1 : 1 ≤ Nat.floor x := by rw [Nat.one_le_floor_iff]; linarith
    have hk_eq : k b = Nat.floor x := max_eq_right hfl1
    rw [hk_eq]
    refine ⟨?_, Nat.floor_le (by positivity)⟩
    have hlt := Nat.lt_floor_add_one x
    linarith
  constructor
  · -- Part 1: a.a.s. unsatisfiability via `erdosRenyi_prob_bCliqueCNF_sat_le`.
    have hsat_zero : Tendsto (fun b : ℕ ↦
        ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure
          {G | (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 0) := by
      have hlog_o :=
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 100 by linarith)).tendsto_div_nhds_zero.comp
          ht_n
      have hev_log : ∀ᶠ b : ℕ in atTop,
          Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ (ε / 100) ≤ 1 / 32 :=
        hlog_o.eventually (Iic_mem_nhds (by norm_num))
      have hev_pow : ∀ᶠ b : ℕ in atTop, (64 : ℝ) ≤ (2 ^ b : ℝ) ^ (ε / 100) :=
        ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 100 by linarith)).comp ht_n).eventually_ge_atTop
          64
      have hev_k2 : ∀ᶠ b : ℕ in atTop, (4 : ℝ) ≤ (k b : ℝ) := by
        filter_upwards [hk_asymp, ((tendsto_rpow_atTop hαk_pos).comp ht_n).eventually_ge_atTop 8]
          with b ⟨hlo, _⟩ h8
        dsimp only [Function.comp_apply] at h8
        linarith
      have hbound : ∀ᶠ b : ℕ in atTop,
          ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure
            {G | (bCliqueCNF G).Satisfiable}).toReal ≤ Real.exp (-(k b : ℝ)) := by
        filter_upwards [hk_asymp, hev_log, hev_pow, hev_k2] with b ⟨hk_lo, hk_hi⟩ hlog hpow hk4
        set n : ℝ := (2 ^ b : ℝ)
        have hn_pos : 0 < n := by positivity
        have hn_ge1 : 1 ≤ n := by
          change (1 : ℝ) ≤ (2 ^ b : ℝ)
          exact_mod_cast Nat.one_le_two_pow
        have hsat := erdosRenyi_prob_bCliqueCNF_sat_le (k b) b (p b)
        refine hsat.trans ?_
        have hch : (((k b * 2 ^ b).choose (k b) : ℕ) : ℝ) ≤ (Real.exp 1 * n) ^ (k b) := by
          have hfac_pos : (0 : ℝ) < ((k b).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (k b)
          have h1' : (((k b * 2 ^ b).choose (k b) : ℕ) : ℝ) * ((k b).factorial : ℝ) ≤
              ((k b * 2 ^ b : ℕ) : ℝ) ^ (k b) := by
            have hnat :
                (k b * 2 ^ b).choose (k b) * (k b).factorial ≤ (k b * 2 ^ b) ^ (k b) := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow _ _
            exact_mod_cast hnat
          have h2' : (k b : ℝ) ^ (k b) / ((k b).factorial : ℝ) ≤ (Real.exp 1) ^ (k b) := by
            have hsum :=
              Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k b : ℝ) by positivity) (k b + 1)
            have hterm := Finset.single_le_sum (f := fun j ↦ (k b : ℝ) ^ j / (j.factorial : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self (k b)))
            have hexp : Real.exp (k b : ℝ) = (Real.exp 1) ^ (k b) := by
              rw [← Real.exp_nat_mul, mul_one]
            exact hexp ▸ hterm.trans hsum
          have h3' : (((k b * 2 ^ b).choose (k b) : ℕ) : ℝ) ≤
              ((k b : ℝ) * n) ^ (k b) / ((k b).factorial : ℝ) := by
            simpa [Nat.cast_mul, n] using (le_div_iff₀ hfac_pos).2 h1'
          calc (((k b * 2 ^ b).choose (k b) : ℕ) : ℝ)
              ≤ ((k b : ℝ) * n) ^ (k b) / ((k b).factorial : ℝ) := h3'
            _ = n ^ (k b) * ((k b : ℝ) ^ (k b) / ((k b).factorial : ℝ)) := by rw [mul_pow]; ring
            _ ≤ n ^ (k b) * (Real.exp 1) ^ (k b) := by gcongr
            _ = (Real.exp 1 * n) ^ (k b) := by rw [← mul_pow, mul_comm]
        have hp_pow : (p b : ℝ) ^ ((k b).choose 2) ≤
            Real.exp (-(n ^ (-(1 / 3 : ℝ)) * (((k b).choose 2 : ℕ) : ℝ))) := by
          have hbase : (p b : ℝ) ≤ Real.exp (-(n ^ (-(1 / 3 : ℝ)))) := by
            dsimp only [p, n]; linarith [Real.add_one_le_exp (-(n ^ (-(1 / 3 : ℝ))))]
          have hpow' := pow_le_pow_left₀ (p b).2.1 hbase ((k b).choose 2)
          rw [← Real.exp_nat_mul] at hpow'
          simpa [mul_neg, mul_comm] using hpow'
        have hch_exp : (Real.exp 1 * n) ^ (k b) = Real.exp ((k b : ℝ) * (1 + Real.log n)) := by
          rw [show Real.exp 1 * n = Real.exp (1 + Real.log n) by
            rw [Real.exp_add, Real.exp_log hn_pos], ← Real.exp_nat_mul]
        have hchoose2 : ((k b : ℝ) * ((k b : ℝ) - 1)) / 2 = (((k b).choose 2 : ℕ) : ℝ) := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ k b * (k b - 1) := (Nat.even_mul_pred_self (k b)).two_dvd
          rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (hk1 b), Nat.cast_one,
            Nat.cast_ofNat]
        have hkn_prod : n ^ (ε / 100) / 2 ≤ n ^ (-(1 / 3 : ℝ)) * (k b : ℝ) := by
          have h1 : n ^ (-(1 / 3 : ℝ)) * (n ^ (1 / 3 + ε / 100) / 2) = n ^ (ε / 100) / 2 := by
            rw [mul_div_assoc', ← Real.rpow_add hn_pos]; congr 2; ring
          have h2 := mul_le_mul_of_nonneg_left hk_lo
            (Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))).le
          linarith
        have hlog_le : Real.log n ≤ (1 / 32 : ℝ) * n ^ (ε / 100) := by
          have := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (ε / 100))).1 hlog
          linarith
        have hexp_le : (k b : ℝ) * (1 + Real.log n) -
            n ^ (-(1 / 3 : ℝ)) * (((k b).choose 2 : ℕ) : ℝ) ≤ -(k b : ℝ) := by
          rw [← hchoose2]
          have hk1_ge : (k b : ℝ) / 2 ≤ (k b : ℝ) - 1 := by linarith
          have hterm : (k b : ℝ) * (n ^ (ε / 100) / 8) ≤
              n ^ (-(1 / 3 : ℝ)) * ((k b : ℝ) * ((k b : ℝ) - 1) / 2) := by
            have h1 : n ^ (-(1 / 3 : ℝ)) * ((k b : ℝ) * ((k b : ℝ) - 1) / 2) =
                (k b : ℝ) * ((n ^ (-(1 / 3 : ℝ)) * ((k b : ℝ) - 1)) / 2) := by ring
            rw [h1]
            have h2 : n ^ (ε / 100) / 4 ≤ n ^ (-(1 / 3 : ℝ)) * ((k b : ℝ) - 1) := by
              have h3 : n ^ (-(1 / 3 : ℝ)) * ((k b : ℝ) / 2) ≤
                  n ^ (-(1 / 3 : ℝ)) * ((k b : ℝ) - 1) :=
                mul_le_mul_of_nonneg_left hk1_ge (Real.rpow_pos_of_pos hn_pos _).le
              linarith
            nlinarith
          nlinarith
        calc (((k b * 2 ^ b).choose (k b) : ℕ) : ℝ) * (p b : ℝ) ^ ((k b).choose 2)
            ≤ (Real.exp 1 * n) ^ (k b) *
                Real.exp (-(n ^ (-(1 / 3 : ℝ)) * (((k b).choose 2 : ℕ) : ℝ))) :=
              mul_le_mul hch hp_pow (pow_nonneg (unitInterval.nonneg (p b)) _) (by positivity)
          _ = Real.exp ((k b : ℝ) * (1 + Real.log n) -
                n ^ (-(1 / 3 : ℝ)) * (((k b).choose 2 : ℕ) : ℝ)) := by
              rw [hch_exp, ← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (-(k b : ℝ)) := Real.exp_le_exp.2 hexp_le
      have hexp_zero : Tendsto (fun b : ℕ ↦ Real.exp (-(k b : ℝ))) atTop (nhds 0) := by
        have hk_top : Tendsto (fun b : ℕ ↦ (k b : ℝ)) atTop atTop := by
          refine tendsto_atTop_mono' atTop (hk_asymp.mono fun b h ↦ h.1) ?_
          exact ((tendsto_rpow_atTop hαk_pos).comp ht_n).atTop_div_const (by norm_num)
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hk_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hbound
    have h1sub : Tendsto (fun b : ℕ ↦ 1 -
        ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure
          {G | (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hsat_zero
    refine h1sub.congr fun b ↦ ?_
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)) {G | (bCliqueCNF G).Satisfiable}
    change ((erdosRenyiPMF _ _).toOuterMeasure {G | (bCliqueCNF G).Satisfiable}).toReal +
      ((erdosRenyiPMF _ _).toOuterMeasure {G | ¬ (bCliqueCNF G).Satisfiable}).toReal = 1 at hcompl
    linarith
  · -- Part 2: exponential size lower bound for `D ≤ m^(3/2 - ε)` from Theorem 5.1 (`γ = 1/3`).
    have hk_sub : ∀ η : ℝ, 0 < η →
        Tendsto (fun b : ℕ ↦ Real.log (k b : ℝ) / (2 ^ b : ℝ) ^ η) atTop (nhds 0) := by
      intro η hη
      have hlog_n :
          Tendsto (fun b : ℕ ↦ Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ η) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp ht_n
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((by rw [mul_zero] : (1 / 3 + ε / 100) * 0 = 0) ▸ hlog_n.const_mul (1 / 3 + ε / 100))
        ?_ ?_
      · exact Filter.Eventually.of_forall fun b ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast hk1 b)) (by positivity)
      · filter_upwards [hk_asymp] with b ⟨_, hk_hi⟩
        have hlog_le : Real.log (k b : ℝ) ≤ (1 / 3 + ε / 100) * Real.log (2 ^ b : ℝ) := by
          calc Real.log (k b : ℝ)
              ≤ Real.log ((2 ^ b : ℝ) ^ (1 / 3 + ε / 100)) :=
                Real.log_le_log (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hk1 b))) hk_hi
            _ = (1 / 3 + ε / 100) * Real.log (2 ^ b : ℝ) :=
                Real.log_rpow (by positivity) _
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog_le (Real.rpow_pos_of_pos (by positivity) η).le
    obtain ⟨c₀, hc₀_pos, h51⟩ := thm_reslin_bound_random_graph_low (γ := 1 / 3) (by norm_num)
      (by norm_num) k hk1 hk_sub p (fun _ ↦ le_rfl)
    -- Exponent algebra:
    -- `m = k * (blockBitWidth k + b) ≤ 3 * b * n^(1/3 + ε/100)`
    -- `m^(3/2 - ε) ≤ (3b)^(3/2) * n^((1/3 + ε/100)(3/2 - ε)) = o(n^(1/2 - ε/4))`
    -- Since `(1/3 + ε/100)(3/2 - ε) = 1/2 - (197/600) ε - ε^2/100 < 1/2 - ε/4`,
    -- `log S ≥ (c₀ * n^(1/2) / D)^2 ≥ c₀^2 * n^(ε/2) ≥ c₀^2 * N^(ε/4)`.
    refine ⟨c₀ ^ 2, ε / 4, sq_pos_of_pos hc₀_pos, by linarith, ?_⟩
    have hexp_gap : (1 / 3 + ε / 100) * (3 / 2 - ε) + ε / 16 < 1 / 2 - ε / 4 := by nlinarith
    have hev_m : ∀ᶠ b : ℕ in atTop,
        let n : ℝ := (2 ^ b : ℝ)
        let m : ℝ := (Fintype.card (FullVar (k b) b) : ℝ)
        m ^ ((3 / 2 : ℝ) - ε) ≤ n ^ ((1 / 2 : ℝ) - ε / 4) ∧
        ((k b * 2 ^ b : ℕ) : ℝ) ≤ n ^ (2 : ℕ) := by
      have hlog_o :=
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 32 by linarith)).tendsto_div_nhds_zero.comp
          ht_n
      have hev1 : ∀ᶠ b : ℕ in atTop, Real.log (2 ^ b : ℝ) / (2 ^ b : ℝ) ^ (ε / 32) ≤ 1 / 12 :=
        hlog_o.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hk_asymp, hev1, Filter.eventually_ge_atTop 4] with b ⟨_, hk_hi⟩ h1 hb4
      set n : ℝ := (2 ^ b : ℝ)
      have hn_pos : 0 < n := by positivity
      have hn_ge1 : 1 ≤ n := by
        change (1 : ℝ) ≤ (2 ^ b : ℝ)
        exact_mod_cast Nat.one_le_two_pow
      have hbw_le : blockBitWidth (k b) ≤ b := by
        apply blockBitWidth_le_of_le_pow
        have hk_le_n : (k b : ℝ) ≤ (2 ^ b : ℝ) :=
          hk_hi.trans ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith :
            (1 / 3 + ε / 100 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]))
        exact_mod_cast hk_le_n
      have hm_le_nat : Fintype.card (FullVar (k b) b) ≤ k b * (2 * b) := by
        rw [card_fullVar]
        exact Nat.mul_le_mul_left _ (by omega)
      have hm_le : (Fintype.card (FullVar (k b) b) : ℝ) ≤
          (2 * (b : ℝ)) * n ^ (1 / 3 + ε / 100) := by
        have h1' : (Fintype.card (FullVar (k b) b) : ℝ) ≤ (k b : ℝ) * (2 * (b : ℝ)) := by
          exact_mod_cast hm_le_nat
        calc (Fintype.card (FullVar (k b) b) : ℝ)
            ≤ (k b : ℝ) * (2 * (b : ℝ)) := h1'
          _ ≤ n ^ (1 / 3 + ε / 100) * (2 * (b : ℝ)) :=
              mul_le_mul_of_nonneg_right hk_hi (by positivity)
          _ = (2 * (b : ℝ)) * n ^ (1 / 3 + ε / 100) := mul_comm _ _
      have h2b_le : 2 * (b : ℝ) ≤ n ^ (ε / 32) := by
        have hlog_n : Real.log n = (b : ℝ) * Real.log 2 := by dsimp only [n]; rw [Real.log_pow]
        have hle := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (ε / 32))).1 h1
        rw [hlog_n] at hle
        nlinarith [Real.log_two_gt_d9]
      have hm_pow : (Fintype.card (FullVar (k b) b) : ℝ) ≤ n ^ (1 / 3 + ε / 100 + ε / 32) := by
        calc (Fintype.card (FullVar (k b) b) : ℝ)
            ≤ (2 * (b : ℝ)) * n ^ (1 / 3 + ε / 100) := hm_le
          _ ≤ n ^ (ε / 32) * n ^ (1 / 3 + ε / 100) :=
              mul_le_mul_of_nonneg_right h2b_le (by positivity)
          _ = n ^ (1 / 3 + ε / 100 + ε / 32) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      refine ⟨?_, ?_⟩
      · calc (Fintype.card (FullVar (k b) b) : ℝ) ^ ((3 / 2 : ℝ) - ε)
            ≤ (n ^ (1 / 3 + ε / 100 + ε / 32)) ^ ((3 / 2 : ℝ) - ε) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hm_pow (by linarith)
          _ = n ^ ((1 / 3 + ε / 100 + ε / 32) * ((3 / 2 : ℝ) - ε)) :=
              (Real.rpow_mul hn_pos.le _ _).symm
          _ ≤ n ^ ((1 / 2 : ℝ) - ε / 4) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by nlinarith)
      · calc ((k b * 2 ^ b : ℕ) : ℝ) = (k b : ℝ) * n := by simp [n]
          _ ≤ n ^ (1 / 3 + ε / 100) * n := mul_le_mul_of_nonneg_right hk_hi hn_pos.le
          _ ≤ n * n := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 1 / 3 + ε / 100 ≤ 1)).trans
                (by rw [Real.rpow_one])) hn_pos.le
          _ = n ^ (2 : ℕ) := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h51 tendsto_const_nhds ?_ ?_
    · filter_upwards [hev_m] with b ⟨hm_bd, hN_bd⟩
      dsimp only at hm_bd hN_bd ⊢
      set n : ℝ := (2 ^ b : ℝ)
      set N : ℝ := ((k b * 2 ^ b : ℕ) : ℝ)
      set m : ℝ := (Fintype.card (FullVar (k b) b) : ℝ)
      have hn_pos : 0 < n := by positivity
      have hmap : kPartiteErdosRenyiPMF (k b) b (p b) =
          (erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).map
            (fun G ↦ G ⊓ completeKPartite (k b) b) := by
        rw [kPartiteErdosRenyiPMF_eq_map, erdosRenyiPMF_eq_map, PMF.map_comp]; rfl
      rw [hmap, PMF.toOuterMeasure_map_apply]
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((erdosRenyiPMF (Fin (k b) × (Fin b → Bool)) (p b)).toOuterMeasure.mono ?_)
      intro G hG π hD_le
      obtain ⟨πb, hlen, hdep⟩ := π.exists_bClique_to_block
      have h51G := hG πb
      rw [hdep] at h51G
      have hlen_r : (πb.length : ℝ) ≤ (π.length : ℝ) := by exact_mod_cast hlen
      have hD_le' : (π.depth : ℝ) ≤ n ^ ((1 / 2 : ℝ) - ε / 4) := hD_le.trans hm_bd
      have h3g : 3 * (1 / 3 : ℝ) / 2 = 1 / 2 := by norm_num
      rw [h3g] at h51G
      have hsqrt_lb : c₀ * n ^ (ε / 4) ≤ Real.sqrt (Real.log (π.length : ℝ)) := by
        have h1 : c₀ * n ^ (1 / 2 : ℝ) ≤ n ^ ((1 / 2 : ℝ) - ε / 4) *
            Real.sqrt (Real.log (π.length : ℝ)) := by
          have hlog_mono : Real.sqrt (Real.log (πb.length : ℝ)) ≤
              Real.sqrt (Real.log (π.length : ℝ)) :=
            Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.2 πb.length_pos) hlen_r)
          calc c₀ * n ^ (1 / 2 : ℝ)
              ≤ (π.depth : ℝ) * Real.sqrt (Real.log (πb.length : ℝ)) := h51G
            _ ≤ n ^ ((1 / 2 : ℝ) - ε / 4) * Real.sqrt (Real.log (π.length : ℝ)) :=
                mul_le_mul hD_le' hlog_mono (Real.sqrt_nonneg _) (by positivity)
        have hsplit : n ^ (1 / 2 : ℝ) = n ^ ((1 / 2 : ℝ) - ε / 4) * n ^ (ε / 4) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hsplit] at h1
        have hpos_f : 0 < n ^ ((1 / 2 : ℝ) - ε / 4) := Real.rpow_pos_of_pos hn_pos _
        nlinarith
      have hlog_lb : c₀ ^ 2 * N ^ (ε / 4) ≤ Real.log (π.length : ℝ) := by
        have hN_pow : N ^ (ε / 4) ≤ n ^ (ε / 2) := by
          calc N ^ (ε / 4) ≤ (n ^ (2 : ℕ)) ^ (ε / 4) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hN_bd (by linarith)
            _ = n ^ (ε / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
        have hsq : (c₀ * n ^ (ε / 4)) ^ 2 ≤ Real.log (π.length : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (π.length : ℝ) :=
            Real.log_nonneg (by exact_mod_cast π.length_pos)
          calc (c₀ * n ^ (ε / 4)) ^ 2 ≤ (Real.sqrt (Real.log (π.length : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hsqrt_lb 2
            _ = Real.log (π.length : ℝ) := Real.sq_sqrt hlog_nn
        have hsq_eq : (c₀ * n ^ (ε / 4)) ^ 2 = c₀ ^ 2 * n ^ (ε / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (n ^ (ε / 4)), ← Real.rpow_mul hn_pos.le]
          congr 2; push_cast; ring
        rw [hsq_eq] at hsq
        exact (mul_le_mul_of_nonneg_left hN_pow (sq_nonneg c₀)).trans hsq
      calc Real.exp (c₀ ^ 2 * N ^ (ε / 4))
          ≤ Real.exp (Real.log (π.length : ℝ)) := Real.exp_le_exp.2 hlog_lb
        _ = (π.length : ℝ) := Real.exp_log (Nat.cast_pos.2 π.length_pos)
    · exact Filter.Eventually.of_forall fun _ ↦
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

end RandomGraphResLin

end Papers.arxiv_2605_10941

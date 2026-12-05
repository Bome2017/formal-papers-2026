module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.AiryGroundState
public import Papers.arxiv_2608_13822.DiscreteVanTrees
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Minimax Risk Lower Bound via Airy Ground-State Prior

Formalization of `thm:second_order_minimax_risk_behavior_detailed_lower_bound` from Section 6 of
`arXiv:2608.13822`, establishing positivity and probability normalization for the discrete Airy
ground-state prior `airyPriorRho n`, half-line Riemann-sum and stretched-exponential tail
convergence for `airyPriorNorm n`, asymptotics of the discrete Fisher information
`discreteFisherInfo n (airyPriorRho n) = 1/n + C_A n^{-4/3} + o(n^{-4/3})`, and the resulting
`1/n - C_A n^{-4/3} + o(n^{-4/3})` Bayes and minimax risk lower bounds via `discrete_van_trees`.

## Source correspondence

* `main.tex`:
  - `thm:second_order_minimax_risk_behavior_detailed_lower_bound` (lines 640–648 and 824–926):
    `airyPriorNorm_pos`, `airyPriorRho_pos`, `isProbDist_airyPriorRho`,
    `tendsto_airyPriorNorm_mul_rpow`, `tendsto_airyPriorRho_zero`,
    `tendsto_discreteFisherInfo_airyPriorRho`, `second_order_minimax_risk_lower_bound_estimator`,
    `second_order_minimax_risk_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Asymptotics Topology

namespace Papers.arxiv_2608_13822

/-! ### Part 1: Positivity, Probability Normalization, and Scaling Helpers -/

private lemma airyPriorMass_pos (n k : ℕ) : 0 < airyPriorMass n k :=
  airyPriorMass_def n k ▸ sq_pos_of_pos (airyGroundState_pos _)

/-- Strict positivity of the discrete Airy prior normalization `Z_n`. -/
theorem airyPriorNorm_pos (n : ℕ) : 0 < airyPriorNorm n := by
  rw [airyPriorNorm_def]
  have h0 : 0 < airyPriorMass n 0 := airyPriorMass_pos n 0
  have hle : airyPriorMass n 0 ≤ ∑ k ∈ Finset.range (n + 1), airyPriorMass n k :=
    Finset.single_le_sum (fun k _ ↦ (airyPriorMass_pos n k).le) (Finset.mem_range.mpr (by omega))
  linarith

/-- Entrywise strict positivity of the discrete Airy prior weights `ρ_{n,k}`. -/
theorem airyPriorRho_pos (n : ℕ) (k : Fin (n + 1)) : 0 < airyPriorRho n k :=
  airyPriorRho_def n k ▸ div_pos (airyPriorMass_pos n k.1) (airyPriorNorm_pos n)

/-- The discrete Airy prior vector `airyPriorRho n` is a probability distribution on
`Fin (n + 1)`. -/
theorem isProbDist_airyPriorRho (n : ℕ) : ProbabilityTheory.IsProbDist (airyPriorRho n) := by
  refine ⟨fun k ↦ (airyPriorRho_pos n k).le, ?_⟩
  simp_rw [airyPriorRho_def, ← Finset.sum_div, Fin.sum_univ_eq_sum_range, ← airyPriorNorm_def]
  exact div_self (airyPriorNorm_pos n).ne'

private def airyQ (t : ℝ) : ℝ := airyGroundState t ^ 2

private lemma airyQ_pos (t : ℝ) : 0 < airyQ t := sq_pos_of_pos (airyGroundState_pos t)

private lemma continuous_airyQ : Continuous airyQ := continuous_airyGroundState.pow 2

private lemma differentiable_airyQ : Differentiable ℝ airyQ := differentiable_airyGroundState.pow 2

private def stepEps (n : ℕ) : ℝ := (n : ℝ) ^ (-2 / 3 : ℝ)

private lemma stepEps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stepEps n :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn) _

private lemma tendsto_nat_rpow_neg {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-q)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop

private lemma tendsto_stepEps_zero : Tendsto stepEps atTop (𝓝 0) := by
  have h : stepEps = fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    ext n; dsimp only [stepEps]; rw [neg_div]
  exact h ▸ tendsto_nat_rpow_neg (q := 2 / 3) (by norm_num)

private def cb (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

private lemma cb_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cb n :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn) _

private lemma cb_identities {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) = cb n ^ 3 ∧ (n : ℝ) ^ (2 / 3 : ℝ) = cb n ^ 2 ∧
      (n : ℝ) ^ (4 / 3 : ℝ) = cb n ^ 4 ∧ (n : ℝ) ^ (5 / 3 : ℝ) = cb n ^ 5 ∧
      (n : ℝ) ^ (-1 / 3 : ℝ) = (cb n)⁻¹ ∧ stepEps n = (cb n ^ 2)⁻¹ ∧
      (n : ℝ) ^ (-4 / 3 : ℝ) = (cb n ^ 4)⁻¹ ∧ (n : ℝ) ^ (-1 : ℝ) = (cb n ^ 3)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hpow : ∀ (k : ℕ) (p : ℝ), p = (k : ℝ) / 3 → (n : ℝ) ^ p = cb n ^ k := fun k p hp ↦ by
    dsimp only [cb]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hn_pos.le, hp, div_eq_mul_inv,
      mul_comm (k : ℝ) 3⁻¹, one_div]
  have hn_eq : (n : ℝ) = cb n ^ 3 := by
    simpa [Real.rpow_one] using hpow 3 1 (by norm_num)
  have hneg : ∀ (k : ℕ) (p : ℝ), p = -(k : ℝ) / 3 → (n : ℝ) ^ p = (cb n ^ k)⁻¹ := fun k p hp ↦ by
    rw [show p = -((k : ℝ) / 3) by linarith, Real.rpow_neg hn_pos.le,
      hpow k ((k : ℝ) / 3) rfl]
  refine ⟨hn_eq, hpow 2 (2 / 3) (by norm_num), hpow 4 (4 / 3) (by norm_num),
    hpow 5 (5 / 3) (by norm_num), ?_, ?_, ?_, ?_⟩
  · simpa using hneg 1 (-1 / 3) (by norm_num)
  · simpa [stepEps] using hneg 2 (-2 / 3) (by norm_num)
  · simpa using hneg 4 (-4 / 3) (by norm_num)
  · simpa using hneg 3 (-1) (by norm_num)

private lemma stepEps_mul_nat {n : ℕ} (hn : 1 ≤ n) :
    stepEps n * (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
  obtain ⟨hn_eq, _, _, _, _, hε, _, _⟩ := cb_identities hn
  have hb := cb_pos hn
  change stepEps n * (n : ℝ) = cb n
  rw [hε, hn_eq]; field_simp [hb.ne']

private lemma tendsto_stepEps_mul_nat :
    Tendsto (fun n : ℕ ↦ stepEps n * (n : ℝ)) atTop atTop := by
  refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (stepEps_mul_nat hn).symm

private lemma airyPriorMass_eq (n k : ℕ) : airyPriorMass n k = airyQ (stepEps n * (k : ℝ)) := by
  rw [airyPriorMass_def, airyQ]
  dsimp only [stepEps]
  rw [show (-2 / 3 : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv,
    mul_comm]

/-! ### Part 2: Exponential Tail Estimates and Half-Line Riemann Sum Convergence -/

private lemma exp_neg_mul_pow_le {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    Real.exp (-u) * u ^ m ≤ (m : ℝ) ^ m := by
  cases m with
  | zero =>
    simp only [pow_zero, mul_one, Real.exp_neg]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp hu)
  | succ m =>
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h1 : u / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (u / ((m + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (u / ((m + 1 : ℕ) : ℝ))]
    have hpow := pow_le_pow_left₀ (by positivity) h1 (m + 1)
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm_pos.ne', div_pow,
      div_le_iff₀ (by positivity)] at hpow
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos u)]
    linarith

private lemma tendsto_nat_rpow_mul_exp_neg (q p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ q * Real.exp (-c * (n : ℝ) ^ p)) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil ((max q 0 + 1) / p)
  have hmp : max q 0 + 1 ≤ (m : ℝ) * p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hq_lt : q - (m : ℝ) * p ≤ -1 := by linarith [le_max_left q 0]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    (by simpa [mul_zero] using (tendsto_nat_rpow_neg zero_lt_one).const_mul ((m : ℝ) ^ m / c ^ m))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have h1 := exp_neg_mul_pow_le (u := c * (n : ℝ) ^ p) (by positivity) m
  have hpow_m : (c * (n : ℝ) ^ p) ^ m = c ^ m * (n : ℝ) ^ ((m : ℝ) * p) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ p) m, ← Real.rpow_mul hn_pos.le, mul_comm p]
  rw [hpow_m, ← le_div_iff₀ (by positivity : 0 < c ^ m * (n : ℝ) ^ ((m : ℝ) * p))] at h1
  have hexp_le : Real.exp (-c * (n : ℝ) ^ p) ≤
      ((m : ℝ) ^ m / c ^ m) * (n : ℝ) ^ (-((m : ℝ) * p)) := by
    rw [show -c * (n : ℝ) ^ p = -(c * (n : ℝ) ^ p) by ring, Real.rpow_neg hn_pos.le]
    calc Real.exp (-(c * (n : ℝ) ^ p))
        ≤ (m : ℝ) ^ m / (c ^ m * (n : ℝ) ^ ((m : ℝ) * p)) := h1
      _ = ((m : ℝ) ^ m / c ^ m) * ((n : ℝ) ^ ((m : ℝ) * p))⁻¹ := by ring
  have hpow_le : (n : ℝ) ^ q * (n : ℝ) ^ (-((m : ℝ) * p)) ≤ (n : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  calc (n : ℝ) ^ q * Real.exp (-c * (n : ℝ) ^ p)
      ≤ ((m : ℝ) ^ m / c ^ m) * ((n : ℝ) ^ q * (n : ℝ) ^ (-((m : ℝ) * p))) := by
        nlinarith [Real.rpow_nonneg hn_pos.le q]
    _ ≤ ((m : ℝ) ^ m / c ^ m) * (n : ℝ) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

private lemma exists_airyQ_poly_exp_decay (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t) ≤ C * Real.exp (-γ * t) := by
  obtain ⟨C₀, hC₀, c, hc, hstr⟩ := exists_airyGroundState_stretched_decay
  let T : ℝ := max 1 (((γ + 1) / c) ^ 2)
  let C₁ : ℝ := (1 + T ^ 2) * C₀ * Real.exp (γ * T)
  let C₂ : ℝ := 17 * C₀
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ht ↦ ?_⟩
  have hFt : airyQ t + deriv airyQ t ^ 2 / airyQ t ≤ C₀ * Real.exp (-c * |t| ^ (3 / 2 : ℝ)) := by
    have h1 := hstr t
    dsimp only at h1
    change airyQ t + |deriv airyQ t| + deriv airyQ t ^ 2 / airyQ t ≤ _ at h1
    linarith [abs_nonneg (deriv airyQ t)]
  rw [abs_of_nonneg ht] at hFt
  have hFnn : 0 ≤ airyQ t + deriv airyQ t ^ 2 / airyQ t :=
    add_nonneg (airyQ_pos t).le (div_nonneg (sq_nonneg _) (airyQ_pos t).le)
  rcases le_or_gt t T with ht_le | ht_gt
  · have hexp1 : Real.exp (-c * t ^ (3 / 2 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hexp2 : 1 ≤ Real.exp (γ * T) * Real.exp (-γ * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t)
        ≤ (1 + T ^ 2) * (C₀ * Real.exp (-c * t ^ (3 / 2 : ℝ))) :=
          mul_le_mul (by nlinarith) hFt hFnn (by positivity)
      _ ≤ (1 + T ^ 2) * (C₀ * (Real.exp (γ * T) * Real.exp (-γ * t))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) hC₀.le) (by positivity)
      _ = C₁ * Real.exp (-γ * t) := by dsimp only [C₁]; ring
      _ ≤ max C₁ C₂ * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have ht_pos : 0 < t := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) ht_gt
    have ht_sq : ((γ + 1) / c) ^ 2 ≤ t :=
      (le_max_right 1 (((γ + 1) / c) ^ 2)).trans ht_gt.le
    have hc_sqrt : γ + 1 ≤ c * Real.sqrt t := by
      have h1 := Real.le_sqrt_of_sq_le ht_sq
      rwa [div_le_iff₀ hc, mul_comm] at h1
    have ht32 : t ^ (3 / 2 : ℝ) = Real.sqrt t * t := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add ht_pos,
        Real.sqrt_eq_rpow, Real.rpow_one]
    have hcexp : (γ + 1) * t ≤ c * t ^ (3 / 2 : ℝ) := by
      rw [ht32]; nlinarith
    have hexp_t4 : t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have ht_sq_exp : t ^ 2 ≤ 16 * Real.exp (t / 2) := by
      have hsq := pow_le_pow_left₀ (by positivity) hexp_t4 2
      rw [← Real.exp_nat_mul, div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num,
        show (2 : ℕ) * (t / 4) = t / 2 by norm_num; ring] at hsq
      linarith
    have hpoly : 1 + t ^ 2 ≤ 17 * Real.exp t := by
      have h1 := Real.one_le_exp (by positivity : 0 ≤ t / 2)
      have h2 : Real.exp (t / 2) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hexp_str : Real.exp (-c * t ^ (3 / 2 : ℝ)) ≤ Real.exp (-(γ + 1) * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_prod : Real.exp t * Real.exp (-(γ + 1) * t) = Real.exp (-γ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t)
        ≤ (17 * Real.exp t) * (C₀ * Real.exp (-(γ + 1) * t)) :=
          mul_le_mul hpoly (hFt.trans (mul_le_mul_of_nonneg_left hexp_str hC₀.le))
            hFnn (by positivity)
      _ = C₂ * Real.exp (-γ * t) := by dsimp only [C₂]; rw [← hexp_prod]; ring
      _ ≤ max C₁ C₂ * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma airyQ_poly_le {γ C : ℝ}
    (hdec : ∀ t : ℝ, 0 ≤ t →
      (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t) ≤ C * Real.exp (-γ * t))
    {t : ℝ} (ht : 0 ≤ t) : (1 + t ^ 2) * airyQ t ≤ C * Real.exp (-γ * t) := by
  have h1 : 0 ≤ deriv airyQ t ^ 2 / airyQ t := div_nonneg (sq_nonneg _) (airyQ_pos t).le
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hdec t ht)

private lemma geom_exp_tail_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (K₀ n : ℕ) :
    ε * ∑ k ∈ Finset.Ico K₀ n, Real.exp (-ε * (k : ℝ)) ≤ 2 * Real.exp (-ε * (K₀ : ℝ)) := by
  by_cases hKn : K₀ ≤ n
  · rw [Finset.sum_Ico_eq_sum_range]
    have hpow : ∀ j : ℕ, Real.exp (-ε * ((K₀ + j : ℕ) : ℝ)) =
        Real.exp (-ε * (K₀ : ℝ)) * (Real.exp (-ε)) ^ j := fun j ↦ by
      rw [Nat.cast_add, mul_add, neg_mul, neg_mul, Real.exp_add, ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [hpow, ← Finset.mul_sum]
    have hden : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hsum_le :
        ∑ j ∈ Finset.range (n - K₀), (Real.exp (-ε)) ^ j ≤ 1 / (1 - Real.exp (-ε)) := by
      rw [le_div_iff₀ hden, mul_comm]
      have hgeom := geom_sum_mul (Real.exp (-ε)) (n - K₀)
      have hnonneg : 0 ≤ (Real.exp (-ε)) ^ (n - K₀) := pow_nonneg (Real.exp_pos _).le _
      linarith
    have hhalf : ε / 2 ≤ 1 - Real.exp (-ε) := by
      have hexp : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
      have hinv : Real.exp (-ε) ≤ (1 + ε)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp
      have hfrac : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
        field_simp [show (1 + ε : ℝ) ≠ 0 by positivity]; ring
      have h2 : ε / 2 ≤ ε / (1 + ε) := div_le_div_of_nonneg_left h0.le (by positivity) (by linarith)
      linarith
    have hmul : ε * (1 / (1 - Real.exp (-ε))) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hden]; linarith
    calc ε * (Real.exp (-ε * (K₀ : ℝ)) * ∑ j ∈ Finset.range (n - K₀), (Real.exp (-ε)) ^ j)
        = (ε * ∑ j ∈ Finset.range (n - K₀), (Real.exp (-ε)) ^ j) * Real.exp (-ε * (K₀ : ℝ)) := by
          ring
      _ ≤ (ε * (1 / (1 - Real.exp (-ε)))) * Real.exp (-ε * (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le h0.le)
            (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-ε * (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, mul_zero]; positivity

private lemma integral_exp_neg_Ioi (b : ℝ) :
    ∫ t in Set.Ioi b, Real.exp (-t) = Real.exp (-b) := by
  have hd : ∀ x ∈ Set.Ici b, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x :=
    fun x _ ↦ ((hasDerivAt_neg x).exp.neg).congr_deriv (by ring)
  have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun x _ ↦ (Real.exp_pos _).le) hlim
  linarith

private lemma tendsto_riemannSum_Ioi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (C : ℝ) (hC : 0 < C) (hf_bd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * Real.exp (-t)) :
    Tendsto (fun n : ℕ ↦ stepEps n * ∑ k ∈ Finset.range n, f (stepEps n * (k : ℝ)))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  have hexp_int : ∀ a : ℝ, IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi a) := fun a ↦
    ((exp_neg_integrableOn_Ioi a zero_lt_one).congr_fun
      (fun t _ ↦ by rw [neg_one_mul]) measurableSet_Ioi).const_mul C
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine (hexp_int 0).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simpa [Real.norm_eq_abs] using hf_bd t ht.le
  rw [Metric.tendsto_atTop]
  intro η hη
  have hM_lim : Tendsto (fun M : ℕ ↦ 3 * C * Real.exp (-(M : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (3 * C)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hM_lim) (η / 4) (by linarith)
  let M : ℕ := max M₀ 1
  have hM_exp : 3 * C * Real.exp (-(M : ℝ)) ≤ η / 4 := by
    have h1 := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf_cont.continuousOn (s := Set.Icc 0 ((M : ℝ) + 1))))
    (η / (4 * ((M : ℝ) + 1))) (by positivity)
  refine eventually_atTop.mp ?_
  filter_upwards [tendsto_stepEps_zero.eventually (gt_mem_nhds (lt_min hδ_pos zero_lt_one)),
    tendsto_stepEps_mul_nat.eventually (eventually_ge_atTop ((M : ℝ) + 1)),
    eventually_ge_atTop 1] with n hn_eps hn_top hn1
  have hε_pos : 0 < stepEps n := stepEps_pos hn1
  have hε_lt_δ : stepEps n < δ := lt_of_lt_of_le hn_eps (min_le_left _ _)
  have hε_le_1 : stepEps n ≤ 1 := (lt_of_lt_of_le hn_eps (min_le_right _ _)).le
  let K : ℕ := Nat.ceil ((M : ℝ) / stepEps n)
  have hMK : (M : ℝ) ≤ stepEps n * (K : ℝ) := by
    rw [← div_le_iff₀' hε_pos]; exact Nat.le_ceil _
  have hK_lt : stepEps n * (K : ℝ) < (M : ℝ) + stepEps n := by
    have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg M) hε_pos.le)
    calc stepEps n * (K : ℝ) < stepEps n * ((M : ℝ) / stepEps n + 1) :=
          mul_lt_mul_of_pos_left hceil hε_pos
      _ = (M : ℝ) + stepEps n := by field_simp [hε_pos.ne']
  have hK_le_n : K ≤ n := by
    exact_mod_cast le_of_mul_le_mul_left (show stepEps n * (K : ℝ) ≤ stepEps n * n by linarith)
      hε_pos
  have hsum_split :
      stepEps n * ∑ k ∈ Finset.range n, f (stepEps n * (k : ℝ)) =
        (∑ k ∈ Finset.range K, stepEps n * f (stepEps n * (k : ℝ))) +
          stepEps n * ∑ k ∈ Finset.Ico K n, f (stepEps n * (k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hK_le_n, Finset.mul_sum]
  have hint_split :
      ∑ k ∈ Finset.range K,
          ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)), f t =
        ∫ t in (0 : ℝ)..(stepEps n * (K : ℝ)), f t := by
    simpa only [Nat.cast_zero, mul_zero] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ stepEps n * (k : ℝ)) (n := K) (μ := volume) (f := f)
      fun k _ ↦ hf_cont.intervalIntegrable _ _
  have hhead :
      |(∑ k ∈ Finset.range K, stepEps n * f (stepEps n * (k : ℝ))) -
          ∫ t in (0 : ℝ)..(stepEps n * (K : ℝ)), f t| ≤ η / 4 := by
    rw [← hint_split, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range K,
        |stepEps n * f (stepEps n * (k : ℝ)) -
            ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)), f t| ≤
          stepEps n * (η / (4 * ((M : ℝ) + 1))) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hconst : stepEps n * f (stepEps n * (k : ℝ)) =
          ∫ _t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
            f (stepEps n * (k : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; push_cast; ring
      have hle_ep : stepEps n * (k : ℝ) ≤ stepEps n * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hε_pos.le
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hf_cont.intervalIntegrable _ _)]
      refine (intervalIntegral.abs_integral_le_integral_abs hle_ep).trans ?_
      calc ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
              |f (stepEps n * (k : ℝ)) - f t|
          ≤ ∫ _t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
              (η / (4 * ((M : ℝ) + 1))) := by
            refine intervalIntegral.integral_mono_on hle_ep
              ((continuous_const.sub hf_cont).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun t ht ↦ ?_
            have hk_ub : stepEps n * ((k + 1 : ℕ) : ℝ) ≤ stepEps n * (K : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hε_pos.le
            have hdist : dist (stepEps n * (k : ℝ)) t < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
              have := ht.2; push_cast at this; linarith
            exact (hδ _ ⟨mul_nonneg hε_pos.le (Nat.cast_nonneg _), by linarith⟩
              _ ⟨(mul_nonneg hε_pos.le (Nat.cast_nonneg _)).trans ht.1, by linarith [ht.2]⟩
              hdist).le
        _ = stepEps n * (η / (4 * ((M : ℝ) + 1))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; push_cast; ring
    calc |∑ k ∈ Finset.range K,
            (stepEps n * f (stepEps n * (k : ℝ)) -
              ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)), f t)|
        ≤ ∑ _k ∈ Finset.range K, stepEps n * (η / (4 * ((M : ℝ) + 1))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ ≤ ((M : ℝ) + 1) * (η / (4 * ((M : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η / 4 := by field_simp [hM_pos.ne']
  have hdtail :
      |stepEps n * ∑ k ∈ Finset.Ico K n, f (stepEps n * (k : ℝ))| ≤
        2 * C * Real.exp (-(M : ℝ)) := by
    rw [abs_mul, abs_of_pos hε_pos]
    calc stepEps n * |∑ k ∈ Finset.Ico K n, f (stepEps n * (k : ℝ))|
        ≤ C * (stepEps n * ∑ k ∈ Finset.Ico K n, Real.exp (-stepEps n * (k : ℝ))) := by
          have h1 : |∑ k ∈ Finset.Ico K n, f (stepEps n * (k : ℝ))| ≤
              ∑ k ∈ Finset.Ico K n, C * Real.exp (-stepEps n * (k : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              simpa [neg_mul] using hf_bd _ (mul_nonneg hε_pos.le (Nat.cast_nonneg _)))
          rw [← Finset.mul_sum] at h1
          nlinarith [hε_pos]
      _ ≤ C * (2 * Real.exp (-stepEps n * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (geom_exp_tail_le hε_pos hε_le_1 K n) hC.le
      _ ≤ 2 * C * Real.exp (-(M : ℝ)) := by
          have : Real.exp (-stepEps n * (K : ℝ)) ≤ Real.exp (-(M : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
          nlinarith [hC.le]
  have hitail :
      |(∫ t in (0 : ℝ)..(stepEps n * (K : ℝ)), f t) - ∫ t in Set.Ioi (0 : ℝ), f t| ≤
        C * Real.exp (-(M : ℝ)) := by
    let b := stepEps n * (K : ℝ)
    have hb0 : 0 ≤ b := mul_nonneg hε_pos.le (Nat.cast_nonneg _)
    have hunion : Set.Ioc (0 : ℝ) b ∪ Set.Ioi b = Set.Ioi (0 : ℝ) := by
      ext t; simp only [mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left (lt_of_le_of_lt hb0),
        fun ht ↦ (le_or_gt t b).imp (⟨ht, ·⟩) id⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) :=
      Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ not_lt.mpr h1.2 h2
    have hf_ioi : IntegrableOn f (Set.Ioi b) :=
      hf_int.mono_set fun _ h ↦ lt_of_le_of_lt hb0 h
    have hsplit := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set fun _ h ↦ h.1) hf_ioi
    rw [hunion] at hsplit
    rw [intervalIntegral.integral_of_le hb0,
      show (∫ t in Set.Ioc (0 : ℝ) b, f t) - ∫ t in Set.Ioi (0 : ℝ), f t =
        -(∫ t in Set.Ioi b, f t) by linarith, abs_neg]
    calc |∫ t in Set.Ioi b, f t|
        ≤ ∫ t in Set.Ioi b, |f t| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi b)) f
      _ ≤ ∫ t in Set.Ioi b, C * Real.exp (-t) :=
          MeasureTheory.setIntegral_mono_on hf_ioi.norm (hexp_int b) measurableSet_Ioi
            fun t ht ↦ hf_bd t (lt_of_le_of_lt hb0 ht).le
      _ = C * Real.exp (-b) := by rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi b]
      _ ≤ C * Real.exp (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
  rw [Real.dist_eq, hsum_split]
  have hrew :
      ((∑ k ∈ Finset.range K, stepEps n * f (stepEps n * (k : ℝ))) +
            stepEps n * ∑ k ∈ Finset.Ico K n, f (stepEps n * (k : ℝ))) -
          (∫ t in Set.Ioi (0 : ℝ), f t) =
        ((∑ k ∈ Finset.range K, stepEps n * f (stepEps n * (k : ℝ))) -
            (∫ t in (0 : ℝ)..(stepEps n * (K : ℝ)), f t)) +
          (stepEps n * ∑ k ∈ Finset.Ico K n, f (stepEps n * (k : ℝ))) +
          ((∫ t in (0 : ℝ)..(stepEps n * (K : ℝ)), f t) -
            (∫ t in Set.Ioi (0 : ℝ), f t)) := by
    ring
  rw [hrew]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) ?_
  linarith

private lemma tendsto_riemannSum_Ioi_succ {f : ℝ → ℝ} (hf_cont : Continuous f)
    (C : ℝ) (hC : 0 < C) (hf_bd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * Real.exp (-t)) :
    Tendsto (fun n : ℕ ↦ stepEps n * ∑ k ∈ Finset.range (n + 1), f (stepEps n * (k : ℝ)))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  have hmain := tendsto_riemannSum_Ioi hf_cont C hC hf_bd
  have hlast : Tendsto (fun n : ℕ ↦ stepEps n * f (stepEps n * (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using tendsto_stepEps_zero.const_mul C)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hε : 0 < stepEps n := stepEps_pos hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have h1 := hf_bd (stepEps n * (n : ℝ)) (mul_nonneg hε.le (Nat.cast_nonneg _))
    have hexp : Real.exp (-(stepEps n * (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (Nat.cast_nonneg _)))
    have h2 : C * Real.exp (-(stepEps n * (n : ℝ))) ≤ C := by nlinarith [hC]
    nlinarith [hε]
  have hrew :
      (fun n : ℕ ↦ stepEps n * ∑ k ∈ Finset.range (n + 1), f (stepEps n * (k : ℝ))) =
        fun n ↦ (stepEps n * ∑ k ∈ Finset.range n, f (stepEps n * (k : ℝ))) +
          stepEps n * f (stepEps n * (n : ℝ)) := by
    ext n; rw [Finset.sum_range_succ, mul_add]
  rw [hrew]
  simpa only [add_zero] using hmain.add hlast

/-- Convergence of the normalized prior partition sum:
`n^{-2/3} * airyPriorNorm n → ∫_0^∞ φ_A(t)^2 dt = 1`. -/
theorem tendsto_airyPriorNorm_mul_rpow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 / 3 : ℝ) * airyPriorNorm n) atTop (𝓝 1) := by
  obtain ⟨C, hC, hdec⟩ := exists_airyQ_poly_exp_decay 1 zero_lt_one
  have hrew : (fun n : ℕ ↦ (n : ℝ) ^ (-2 / 3 : ℝ) * airyPriorNorm n) =
      fun n ↦ stepEps n * ∑ k ∈ Finset.range (n + 1), airyQ (stepEps n * (k : ℝ)) := by
    ext n; simp only [airyPriorNorm_def, stepEps, airyPriorMass_eq]
  rw [hrew, ← integral_airyGroundState_sq_Ioi]
  exact tendsto_riemannSum_Ioi_succ continuous_airyQ C hC fun t ht ↦ by
    rw [abs_of_pos (airyQ_pos t)]
    have h1 := airyQ_poly_le hdec ht
    rw [neg_one_mul] at h1
    nlinarith [(airyQ_pos t).le, sq_nonneg t]

private lemma tendsto_stepEps_inv_norm :
    Tendsto (fun n : ℕ ↦ (stepEps n * airyPriorNorm n)⁻¹) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-2 / 3 : ℝ) * airyPriorNorm n)⁻¹) atTop (𝓝 1)
  simpa only [inv_one] using tendsto_airyPriorNorm_mul_rpow.inv₀ one_ne_zero

/-- Asymptotic decay of the zero-th prior weight: `n^{2/3} * ρ_{n,0} → φ_A(0)^2`. -/
theorem tendsto_airyPriorRho_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) * airyPriorRho n 0)
      atTop (𝓝 (airyGroundState 0 ^ 2)) := by
  have hlim : Tendsto (fun n : ℕ ↦ airyGroundState 0 ^ 2 * (stepEps n * airyPriorNorm n)⁻¹)
      atTop (𝓝 (airyGroundState 0 ^ 2)) := by
    simpa only [mul_one] using tendsto_stepEps_inv_norm.const_mul (airyGroundState 0 ^ 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨_, h23, _, _, _, hε, _, _⟩ := cb_identities hn
  have hb := cb_pos hn
  rw [airyPriorRho_def, Fin.val_zero, airyPriorMass_def, Nat.cast_zero, zero_div, h23, hε]
  field_simp [hb.ne', (airyPriorNorm_pos n).ne']

/-! ### Part 3: First Fisher Information Term `I_{1,n}` -/

private lemma deriv_airyQ (t : ℝ) : deriv airyQ t = -airyShrinkage t * airyQ t := by
  have hd : deriv airyQ t = 2 * airyGroundState t * deriv airyGroundState t :=
    ((differentiable_airyGroundState t).hasDerivAt.pow 2).deriv.trans (by simp)
  rw [hd, airyShrinkage_def, airyQ]
  field_simp [(airyGroundState_pos t).ne']

private lemma airyQ_ratio_eq_exp_neg_integral {a b : ℝ} :
    airyQ b / airyQ a = Real.exp (-∫ t in a..b, airyShrinkage t) := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.log (airyQ x)) (-airyShrinkage t) t := fun t _ ↦ by
    refine ((differentiable_airyQ t).hasDerivAt.log (airyQ_pos t).ne').congr_deriv ?_
    rw [deriv_airyQ]; field_simp [(airyQ_pos t).ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_airyShrinkage.neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at hftc
  have hexp := congrArg Real.exp hftc
  rw [Real.exp_sub, Real.exp_log (airyQ_pos b), Real.exp_log (airyQ_pos a)] at hexp
  exact hexp.symm

private lemma one_sub_exp_neg_bounds {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ 1 - Real.exp (-a) ∧ 1 - Real.exp (-a) ≤ a ∧ |1 - Real.exp (-a) - a| ≤ a ^ 2 / 2 := by
  have h1 : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have h0 : 0 ≤ 1 - Real.exp (-a) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -a ≤ 0)]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s)) volume 0 a :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 a
  have hftc : 1 - Real.exp (-a) = ∫ s in (0 : ℝ)..a, Real.exp (-s) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-s)) s :=
      fun s _ ↦ ((hasDerivAt_neg s).exp.neg).congr_deriv (by ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1
    simp only [neg_zero, Real.exp_zero] at h
    linarith
  have hlb : a - a ^ 2 / 2 ≤ 1 - Real.exp (-a) := by
    have hint_lin : IntervalIntegrable (fun s : ℝ ↦ 1 - s) volume 0 a :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 a
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s :=
      fun s _ ↦ ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
        (by simp)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lin
    simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h
    rw [hftc, ← h]
    exact intervalIntegral.integral_mono_on ha hint_lin hint1 fun s _ ↦
      (Real.add_one_le_exp (-s)).trans_eq' (by ring)
  refine ⟨h0, h1, abs_le.mpr ⟨by linarith, by linarith [sq_nonneg a]⟩⟩

private def aRatio (n k : ℕ) : ℝ := airyPriorMass n (k + 1) / airyPriorMass n k

private lemma aRatio_bounds {n k : ℕ} (hn : 1 ≤ n) (K_h : ℝ)
    (hK_bd : ∀ t : ℝ, |airyShrinkage t| ≤ K_h * (1 + Real.sqrt |t|)) :
    let J := ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)), airyShrinkage t
    aRatio n k = Real.exp (-J) ∧ 0 ≤ J ∧ J ≤ stepEps n * K_h * (3 + stepEps n * (k : ℝ)) ∧
      0 ≤ 1 - aRatio n k ∧ aRatio n k ≤ 1 ∧
      0 ≤ (1 - aRatio n k) / stepEps n ∧
      (1 - aRatio n k) / stepEps n ≤ K_h * (3 + stepEps n * (k : ℝ)) := by
  intro J
  have hε_pos : 0 < stepEps n := stepEps_pos hn
  have hε_le1 : stepEps n ≤ 1 := by
    obtain ⟨_, _, _, _, _, hε, _, _⟩ := cb_identities hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb1 : 1 ≤ cb n := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    exact hε ▸ inv_le_one_of_one_le₀ (by nlinarith)
  have hle : stepEps n * (k : ℝ) ≤ stepEps n * ((k + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hε_pos.le
  have ha_eq : aRatio n k = Real.exp (-J) := by
    rw [aRatio, airyPriorMass_eq, airyPriorMass_eq]; exact airyQ_ratio_eq_exp_neg_integral
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hle fun t ht ↦
    airyShrinkage_nonneg ((mul_nonneg hε_pos.le (Nat.cast_nonneg k)).trans ht.1)
  have hJ_ub : J ≤ stepEps n * K_h * (3 + stepEps n * (k : ℝ)) := by
    have hconst : ∫ _t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
        (K_h * (3 + stepEps n * (k : ℝ))) = stepEps n * K_h * (3 + stepEps n * (k : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : stepEps n * ((k + 1 : ℕ) : ℝ) - stepEps n * (k : ℝ) = stepEps n := by
        push_cast; ring
      rw [this]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle (continuous_airyShrinkage.intervalIntegrable _ _)
      intervalIntegrable_const fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (mul_nonneg hε_pos.le (Nat.cast_nonneg k)).trans ht.1
    have ht_ub : t ≤ stepEps n * (k : ℝ) + 1 := by have := ht.2; push_cast at this; linarith
    have hsqrt_le : Real.sqrt |t| ≤ 1 + t := by
      rw [abs_of_nonneg ht0, Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hKh_nn : 0 ≤ K_h := by simpa using hK_bd 0
    calc airyShrinkage t ≤ |airyShrinkage t| := le_abs_self _
      _ ≤ K_h * (1 + Real.sqrt |t|) := hK_bd t
      _ ≤ K_h * (3 + stepEps n * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hKh_nn
  obtain ⟨h1a_nn, h1a_le, _⟩ := one_sub_exp_neg_bounds hJ0
  rw [← ha_eq] at h1a_nn h1a_le
  have hdiv_ub : (1 - aRatio n k) / stepEps n ≤ K_h * (3 + stepEps n * (k : ℝ)) := by
    rw [div_le_iff₀ hε_pos]; linarith
  exact ⟨ha_eq, hJ0, hJ_ub, h1a_nn, by linarith, div_nonneg h1a_nn hε_pos.le, hdiv_ub⟩

private def infoTerm1 (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1),
    ((if _ : k.1 + 1 ≤ n then airyPriorRho n ⟨k.1 + 1, by omega⟩ else 0) -
      airyPriorRho n k) ^ 2 / airyPriorRho n k

private def infoDiff (n k : ℕ) : ℝ :=
  airyQ (stepEps n * (k : ℝ)) * ((1 - aRatio n k) / stepEps n) ^ 2 -
    airyQ (stepEps n * (k : ℝ)) * airyShrinkage (stepEps n * (k : ℝ)) ^ 2

private lemma abs_infoDiff_le {K_h C_Q : ℝ} (hKh_pos : 0 < K_h)
    (hKh : ∀ t : ℝ, |airyShrinkage t| ≤ K_h * (1 + Real.sqrt |t|))
    (hQ_dec : ∀ t : ℝ, 0 ≤ t →
      (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t) ≤ C_Q * Real.exp (-1 * t))
    {n : ℕ} (hn1 : 1 ≤ n) (k : ℕ) :
    |infoDiff n k| ≤ (24 * K_h ^ 2 * C_Q) * Real.exp (-(stepEps n * (k : ℝ))) := by
  have hε_pos : 0 < stepEps n := stepEps_pos hn1
  have ht0 : 0 ≤ stepEps n * (k : ℝ) := mul_nonneg hε_pos.le (Nat.cast_nonneg k)
  obtain ⟨_, _, _, _, _, hdiv_nn, hdiv_ub⟩ := aRatio_bounds hn1 K_h hKh (k := k)
  have hsh_nn : 0 ≤ airyShrinkage (stepEps n * (k : ℝ)) := airyShrinkage_nonneg ht0
  have hsh_ub : airyShrinkage (stepEps n * (k : ℝ)) ≤ K_h * (3 + stepEps n * (k : ℝ)) := by
    have hsq : Real.sqrt |stepEps n * (k : ℝ)| ≤ 1 + stepEps n * (k : ℝ) := by
      rw [abs_of_nonneg ht0, Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hle := hKh (stepEps n * (k : ℝ))
    exact (le_abs_self _).trans (hle.trans (mul_le_mul_of_nonneg_left (by linarith) hKh_pos.le))
  have hQ_bd := airyQ_poly_le hQ_dec ht0
  rw [neg_one_mul] at hQ_bd
  have hsq1 := pow_le_pow_left₀ hdiv_nn hdiv_ub 2
  have hsq2 := pow_le_pow_left₀ hsh_nn hsh_ub 2
  have hsub : |((1 - aRatio n k) / stepEps n) ^ 2 - airyShrinkage (stepEps n * (k : ℝ)) ^ 2| ≤
      2 * (K_h * (3 + stepEps n * (k : ℝ))) ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg ((1 - aRatio n k) / stepEps n)],
      by nlinarith [sq_nonneg (airyShrinkage (stepEps n * (k : ℝ)))]⟩
  have hsq_sum : (3 + stepEps n * (k : ℝ)) ^ 2 ≤ 12 * (1 + (stepEps n * (k : ℝ)) ^ 2) := by
    nlinarith
  calc |infoDiff n k|
      = airyQ (stepEps n * (k : ℝ)) *
          |((1 - aRatio n k) / stepEps n) ^ 2 - airyShrinkage (stepEps n * (k : ℝ)) ^ 2| := by
        dsimp only [infoDiff]; rw [← mul_sub, abs_mul, abs_of_pos (airyQ_pos _)]
    _ ≤ airyQ (stepEps n * (k : ℝ)) * (2 * K_h ^ 2 * (12 * (1 + (stepEps n * (k : ℝ)) ^ 2))) :=
        mul_le_mul_of_nonneg_left (hsub.trans (by nlinarith [sq_nonneg K_h])) (airyQ_pos _).le
    _ ≤ (24 * K_h ^ 2 * C_Q) * Real.exp (-(stepEps n * (k : ℝ))) := by
        nlinarith [sq_nonneg K_h]

private lemma abs_infoDiff_head_le {K_h C_Q M_r α δ η : ℝ}
    (hKh_pos : 0 < K_h) (hKh : ∀ t : ℝ, |airyShrinkage t| ≤ K_h * (1 + Real.sqrt |t|))
    (hCQ_pos : 0 < C_Q)
    (hQ_dec : ∀ t : ℝ, 0 ≤ t →
      (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t) ≤ C_Q * Real.exp (-1 * t))
    (hMr_pos : 0 < M_r)
    (hδ : ∀ x ∈ Set.Icc 0 M_r, ∀ y ∈ Set.Icc 0 M_r,
      dist x y < δ → dist (airyShrinkage x) (airyShrinkage y) < α / 2)
    (hα_def : α = η / (4 * M_r * C_Q * (2 * (K_h * (3 + M_r))))) (hη_pos : 0 < η)
    {n k : ℕ} (hn1 : 1 ≤ n) (hε_lt_δ : stepEps n < δ)
    (hε_lt_α : stepEps n < α / (K_h * (3 + M_r)) ^ 2)
    (hk_ub : stepEps n * ((k + 1 : ℕ) : ℝ) ≤ M_r) :
    |infoDiff n k| ≤ η / (2 * M_r) := by
  have hε_pos : 0 < stepEps n := stepEps_pos hn1
  have ht0 : 0 ≤ stepEps n * (k : ℝ) := mul_nonneg hε_pos.le (Nat.cast_nonneg k)
  have hk_le_M : stepEps n * (k : ℝ) ≤ M_r :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hε_pos.le).trans hk_ub
  let H_M : ℝ := K_h * (3 + M_r)
  have hHM_pos : 0 < H_M := by positivity
  obtain ⟨ha_eq, hJ0, hJ_ub, _, _, hdiv_nn, hdiv_ub⟩ := aRatio_bounds hn1 K_h hKh (k := k)
  let J := ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)), airyShrinkage t
  have hJ_HM : J ≤ stepEps n * H_M := calc
    J ≤ stepEps n * K_h * (3 + stepEps n * (k : ℝ)) := hJ_ub
    _ ≤ stepEps n * K_h * (3 + M_r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = stepEps n * H_M := by dsimp only [H_M]; ring
  have hdiv_HM : (1 - aRatio n k) / stepEps n ≤ H_M :=
    hdiv_ub.trans (mul_le_mul_of_nonneg_left (by linarith) hKh_pos.le)
  have hsh_HM : airyShrinkage (stepEps n * (k : ℝ)) ≤ H_M := by
    have hsq : Real.sqrt |stepEps n * (k : ℝ)| ≤ 1 + stepEps n * (k : ℝ) := by
      rw [abs_of_nonneg ht0, Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hle := hKh (stepEps n * (k : ℝ))
    exact (le_abs_self _).trans (hle.trans (mul_le_mul_of_nonneg_left (by linarith) hKh_pos.le))
  have hpart1 : |(1 - aRatio n k) / stepEps n - J / stepEps n| ≤ α / 2 := by
    rw [show (1 - aRatio n k) / stepEps n - J / stepEps n =
      (1 - Real.exp (-J) - J) / stepEps n by rw [ha_eq]; ring,
      abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
    have hbd1 := (one_sub_exp_neg_bounds hJ0).2.2
    have hlt : stepEps n * H_M ^ 2 < α := (lt_div_iff₀ (by positivity)).mp hε_lt_α
    nlinarith [sq_nonneg J, hε_pos]
  have hpart2 : |J / stepEps n - airyShrinkage (stepEps n * (k : ℝ))| ≤ α / 2 := by
    have hle_ep : stepEps n * (k : ℝ) ≤ stepEps n * ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hε_pos.le
    have hconst : stepEps n * airyShrinkage (stepEps n * (k : ℝ)) =
        ∫ _t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
          airyShrinkage (stepEps n * (k : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; push_cast; ring
    rw [show J / stepEps n - airyShrinkage (stepEps n * (k : ℝ)) =
      (∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
        (airyShrinkage t - airyShrinkage (stepEps n * (k : ℝ)))) / stepEps n by
      dsimp only [J]
      rw [intervalIntegral.integral_sub (continuous_airyShrinkage.intervalIntegrable _ _)
        intervalIntegrable_const, ← hconst]; field_simp [hε_pos.ne'],
      abs_div, abs_of_pos hε_pos, div_le_iff₀ hε_pos]
    refine (intervalIntegral.abs_integral_le_integral_abs hle_ep).trans ?_
    calc ∫ t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)),
            |airyShrinkage t - airyShrinkage (stepEps n * (k : ℝ))|
        ≤ ∫ _t in (stepEps n * (k : ℝ))..(stepEps n * ((k + 1 : ℕ) : ℝ)), (α / 2) := by
          refine intervalIntegral.integral_mono_on hle_ep
            ((continuous_airyShrinkage.sub continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          have hdist : dist t (stepEps n * (k : ℝ)) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have := ht.2; push_cast at this; linarith
          exact (hδ _ ⟨ht0.trans ht.1, ht.2.trans hk_ub⟩ _ ⟨ht0, hk_le_M⟩ hdist).le
      _ = (α / 2) * stepEps n := by
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show stepEps n * ((k + 1 : ℕ) : ℝ) - stepEps n * (k : ℝ) = stepEps n by
              push_cast; ring, mul_comm]
  have hlin_diff : |(1 - aRatio n k) / stepEps n - airyShrinkage (stepEps n * (k : ℝ))| ≤ α :=
    (abs_sub_le _ (J / stepEps n) _).trans (by linarith)
  have hQ_le : airyQ (stepEps n * (k : ℝ)) ≤ C_Q := by
    have h1 := airyQ_poly_le hQ_dec ht0
    have hexp : Real.exp (-1 * (stepEps n * (k : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht0)
    nlinarith [(airyQ_pos (stepEps n * (k : ℝ))).le, sq_nonneg (stepEps n * (k : ℝ)), hCQ_pos]
  have hsum_ub : |(1 - aRatio n k) / stepEps n + airyShrinkage (stepEps n * (k : ℝ))| ≤ 2 * H_M :=
    by rw [abs_of_nonneg (add_nonneg hdiv_nn (airyShrinkage_nonneg ht0))]; linarith
  have hα_nn : 0 ≤ α := by rw [hα_def]; positivity
  have hsq_diff :
      |((1 - aRatio n k) / stepEps n) ^ 2 - airyShrinkage (stepEps n * (k : ℝ)) ^ 2| ≤
        α * (2 * H_M) := by
    rw [show ((1 - aRatio n k) / stepEps n) ^ 2 - airyShrinkage (stepEps n * (k : ℝ)) ^ 2 =
      ((1 - aRatio n k) / stepEps n - airyShrinkage (stepEps n * (k : ℝ))) *
        ((1 - aRatio n k) / stepEps n + airyShrinkage (stepEps n * (k : ℝ))) by ring, abs_mul]
    exact mul_le_mul hlin_diff hsum_ub (abs_nonneg _) hα_nn
  calc |infoDiff n k|
      = airyQ (stepEps n * (k : ℝ)) *
          |((1 - aRatio n k) / stepEps n) ^ 2 - airyShrinkage (stepEps n * (k : ℝ)) ^ 2| := by
        dsimp only [infoDiff]; rw [← mul_sub, abs_mul, abs_of_pos (airyQ_pos _)]
    _ ≤ C_Q * (α * (2 * H_M)) := mul_le_mul hQ_le hsq_diff (abs_nonneg _) hCQ_pos.le
    _ = η / (4 * M_r) := by
        rw [hα_def]; dsimp only [H_M]; field_simp [hMr_pos.ne', hCQ_pos.ne', hHM_pos.ne']
    _ ≤ η / (2 * M_r) := div_le_div_of_nonneg_left hη_pos.le (by positivity) (by linarith)

private lemma tendsto_infoTerm1_diff_zero :
    Tendsto (fun n : ℕ ↦ stepEps n * ∑ k ∈ Finset.range n, infoDiff n k) atTop (𝓝 0) := by
  obtain ⟨K_h, hKh_pos, hKh⟩ := exists_airyShrinkage_bounds
  obtain ⟨C_Q, hCQ_pos, hQ_dec⟩ := exists_airyQ_poly_exp_decay 1 zero_lt_one
  let C_tail : ℝ := 24 * K_h ^ 2 * C_Q
  have hCtail_pos : 0 < C_tail := by positivity
  rw [Metric.tendsto_atTop]
  intro η hη
  have hM_lim : Tendsto (fun M : ℕ ↦ 2 * C_tail * Real.exp (-(M : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (2 * C_tail)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hM_lim) (η / 2) (by linarith)
  let M : ℕ := max M₀ 1
  have hM_exp : 2 * C_tail * Real.exp (-(M : ℝ)) < η / 2 := by
    have h1 := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let H_M : ℝ := K_h * (3 + ((M : ℝ) + 1))
  have hHM_pos : 0 < H_M := by positivity
  let α : ℝ := η / (4 * ((M : ℝ) + 1) * C_Q * (2 * H_M))
  have hα_pos : 0 < α := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_airyShrinkage.continuousOn (s := Set.Icc 0 ((M : ℝ) + 1))))
    (α / 2) (by positivity)
  refine eventually_atTop.mp ?_
  filter_upwards [tendsto_stepEps_zero.eventually
      (gt_mem_nhds (lt_min (lt_min hδ_pos zero_lt_one) (by positivity : 0 < α / H_M ^ 2))),
    tendsto_stepEps_mul_nat.eventually (eventually_ge_atTop ((M : ℝ) + 1)),
    eventually_ge_atTop 1] with n hn_eps hn_top hn1
  have hε_pos : 0 < stepEps n := stepEps_pos hn1
  have hε_lt_δ : stepEps n < δ := lt_of_lt_of_le hn_eps ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le_1 : stepEps n ≤ 1 :=
    (lt_of_lt_of_le hn_eps ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_lt_α : stepEps n < α / (H_M ^ 2) := lt_of_lt_of_le hn_eps (min_le_right _ _)
  let K : ℕ := Nat.ceil ((M : ℝ) / stepEps n)
  have hMK : (M : ℝ) ≤ stepEps n * (K : ℝ) := by rw [← div_le_iff₀' hε_pos]; exact Nat.le_ceil _
  have hK_lt : stepEps n * (K : ℝ) < (M : ℝ) + stepEps n := by
    have hceil := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg M) hε_pos.le)
    calc stepEps n * (K : ℝ) < stepEps n * ((M : ℝ) / stepEps n + 1) :=
          mul_lt_mul_of_pos_left hceil hε_pos
      _ = (M : ℝ) + stepEps n := by field_simp [hε_pos.ne']
  have hK_le_n : K ≤ n := by
    exact_mod_cast le_of_mul_le_mul_left (show stepEps n * (K : ℝ) ≤ stepEps n * n by linarith)
      hε_pos
  have hpt_bd : ∀ k : ℕ, |infoDiff n k| ≤ C_tail * Real.exp (-(stepEps n * (k : ℝ))) :=
    abs_infoDiff_le hKh_pos (fun t ↦ (hKh t).1) hQ_dec hn1
  have hhead_bd : ∀ k ∈ Finset.range K, |infoDiff n k| ≤ η / (2 * ((M : ℝ) + 1)) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hk_ub : stepEps n * ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 :=
      (mul_le_mul_of_nonneg_left
        (show ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast (by omega : k + 1 ≤ K))
        hε_pos.le).trans (by linarith)
    exact abs_infoDiff_head_le hKh_pos (fun t ↦ (hKh t).1) hCQ_pos hQ_dec hM_pos hδ rfl hη
      hn1 hε_lt_δ hε_lt_α hk_ub
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε_pos]
  calc stepEps n * |∑ k ∈ Finset.range n, infoDiff n k|
      ≤ stepEps n * ∑ k ∈ Finset.range K, |infoDiff n k| +
          stepEps n * ∑ k ∈ Finset.Ico K n, |infoDiff n k| := by
        rw [← Finset.sum_range_add_sum_Ico _ hK_le_n, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))) hε_pos.le
    _ ≤ (stepEps n * (K : ℝ)) * (η / (2 * ((M : ℝ) + 1))) +
          C_tail * (stepEps n * ∑ k ∈ Finset.Ico K n, Real.exp (-stepEps n * (k : ℝ))) := by
        have h1 : stepEps n * ∑ k ∈ Finset.range K, |infoDiff n k| ≤
            (stepEps n * (K : ℝ)) * (η / (2 * ((M : ℝ) + 1))) := by
          calc stepEps n * ∑ k ∈ Finset.range K, |infoDiff n k|
              ≤ stepEps n * ∑ _k ∈ Finset.range K, (η / (2 * ((M : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hhead_bd) hε_pos.le
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have h2 : stepEps n * ∑ k ∈ Finset.Ico K n, |infoDiff n k| ≤
            C_tail * (stepEps n * ∑ k ∈ Finset.Ico K n, Real.exp (-stepEps n * (k : ℝ))) := by
          calc stepEps n * ∑ k ∈ Finset.Ico K n, |infoDiff n k|
              ≤ stepEps n * ∑ k ∈ Finset.Ico K n, C_tail * Real.exp (-stepEps n * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
                  simpa [neg_mul] using hpt_bd k) hε_pos.le
            _ = _ := by rw [← Finset.mul_sum]; ring
        linarith
    _ ≤ ((M : ℝ) + 1) * (η / (2 * ((M : ℝ) + 1))) + 2 * C_tail * Real.exp (-(M : ℝ)) := by
        have hg := geom_exp_tail_le hε_pos hε_le_1 K n
        have hexp : Real.exp (-stepEps n * (K : ℝ)) ≤ Real.exp (-(M : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        nlinarith [hCtail_pos, (by positivity : 0 ≤ η / (2 * ((M : ℝ) + 1)))]
    _ < η := by
        have h1 : ((M : ℝ) + 1) * (η / (2 * ((M : ℝ) + 1))) = η / 2 := by
          field_simp [hM_pos.ne']
        linarith

private lemma tendsto_infoTerm1_mul_rpow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * infoTerm1 n)
      atTop (𝓝 (4 * ∫ t in Set.Ioi (0 : ℝ), deriv airyGroundState t ^ 2)) := by
  obtain ⟨C, hC, hdec⟩ := exists_airyQ_poly_exp_decay 1 zero_lt_one
  have hdecomp : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (4 / 3 : ℝ) * infoTerm1 n =
        (stepEps n * airyPriorNorm n)⁻¹ *
          (stepEps n * ∑ k ∈ Finset.range n,
            airyQ (stepEps n * (k : ℝ)) * ((1 - aRatio n k) / stepEps n) ^ 2) +
          (n : ℝ) ^ (4 / 3 : ℝ) * airyPriorRho n (Fin.last n) := fun n hn ↦ by
    obtain ⟨_, _, h43, _, _, hε, _, _⟩ := cb_identities hn
    have hb := cb_pos hn
    have hε_pos : 0 < stepEps n := stepEps_pos hn
    have hZ : 0 < airyPriorNorm n := airyPriorNorm_pos n
    rw [infoTerm1, Fin.sum_univ_castSucc]
    have hlast :
        ((if _ : (Fin.last n).1 + 1 ≤ n then
              airyPriorRho n ⟨(Fin.last n).1 + 1, by omega⟩ else 0) -
            airyPriorRho n (Fin.last n)) ^ 2 / airyPriorRho n (Fin.last n) =
          airyPriorRho n (Fin.last n) := by
      have hnot : ¬ (Fin.last n).1 + 1 ≤ n := by simp
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_sub, neg_sq, sq,
        mul_div_cancel_right₀ _ (airyPriorRho_pos n _).ne']
    have hmain_sum :
        ∑ k : Fin n,
            ((if _ : k.castSucc.1 + 1 ≤ n then
                  airyPriorRho n ⟨k.castSucc.1 + 1, by omega⟩ else 0) -
                airyPriorRho n k.castSucc) ^ 2 / airyPriorRho n k.castSucc =
          (airyPriorNorm n)⁻¹ * ∑ k ∈ Finset.range n,
            airyQ (stepEps n * (k : ℝ)) * (1 - aRatio n k) ^ 2 := by
      have hterm : ∀ k : Fin n,
          ((if _ : k.castSucc.1 + 1 ≤ n then
                airyPriorRho n ⟨k.castSucc.1 + 1, by omega⟩ else 0) -
              airyPriorRho n k.castSucc) ^ 2 / airyPriorRho n k.castSucc =
            (airyPriorNorm n)⁻¹ * (airyQ (stepEps n * (k.1 : ℝ)) * (1 - aRatio n k.1) ^ 2) :=
        fun k ↦ by
          split_ifs with hlt
          · simp only [airyPriorRho_def, Fin.val_castSucc]
            rw [← airyPriorMass_eq]; dsimp only [aRatio]
            field_simp [hZ.ne', (airyPriorMass_pos n k.1).ne']; ring
          · exfalso; exact hlt (by rw [Fin.val_castSucc]; exact k.isLt)
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range
        (fun k ↦ airyQ (stepEps n * (k : ℝ)) * (1 - aRatio n k) ^ 2) n
    rw [hlast, hmain_sum, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h43, hε]
    field_simp [hb.ne', hZ.ne', hε_pos.ne']
  have hriem :
      Tendsto (fun n : ℕ ↦ stepEps n * ∑ k ∈ Finset.range n,
          airyQ (stepEps n * (k : ℝ)) * airyShrinkage (stepEps n * (k : ℝ)) ^ 2)
        atTop (𝓝 (4 * ∫ t in Set.Ioi (0 : ℝ), deriv airyGroundState t ^ 2)) := by
    have hfn : (fun t : ℝ ↦ airyQ t * airyShrinkage t ^ 2) =
        fun t ↦ 4 * deriv airyGroundState t ^ 2 := funext fun t ↦ by
      rw [airyQ, airyShrinkage_def]; field_simp [(airyGroundState_pos t).ne']; ring
    have hcont : Continuous (fun t : ℝ ↦ airyQ t * airyShrinkage t ^ 2) := by
      rw [hfn]; exact continuous_const.mul (continuous_deriv_airyGroundState.pow 2)
    have hlim := tendsto_riemannSum_Ioi hcont C hC fun t ht ↦ by
      rw [abs_of_nonneg (mul_nonneg (airyQ_pos t).le (sq_nonneg _))]
      have h1 := hdec t ht
      have hrat : airyQ t * airyShrinkage t ^ 2 = deriv airyQ t ^ 2 / airyQ t := by
        rw [deriv_airyQ]; field_simp [(airyQ_pos t).ne']
      rw [hrat]; rw [neg_one_mul] at h1
      nlinarith [(airyQ_pos t).le, div_nonneg (sq_nonneg (deriv airyQ t)) (airyQ_pos t).le,
        sq_nonneg t]
    rwa [hfn, MeasureTheory.integral_const_mul] at hlim
  have hS_lim :
      Tendsto (fun n : ℕ ↦ stepEps n * ∑ k ∈ Finset.range n,
          airyQ (stepEps n * (k : ℝ)) * ((1 - aRatio n k) / stepEps n) ^ 2)
        atTop (𝓝 (4 * ∫ t in Set.Ioi (0 : ℝ), deriv airyGroundState t ^ 2)) := by
    have hadd :
        Tendsto (fun n : ℕ ↦
            stepEps n * ∑ k ∈ Finset.range n, infoDiff n k +
              stepEps n * ∑ k ∈ Finset.range n,
                airyQ (stepEps n * (k : ℝ)) * airyShrinkage (stepEps n * (k : ℝ)) ^ 2)
          atTop (𝓝 (4 * ∫ t in Set.Ioi (0 : ℝ), deriv airyGroundState t ^ 2)) := by
      simpa only [zero_add] using tendsto_infoTerm1_diff_zero.add hriem
    refine hadd.congr fun n ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [infoDiff]; ring
  have hlast_lim :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * airyPriorRho n (Fin.last n)) atTop (𝓝 0) := by
    have hexp_lim :
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 3 : ℝ) * airyQ (stepEps n * (n : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (airyQ_pos _).le) ?_
        (by simpa [mul_zero] using (tendsto_nat_rpow_mul_exp_neg (2 / 3) (1 / 3) 1
          (by norm_num) zero_lt_one).const_mul C)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
      have h1 := airyQ_poly_le hdec (mul_nonneg (stepEps_pos hn).le (Nat.cast_nonneg n))
      rw [neg_one_mul, stepEps_mul_nat hn] at h1
      have hQ_ub : airyQ (stepEps n * (n : ℝ)) ≤ C * Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [stepEps_mul_nat hn]
        nlinarith [(airyQ_pos ((n : ℝ) ^ (1 / 3 : ℝ))).le, sq_nonneg ((n : ℝ) ^ (1 / 3 : ℝ))]
      simpa only [one_div, mul_left_comm] using
        mul_le_mul_of_nonneg_left hQ_ub (Real.rpow_nonneg hn_pos.le (2 / 3))
    have hprod := tendsto_stepEps_inv_norm.mul hexp_lim
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_, h23, h43, _, _, hε, _, _⟩ := cb_identities hn
    have hb := cb_pos hn
    rw [airyPriorRho_def, Fin.val_last, airyPriorMass_eq, h23, h43, hε]
    field_simp [hb.ne', (airyPriorNorm_pos n).ne']
  have htot := (tendsto_stepEps_inv_norm.mul hS_lim).add hlast_lim
  rw [one_mul, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hdecomp n hn).symm

/-! ### Part 4: Second Fisher Information Term `I_{2,n}` -/

private def infoTerm2 (n : ℕ) : ℝ :=
  ∑ k : Fin n,
    airyPriorRho n k.succ ^ 2 / (airyPriorRho n k.castSucc * ((n - k.1 : ℕ) : ℝ))

private lemma infoTerm2_tail_C_zero (C : ℝ) (hC_pos : 0 < C)
    (hdec : ∀ t : ℝ, 0 ≤ t →
      (1 + t ^ 2) * (airyQ t + deriv airyQ t ^ 2 / airyQ t) ≤ C * Real.exp (-3 * t)) :
    Tendsto (fun n : ℕ ↦
        stepEps n * ∑ k ∈ Finset.range n,
          if n / 2 ≤ k then (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) else 0)
      atTop (𝓝 0) := by
  have hlim_ub : Tendsto (fun n : ℕ ↦
      C * ((n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_nat_rpow_mul_exp_neg (2 / 3) (1 / 3) 1
      (by norm_num) zero_lt_one).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_) ?_ hlim_ub
  · have hε0 : 0 ≤ stepEps n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    refine mul_nonneg hε0 (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg k)) (airyQ_pos _).le
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hε : 0 < stepEps n := stepEps_pos hn1
    have hterm : ∀ k ∈ Finset.range n,
        (if n / 2 ≤ k then (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) else 0) ≤
          C * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := fun k _ ↦ by
      split_ifs with hk
      · have h3k : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * k)
        have ht0 : 0 ≤ stepEps n * (k : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg k)
        have h1 := airyQ_poly_le hdec ht0
        have hexp_arg : -3 * (stepEps n * (k : ℝ)) ≤ -(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← stepEps_mul_nat hn1]; linarith [mul_le_mul_of_nonneg_left h3k hε.le]
        have h2 : (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) ≤
            C * Real.exp (-3 * (stepEps n * (k : ℝ))) :=
          (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (stepEps n * (k : ℝ) - 1)])
            (airyQ_pos _).le).trans h1
        exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC_pos.le)
      · positivity
    calc stepEps n * ∑ k ∈ Finset.range n,
            (if n / 2 ≤ k then (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) else 0)
        ≤ stepEps n *
            ∑ _k ∈ Finset.range n, (C * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hε.le
      _ = C * ((n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            stepEps_mul_nat hn1]; ring
      _ ≤ C * ((n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num))
            (Real.exp_pos _).le) hC_pos.le

private lemma tendsto_infoTerm2_sub_inv_mul_rpow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * (infoTerm2 n - 1 / (n : ℝ)))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), t * airyGroundState t ^ 2)) := by
  obtain ⟨K_h, hKh_pos, hKh⟩ := exists_airyShrinkage_bounds
  obtain ⟨C, hC_pos, hdec⟩ := exists_airyQ_poly_exp_decay 3 (by norm_num)
  have hQ_poly1 : ∀ t : ℝ, 0 ≤ t → (1 + t ^ 2) * airyQ t ≤ C * Real.exp (-t) := fun t ht ↦ by
    have hexp : Real.exp (-3 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    exact (airyQ_poly_le hdec ht).trans (mul_le_mul_of_nonneg_left hexp hC_pos.le)
  let termA : ℕ → ℝ := fun n ↦ ∑ k : Fin n, if k.1 < n / 2 then
    airyPriorRho n k.castSucc * (aRatio n k.1 ^ 2 - 1) / ((n - k.1 : ℕ) : ℝ) else 0
  let termB : ℕ → ℝ := fun n ↦ ∑ k : Fin n, if k.1 < n / 2 then
    airyPriorRho n k.castSucc *
      (1 / ((n - k.1 : ℕ) : ℝ) - 1 / (n : ℝ) - (k.1 : ℝ) / (n : ℝ) ^ 2) else 0
  let termC : ℕ → ℝ := fun n ↦ ∑ k : Fin n, if k.1 < n / 2 then
    airyPriorRho n k.castSucc * ((k.1 : ℝ) / (n : ℝ) ^ 2) else 0
  let termD : ℕ → ℝ := fun n ↦ ∑ k : Fin n, if n / 2 ≤ k.1 then
    airyPriorRho n k.castSucc * aRatio n k.1 ^ 2 / ((n - k.1 : ℕ) : ℝ) else 0
  let termE : ℕ → ℝ := fun n ↦ ∑ k : Fin (n + 1), if n / 2 ≤ k.1 then
    airyPriorRho n k / (n : ℝ) else 0
  have hsplit : ∀ n : ℕ, 1 ≤ n →
      infoTerm2 n - 1 / (n : ℝ) = termA n + termB n + termC n + termD n - termE n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have hZ_ne : airyPriorNorm n ≠ 0 := (airyPriorNorm_pos n).ne'
    have hI2_eq : infoTerm2 n =
        (∑ k : Fin n, if k.1 < n / 2 then
          airyPriorRho n k.castSucc * aRatio n k.1 ^ 2 / ((n - k.1 : ℕ) : ℝ) else 0) + termD n := by
      rw [infoTerm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : airyPriorRho n k.succ ^ 2 / (airyPriorRho n k.castSucc * ((n - k.1 : ℕ) : ℝ)) =
          airyPriorRho n k.castSucc * aRatio n k.1 ^ 2 / ((n - k.1 : ℕ) : ℝ) := by
        simp only [airyPriorRho_def, Fin.val_succ, Fin.val_castSucc, aRatio]
        have hnk : ((n - k.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt k.isLt).ne'
        field_simp [hZ_ne, (airyPriorMass_pos n k.1).ne', hnk]
      rw [hterm]
      split_ifs with h1 h2 h2 <;> [exact absurd h2 (not_le.mpr h1); simp; simp;
        exact absurd (le_of_not_gt h1) h2]
    have h1n_eq : 1 / (n : ℝ) =
        (∑ k : Fin n, if k.1 < n / 2 then airyPriorRho n k.castSucc / (n : ℝ) else 0) +
          termE n := by
      have hdiv : 1 / (n : ℝ) = ∑ k : Fin (n + 1), airyPriorRho n k / (n : ℝ) := by
        rw [← Finset.sum_div, (isProbDist_airyPriorRho n).sum_eq_one]
      rw [hdiv, Fin.sum_univ_castSucc]
      dsimp only [termE]
      rw [Fin.sum_univ_castSucc, ite_eq_left_iff.mpr
        (fun h ↦ absurd (by rw [Fin.val_last]; exact Nat.div_le_self n 2) h)]
      have hsum_cast :
          ∑ k : Fin n, airyPriorRho n k.castSucc / (n : ℝ) =
            (∑ k : Fin n, if k.1 < n / 2 then airyPriorRho n k.castSucc / (n : ℝ) else 0) +
              ∑ k : Fin n,
                if n / 2 ≤ k.castSucc.1 then airyPriorRho n k.castSucc / (n : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        split_ifs with h1 h2 h2 <;> [exact absurd h2 (not_le.mpr h1); simp; simp;
          exact absurd (le_of_not_gt h1) h2]
      rw [hsum_cast]; ring
    rw [hI2_eq, h1n_eq]
    have hhead :
        (∑ k : Fin n, if k.1 < n / 2 then
          airyPriorRho n k.castSucc * aRatio n k.1 ^ 2 / ((n - k.1 : ℕ) : ℝ) else 0) -
          (∑ k : Fin n, if k.1 < n / 2 then airyPriorRho n k.castSucc / (n : ℝ) else 0) =
          termA n + termB n + termC n := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · have hnk : ((n - k.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt k.isLt).ne'
        field_simp [hnk, hn_pos.ne']; ring
      · ring
    linarith
  have hpow_neg13 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa only [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num] using
      tendsto_nat_rpow_neg (q := 1 / 3) (by norm_num)
  have hlim_A : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * termA n) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ ↦
        stepEps n * ∑ k ∈ Finset.range n, (3 + stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), (3 + t) * airyQ t)) := by
      refine tendsto_riemannSum_Ioi ((continuous_const.add continuous_id).mul continuous_airyQ)
        (4 * C) (by positivity) fun t ht ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (by linarith) (airyQ_pos t).le)]
      have h1 := hQ_poly1 t ht
      have ht3 : 3 + t ≤ 4 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
      exact (mul_le_mul_of_nonneg_right ht3 (airyQ_pos t).le).trans (by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring))
    have hlim_ub := (((tendsto_const_nhds (x := 4 * K_h)).mul hpow_neg13).mul
      (tendsto_stepEps_inv_norm.mul hR))
    simp only [mul_zero, zero_mul] at hlim_ub
    refine squeeze_zero_norm' ?_ hlim_ub
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hn_eq, _, h43, _, hm13, hε, _, _⟩ := cb_identities hn
    have hb := cb_pos hn
    have hε_pos : 0 < stepEps n := stepEps_pos hn
    have hZ : 0 < airyPriorNorm n := airyPriorNorm_pos n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hterm_bd : ∀ k : Fin n,
        |if k.1 < n / 2 then
            airyPriorRho n k.castSucc * (aRatio n k.1 ^ 2 - 1) / ((n - k.1 : ℕ) : ℝ) else 0| ≤
          (2 / (n : ℝ)) * (2 * stepEps n * K_h) *
            (airyPriorRho n k.castSucc * (3 + stepEps n * (k.1 : ℝ))) := fun k ↦ by
      split_ifs with hk
      · obtain ⟨_, _, _, h1a_nn, ha_le1, _, hdiv_ub⟩ :=
          aRatio_bounds hn K_h (fun t ↦ (hKh t).1) (k := k.1)
        have ha_nn : 0 ≤ aRatio n k.1 := by
          rw [aRatio]; exact div_nonneg (airyPriorMass_pos _ _).le (airyPriorMass_pos _ _).le
        have ha2_abs : |aRatio n k.1 ^ 2 - 1| ≤ 2 * (1 - aRatio n k.1) := by
          rw [abs_of_nonpos (by nlinarith)]; nlinarith
        have h1a_le : 1 - aRatio n k.1 ≤ stepEps n * K_h * (3 + stepEps n * (k.1 : ℝ)) := by
          rwa [div_le_iff₀ hε_pos, mul_comm (K_h * _), ← mul_assoc] at hdiv_ub
        have hnk_pos : (0 : ℝ) < ((n - k.1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)
        have hnk_ge : (n : ℝ) / 2 ≤ ((n - k.1 : ℕ) : ℝ) := by
          have h2k : 2 * k.1 ≤ n := by omega
          have h2r : 2 * (k.1 : ℝ) ≤ n := by exact_mod_cast h2k
          rw [Nat.cast_sub k.isLt.le]; linarith
        have hnk_inv : 1 / ((n - k.1 : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
          rw [div_le_div_iff₀ hnk_pos hn_pos]; linarith
        have hρnn : 0 ≤ airyPriorRho n k.castSucc := (airyPriorRho_pos n _).le
        rw [abs_div, abs_mul, abs_of_pos (airyPriorRho_pos n _), abs_of_pos hnk_pos]
        calc airyPriorRho n k.castSucc * |aRatio n k.1 ^ 2 - 1| / ((n - k.1 : ℕ) : ℝ)
            ≤ airyPriorRho n k.castSucc * (2 * (1 - aRatio n k.1)) * (2 / (n : ℝ)) := by
              rw [div_eq_mul_inv, ← one_div]
              exact mul_le_mul (mul_le_mul_of_nonneg_left ha2_abs hρnn)
                hnk_inv (by positivity) (by positivity)
          _ ≤ (2 / (n : ℝ)) * (2 * stepEps n * K_h) *
                (airyPriorRho n k.castSucc * (3 + stepEps n * (k.1 : ℝ))) := by
              have hnn : 0 ≤ airyPriorRho n k.castSucc * 2 * (2 / (n : ℝ)) := by positivity
              have hle := mul_le_mul_of_nonneg_left h1a_le hnn
              linarith
      · have hρnn : 0 ≤ airyPriorRho n k.castSucc := (airyPriorRho_pos n _).le
        rw [abs_zero]; positivity
    calc (n : ℝ) ^ (4 / 3 : ℝ) * |termA n|
        ≤ (n : ℝ) ^ (4 / 3 : ℝ) * ∑ k : Fin n, (2 / (n : ℝ)) * (2 * stepEps n * K_h) *
            (airyPriorRho n k.castSucc * (3 + stepEps n * (k.1 : ℝ))) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hterm_bd k)) (Real.rpow_nonneg hn_pos.le _)
      _ = 4 * K_h * (n : ℝ) ^ (-1 / 3 : ℝ) * ((stepEps n * airyPriorNorm n)⁻¹ *
            (stepEps n * ∑ k ∈ Finset.range n,
              (3 + stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)))) := by
          rw [← Finset.mul_sum]
          have hsum_eq :
              ∑ k : Fin n, airyPriorRho n k.castSucc * (3 + stepEps n * (k.1 : ℝ)) =
                (airyPriorNorm n)⁻¹ * ∑ k ∈ Finset.range n,
                  (3 + stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) := by
            have hpt : ∀ k : Fin n, airyPriorRho n k.castSucc * (3 + stepEps n * (k.1 : ℝ)) =
                (airyPriorNorm n)⁻¹ *
                  ((3 + stepEps n * (k.1 : ℝ)) * airyQ (stepEps n * (k.1 : ℝ))) := fun k ↦ by
              rw [airyPriorRho_def, Fin.val_castSucc, airyPriorMass_eq]; ring
            simp_rw [hpt, ← Finset.mul_sum]
            congr 1
            exact Fin.sum_univ_eq_sum_range
              (fun k ↦ (3 + stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ))) n
          rw [hsum_eq, h43, hm13, hn_eq, hε]
          field_simp [hb.ne', hZ.ne']; ring
  have hlim_B : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * termB n) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ ↦
        stepEps n * ∑ k ∈ Finset.range n, (stepEps n * (k : ℝ)) ^ 2 * airyQ (stepEps n * (k : ℝ)))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * airyQ t)) := by
      refine tendsto_riemannSum_Ioi ((continuous_id.pow 2).mul continuous_airyQ)
        C hC_pos fun t ht ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (airyQ_pos t).le)]
      nlinarith [(airyQ_pos t).le, hQ_poly1 t ht]
    have hlim_ub := ((tendsto_const_nhds (x := (2 : ℝ))).mul hpow_neg13).mul
      (tendsto_stepEps_inv_norm.mul hR)
    simp only [mul_zero, zero_mul] at hlim_ub
    refine squeeze_zero_norm' ?_ hlim_ub
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hn_eq, _, h43, _, hm13, hε, _, _⟩ := cb_identities hn
    have hb := cb_pos hn
    have hε_pos : 0 < stepEps n := stepEps_pos hn
    have hZ : 0 < airyPriorNorm n := airyPriorNorm_pos n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hterm_bd : ∀ k : Fin n,
        |if k.1 < n / 2 then airyPriorRho n k.castSucc *
            (1 / ((n - k.1 : ℕ) : ℝ) - 1 / (n : ℝ) - (k.1 : ℝ) / (n : ℝ) ^ 2) else 0| ≤
          (2 / (n : ℝ) ^ 3) * (airyPriorRho n k.castSucc * (k.1 : ℝ) ^ 2) := fun k ↦ by
      have hρnn : 0 ≤ airyPriorRho n k.castSucc := (airyPriorRho_pos n _).le
      split_ifs with hk
      · have hnk_pos : (0 : ℝ) < ((n - k.1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)
        have hid : 1 / ((n - k.1 : ℕ) : ℝ) - 1 / (n : ℝ) - (k.1 : ℝ) / (n : ℝ) ^ 2 =
            (k.1 : ℝ) ^ 2 / ((n : ℝ) ^ 2 * ((n - k.1 : ℕ) : ℝ)) := by
          rw [Nat.cast_sub k.isLt.le]
          field_simp [hn_pos.ne', (show (n : ℝ) - (k.1 : ℝ) ≠ 0 by
            rw [← Nat.cast_sub k.isLt.le]; exact hnk_pos.ne')]; ring
        have hnk_ge : (n : ℝ) / 2 ≤ ((n - k.1 : ℕ) : ℝ) := by
          have h2k : 2 * k.1 ≤ n := by omega
          have h2r : 2 * (k.1 : ℝ) ≤ n := by exact_mod_cast h2k
          rw [Nat.cast_sub k.isLt.le]; linarith
        have hnn : 0 ≤ 1 / ((n - k.1 : ℕ) : ℝ) - 1 / (n : ℝ) - (k.1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [hid]; positivity
        have hub : 1 / ((n - k.1 : ℕ) : ℝ) - 1 / (n : ℝ) - (k.1 : ℝ) / (n : ℝ) ^ 2 ≤
            2 * (k.1 : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
          rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
          calc (k.1 : ℝ) ^ 2 * (n : ℝ) ^ 3
              = (k.1 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) := by ring
            _ ≤ (k.1 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (2 * ((n - k.1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * (k.1 : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((n - k.1 : ℕ) : ℝ)) := by ring
        rw [abs_mul, abs_of_pos (airyPriorRho_pos n _), abs_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left hub hρnn).trans_eq (by ring)
      · rw [abs_zero]; positivity
    calc (n : ℝ) ^ (4 / 3 : ℝ) * |termB n|
        ≤ (n : ℝ) ^ (4 / 3 : ℝ) * ∑ k : Fin n,
            (2 / (n : ℝ) ^ 3) * (airyPriorRho n k.castSucc * (k.1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hterm_bd k)) (Real.rpow_nonneg hn_pos.le _)
      _ = 2 * (n : ℝ) ^ (-1 / 3 : ℝ) * ((stepEps n * airyPriorNorm n)⁻¹ *
            (stepEps n * ∑ k ∈ Finset.range n,
              (stepEps n * (k : ℝ)) ^ 2 * airyQ (stepEps n * (k : ℝ)))) := by
          rw [← Finset.mul_sum]
          have hsum_eq : ∑ k : Fin n, airyPriorRho n k.castSucc * (k.1 : ℝ) ^ 2 =
              (airyPriorNorm n)⁻¹ * ∑ k ∈ Finset.range n,
                (k : ℝ) ^ 2 * airyQ (stepEps n * (k : ℝ)) := by
            have hpt : ∀ k : Fin n, airyPriorRho n k.castSucc * (k.1 : ℝ) ^ 2 =
                (airyPriorNorm n)⁻¹ * ((k.1 : ℝ) ^ 2 * airyQ (stepEps n * (k.1 : ℝ))) := fun k ↦ by
              rw [airyPriorRho_def, Fin.val_castSucc, airyPriorMass_eq]; ring
            simp_rw [hpt, ← Finset.mul_sum]; congr 1
            exact Fin.sum_univ_eq_sum_range
              (fun k ↦ (k : ℝ) ^ 2 * airyQ (stepEps n * (k : ℝ))) n
          rw [hsum_eq]; simp_rw [mul_pow, mul_assoc, ← Finset.mul_sum]
          rw [h43, hm13, hn_eq, hε]; field_simp [hb.ne', hZ.ne']
  have htail_sum_zero :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) *
          ∑ k : Fin (n + 1), if n / 2 ≤ k.1 then airyPriorRho n k else 0) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦
        (2 * C) * ((n : ℝ) ^ (5 / 3 : ℝ) * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ))))
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_nat_rpow_mul_exp_neg (5 / 3) (1 / 3) 1
        (by norm_num) zero_lt_one).const_mul (2 * C)
    have hprod := tendsto_stepEps_inv_norm.mul hexp_lim
    rw [mul_zero] at hprod
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hn_eq, _, h43, h53, _, hε, _, _⟩ := cb_identities hn1
    have hb := cb_pos hn1
    have hε_pos : 0 < stepEps n := stepEps_pos hn1
    have hZ : 0 < airyPriorNorm n := airyPriorNorm_pos n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hsum_nn : 0 ≤ ∑ k : Fin (n + 1), if n / 2 ≤ k.1 then airyPriorRho n k else 0 :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact (airyPriorRho_pos n _).le; exact le_rfl]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hsum_nn)]
    have hterm : ∀ k : Fin (n + 1),
        (if n / 2 ≤ k.1 then airyPriorRho n k else 0) ≤
          (airyPriorNorm n)⁻¹ * (C * Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ))) := fun k ↦ by
      split_ifs with hk
      · have h3k : (n : ℝ) ≤ 3 * (k.1 : ℝ) := by
          have hk1 : 1 ≤ k.1 := by omega
          have h2k : n ≤ 2 * (n / 2) + 1 := by omega
          exact_mod_cast (by omega : n ≤ 3 * k.1)
        have ht0 : 0 ≤ stepEps n * (k.1 : ℝ) := mul_nonneg hε_pos.le (Nat.cast_nonneg _)
        have h1 := airyQ_poly_le hdec ht0
        have hQ_ub : airyQ (stepEps n * (k.1 : ℝ)) ≤ C * Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ)) := by
          have hexp_arg : -3 * (stepEps n * (k.1 : ℝ)) ≤ -(n : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← stepEps_mul_nat hn1]; linarith [mul_le_mul_of_nonneg_left h3k hε_pos.le]
          have h2 :
              airyQ (stepEps n * (k.1 : ℝ)) ≤ C * Real.exp (-3 * (stepEps n * (k.1 : ℝ))) := by
            nlinarith [(airyQ_pos (stepEps n * (k.1 : ℝ))).le, sq_nonneg (stepEps n * (k.1 : ℝ))]
          exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC_pos.le)
        rw [airyPriorRho_def, airyPriorMass_eq, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hQ_ub (inv_pos.mpr hZ).le
      · positivity
    have hn_plus1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    calc (n : ℝ) ^ (4 / 3 : ℝ) * ∑ k : Fin (n + 1), (if n / 2 ≤ k.1 then airyPriorRho n k else 0)
        ≤ (n : ℝ) ^ (4 / 3 : ℝ) *
            ∑ _k : Fin (n + 1), (airyPriorNorm n)⁻¹ * (C * Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
            (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (airyPriorNorm n)⁻¹ * (2 * (n : ℝ)) *
            (C * Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have : 0 ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (airyPriorNorm n)⁻¹ *
              (C * Real.exp (-(n : ℝ) ^ (1 / 3 : ℝ))) := by positivity
          nlinarith
      _ = (stepEps n * airyPriorNorm n)⁻¹ *
            ((2 * C) * ((n : ℝ) ^ (5 / 3 : ℝ) * Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)))) := by
          rw [show (n : ℝ) ^ (1 / 3 : ℝ) = cb n from rfl, h43, h53, hn_eq, hε, neg_one_mul]
          field_simp [hb.ne', hZ.ne']
  have hlim_D : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * termD n) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_) ?_ htail_sum_zero
    · refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Finset.sum_nonneg fun k _ ↦ ?_)
      split_ifs <;> [exact div_nonneg (mul_nonneg (airyPriorRho_pos n _).le (sq_nonneg _))
        (Nat.cast_nonneg _); exact le_rfl]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [Fin.sum_univ_castSucc]
      have hterm_le : ∀ k : Fin n,
          (if n / 2 ≤ k.1 then
              airyPriorRho n k.castSucc * aRatio n k.1 ^ 2 / ((n - k.1 : ℕ) : ℝ) else 0) ≤
            (if n / 2 ≤ k.castSucc.1 then airyPriorRho n k.castSucc else 0) := fun k ↦ by
        simp only [Fin.val_castSucc]
        split_ifs with hk
        · obtain ⟨_, _, _, _, ha_le1, _, _⟩ := aRatio_bounds hn K_h (fun t ↦ (hKh t).1) (k := k.1)
          have ha_nn : 0 ≤ aRatio n k.1 := by
            rw [aRatio]; exact div_nonneg (airyPriorMass_pos _ _).le (airyPriorMass_pos _ _).le
          have ha2_le1 : aRatio n k.1 ^ 2 ≤ 1 := by nlinarith
          have hnk_ge1 : (1 : ℝ) ≤ ((n - k.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt k.isLt
          exact (div_le_self (mul_nonneg (airyPriorRho_pos n _).le (sq_nonneg _)) hnk_ge1).trans
            (by nlinarith [(airyPriorRho_pos n k.castSucc).le])
        · exact le_rfl
      have hlast_nn : 0 ≤ (if n / 2 ≤ (Fin.last n).1 then airyPriorRho n (Fin.last n) else 0) := by
        split_ifs <;> [exact (airyPriorRho_pos n _).le; exact le_rfl]
      linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_le k]
  have hlim_E : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * termE n) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ ?_) ?_ htail_sum_zero
    · refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Finset.sum_nonneg fun k _ ↦ ?_)
      split_ifs <;> [exact div_nonneg (airyPriorRho_pos n _).le (Nat.cast_nonneg _); exact le_rfl]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      split_ifs <;> [exact div_le_self (airyPriorRho_pos n _).le hn1; exact le_rfl]
  have hlim_C :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * termC n)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), t * airyGroundState t ^ 2)) := by
    have hR :
        Tendsto (fun n : ℕ ↦
            stepEps n * ∑ k ∈ Finset.range n, (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)))
          atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), t * airyQ t)) := by
      refine tendsto_riemannSum_Ioi (continuous_id.mul continuous_airyQ) C hC_pos fun t ht ↦ ?_
      rw [abs_of_nonneg (mul_nonneg ht (airyQ_pos t).le)]
      have h1 := hQ_poly1 t ht
      have hle : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      exact (mul_le_mul_of_nonneg_right hle (airyQ_pos t).le).trans h1
    have htail_C := infoTerm2_tail_C_zero C hC_pos hdec
    have hlim_sub := tendsto_stepEps_inv_norm.mul (hR.sub htail_C)
    rw [sub_zero, one_mul] at hlim_sub
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hn_eq, _, h43, _, _, hε, _, _⟩ := cb_identities hn
    have hb := cb_pos hn
    have hε_pos : 0 < stepEps n := stepEps_pos hn
    have hZ : 0 < airyPriorNorm n := airyPriorNorm_pos n
    dsimp only [termC]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsub_pt : ∀ k ∈ Finset.range n,
        (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) -
          (if n / 2 ≤ k then (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) else 0) =
          if k < n / 2 then (stepEps n * (k : ℝ)) * airyQ (stepEps n * (k : ℝ)) else 0 :=
      fun k _ ↦ by split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl hsub_pt, ← Fin.sum_univ_eq_sum_range,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [airyPriorRho_def, Fin.val_castSucc, airyPriorMass_eq, h43, hn_eq, hε]
      field_simp [hb.ne', hZ.ne', hε_pos.ne']
    · simp
  have hcomb := (((hlim_A.add hlim_B).add hlim_C).add hlim_D).sub hlim_E
  simp only [zero_add, add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hsplit n hn]; ring

/-! ### Part 5: Discrete Fisher Information Limit and Minimax Lower Bound -/

/-- Exact second-order asymptotic of the discrete Fisher information:
`n^{4/3} * (I_n(ρ_n) - 1/n) → C_A`. -/
theorem tendsto_discreteFisherInfo_airyPriorRho :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) *
        (discreteFisherInfo n (airyPriorRho n) - 1 / (n : ℝ)))
      atTop (𝓝 airyMinimaxConst) := by
  have hsum := tendsto_infoTerm1_mul_rpow.add tendsto_infoTerm2_sub_inv_mul_rpow
  have hid :
      4 * (∫ t in Set.Ioi (0 : ℝ), deriv airyGroundState t ^ 2) +
          (∫ t in Set.Ioi (0 : ℝ), t * airyGroundState t ^ 2) =
        airyMinimaxConst := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add
      (integrableOn_deriv_airyGroundState_sq_Ioi.const_mul 4)
      integrableOn_mul_airyGroundState_sq_Ioi]
    exact integral_airyGroundState_energy_Ioi
  rw [hid] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [discreteFisherInfo_def, infoTerm1, infoTerm2]; ring

private def airyLowerBoundRem (n : ℕ) : ℝ :=
  (1 - airyPriorRho n 0) ^ 2 / ((n : ℝ) ^ 2 * discreteFisherInfo n (airyPriorRho n)) -
    (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ))

private lemma airyLowerBoundRem_isLittleO :
    airyLowerBoundRem =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    exact absurd h0 (Real.rpow_pos_of_pos hn_pos _).ne'
  · let u : ℕ → ℝ := fun n ↦
      (n : ℝ) ^ (4 / 3 : ℝ) * (discreteFisherInfo n (airyPriorRho n) - 1 / (n : ℝ))
    let v : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (2 / 3 : ℝ) * airyPriorRho n 0
    have hu : Tendsto u atTop (𝓝 airyMinimaxConst) := tendsto_discreteFisherInfo_airyPriorRho
    have hv : Tendsto v atTop (𝓝 (airyGroundState 0 ^ 2)) := tendsto_airyPriorRho_zero
    have hpow13 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa only [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num] using
        tendsto_nat_rpow_neg (q := 1 / 3) (by norm_num)
    have hpow1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [show (-1 : ℝ) = -(1 : ℝ) by norm_num] using
        tendsto_nat_rpow_neg (q := 1) zero_lt_one
    have hden : Tendsto (fun n : ℕ ↦ 1 + u n * (n : ℝ) ^ (-1 / 3 : ℝ)) atTop (𝓝 1) := by
      simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hu.mul hpow13)
    have hnum : Tendsto (fun n : ℕ ↦
        -(2 * v n * (n : ℝ) ^ (-1 / 3 : ℝ)) + v n ^ 2 * (n : ℝ) ^ (-1 : ℝ) - u n)
        atTop (𝓝 (-airyMinimaxConst)) := by
      simpa [mul_zero, zero_add, zero_sub] using
        ((((tendsto_const_nhds (x := (2 : ℝ))).mul hv).mul hpow13).neg.add
          ((hv.pow 2).mul hpow1)).sub hu
    have hfrac : Tendsto (fun n : ℕ ↦
        (-(2 * v n * (n : ℝ) ^ (-1 / 3 : ℝ)) + v n ^ 2 * (n : ℝ) ^ (-1 : ℝ) - u n) /
          (1 + u n * (n : ℝ) ^ (-1 / 3 : ℝ)) + airyMinimaxConst) atTop (𝓝 0) := by
      simpa using (hnum.div hden one_ne_zero).add_const airyMinimaxConst
    refine hfrac.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hn_eq, h23, h43, _, hm13, _, hm43, hm1⟩ := cb_identities hn
    have hb := cb_pos hn
    have hI_pos : 0 < discreteFisherInfo n (airyPriorRho n) :=
      discreteFisherInfo_pos (airyPriorRho n) (airyPriorRho_pos n)
    have hI_eq : discreteFisherInfo n (airyPriorRho n) = (1 + u n * (cb n)⁻¹) / cb n ^ 3 := by
      dsimp only [u]; rw [h43, hn_eq]; field_simp [hb.ne']; ring
    have hden_pos : 0 < 1 + u n * (cb n)⁻¹ := by
      have : (1 + u n * (cb n)⁻¹) = cb n ^ 3 * discreteFisherInfo n (airyPriorRho n) := by
        rw [hI_eq]; field_simp [hb.ne']
      rw [this]; positivity
    have hcu_ne : cb n + u n ≠ 0 := by
      have h : cb n + u n = cb n * (1 + u n * (cb n)⁻¹) := by field_simp [hb.ne']
      rw [h]; exact (mul_pos hb hden_pos).ne'
    have hρ0 : airyPriorRho n 0 = v n / cb n ^ 2 := by
      dsimp only [v]; rw [h23]; field_simp [hb.ne']
    dsimp only [airyLowerBoundRem]
    rw [hm13, hm1, hm43, h43, hn_eq, hI_eq, hρ0]
    field_simp [hb.ne', hden_pos.ne', hcu_ne]; ring

/-- Second-order Bayes risk lower bound for every estimator under the Airy ground-state prior
(`thm:second_order_minimax_risk_behavior_detailed_lower_bound`). -/
theorem second_order_minimax_risk_lower_bound_estimator :
    ∃ rem : ℕ → ℝ,
      (rem =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ → ℝ,
          1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) + rem n ≤
            ∑ p : SignedPoint n,
              (symmetricPriorPMF n (airyPriorRho n) (isProbDist_airyPriorRho n) p).toReal *
                secondOrderRisk n δ p := by
  refine ⟨airyLowerBoundRem, airyLowerBoundRem_isLittleO, fun n hn δ ↦ ?_⟩
  have hvt := discrete_van_trees hn (airyPriorRho n) (isProbDist_airyPriorRho n)
    (airyPriorRho_pos n) δ
  dsimp only [airyLowerBoundRem]; linarith

/-- Second-order minimax risk lower bound over all estimators
(`thm:second_order_minimax_risk_behavior_detailed_lower_bound`). -/
theorem second_order_minimax_risk_lower_bound :
    ∃ rem : ℕ → ℝ,
      (rem =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ → ℝ,
          1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) + rem n ≤
            ⨆ p : SignedPoint n, secondOrderRisk n δ p := by
  obtain ⟨rem, hrem_o, hrem_le⟩ := second_order_minimax_risk_lower_bound_estimator
  refine ⟨rem, hrem_o, fun n hn δ ↦ (hrem_le n hn δ).trans ?_⟩
  let piM := symmetricPriorPMF n (airyPriorRho n) (isProbDist_airyPriorRho n)
  have hbdd : BddAbove (Set.range (secondOrderRisk n δ)) := Set.Finite.bddAbove (Set.finite_range _)
  have hle : ∑ p : SignedPoint n, (piM p).toReal * secondOrderRisk n δ p ≤
      ∑ p : SignedPoint n, (piM p).toReal * ⨆ q : SignedPoint n, secondOrderRisk n δ q :=
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd p) ENNReal.toReal_nonneg
  have hts : (∑ p : SignedPoint n, piM p) = 1 := (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  have hsum_w : ∑ p : SignedPoint n, (piM p).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun p _ ↦ PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
  simpa only [← Finset.sum_mul, hsum_w, one_mul] using hle

end Papers.arxiv_2608_13822

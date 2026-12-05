module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.GammaExpansionBasic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# DP Sequence Expansions, Third-Order Constants, and Analytic Gap Positivity

Uniform large-`k` expansions for the DP (`dpFormula`, `dpSeq`, `dpScaleSeq`) competitive ratio
(`prop:dp-large-k`, `lem:sk-asymp`, `lem:Ak-exp`), third-order convergence of
`k^γ * (dpScaleSeq γ k - ceSeq γ k)` in Fréchet (`γ ∈ (0, 1)`) and Weibull (`γ ∈ (-1, 0)`)
regimes (`lem:dp-sk-constant`, `lem:ce-sum-constant`, `thm:regret-ce-dp`), and analytic strict
inequality `ceSeq γ k < dpScaleSeq γ k` (`ceFormula γ k < dpFormula γ k` on `γ ∈ (0, 1)`).

## Main declarations

- `Papers.arxiv_2602_18756.dpAuxSeq`, `dpAuxSeq_rec`, `dpAuxSeq_expansion`,
  `dpRatio_expansion`, `dpRatio_expansion_uniform`, `dpFormula_large_k`,
  `exists_dp_third_order_const`, `exists_ce_third_order_const`: DP and CE third-order and
  uniform large-`k` asymptotics (`lem:sk-asymp`, `lem:Ak-exp`, `prop:dp-large-k`).
- `Papers.arxiv_2602_18756.ceSeq_lt_dpScaleSeq`, `ceFormula_lt_dpFormula`,
  `exists_pos_tendsto_regret_gap`, `dpScaleSeq_lt_ceSeq_weibull`,
  `exists_pos_tendsto_regret_gap_weibull`: analytic positivity (`γ ∈ (0, 1)`) and Weibull
  (`γ ∈ (-1, 0)`) analogue (`thm:regret-ce-dp`).

## Source correspondence

`Main.tex` (`arXiv:2602.18756`), Section 6 and Appendices
(`lem:sk-asymp`, `lem:Ak-exp`, `prop:dp-large-k`, `lem:dp-sk-constant`, `lem:ce-sum-constant`,
`thm:regret-ce-dp`), plus analytic proof of `c_γ > 0` and Weibull case.
-/

public section

namespace Papers.arxiv_2602_18756

open Filter Topology Real

private lemma summable_one_add_log_div_sq :
    Summable (fun k : ℕ ↦ (1 + Real.log k) / (k : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((by simp : Summable fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)).add
      ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 2))
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)); positivity
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hlog : Real.log k ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) :=
        (Real.log_le_rpow_div hkpos.le (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq (by ring)
      rw [Real.rpow_neg hkpos.le, Real.rpow_two, ← one_div,
        show (k : ℝ) ^ (-3 / 2 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) / (k : ℝ) ^ 2 by
          rw [show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hkpos]; norm_num,
        ← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-! ### 1. DP Sequence Asymptotics, Third-Order Constant, and Uniform `O(1 / k)` Expansion -/

/-- Auxiliary DP sequence `s_k = (1 - γ) * v_k^{1 / (1 - γ)}` (`lem:sk-asymp`). -/
noncomputable def dpAuxSeq (γ : ℝ) (k : ℕ) : ℝ := (1 - γ) * dpSeq γ k ^ (1 / (1 - γ))

theorem dpAuxSeq_def (γ : ℝ) (k : ℕ) :
    dpAuxSeq γ k = (1 - γ) * dpSeq γ k ^ (1 / (1 - γ)) := by rfl

@[simp] theorem dpAuxSeq_zero (γ : ℝ) : dpAuxSeq γ 0 = 0 := by
  by_cases h : 1 - γ = 0 <;> simp [dpAuxSeq, h]

@[simp] theorem dpAuxSeq_one (γ : ℝ) : dpAuxSeq γ 1 = 1 - γ := by simp [dpAuxSeq]

theorem dpAuxSeq_pos {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    0 < dpAuxSeq γ k :=
  mul_pos (sub_pos.mpr hγ_lt) (Real.rpow_pos_of_pos (dpSeq_pos hγ_lt hγ_ne hk) _)

private lemma dpAuxSeq_rpow {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    dpAuxSeq γ k ^ (1 - γ) = (1 - γ) ^ (1 - γ) * dpSeq γ k := by
  have h1γ := sub_pos.mpr hγ_lt; have hvk := dpSeq_pos hγ_lt hγ_ne hk
  rw [dpAuxSeq_def, Real.mul_rpow h1γ.le (Real.rpow_nonneg hvk.le _),
    ← Real.rpow_mul hvk.le, one_div_mul_cancel h1γ.ne', Real.rpow_one]

private lemma dpAuxSeq_strictMono {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) :
    StrictMono (dpAuxSeq γ) := by
  intro a b hab
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hp : 0 < 1 / (1 - γ) := one_div_pos.mpr h1γ
  have ha0 : 0 ≤ dpSeq γ a := by
    simpa only [dpSeq_zero] using (dpSeq_strictMono hγ_lt hγ_ne).monotone (Nat.zero_le a)
  rw [dpAuxSeq_def, dpAuxSeq_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha0 (dpSeq_strictMono hγ_lt hγ_ne hab) hp) h1γ

/-- Exact backward recurrence `s_{k - 1} = s_k * (1 - (1 - γ) / s_k)^{1 / (1 - γ)}` for `k ≥ 2`
(`lem:sk-asymp`). -/
theorem dpAuxSeq_rec {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    dpAuxSeq γ (k - 1) = dpAuxSeq γ k * (1 - (1 - γ) / dpAuxSeq γ k) ^ (1 / (1 - γ)) := by
  rcases k with _ | m
  · omega
  · have hm : 1 ≤ m := by omega
    rw [Nat.add_sub_cancel]; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
    have hvm : 0 < dpSeq γ m := dpSeq_pos hγ_lt hγ_ne hm
    have hvm1 : 0 < dpSeq γ (m + 1) := dpSeq_pos hγ_lt hγ_ne (by omega)
    have hratio : (1 - γ) / dpAuxSeq γ (m + 1) = dpSeq γ (m + 1) ^ (-1 / (1 - γ)) := by
      rw [dpAuxSeq_def, div_mul_cancel_left₀ h1γ.ne', ← Real.rpow_neg hvm1.le, neg_div]
    have hpow : dpSeq γ (m + 1) * dpSeq γ (m + 1) ^ (-1 / (1 - γ)) =
        dpSeq γ (m + 1) ^ (-γ / (1 - γ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (dpSeq γ (m + 1))]
      rw [← Real.rpow_add hvm1]; congr 1; field_simp [h1γ.ne']; ring
    have hvm_eq : dpSeq γ m = dpSeq γ (m + 1) * (1 - (1 - γ) / dpAuxSeq γ (m + 1)) := by
      rw [hratio, mul_sub, mul_one, hpow]; linarith [dpSeq_diff_eq_rpow_neg hγ_lt hγ_ne hm]
    have h1u_pos : 0 < 1 - (1 - γ) / dpAuxSeq γ (m + 1) := by
      rw [show 1 - (1 - γ) / dpAuxSeq γ (m + 1) = dpSeq γ m / dpSeq γ (m + 1) by
        rw [hvm_eq]; field_simp [hvm1.ne']]; exact div_pos hvm hvm1
    rw [dpAuxSeq_def, hvm_eq, Real.mul_rpow hvm1.le h1u_pos.le, ← mul_assoc]; rfl

private lemma dpSeq_tendsto_atTop {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) :
    Tendsto (dpSeq γ) atTop atTop := by
  rw [tendsto_atTop_atTop]; by_contra hnb; push Not at hnb; obtain ⟨M, hM⟩ := hnb
  have hM_lt : ∀ k : ℕ, dpSeq γ k < M := fun k ↦ by
    obtain ⟨m, hm1, hm2⟩ := hM k; exact ((dpSeq_strictMono hγ_lt hγ_ne).monotone hm1).trans_lt hm2
  have hM1 : 1 ≤ M := by simpa only [dpSeq_one] using (hM_lt 1).le
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt; let δ : ℝ := if 0 < γ then M ^ (-γ / (1 - γ)) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs; exacts [Real.rpow_pos_of_pos (by linarith) _, one_pos]
  have hstep : ∀ k : ℕ, 1 ≤ k → δ ≤ dpSeq γ (k + 1) - dpSeq γ k := fun k hk ↦ by
    rw [dpSeq_diff_eq_rpow_neg hγ_lt hγ_ne hk]
    have hvk1 : 0 < dpSeq γ (k + 1) := dpSeq_pos hγ_lt hγ_ne (by omega)
    dsimp [δ]; split_ifs with hγ0
    · exact Real.rpow_le_rpow_of_nonpos hvk1 (hM_lt (k + 1)).le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0.le) h1γ.le)
    · exact Real.one_le_rpow (by simpa only [dpSeq_one] using
          (dpSeq_strictMono hγ_lt hγ_ne).monotone (by omega : 1 ≤ k + 1))
        (div_nonneg (neg_nonneg.mpr (lt_of_le_of_ne (not_lt.mp hγ0) hγ_ne).le) h1γ.le)
  have hlin : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ dpSeq γ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => have hs := hstep (n + 1) (by omega); push_cast; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - 1) / δ)
  linarith [hlin N, hM_lt (N + 1), (div_lt_iff₀ hδ_pos).mp hN]

private lemma dpAuxSeq_tendsto_const_general {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) :
    ∃ dDP : ℝ, Tendsto
      (fun k : ℕ ↦ dpAuxSeq γ k - (k : ℝ) + (γ / 2) * Real.log k) atTop (𝓝 dDP) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt; let s := dpAuxSeq γ; let p := 1 / (1 - γ)
  have hs_top : Tendsto s atTop atTop := ((tendsto_rpow_atTop (by positivity : 0 < p)).comp
    (dpSeq_tendsto_atTop hγ_lt hγ_ne)).const_mul_atTop h1γ
  obtain ⟨K, _, hK⟩ := abs_one_sub_rpow_sub_quad_le p
  let K₁ : ℝ := K * (1 - γ) ^ 3; have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  let M₀ : ℝ := max (2 * (1 - γ)) (max (4 * |γ| + 4) (4 * K₁ + 4))
  obtain ⟨N₀', hN₀'⟩ := eventually_atTop.mp (hs_top.eventually (eventually_ge_atTop M₀))
  let N₀ : ℕ := max N₀' 2
  have hM₀_ge : 4 ≤ M₀ := le_max_of_le_right (le_max_of_le_left (by linarith [abs_nonneg γ]))
  have hs_ge : ∀ k ≥ N₀, M₀ ≤ s k := fun k hk ↦ hN₀' k ((le_max_left _ _).trans hk)
  have hrec_err : ∀ k ≥ N₀,
      |(s k - s (k - 1)) - (1 - γ / (2 * s k))| ≤ K₁ / s k ^ 2 := fun k hk ↦ by
    have hsk_pos : 0 < s k := lt_of_lt_of_le (by linarith) (hs_ge k hk); let u := (1 - γ) / s k
    have hq := hK u (by
      rw [abs_of_pos (div_pos h1γ hsk_pos), div_le_iff₀ hsk_pos]
      linarith [le_max_left (2 * (1 - γ)) (max (4 * |γ| + 4) (4 * K₁ + 4)), hs_ge k hk])
    rw [show p * u = 1 / s k by dsimp [p, u]; field_simp [h1γ.ne', hsk_pos.ne'],
      show p * (p - 1) / 2 * u ^ 2 = γ / (2 * s k ^ 2) by
        dsimp [p, u]; field_simp [h1γ.ne', hsk_pos.ne']; ring] at hq
    rw [show (s k - s (k - 1)) - (1 - γ / (2 * s k)) =
        -(s k * ((1 - u) ^ p - (1 - 1 / s k + γ / (2 * s k ^ 2)))) by
        have hrec := dpAuxSeq_rec hγ_lt hγ_ne ((le_max_right _ _).trans hk)
        change s (k - 1) = s k * (1 - u) ^ p at hrec
        rw [hrec]; dsimp [u]; field_simp [hsk_pos.ne']; ring,
      abs_neg, abs_mul, abs_of_pos hsk_pos]
    exact (mul_le_mul_of_nonneg_left hq hsk_pos.le).trans_eq
      (by rw [abs_of_pos (div_pos h1γ hsk_pos)]; dsimp [K₁, u]; field_simp [hsk_pos.ne'])
  have hstep_lo : ∀ k ≥ N₀, 1 / 2 ≤ s k - s (k - 1) := fun k hk ↦ by
    have hsk_M := hs_ge k hk; have hsk_pos : 0 < s k := lt_of_lt_of_le (by linarith) hsk_M
    have h1 : |γ / (2 * s k)| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s k), div_le_iff₀ (by positivity)]
      linarith [(le_max_left (4 * |γ| + 4) (4 * K₁ + 4)).trans ((le_max_right _ _).trans hsk_M)]
    have h2 : K₁ / s k ^ 2 ≤ 1 / 4 := (div_le_div_of_nonneg_left hK₁ hsk_pos
      (by nlinarith : s k ≤ s k ^ 2)).trans ((div_le_iff₀ hsk_pos).mpr (by
        linarith [(le_max_right (4 * |γ| + 4) (4 * K₁ + 4)).trans
          ((le_max_right _ _).trans hsk_M)]))
    linarith [(abs_le.mp (hrec_err k hk)).1, (abs_le.mp h1).2]
  have hs_lin_add : ∀ n : ℕ, (n : ℝ) / 2 ≤ s (N₀ + n) := fun n ↦ by
    induction n with
    | zero => simpa using (dpAuxSeq_pos hγ_lt hγ_ne (by omega : 1 ≤ N₀)).le
    | succ n ih =>
      have h := hstep_lo (N₀ + n + 1) (by omega); rw [Nat.add_sub_cancel] at h
      rw [← add_assoc]; push_cast; linarith
  let N₂ : ℕ := max (2 * N₀) 4; have hs_lin : ∀ k ≥ N₂, (k : ℝ) / 4 ≤ s k := fun k hk ↦ by
    have h1 := hs_lin_add (k - N₀); rw [show N₀ + (k - N₀) = k by omega] at h1
    linarith [show (k : ℝ) ≤ 2 * ((k - N₀ : ℕ) : ℝ) by
      exact_mod_cast (by omega : k ≤ 2 * (k - N₀))]
  let C₂ : ℝ := 2 * |γ| + 16 * K₁; have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hinc_bd : ∀ j ≥ N₂ + 1, |(s j - s (j - 1)) - 1| ≤ C₂ / (j : ℝ) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have h2 : |γ / (2 * s j)| ≤ 2 * |γ| / (j : ℝ) := by
      rw [abs_div, abs_of_pos (by linarith [hs_lin j (by omega)] : 0 < 2 * s j)]
      exact (div_le_div_of_nonneg_left (abs_nonneg γ) (by positivity)
        (by linarith [hs_lin j (by omega)] : 2 * ((j : ℝ) / 4) ≤ 2 * s j)).trans_eq (by ring)
    have h3 : K₁ / s j ^ 2 ≤ 16 * K₁ / (j : ℝ) := ((div_le_div_of_nonneg_left hK₁ (by positivity)
        (pow_le_pow_left₀ (by positivity) (hs_lin j (by omega)) 2)).trans_eq
        (by ring : K₁ / ((j : ℝ) / 4) ^ 2 = 16 * K₁ / (j : ℝ) ^ 2)).trans
        (div_le_div_of_nonneg_left (by positivity) hj_pos
          (by nlinarith [(Nat.one_le_cast.mpr (by omega : 1 ≤ j) : (1 : ℝ) ≤ j)]))
    have htri := abs_add_le ((s j - s (j - 1)) - (1 - γ / (2 * s j))) (-(γ / (2 * s j)))
    rw [abs_neg, show (s j - s (j - 1)) - (1 - γ / (2 * s j)) + -(γ / (2 * s j)) =
      (s j - s (j - 1)) - 1 by ring] at htri
    linarith [hrec_err j (by omega), show C₂ / (j : ℝ) = 16 * K₁ / j + 2 * |γ| / j by
      dsimp [C₂]; ring]
  have hsum_diff : ∀ m : ℕ, |(s (N₂ + m) - (N₂ + m : ℕ)) - (s N₂ - N₂)| ≤
      C₂ * ∑ r ∈ Finset.Icc 1 (N₂ + m), (1 : ℝ) / (r : ℝ) := fun m ↦ by
    induction m with
    | zero => simpa only [Nat.add_zero, sub_self, abs_zero] using
        mul_nonneg hC₂ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    | succ m ih =>
      have hstep := hinc_bd (N₂ + m + 1) (by omega); rw [Nat.add_sub_cancel] at hstep
      rw [show N₂ + (m + 1) = N₂ + m + 1 by omega, Finset.sum_Icc_succ_top (Nat.succ_pos _),
        mul_add, show (s (N₂ + m + 1) - ((N₂ + m + 1 : ℕ) : ℝ)) - (s N₂ - N₂) =
          ((s (N₂ + m) - ((N₂ + m : ℕ) : ℝ)) - (s N₂ - N₂)) +
            ((s (N₂ + m + 1) - s (N₂ + m)) - 1) by push_cast; ring]
      exact (abs_add_le _ _).trans (add_le_add ih (by simpa only [mul_one_div] using hstep))
  let C₃ : ℝ := |s N₂ - N₂| + C₂
  have hs_sub_bd : ∀ k ≥ N₂, |s k - k| ≤ C₃ * (1 + Real.log k) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1log : 1 ≤ 1 + Real.log ((N₂ + m : ℕ) : ℝ) :=
      le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
    have htri := abs_add_le ((s (N₂ + m) - ((N₂ + m : ℕ) : ℝ)) - (s N₂ - N₂)) (s N₂ - N₂)
    rw [sub_add_cancel] at htri; dsimp [C₃]
    nlinarith [hsum_diff m, (harmonic_sub_log_bounds (by omega : 1 ≤ N₂ + m)).2, hC₂,
      le_mul_of_one_le_right (abs_nonneg (s N₂ - N₂)) h1log]
  let t : ℕ → ℝ := fun k ↦ s k - (k : ℝ) + (γ / 2) * Real.log k
  let C₄ : ℝ := 16 * K₁ + 2 * |γ| * C₃ + |γ|
  have ht_diff : ∀ k ≥ N₂,
      |t (k + 1) - t k| ≤ C₄ * ((1 + Real.log (k + 1 : ℕ)) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    fun k hk ↦ by
    let m : ℝ := (k + 1 : ℕ); change |t (k + 1) - t k| ≤ C₄ * ((1 + Real.log m) / m ^ 2)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hm_ge4 : (4 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 4 ≤ k + 1)
    have hm_pos : 0 < m := by positivity
    have h1log : 1 ≤ 1 + Real.log m := by linarith [Real.log_nonneg (by linarith : 1 ≤ m)]
    have hsm : m / 4 ≤ s (k + 1) := hs_lin (k + 1) (by omega)
    have hsm_pos : 0 < s (k + 1) := by linarith
    have hb1 : |(s (k + 1) - s k) - (1 - γ / (2 * s (k + 1)))| ≤ 16 * K₁ / m ^ 2 := by
      have h1 := hrec_err (k + 1) (by omega); rw [Nat.add_sub_cancel] at h1
      exact (h1.trans (div_le_div_of_nonneg_left hK₁ (by positivity)
        (pow_le_pow_left₀ (by positivity) hsm 2))).trans_eq (by ring)
    have hb2 : |(γ / 2) * ((s (k + 1) - m) / (m * s (k + 1)))| ≤
        2 * |γ| * C₃ * ((1 + Real.log m) / m ^ 2) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (mul_pos hm_pos hsm_pos)]
      exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (hs_sub_bd (k + 1) (by omega))
        (by positivity) (by nlinarith : m ^ 2 / 4 ≤ m * s (k + 1))) (by positivity)).trans_eq
        (by ring)
    have hb3 : |(γ / 2) * (Real.log m - Real.log k - 1 / m)| ≤ |γ| / m ^ 2 := by
      have hm_abs : |-1 / m| ≤ 1 / 2 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos hm_pos, div_le_iff₀ hm_pos]; linarith
      rw [show Real.log m - Real.log k - 1 / m = -(Real.log (1 + (-1 / m)) - (-1 / m)) by
          rw [show 1 + (-1 / m) = (k : ℝ) / m by
            dsimp [m]; push_cast; field_simp [hm_pos.ne']; ring,
            Real.log_div hk_pos.ne' hm_pos.ne']; ring,
        abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg]
      exact (mul_le_mul_of_nonneg_left ((abs_log_one_add_sub_self_le hm_abs).trans_eq
        (by ring : 2 * (-1 / m) ^ 2 = 2 / m ^ 2)) (by positivity : 0 ≤ |γ| / 2)).trans_eq
        (by ring : |γ| / 2 * (2 / m ^ 2) = |γ| / m ^ 2)
    have hb13 : (16 * K₁ + |γ|) / m ^ 2 ≤ (16 * K₁ + |γ|) * ((1 + Real.log m) / m ^ 2) :=
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1log)
        (sq_nonneg _)).trans_eq (mul_div_assoc _ _ _)
    rw [show t (k + 1) - t k = ((s (k + 1) - s k) - (1 - γ / (2 * s (k + 1)))) +
        (γ / 2) * ((s (k + 1) - m) / (m * s (k + 1))) +
        (γ / 2) * (Real.log m - Real.log k - 1 / m) by
        dsimp [t, m]; push_cast; field_simp [hm_pos.ne', hsm_pos.ne']; ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hb1 hb2)) hb3)).trans ?_
    rw [show C₄ * ((1 + Real.log m) / m ^ 2) = (16 * K₁ + |γ|) * ((1 + Real.log m) / m ^ 2) +
      2 * |γ| * C₃ * ((1 + Real.log m) / m ^ 2) by dsimp [C₄]; ring]
    linarith [add_div (16 * K₁) |γ| (m ^ 2)]
  let d : ℕ → ℝ := fun k ↦ if k = 0 then t 0 else t k - t (k - 1); have hd_sum : Summable d := by
    refine Summable.of_norm_bounded_eventually_nat (summable_one_add_log_div_sq.mul_left C₄)
      (eventually_atTop.mpr ⟨N₂ + 1, fun k hk ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa only [d, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      Real.norm_eq_abs] using ht_diff m (by omega)
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), d i = t n := fun n ↦ by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [d, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
  exact ⟨∑' i, d i, ((tendsto_add_atTop_iff_nat 1).mpr hd_sum.hasSum.tendsto_sum_nat).congr hsum⟩

/-- Convergence of `s_k - k + (γ / 2) log k` to `d^{DP}_γ` (`lem:dp-sk-constant`). -/
theorem exists_dp_third_order_const {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : ∃ dDP : ℝ, Tendsto
    (fun k : ℕ ↦ (1 - γ) * dpSeq γ k ^ (1 / (1 - γ)) - (k : ℝ) + (γ / 2) * Real.log k)
    atTop (𝓝 dDP) := dpAuxSeq_tendsto_const_general hγ.2 hγ.1.ne'

private lemma dpAuxSeq_sub_id_rpow_bound {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ k : ℕ, 1 ≤ k → |dpAuxSeq γ k - ((k : ℝ) - (γ / 2) * Real.log k)| ≤ C₀) ∧
      (∀ k : ℕ, 1 ≤ k → |(dpAuxSeq γ k - (k : ℝ)) / k| ≤ C₁ * (k : ℝ) ^ (-2 / 3 : ℝ)) := by
  obtain ⟨dDP, hlim⟩ := dpAuxSeq_tendsto_const_general hγ_lt hγ_ne
  let t : ℕ → ℝ := fun k ↦ dpAuxSeq γ k - (k : ℝ) + (γ / 2) * Real.log k
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds dDP zero_lt_one))
  let C₀ : ℝ := max (|dDP| + 1) (∑ j ∈ Finset.range N, |t j|)
  have hC₀_nn : 0 ≤ C₀ := le_max_of_le_left (by positivity)
  have ht_bd : ∀ k : ℕ, |t k| ≤ C₀ := fun k ↦ by
    rcases le_or_gt N k with hkN | hkN
    · have hk_bd : |t k - dDP| ≤ 1 := by
        simpa only [Metric.mem_ball, Real.dist_eq] using (hN k hkN).le
      have htri := abs_add_le (t k - dDP) dDP; rw [sub_add_cancel] at htri
      linarith [le_max_left (|dDP| + 1) (∑ j ∈ Finset.range N, |t j|)]
    · exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j))
        (Finset.mem_range.mpr hkN)).trans (le_max_right _ _)
  refine ⟨C₀, 3 * |γ / 2| + C₀, hC₀_nn, by positivity, fun k _ ↦ ?_, fun k hk ↦ ?_⟩
  · simpa only [show dpAuxSeq γ k - ((k : ℝ) - (γ / 2) * Real.log k) = t k by dsimp [t]; ring]
      using ht_bd k
  · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk_pos : (0 : ℝ) < k := by positivity
    have hlog := (Real.log_le_rpow_div hk_pos.le (by norm_num : (0 : ℝ) < 1 / 3)).trans_eq
      (by ring : (k : ℝ) ^ (1 / 3 : ℝ) / (1 / 3) = 3 * (k : ℝ) ^ (1 / 3 : ℝ))
    have hC₀_mul : C₀ ≤ C₀ * (k : ℝ) ^ (1 / 3 : ℝ) :=
      le_mul_of_one_le_right hC₀_nn (Real.one_le_rpow hk1 (by norm_num))
    have h2 : |(γ / 2) * Real.log k| ≤ 3 * |γ / 2| * (k : ℝ) ^ (1 / 3 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hk1)]
      exact (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)).trans_eq (by ring)
    have hsub : |dpAuxSeq γ k - (k : ℝ)| ≤ (3 * |γ / 2| + C₀) * (k : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show dpAuxSeq γ k - (k : ℝ) = t k - (γ / 2) * Real.log k by dsimp [t]; ring]
      exact ((abs_sub _ _).trans (add_le_add (ht_bd k) h2)).trans (by linarith)
    rw [abs_div, abs_of_pos hk_pos]
    refine (div_le_div_of_nonneg_right hsub hk_pos.le).trans_eq ?_
    rw [mul_div_assoc, show (k : ℝ) ^ (1 / 3 : ℝ) / (k : ℝ) =
        (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, div_eq_mul_inv],
      ← Real.rpow_add hk_pos]; norm_num

/-- Large-`k` asymptotic expansion `s_k = k - (γ / 2) log k + O(1)` (`lem:sk-asymp`). -/
theorem dpAuxSeq_expansion {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    |dpAuxSeq γ k - ((k : ℝ) - (γ / 2) * Real.log k)| ≤ C := by
  obtain ⟨C₀, _, _, _, hbd, _⟩ := dpAuxSeq_sub_id_rpow_bound hγ.2 hγ.1.ne'; exact ⟨C₀, hbd⟩

private lemma dpAuxSeq_diff_le_one {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    dpAuxSeq γ k - dpAuxSeq γ (k - 1) ≤ 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hp : 1 ≤ 1 / (1 - γ) := (one_le_div h1γ).mpr (by linarith [hγ.1])
  have hsk_pos : 0 < dpAuxSeq γ k := dpAuxSeq_pos hγ.2 hγ.1.ne' (by omega)
  have h1_lt : dpAuxSeq γ 1 < dpAuxSeq γ k :=
    dpAuxSeq_strictMono hγ.2 hγ.1.ne' (by omega : 1 < k)
  rw [dpAuxSeq_one] at h1_lt
  have hu0 : 0 ≤ (1 - γ) / dpAuxSeq γ k := (div_pos h1γ hsk_pos).le
  have hu1 : (1 - γ) / dpAuxSeq γ k < 1 := (div_lt_one hsk_pos).mpr h1_lt
  have hbern := one_sub_mul_le_one_sub_rpow hp hu0 hu1
  have hmul := mul_le_mul_of_nonneg_left hbern hsk_pos.le
  rw [← dpAuxSeq_rec hγ.2 hγ.1.ne' hk, show dpAuxSeq γ k * (1 - 1 / (1 - γ) *
      ((1 - γ) / dpAuxSeq γ k)) = dpAuxSeq γ k - 1 by
      field_simp [h1γ.ne', hsk_pos.ne']] at hmul
  linarith

private lemma dpAuxSeq_le_natCast {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    dpAuxSeq γ k ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Nat.zero_add, dpAuxSeq_one, Nat.cast_one]; linarith [hγ.1]
    · have hd := dpAuxSeq_diff_le_one hγ (by omega : 2 ≤ k + 1)
      rw [Nat.add_sub_cancel] at hd
      push_cast; linarith

private lemma dpAuxSeq_prev_le_mul_exp {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ}
    (hk : 2 ≤ k) :
    dpAuxSeq γ (k - 1) ≤ dpAuxSeq γ k * Real.exp (-1 / dpAuxSeq γ k) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hsk_pos : 0 < dpAuxSeq γ k := dpAuxSeq_pos hγ.2 hγ.1.ne' (by omega)
  have h1_lt : dpAuxSeq γ 1 < dpAuxSeq γ k :=
    dpAuxSeq_strictMono hγ.2 hγ.1.ne' (by omega : 1 < k)
  rw [dpAuxSeq_one] at h1_lt
  let u : ℝ := (1 - γ) / dpAuxSeq γ k
  have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one hsk_pos).mpr h1_lt.le)
  have hexp_base : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_rpow : (1 - u) ^ (1 / (1 - γ)) ≤ Real.exp (-u) ^ (1 / (1 - γ)) :=
    Real.rpow_le_rpow h1u_nn hexp_base (one_div_pos.mpr h1γ).le
  have hexp_eq : Real.exp (-u) ^ (1 / (1 - γ)) = Real.exp (-1 / dpAuxSeq γ k) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; dsimp [u]; field_simp [h1γ.ne', hsk_pos.ne']
  rw [hexp_eq] at hexp_rpow
  rw [dpAuxSeq_rec hγ.2 hγ.1.ne' hk]
  exact mul_le_mul_of_nonneg_left hexp_rpow hsk_pos.le

private lemma dpAuxSeq_entry_index {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ j₀ : ℕ, 2 ≤ j₀ ∧ 8 ≤ dpAuxSeq γ j₀ ∧ dpAuxSeq γ j₀ ≤ 9 ∧
      (j₀ : ℝ) ≤ 2 + 8 * Real.log (8 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  let s := dpAuxSeq γ
  have hs_top : Tendsto s atTop atTop := ((tendsto_rpow_atTop (one_div_pos.mpr h1γ)).comp
    (dpSeq_tendsto_atTop hγ.2 hγ.1.ne')).const_mul_atTop h1γ
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((hs_top.eventually (eventually_ge_atTop (8 : ℝ))).and (eventually_ge_atTop (1 : ℕ)))
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 8 ≤ s k := ⟨K, (hK K le_rfl).2, (hK K le_rfl).1⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀ : 1 ≤ j₀ ∧ 8 ≤ s j₀ := Nat.find_spec hex
  have hj₀_ge2 : 2 ≤ j₀ := by
    by_contra! hj₀_lt
    have hj1 : j₀ = 1 := by omega
    have h8 := hj₀.2
    rw [hj1, show s 1 = 1 - γ from dpAuxSeq_one γ] at h8
    linarith [hγ.1]
  have hj₀_prev_lt : s (j₀ - 1) < 8 := by
    by_contra! hge
    exact Nat.find_min hex (by omega : j₀ - 1 < j₀) ⟨by omega, hge⟩
  have hj₀_le9 : s j₀ ≤ 9 := by
    linarith [dpAuxSeq_diff_le_one hγ hj₀_ge2]
  have hdecay : ∀ m : ℕ, 1 + m ≤ j₀ - 1 → s 1 ≤ s (1 + m) * Real.exp (-(m : ℝ) / 8) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h_le : 1 + m + 1 ≤ j₀ - 1 := by omega
      have hsm1_lt : s (1 + m + 1) < 8 :=
        ((dpAuxSeq_strictMono hγ.2 hγ.1.ne').monotone h_le).trans_lt hj₀_prev_lt
      have hsm1_pos : 0 < s (1 + m + 1) := dpAuxSeq_pos hγ.2 hγ.1.ne' (by omega)
      have hprev := dpAuxSeq_prev_le_mul_exp hγ (by omega : 2 ≤ 1 + m + 1)
      rw [Nat.add_sub_cancel] at hprev
      have hexp_le : Real.exp (-1 / s (1 + m + 1)) ≤ Real.exp (-1 / 8) :=
        Real.exp_le_exp.mpr (by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le hsm1_pos hsm1_lt.le)
      have hstep : s (1 + m) ≤ s (1 + m + 1) * Real.exp (-1 / 8) :=
        hprev.trans (mul_le_mul_of_nonneg_left hexp_le hsm1_pos.le)
      calc s 1 ≤ s (1 + m) * Real.exp (-(m : ℝ) / 8) := ih (by omega)
        _ ≤ (s (1 + m + 1) * Real.exp (-1 / 8)) * Real.exp (-(m : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
        _ = s (1 + (m + 1)) * Real.exp (-((m + 1 : ℕ) : ℝ) / 8) := by
            rw [mul_assoc, ← Real.exp_add, ← add_assoc]
            congr 2; push_cast; ring
  have hm_eq := hdecay (j₀ - 2) (by omega)
  rw [show 1 + (j₀ - 2) = j₀ - 1 by omega, show s 1 = 1 - γ from dpAuxSeq_one γ] at hm_eq
  have hlt_exp : 1 - γ < 8 * Real.exp (-((j₀ - 2 : ℕ) : ℝ) / 8) :=
    hm_eq.trans_lt (mul_lt_mul_of_pos_right hj₀_prev_lt (Real.exp_pos _))
  have hexp_lt : Real.exp (((j₀ - 2 : ℕ) : ℝ) / 8) < 8 / (1 - γ) := by
    rw [neg_div, Real.exp_neg] at hlt_exp
    have he_pos : 0 < Real.exp (((j₀ - 2 : ℕ) : ℝ) / 8) := Real.exp_pos _
    rw [← div_eq_mul_inv, lt_div_iff₀ he_pos] at hlt_exp
    exact (lt_div_iff₀ h1γ).mpr (by linarith)
  have hlog_gt : ((j₀ - 2 : ℕ) : ℝ) / 8 < Real.log (8 / (1 - γ)) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hj₀_cast : (j₀ : ℝ) = ((j₀ - 2 : ℕ) : ℝ) + 2 := by
    have : j₀ = (j₀ - 2) + 2 := by omega
    exact_mod_cast this
  exact ⟨j₀, hj₀_ge2, hj₀.2, hj₀_le9, by linarith⟩

private lemma sum_Icc_inv_sq_tail_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have hsub : ∀ m : ℕ, ∑ j ∈ Finset.Icc (a + 1) (a + m), (1 : ℝ) / (j : ℝ) ^ 2 ≤
      1 / (a : ℝ) - 1 / ((a + m : ℕ) : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show a + (m + 1) = (a + m) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : a + 1 ≤ (a + m) + 1)]
      have hm_pos : (0 : ℝ) < ((a + m : ℕ) : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (((a + m) + 1 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / ((a + m : ℕ) : ℝ) - 1 / (((a + m) + 1 : ℕ) : ℝ) -
          1 / (((a + m) + 1 : ℕ) : ℝ) ^ 2 =
          1 / (((a + m : ℕ) : ℝ) * (((a + m) + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
      have hnn : 0 ≤ 1 / (((a + m : ℕ) : ℝ) * (((a + m) + 1 : ℕ) : ℝ) ^ 2) := by positivity
      linarith
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    exact (hsub m).trans (sub_le_self _ (by positivity))

private lemma dpAuxSeq_uniform_log_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      |dpAuxSeq γ k - (k : ℝ) + (γ / 2) * Real.log k| ≤ D * (1 + Real.log (8 / (1 - γ))) := by
  let L_sum : ℝ := ∑' n : ℕ, (1 + Real.log n) / (n : ℝ) ^ 2
  have hL_nn_term : ∀ n : ℕ, 0 ≤ (1 + Real.log n) / (n : ℝ) ^ 2 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)); positivity
  have hL_nn : 0 ≤ L_sum := tsum_nonneg hL_nn_term
  let C_abs : ℝ := 132 + 8 * L_sum
  let D : ℝ := 32 + C_abs
  refine ⟨D, by dsimp [D, C_abs]; linarith, fun γ hγ k hk ↦ ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  let s := dpAuxSeq γ; let p : ℝ := 1 / (1 - γ)
  have hp_gt1 : 1 < p := (one_lt_div h1γ).mpr (by linarith [hγ.1])
  obtain ⟨j₀, hj₀_ge2, hj₀_ge8, _, hj₀_bd⟩ := dpAuxSeq_entry_index hγ
  have hrec_err : ∀ j : ℕ, j₀ ≤ j →
      |(s j - s (j - 1)) - (1 - γ / (2 * s j))| ≤ 4 / s j ^ 2 := fun j hj ↦ by
    have hsj_ge8 : 8 ≤ s j := hj₀_ge8.trans ((dpAuxSeq_strictMono hγ.2 hγ.1.ne').monotone hj)
    have hsj_pos : 0 < s j := by linarith
    let u : ℝ := (1 - γ) / s j
    have hu0 : 0 ≤ u := (div_pos h1γ hsj_pos).le
    have hu_le : u ≤ 1 / 2 := by
      rw [div_le_iff₀ hsj_pos]; linarith [hγ.1]
    have hq := abs_one_sub_rpow_sub_quad_uniform_le hp_gt1 hu0 hu_le
    have hprod_le : |p * (p - 1) * (p - 2)| * (1 - γ) ^ 3 ≤ 1 := by
      have h13 : (1 - γ) ^ 3 = |(1 - γ) * (1 - γ) * (1 - γ)| := by
        rw [abs_of_pos (by positivity : 0 < (1 - γ) * (1 - γ) * (1 - γ))]; ring
      rw [h13, ← abs_mul, show p * (p - 1) * (p - 2) * ((1 - γ) * (1 - γ) * (1 - γ)) =
          γ * (2 * γ - 1) by dsimp [p]; field_simp [h1γ.ne']; ring,
        abs_mul, abs_of_pos hγ.1]
      have h2g : |2 * γ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
      nlinarith [hγ.1, hγ.2]
    rw [show p * u = 1 / s j by dsimp [p, u]; field_simp [h1γ.ne', hsj_pos.ne'],
      show p * (p - 1) / 2 * u ^ 2 = γ / (2 * s j ^ 2) by
        dsimp [p, u]; field_simp [h1γ.ne', hsj_pos.ne']; ring] at hq
    rw [show (s j - s (j - 1)) - (1 - γ / (2 * s j)) =
        -(s j * ((1 - u) ^ p - (1 - 1 / s j + γ / (2 * s j ^ 2)))) by
        have hrec := dpAuxSeq_rec hγ.2 hγ.1.ne' (hj₀_ge2.trans hj)
        change s (j - 1) = s j * (1 - u) ^ p at hrec
        rw [hrec]; dsimp [u]; field_simp [hsj_pos.ne']; ring,
      abs_neg, abs_mul, abs_of_pos hsj_pos]
    calc s j * |(1 - u) ^ p - (1 - 1 / s j + γ / (2 * s j ^ 2))|
        ≤ s j * (4 * |p * (p - 1) * (p - 2)| * u ^ 3) :=
          mul_le_mul_of_nonneg_left hq hsj_pos.le
      _ = 4 * (|p * (p - 1) * (p - 2)| * (1 - γ) ^ 3) / s j ^ 2 := by
          dsimp [u]; field_simp [hsj_pos.ne']
      _ ≤ 4 * 1 / s j ^ 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_le zero_le_four) (sq_nonneg _)
      _ = 4 / s j ^ 2 := by ring
  have hstep_lo : ∀ j : ℕ, j₀ + 1 ≤ j → 1 / 2 ≤ s j - s (j - 1) := fun j hj ↦ by
    have hsj_ge8 : 8 ≤ s j :=
      hj₀_ge8.trans ((dpAuxSeq_strictMono hγ.2 hγ.1.ne').monotone (by omega : j₀ ≤ j))
    have h1 : |γ / (2 * s j)| ≤ 1 / 16 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * s j), abs_of_pos hγ.1,
        div_le_iff₀ (by linarith)]
      nlinarith [hγ.1, hγ.2]
    have h2 : 4 / s j ^ 2 ≤ 1 / 16 := (div_le_div_of_nonneg_left zero_le_four (by positivity)
      (by nlinarith : (64 : ℝ) ≤ s j ^ 2)).trans_eq (by norm_num)
    linarith [(abs_le.mp (hrec_err j (by omega))).1, (abs_le.mp h1).2]
  have hs_lin_add : ∀ m : ℕ, 8 + (m : ℝ) / 2 ≤ s (j₀ + m) := fun m ↦ by
    induction m with
    | zero => simpa using hj₀_ge8
    | succ m ih =>
      have hs := hstep_lo (j₀ + m + 1) (by omega); rw [Nat.add_sub_cancel] at hs
      rw [← add_assoc]; push_cast; linarith
  have hs_lin : ∀ j : ℕ, 2 * j₀ ≤ j → (j : ℝ) / 4 ≤ s j := fun j hj ↦ by
    have h1 := hs_lin_add (j - j₀); rw [show j₀ + (j - j₀) = j by omega] at h1
    have hcast : (j : ℝ) ≤ 2 * ((j - j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (j - j₀))
    linarith
  have hdiff_s : ∀ j : ℕ, 2 * j₀ + 1 ≤ j →
      |s j - s (j - 1) - 1| ≤ 4 / (j : ℝ) := fun j hj ↦ by
    have hsj_ge8 : 8 ≤ s j :=
      hj₀_ge8.trans ((dpAuxSeq_strictMono hγ.2 hγ.1.ne').monotone (by omega : j₀ ≤ j))
    have hsj_lin : (j : ℝ) / 4 ≤ s j := hs_lin j (by omega)
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have h1 : |γ / (2 * s j)| ≤ 1 / (2 * s j) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * s j), abs_of_pos hγ.1]
      exact div_le_div_of_nonneg_right hγ.2.le (by positivity)
    have h2 : 4 / s j ^ 2 ≤ 1 / (2 * s j) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith : 0 < 2 * s j)]
      nlinarith
    have htri := abs_add_le ((s j - s (j - 1)) - (1 - γ / (2 * s j))) (-(γ / (2 * s j)))
    rw [abs_neg, show (s j - s (j - 1)) - (1 - γ / (2 * s j)) + -(γ / (2 * s j)) =
      s j - s (j - 1) - 1 by ring] at htri
    calc |s j - s (j - 1) - 1| ≤ 4 / s j ^ 2 + |γ / (2 * s j)| := by
          linarith [hrec_err j (by omega)]
      _ ≤ 1 / (2 * s j) + 1 / (2 * s j) := add_le_add h2 h1
      _ = 1 / s j := by ring
      _ ≤ 1 / ((j : ℝ) / 4) := one_div_le_one_div_of_le (by positivity) hsj_lin
      _ = 4 / (j : ℝ) := by ring
  have hs_sub_bd : ∀ j : ℕ, 2 * j₀ ≤ j →
      |s j - (j : ℝ)| ≤ 2 * (j₀ : ℝ) + 4 + 4 * Real.log j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hsum : ∀ m : ℕ, |(s (2 * j₀ + m) - ((2 * j₀ + m : ℕ) : ℝ)) -
        (s (2 * j₀) - (2 * j₀ : ℕ))| ≤
        4 * ∑ r ∈ Finset.Icc 1 (2 * j₀ + m), (1 : ℝ) / (r : ℝ) := fun m ↦ by
      induction m with
      | zero =>
        simp only [Nat.add_zero, sub_self, abs_zero]
        exact mul_nonneg zero_le_four (Finset.sum_nonneg fun _ _ ↦ by positivity)
      | succ m ih =>
        have hstep := hdiff_s (2 * j₀ + m + 1) (by omega); rw [Nat.add_sub_cancel] at hstep
        rw [show 2 * j₀ + (m + 1) = 2 * j₀ + m + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * j₀ + m + 1), mul_add,
          show (s (2 * j₀ + m + 1) - ((2 * j₀ + m + 1 : ℕ) : ℝ)) - (s (2 * j₀) - (2 * j₀ : ℕ)) =
            ((s (2 * j₀ + m) - ((2 * j₀ + m : ℕ) : ℝ)) - (s (2 * j₀) - (2 * j₀ : ℕ))) +
              (s (2 * j₀ + m + 1) - s (2 * j₀ + m) - 1) by push_cast; ring]
        exact (abs_add_le _ _).trans (add_le_add ih (by simpa only [mul_one_div] using hstep))
    have hs2j_pos : 0 < s (2 * j₀) := dpAuxSeq_pos hγ.2 hγ.1.ne' (by omega)
    have hs2j_le : s (2 * j₀) ≤ 2 * (j₀ : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using dpAuxSeq_le_natCast hγ (2 * j₀)
    have hs2j_abs : |s (2 * j₀) - ((2 * j₀ : ℕ) : ℝ)| ≤ 2 * (j₀ : ℝ) := by
      rw [abs_le]; constructor <;> push_cast <;> linarith
    have hh := (harmonic_sub_log_bounds (by omega : 1 ≤ 2 * j₀ + m)).2
    have htri := abs_add_le
      ((s (2 * j₀ + m) - ((2 * j₀ + m : ℕ) : ℝ)) - (s (2 * j₀) - (2 * j₀ : ℕ)))
      (s (2 * j₀) - (2 * j₀ : ℕ))
    rw [sub_add_cancel] at htri
    linarith [hsum m]
  let t : ℕ → ℝ := fun n ↦ s n - (n : ℝ) + (γ / 2) * Real.log n
  have ht_diff : ∀ j : ℕ, 2 * j₀ ≤ j →
      |t (j + 1) - t j| ≤ 65 / ((j + 1 : ℕ) : ℝ) ^ 2 +
        4 * (j₀ : ℝ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) +
        8 * ((1 + Real.log ((j + 1 : ℕ) : ℝ)) / ((j + 1 : ℕ) : ℝ) ^ 2) := fun j hj ↦ by
    let m : ℝ := (j + 1 : ℕ)
    change |t (j + 1) - t j| ≤ 65 / m ^ 2 + 4 * (j₀ : ℝ) * (1 / m ^ 2) +
      8 * ((1 + Real.log m) / m ^ 2)
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hm_ge5 : (5 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 5 ≤ j + 1)
    have hm_pos : 0 < m := by positivity
    have hsm : m / 4 ≤ s (j + 1) := hs_lin (j + 1) (by omega)
    have hsm_pos : 0 < s (j + 1) := by linarith
    have hb1 : |(s (j + 1) - s j) - (1 - γ / (2 * s (j + 1)))| ≤ 64 / m ^ 2 := by
      have h1 := hrec_err (j + 1) (by omega); rw [Nat.add_sub_cancel] at h1
      exact (h1.trans (div_le_div_of_nonneg_left zero_le_four (by positivity)
        (pow_le_pow_left₀ (by positivity) hsm 2))).trans_eq (by ring)
    have hb2 : |(γ / 2) * ((s (j + 1) - m) / (m * s (j + 1)))| ≤
        4 * (j₀ : ℝ) * (1 / m ^ 2) + 8 * ((1 + Real.log m) / m ^ 2) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (mul_pos hm_pos hsm_pos), abs_of_pos hγ.1]
      have hsub := hs_sub_bd (j + 1) (by omega)
      change |s (j + 1) - m| ≤ 2 * (j₀ : ℝ) + 4 + 4 * Real.log m at hsub
      have hden : m ^ 2 / 4 ≤ m * s (j + 1) := by nlinarith
      calc (γ / 2) * (|s (j + 1) - m| / (m * s (j + 1)))
          ≤ (1 / 2) * ((2 * (j₀ : ℝ) + 4 + 4 * Real.log m) / (m ^ 2 / 4)) :=
            mul_le_mul (by linarith [hγ.2]) (div_le_div₀ (by positivity) hsub (by positivity) hden)
              (by positivity) (by norm_num)
        _ = 4 * (j₀ : ℝ) * (1 / m ^ 2) + 8 * ((1 + Real.log m) / m ^ 2) := by ring
    have hb3 : |(γ / 2) * (Real.log m - Real.log j - 1 / m)| ≤ 1 / m ^ 2 := by
      have hm_abs : |-1 / m| ≤ 1 / 2 := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos hm_pos, div_le_iff₀ hm_pos]; linarith
      rw [show Real.log m - Real.log j - 1 / m = -(Real.log (1 + (-1 / m)) - (-1 / m)) by
          rw [show 1 + (-1 / m) = (j : ℝ) / m by
            dsimp [m]; push_cast; field_simp [hm_pos.ne']; ring,
            Real.log_div hj_pos.ne' hm_pos.ne']; ring,
        abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg, abs_of_pos hγ.1]
      calc (γ / 2) * |Real.log (1 + -1 / m) - -1 / m|
          ≤ (1 / 2) * (2 * (-1 / m) ^ 2) :=
            mul_le_mul (by linarith [hγ.2]) (abs_log_one_add_sub_self_le hm_abs) (abs_nonneg _)
              (by norm_num)
        _ = 1 / m ^ 2 := by ring
    rw [show t (j + 1) - t j = ((s (j + 1) - s j) - (1 - γ / (2 * s (j + 1)))) +
        (γ / 2) * ((s (j + 1) - m) / (m * s (j + 1))) +
        (γ / 2) * (Real.log m - Real.log j - 1 / m) by
        dsimp [t, m]; push_cast; field_simp [hm_pos.ne', hsm_pos.ne']; ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    linarith [hb1, hb2, hb3, show 64 / m ^ 2 + 1 / m ^ 2 = 65 / m ^ 2 by ring]
  have ht_le_3j₀ : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * j₀ → |t n| ≤ 3 * (j₀ : ℝ) := fun n hn1 hn2 ↦ by
    have hsn_pos : 0 < s n := dpAuxSeq_pos hγ.2 hγ.1.ne' hn1
    have hsn_le : s n ≤ (n : ℝ) := dpAuxSeq_le_natCast hγ n
    have hsub_abs : |s n - (n : ℝ)| ≤ 2 * (j₀ : ℝ) := by
      have hn_le : (n : ℝ) ≤ 2 * (j₀ : ℝ) := by exact_mod_cast hn2
      rw [abs_le]; constructor <;> linarith
    have hlog_bd : |(γ / 2) * Real.log n| ≤ (j₀ : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
      have hlog_le : Real.log n ≤ 2 * (j₀ : ℝ) := by
        have hn_le : (n : ℝ) ≤ 2 * (j₀ : ℝ) := by exact_mod_cast hn2
        exact (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      rw [abs_mul, abs_of_pos (by linarith [hγ.1] : 0 < γ / 2), abs_of_nonneg hlog_nn]
      nlinarith [hγ.1, hγ.2]
    have htri := abs_add_le (s n - (n : ℝ)) ((γ / 2) * Real.log n)
    dsimp [t]; linarith
  have ht_all : |t k| ≤ 4 * (j₀ : ℝ) + C_abs := by
    rcases le_or_gt k (2 * j₀) with hle | hgt
    · exact (ht_le_3j₀ k hk hle).trans (by linarith [Nat.cast_nonneg (α := ℝ) j₀])
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
      have hsum_bd : ∀ m : ℕ, |t (2 * j₀ + m) - t (2 * j₀)| ≤
          ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m),
            (65 / (r : ℝ) ^ 2 + 4 * (j₀ : ℝ) * (1 / (r : ℝ) ^ 2) +
              8 * ((1 + Real.log r) / (r : ℝ) ^ 2)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show 2 * j₀ + (m + 1) = 2 * j₀ + m + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : 2 * j₀ + 1 ≤ 2 * j₀ + m + 1),
            show t (2 * j₀ + m + 1) - t (2 * j₀) =
              (t (2 * j₀ + m) - t (2 * j₀)) + (t (2 * j₀ + m + 1) - t (2 * j₀ + m)) by ring]
          exact (abs_add_le _ _).trans (add_le_add ih (ht_diff (2 * j₀ + m) (by omega)))
      have hsub_sum : ∀ (g : ℕ → ℝ), (∀ r : ℕ, 0 ≤ g r) →
          ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m), g r ≤
            ∑ r ∈ Finset.Icc 1 (2 * j₀ + m), g r := fun g hg ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
          fun r _ _ ↦ hg r
      have hs1 : ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m), (65 : ℝ) / (r : ℝ) ^ 2 ≤ 130 := by
        calc ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m), (65 : ℝ) / (r : ℝ) ^ 2
            ≤ ∑ r ∈ Finset.Icc 1 (2 * j₀ + m), (65 : ℝ) / (r : ℝ) ^ 2 :=
              hsub_sum _ (fun _ ↦ by positivity)
          _ = 65 * ∑ r ∈ Finset.Icc 1 (2 * j₀ + m), (1 : ℝ) / (r : ℝ) ^ 2 := by
              simp only [Finset.mul_sum, mul_one_div]
          _ ≤ 65 * 2 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two _) (by norm_num)
          _ = 130 := by norm_num
      have hs2 : ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m),
          4 * (j₀ : ℝ) * (1 / (r : ℝ) ^ 2) ≤ 2 := by
        rw [← Finset.mul_sum]
        have htail := sum_Icc_inv_sq_tail_le (b := 2 * j₀ + m) (by omega : 1 ≤ 2 * j₀)
        have hj₀_pos : (0 : ℝ) < j₀ := by positivity
        calc 4 * (j₀ : ℝ) * ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m), (1 : ℝ) / (r : ℝ) ^ 2
            ≤ 4 * (j₀ : ℝ) * (1 / ((2 * j₀ : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
          _ = 2 := by push_cast; field_simp [hj₀_pos.ne']; ring
      have hs3 : ∑ r ∈ Finset.Icc (2 * j₀ + 1) (2 * j₀ + m),
          8 * ((1 + Real.log r) / (r : ℝ) ^ 2) ≤ 8 * L_sum := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (summable_one_add_log_div_sq.sum_le_tsum _ (fun r _ ↦ hL_nn_term r)) (by norm_num)
      have hsum_bd_m := hsum_bd m
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bd_m
      have htri := abs_add_le (t (2 * j₀ + m) - t (2 * j₀)) (t (2 * j₀))
      rw [sub_add_cancel] at htri
      have hbase := ht_le_3j₀ (2 * j₀) (by omega) le_rfl
      dsimp [C_abs]; linarith
  have hL_nn' : 0 ≤ Real.log (8 / (1 - γ)) :=
    Real.log_nonneg ((one_le_div h1γ).mpr (by linarith [hγ.1]))
  have h1 : 4 * (j₀ : ℝ) + C_abs ≤ (8 + C_abs) + 32 * Real.log (8 / (1 - γ)) := by linarith
  have h2 : (8 + C_abs) + 32 * Real.log (8 / (1 - γ)) ≤ D * (1 + Real.log (8 / (1 - γ))) := by
    dsimp [D]; nlinarith
  exact ht_all.trans (h1.trans h2)

/-- Uniform large-`k` expansion of `A_k = ((1 - γ)^{1 - γ} v_k) / k^{1 - γ}` (`lem:Ak-exp`). -/
theorem dpRatio_expansion_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      |((1 - γ) ^ (1 - γ) * dpSeq γ k) / (k : ℝ) ^ (1 - γ) -
          (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ C / k := by
  obtain ⟨D, hD1, ht_bd⟩ := dpAuxSeq_uniform_log_bound
  refine ⟨5280 * D ^ 2 + 32, by positivity, fun γ hγ k hk ↦ ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  let η : ℝ := 1 - γ
  let Q : ℝ := D * (1 + Real.log (8 / η))
  let t : ℝ := dpAuxSeq γ k - (k : ℝ) + (γ / 2) * Real.log k
  let A : ℝ := ((1 - γ) ^ (1 - γ) * dpSeq γ k) / (k : ℝ) ^ (1 - γ)
  let L : ℝ := 1 - γ * (1 - γ) / 2 * (Real.log k / k)
  let x : ℝ := (dpAuxSeq γ k - (k : ℝ)) / k
  have hL8_pos : 0 < Real.log (8 / η) :=
    Real.log_pos ((one_lt_div h1γ).mpr (by linarith [hγ.1]))
  have hQ_geD : D ≤ Q := le_mul_of_one_le_right (by positivity) (by linarith)
  have hQ_ge1 : 1 ≤ Q := hD1.trans hQ_geD
  have hη_log2 : η * Real.log (8 / η) ^ 2 ≤ 32 := by
    let y : ℝ := (8 / η) ^ (1 / 2 : ℝ)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos (by positivity) _
    have hy2 : y ^ 2 = 8 / η := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hlog_eq : Real.log (8 / η) = 2 * Real.log y := by
      rw [← hy2, Real.log_pow]; norm_num
    have hlog_le : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    have hsq : Real.log (8 / η) ^ 2 ≤ 4 * y ^ 2 := by
      rw [hlog_eq]
      nlinarith [hlog_eq ▸ hL8_pos]
    rw [hy2] at hsq
    calc η * Real.log (8 / η) ^ 2 ≤ η * (4 * (8 / η)) := mul_le_mul_of_nonneg_left hsq h1γ.le
      _ = 32 := by dsimp [η]; field_simp [h1γ.ne']; norm_num
  have hηQ2 : η * Q ^ 2 ≤ 66 * D ^ 2 := by
    have hsq : (1 + Real.log (8 / η)) ^ 2 ≤ 2 + 2 * Real.log (8 / η) ^ 2 := by
      nlinarith [sq_nonneg (1 - Real.log (8 / η))]
    calc η * Q ^ 2 = η * D ^ 2 * (1 + Real.log (8 / η)) ^ 2 := by dsimp [Q]; ring
      _ ≤ η * D ^ 2 * (2 + 2 * Real.log (8 / η) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * D ^ 2 * (η + η * Real.log (8 / η) ^ 2) := by ring
      _ ≤ 2 * D ^ 2 * (1 + 32) := mul_le_mul_of_nonneg_left (by linarith [hγ.1]) (by positivity)
      _ = 66 * D ^ 2 := by ring
  have hηQ : η * Q ≤ 66 * D ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hQ_ge1 (mul_nonneg h1γ.le (by positivity : 0 ≤ Q))]
  have hk_mul : (k : ℝ) * |A - L| ≤ 5280 * D ^ 2 + 32 := by
    rcases le_or_gt (4 * Q + 4) (k : ℝ) with hk_big | hk_small
    · have hlog_lin : Real.log (k : ℝ) ≤ (k : ℝ) / 4 + 1 := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / 4)
        have h4 : Real.log 4 < 2 := by
          have hexp2 : (4 : ℝ) < Real.exp 2 := calc
            (4 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
            _ < (Real.exp 1) ^ 2 :=
                pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) two_ne_zero
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
        rw [Real.log_div hk_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)] at h1
        linarith
      have hx_half : |x| ≤ 1 / 2 := by
        have hsk_sub : |dpAuxSeq γ k - (k : ℝ)| ≤ Q + Real.log k := by
          have htri := abs_add_le t (-(γ / 2) * Real.log k)
          rw [show dpAuxSeq γ k - (k : ℝ) = t + -(γ / 2) * Real.log k by dsimp [t]; ring]
          have hg2 : |-(γ / 2) * Real.log k| ≤ Real.log k := by
            rw [abs_mul, abs_neg, abs_of_pos (by linarith [hγ.1] : 0 < γ / 2),
              abs_of_nonneg (Real.log_nonneg hk1)]
            nlinarith [hγ.2, Real.log_nonneg hk1]
          exact htri.trans (add_le_add (ht_bd γ hγ k hk) hg2)
        rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
        linarith
      have hA_eq : A = (1 + x) ^ η := by
        rw [show 1 + x = dpAuxSeq γ k / k by dsimp [x]; field_simp [hk_pos.ne']; ring,
          Real.div_rpow (dpAuxSeq_pos hγ.2 hγ.1.ne' hk).le hk_pos.le,
          dpAuxSeq_rpow hγ.2 hγ.1.ne' hk]
      have htri : |A - L| ≤ |(1 + x) ^ η - (1 + η * x)| + |η * t / k| := by
        rw [hA_eq, (show (1 + η * x) - L = η * t / k by
          dsimp [η, x, L, t]; field_simp [hk_pos.ne']; ring).symm]
        simpa only [sub_add_sub_cancel] using abs_add_le ((1 + x) ^ η - (1 + η * x))
          ((1 + η * x) - L)
      have hterm1 : |(1 + x) ^ η - (1 + η * x)| ≤ 4 * η * x ^ 2 :=
        abs_one_add_rpow_sub_lin_uniform_le h1γ (by linarith [hγ.1]) hx_half
      have hterm2 : (k : ℝ) * |η * t / k| ≤ η * Q := by
        rw [abs_div, abs_mul, abs_of_pos h1γ, abs_of_pos hk_pos,
          mul_div_cancel₀ _ hk_pos.ne']
        exact mul_le_mul_of_nonneg_left (ht_bd γ hγ k hk) h1γ.le
      have hlog_sq : Real.log (k : ℝ) ^ 2 ≤ 4 * k := by
        have h1 := (Real.log_le_rpow_div hk_pos.le (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq
          (by ring : (k : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (k : ℝ) ^ (1 / 2 : ℝ))
        have hsq : Real.log (k : ℝ) ^ 2 ≤ (2 * (k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hk1) h1 2
        have hpow : ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        nlinarith
      have hkx2 : (k : ℝ) * x ^ 2 ≤ Q / 2 + 8 := by
        have hsk_sub : |dpAuxSeq γ k - (k : ℝ)| ≤ Q + Real.log k := by
          have htri' := abs_add_le t (-(γ / 2) * Real.log k)
          rw [show dpAuxSeq γ k - (k : ℝ) = t + -(γ / 2) * Real.log k by dsimp [t]; ring]
          have hg2 : |-(γ / 2) * Real.log k| ≤ Real.log k := by
            rw [abs_mul, abs_neg, abs_of_pos (by linarith [hγ.1] : 0 < γ / 2),
              abs_of_nonneg (Real.log_nonneg hk1)]
            nlinarith [hγ.2, Real.log_nonneg hk1]
          exact htri'.trans (add_le_add (ht_bd γ hγ k hk) hg2)
        have hsk2 : (dpAuxSeq γ k - (k : ℝ)) ^ 2 ≤ 2 * Q ^ 2 + 2 * Real.log (k : ℝ) ^ 2 := by
          have hsq1 : (dpAuxSeq γ k - (k : ℝ)) ^ 2 ≤ (Q + Real.log k) ^ 2 := by
            rw [← sq_abs (dpAuxSeq γ k - (k : ℝ))]
            exact pow_le_pow_left₀ (abs_nonneg _) hsk_sub 2
          nlinarith [sq_nonneg (Q - Real.log k)]
        have hq2 : 2 * Q ^ 2 / k ≤ Q / 2 := by
          rw [div_le_iff₀ hk_pos]
          nlinarith [show 0 ≤ Q by positivity]
        calc (k : ℝ) * x ^ 2 = (dpAuxSeq γ k - (k : ℝ)) ^ 2 / k := by
              dsimp [x]; field_simp [hk_pos.ne']
          _ ≤ (2 * Q ^ 2 + 2 * Real.log (k : ℝ) ^ 2) / k :=
              div_le_div_of_nonneg_right hsk2 hk_pos.le
          _ = 2 * Q ^ 2 / k + 2 * Real.log (k : ℝ) ^ 2 / k := add_div _ _ _
          _ ≤ Q / 2 + (2 * (4 * k)) / k := add_le_add hq2
              (div_le_div_of_nonneg_right (by linarith) hk_pos.le)
          _ = Q / 2 + 8 := by field_simp [hk_pos.ne']; norm_num
      calc (k : ℝ) * |A - L| ≤ (k : ℝ) * |(1 + x) ^ η - (1 + η * x)| + (k : ℝ) * |η * t / k| := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hk_pos.le
        _ ≤ 4 * η * ((k : ℝ) * x ^ 2) + η * Q := by
            have := mul_le_mul_of_nonneg_left hterm1 hk_pos.le
            linarith
        _ ≤ 4 * η * (Q / 2 + 8) + η * Q := by
            have := mul_le_mul_of_nonneg_left hkx2 (by positivity : 0 ≤ 4 * η)
            linarith
        _ = 3 * (η * Q) + 32 * η := by ring
        _ ≤ 3 * (66 * D ^ 2) + 32 := by nlinarith [hγ.1]
        _ ≤ 5280 * D ^ 2 + 32 := by nlinarith [sq_nonneg D]
    · have hs_ge_η : η ≤ dpAuxSeq γ k := by
        simpa only [dpAuxSeq_one] using (dpAuxSeq_strictMono hγ.2 hγ.1.ne').monotone hk
      have hs_le_k : dpAuxSeq γ k ≤ k := dpAuxSeq_le_natCast hγ k
      let u : ℝ := dpAuxSeq γ k / k
      have hu_pos : 0 < u := div_pos (dpAuxSeq_pos hγ.2 hγ.1.ne' hk) hk_pos
      have hu_ge : η / k ≤ u := div_le_div_of_nonneg_right hs_ge_η hk_pos.le
      have hu_le1 : u ≤ 1 := (div_le_one hk_pos).mpr hs_le_k
      have hA_eq : A = u ^ η := by
        dsimp [u, A]; rw [Real.div_rpow (dpAuxSeq_pos hγ.2 hγ.1.ne' hk).le hk_pos.le,
          dpAuxSeq_rpow hγ.2 hγ.1.ne' hk]
      have hA_le1 : A ≤ 1 := hA_eq ▸ Real.rpow_le_one hu_pos.le hu_le1 h1γ.le
      have hA_exp : A = Real.exp (η * Real.log u) := by
        rw [hA_eq, Real.rpow_def_of_pos hu_pos, mul_comm]
      have h1_sub_A : |A - 1| ≤ -(η * Real.log u) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hA_le1), hA_exp]
        linarith [Real.add_one_le_exp (η * Real.log u)]
      have hneg_log_u : -Real.log u ≤ 9 * Q := by
        have hlog_u_ge : Real.log (η / k) ≤ Real.log u :=
          Real.log_le_log (div_pos h1γ hk_pos) hu_ge
        have hlog_div : -Real.log (η / k) = Real.log k + Real.log (1 / η) := by
          rw [Real.log_div h1γ.ne' hk_pos.ne', Real.log_div one_ne_zero h1γ.ne', Real.log_one]
          ring
        have hlog_k_le : Real.log (k : ℝ) ≤ k :=
          (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
        have hlog_eta_le : Real.log (1 / η) ≤ Real.log (8 / η) :=
          Real.log_le_log (one_div_pos.mpr h1γ) (div_le_div_of_nonneg_right (by norm_num) h1γ.le)
        have hlog8_le_Q : Real.log (8 / η) ≤ Q := by
          have h1 : Real.log (8 / η) ≤ 1 * (1 + Real.log (8 / η)) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_right hD1 (by linarith))
        linarith
      have hA_sub_1 : |A - 1| ≤ 9 * η * Q := by
        calc |A - 1| ≤ η * (-Real.log u) := by linarith
          _ ≤ η * (9 * Q) := mul_le_mul_of_nonneg_left hneg_log_u h1γ.le
          _ = 9 * η * Q := by ring
      have h1_sub_L : |1 - L| ≤ η := by
        have hlogk : 0 ≤ Real.log k / k ∧ Real.log k / k ≤ 1 :=
          ⟨div_nonneg (Real.log_nonneg hk1) hk_pos.le,
           (div_le_one hk_pos).mpr ((Real.log_le_sub_one_of_pos hk_pos).trans (by linarith))⟩
        rw [show 1 - L = γ * η / 2 * (Real.log k / k) by dsimp [L, η]; ring,
          abs_of_nonneg (mul_nonneg (by have := hγ.1; positivity) hlogk.1)]
        have hc : γ * η / 2 ≤ η := by nlinarith [hγ.1, hγ.2]
        calc γ * η / 2 * (Real.log k / k) ≤ η * 1 :=
              mul_le_mul hc hlogk.2 hlogk.1 h1γ.le
          _ = η := mul_one η
      have hAL : |A - L| ≤ 10 * η * Q := by
        have htri := abs_add_le (A - 1) (1 - L)
        rw [sub_add_sub_cancel] at htri
        nlinarith [hQ_ge1]
      have hk_le8Q : (k : ℝ) ≤ 8 * Q := by linarith
      calc (k : ℝ) * |A - L| ≤ (8 * Q) * (10 * η * Q) :=
            mul_le_mul hk_le8Q hAL (abs_nonneg _) (by positivity)
        _ = 80 * (η * Q ^ 2) := by ring
        _ ≤ 80 * (66 * D ^ 2) := mul_le_mul_of_nonneg_left hηQ2 (by norm_num)
        _ ≤ 5280 * D ^ 2 + 32 := by linarith
  exact (le_div_iff₀' hk_pos).mpr hk_mul

/-- Large-`k` expansion of `A_k = ((1 - γ)^{1 - γ} v_k) / k^{1 - γ}` (`lem:Ak-exp`). -/
theorem dpRatio_expansion {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    |((1 - γ) ^ (1 - γ) * dpSeq γ k) / (k : ℝ) ^ (1 - γ) -
        (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ C / k := by
  obtain ⟨C, _, hunif⟩ := dpRatio_expansion_uniform
  exact ⟨C, fun k hk ↦ hunif γ hγ k hk⟩

/-- Uniform large-`k` asymptotic expansion of the DP competitive ratio (`prop:dp-large-k`). -/
theorem dpFormula_large_k : ∃ M : ℝ, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
    |dpFormula γ k - (1 - γ * (1 - γ) / 2 * (Real.log k / k))| ≤ M / k := by
  obtain ⟨C_A, hCA, hA⟩ := dpRatio_expansion_uniform
  obtain ⟨C_B, hCB, hB⟩ := gamma_ratio_B_sub_one_le
  refine ⟨C_A * (1 + C_B) + 2 * C_B, fun γ hγ k hk ↦ ?_⟩
  have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; have hk_pos : (0 : ℝ) < k := by positivity
  let A : ℝ := ((1 - γ) ^ (1 - γ) * dpSeq γ k) / (k : ℝ) ^ (1 - γ)
  let B : ℝ := (k : ℝ) ^ (1 - γ) * Real.Gamma k / Real.Gamma (k + 1 - γ)
  let L : ℝ := 1 - γ * (1 - γ) / 2 * (Real.log k / k)
  have hdp : dpFormula γ k = A * B := by
    rw [dpFormula_def]; dsimp [A, B]; field_simp [(Real.rpow_pos_of_pos hk_pos (1 - γ)).ne']
  have hA_bd : |A - L| ≤ C_A / k := hA γ hγ k hk
  have hB_err : |B - 1| ≤ C_B / k := hB γ hγ k hk
  have hB_abs : |B| ≤ 1 + C_B := by
    have htri := abs_add_le (B - 1) 1; rw [sub_add_cancel, abs_one] at htri
    linarith [hB_err.trans (div_le_self hCB.le hk_ge1)]
  have hL_bd : |L| ≤ 2 := by
    have h1 : 0 ≤ Real.log k / k ∧ Real.log k / k ≤ 1 :=
      ⟨div_nonneg (Real.log_nonneg hk_ge1) hk_pos.le,
       (div_le_one hk_pos).mpr ((Real.log_le_sub_one_of_pos hk_pos).trans (by linarith))⟩
    have hc : 0 ≤ γ * (1 - γ) / 2 ∧ γ * (1 - γ) / 2 ≤ 1 :=
      ⟨by have := hγ.1; have := hγ.2; positivity, by nlinarith [hγ.1, hγ.2]⟩
    have hterm := mul_le_mul hc.2 h1.2 h1.1 zero_le_one
    rw [abs_le]; constructor <;> dsimp [L] <;> nlinarith [mul_nonneg hc.1 h1.1]
  rw [show dpFormula γ k - L = (A - L) * B + L * (B - 1) by rw [hdp]; ring]
  have htri : |(A - L) * B + L * (B - 1)| ≤ |A - L| * |B| + |L| * |B - 1| := by
    simpa only [abs_mul] using abs_add_le ((A - L) * B) (L * (B - 1))
  exact (htri.trans (add_le_add (mul_le_mul hA_bd hB_abs (abs_nonneg _) (by positivity))
    (mul_le_mul hL_bd hB_err (abs_nonneg _) zero_le_two))).trans_eq (by ring)

/-! ### 2. CE Third-Order Constant and Regret Gap Limit -/

private lemma ceSum_tendsto_const_general {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) :
    ∃ dCE : ℝ, Tendsto (fun k : ℕ ↦
      ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) -
        (k : ℝ) + (γ * (1 - γ) / 2) * Real.log k) atTop (𝓝 dCE) := by
  obtain ⟨C₀, _, hunif⟩ := ceSummand_expansion_large; let c : ℝ := γ * (1 - γ) / 2
  let a : ℕ → ℝ := fun r ↦ (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ)
  let b : ℕ → ℝ := fun r ↦ if r = 0 then 0 else a r - (1 - c / r); have hb_sum : Summable b := by
    refine Summable.of_norm_bounded_eventually_nat
      (Summable.mul_left C₀ (by simp : Summable fun r : ℕ ↦ (r : ℝ) ^ (-2 : ℝ)))
      (eventually_atTop.mpr ⟨4, fun r hr ↦ ?_⟩)
    simpa only [b, show r ≠ 0 by omega, ↓reduceIte, Real.norm_eq_abs, c,
      show γ * (1 - γ) / 2 / r = γ * (1 - γ) / (2 * r) by ring,
      show C₀ / (r : ℝ) ^ 2 = C₀ * (r : ℝ) ^ (-2 : ℝ) by
        rw [Real.rpow_neg (Nat.cast_nonneg r), Real.rpow_two, div_eq_mul_inv]] using
      hunif γ (abs_le.mpr ⟨by linarith, by linarith⟩) r hr
  have hb_eq : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), b r = ∑ r ∈ Finset.Icc 1 n, b r := fun n ↦ by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
  have hsum_eq : ∀ k : ℕ, 1 ≤ k → ∑ r ∈ Finset.Icc 1 k, a r - (k : ℝ) + c * Real.log k =
      -c * ((harmonic k : ℝ) - Real.log k) + ∑ r ∈ Finset.range (k + 1), b r := fun k _ ↦ by
    rw [hb_eq k, Finset.sum_congr rfl fun r hr ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by have := (Finset.mem_Icc.mp hr).1; omega)]; simp only [Finset.sum_sub_distrib,
      show ∑ _r ∈ Finset.Icc 1 k, (1 : ℝ) = k by simp [Nat.card_Icc],
      show ∑ r ∈ Finset.Icc 1 k, c / (r : ℝ) = c * (harmonic k : ℝ) by
        simp only [← sum_Icc_one_div_eq_harmonic, Finset.mul_sum, mul_one_div]]; ring
  exact ⟨-c * Real.eulerMascheroniConstant + ∑' r, b r,
    ((Real.tendsto_harmonic_sub_log.const_mul (-c)).add
      ((tendsto_add_atTop_iff_nat 1).mpr hb_sum.hasSum.tendsto_sum_nat)).congr'
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hsum_eq k hk).symm⟩)⟩

/-- Convergence of the CE partial sum remainder (`lem:ce-sum-constant`). -/
theorem exists_ce_third_order_const {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ dCE : ℝ, Tendsto (fun k : ℕ ↦
      ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) -
        (k : ℝ) + (γ * (1 - γ) / 2) * Real.log k) atTop (𝓝 dCE) :=
  ceSum_tendsto_const_general (by linarith [hγ.1]) hγ.2

/-- Exact telescoping identity linking `ceSeq γ k` and the CE partial sum. -/
theorem ceSeq_eq_sum {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) (k : ℕ) :
    (Real.Gamma (k + 1 + γ) / Real.Gamma (k + 1)) * ceSeq γ k = (1 - γ)⁻¹ *
      ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ceSeq_succ, Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add]
    set n : ℝ := (k : ℝ) + 1; have hn : 0 < n := by positivity
    have hnγ : 0 < n + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hG1 : Real.Gamma (n + 1 + γ) = (n + γ) * Real.Gamma (n + γ) := by
      rw [show n + 1 + γ = (n + γ) + 1 by ring, Real.Gamma_add_one hnγ.ne']
    have h1 : (Real.Gamma ((k + 1 : ℕ) + 1 + γ) / Real.Gamma ((k + 1 : ℕ) + 1)) *
        ((n / (n + γ)) * ceSeq γ k) = (1 - γ)⁻¹ * ∑ r ∈ Finset.Icc 1 k,
          (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) := by
      rw [← ih]; push_cast; rw [show (k : ℝ) + 1 = n by rfl, hG1, Real.Gamma_add_one hn.ne']
      field_simp [hn.ne', hnγ.ne', (Real.Gamma_pos_of_pos hn).ne']
    have h2 : (Real.Gamma ((k + 1 : ℕ) + 1 + γ) / Real.Gamma ((k + 1 : ℕ) + 1)) *
        ((1 / (n + γ)) * (n ^ (1 - γ) / (1 - γ))) = (1 - γ)⁻¹ *
        ((Real.Gamma ((k + 1 : ℕ) + γ) / Real.Gamma ((k + 1 : ℕ) + 1)) *
          ((k + 1 : ℕ) : ℝ) ^ (1 - γ)) := by
      push_cast; rw [show (k : ℝ) + 1 = n by rfl, hG1]
      field_simp [hnγ.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < n + 1)).ne',
        sub_ne_zero.mpr hγ_hi.ne']
    rw [h1, h2]; ring

theorem dpFormula_eq_mul_dpScaleSeq {γ : ℝ} (hγ : γ < 1) (k : ℕ) :
    dpFormula γ k = (1 - γ) * (Real.Gamma k / Real.Gamma (k + 1 - γ)) * dpScaleSeq γ k := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hpow : (1 - γ) ^ (1 - γ) * (1 - γ) ^ γ = 1 - γ := by
    rw [← Real.rpow_add h1γ, show (1 - γ) + γ = 1 by ring, Real.rpow_one]
  rw [dpFormula_def, dpScaleSeq_def]; field_simp [(Real.rpow_pos_of_pos h1γ γ).ne']
  rw [show (1 - γ) ^ (1 - γ) * dpSeq γ k * Real.Gamma k * (1 - γ) ^ γ =
    ((1 - γ) ^ (1 - γ) * (1 - γ) ^ γ) * dpSeq γ k * Real.Gamma k by ring, hpow]

theorem ceFormula_eq_mul_ceSeq {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ceFormula γ k = (1 - γ) * (Real.Gamma k / Real.Gamma (k + 1 - γ)) * ceSeq γ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hg1 : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (k + 1 + γ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < k + 1 + γ)).ne'
  rw [ceFormula_def, show ∑ r ∈ Finset.Icc 1 k,
      (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) =
      (1 - γ) * (Real.Gamma (k + 1 + γ) / Real.Gamma (k + 1)) * ceSeq γ k by
    rw [mul_assoc, ceSeq_eq_sum hγ_lo hγ_hi k]; field_simp [sub_ne_zero.mpr hγ_hi.ne']]
  field_simp [hg1, hg2]

private lemma gamma_ratio_one_add_tendsto {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) *
      ((k : ℝ) ^ γ * Real.Gamma (k + 1) / Real.Gamma (k + 1 + γ) - 1))
      atTop (𝓝 (-(γ * (1 + γ) / 2))) := by
  obtain ⟨C₀, _, hunif⟩ := gamma_ratio_expansion_uniform (by norm_num : (0 : ℝ) < 2)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ ↦ C₀ / (k : ℝ)) atTop (𝓝 0)))
  filter_upwards [eventually_ge_atTop 6] with k hk; have hk_pos : (0 : ℝ) < k := by positivity
  have hstep := hunif 1 (1 + γ) (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩) k
    (by exact_mod_cast hk)
  rw [show (Real.Gamma (k + 1) / Real.Gamma (k + (1 + γ))) / (k : ℝ) ^ (1 - (1 + γ)) =
      (k : ℝ) ^ γ * Real.Gamma (k + 1) / Real.Gamma (k + 1 + γ) by
      rw [show 1 - (1 + γ) = -γ by ring, Real.rpow_neg hk_pos.le, div_inv_eq_mul, add_assoc]
      ring, show (1 - (1 + γ)) * (1 + (1 + γ) - 1) / (2 * (k : ℝ)) =
      -(γ * (1 + γ) / (2 * (k : ℝ))) by ring] at hstep
  rw [Real.norm_eq_abs, show (k : ℝ) * ((k : ℝ) ^ γ * Real.Gamma (k + 1) /
      Real.Gamma (k + 1 + γ) - 1) - -(γ * (1 + γ) / 2) = (k : ℝ) * ((k : ℝ) ^ γ *
      Real.Gamma (k + 1) / Real.Gamma (k + 1 + γ) - (1 + -(γ * (1 + γ) / (2 * (k : ℝ)))))
    by field_simp [hk_pos.ne']; ring, abs_mul, abs_of_pos hk_pos]
  exact (mul_le_mul_of_nonneg_left hstep hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])

private lemma exists_tendsto_rpow_mul_dpScaleSeq_sub_ceSeq {γ : ℝ} (hγ_lo : -1 < γ)
    (hγ_hi : γ < 1) (hγ_ne : γ ≠ 0) :
    ∃ cγ : ℝ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ * (dpScaleSeq γ k - ceSeq γ k)) atTop (𝓝 cγ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_hi
  obtain ⟨dDP, hdDP⟩ := dpAuxSeq_tendsto_const_general hγ_hi hγ_ne
  obtain ⟨dCE, hdCE⟩ := ceSum_tendsto_const_general hγ_lo hγ_hi
  obtain ⟨_, C₁, _, _, _, hlog3⟩ := dpAuxSeq_sub_id_rpow_bound hγ_hi hγ_ne
  obtain ⟨K, _, hK⟩ := abs_one_add_rpow_sub_lin_le (1 - γ)
  have hneg : ∀ (C p : ℝ), 0 < p → Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ (-p)) atTop (𝓝 0) :=
    fun C p hp ↦ by simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul C
  let t : ℕ → ℝ := fun k ↦ dpAuxSeq γ k - (k : ℝ) + (γ / 2) * Real.log k
  let x : ℕ → ℝ := fun k ↦ (dpAuxSeq γ k - k) / k; have hx_tend : Tendsto x atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun k hk ↦ by
      simpa only [Real.norm_eq_abs, neg_div] using hlog3 k hk⟩) (hneg C₁ (2 / 3) (by norm_num))
  have hkx2_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) * x k ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      (hneg (C₁ ^ 2) (1 / 3) (by norm_num)); have hk_pos : (0 : ℝ) < k := by positivity
    have hpow : ((k : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 = (k : ℝ) ^ (-4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have hx2 : x k ^ 2 ≤ C₁ ^ 2 * (k : ℝ) ^ (-4 / 3 : ℝ) := by
      simpa only [sq_abs, mul_pow, hpow] using pow_le_pow_left₀ (abs_nonneg _) (hlog3 k hk) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk_pos.le (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hx2 hk_pos.le).trans_eq (by
      rw [mul_left_comm, show (k : ℝ) * (k : ℝ) ^ (-4 / 3 : ℝ) =
        (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-4 / 3 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hk_pos]; norm_num)
  have hdp_lim : Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ γ * dpScaleSeq γ k - (k : ℝ) / (1 - γ) + (γ / 2) * Real.log k)
      atTop (𝓝 dDP) := by
    have hdiff : Tendsto (fun k : ℕ ↦
        ((k : ℝ) ^ γ * dpScaleSeq γ k - (k : ℝ) / (1 - γ) + (γ / 2) * Real.log k) - t k)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [mul_zero] using hkx2_tend.const_mul (K / (1 - γ)))
      filter_upwards [eventually_ge_atTop 1,
        hx_tend (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with k hk hxk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hdp_eq :
          (k : ℝ) ^ γ * dpScaleSeq γ k = (k : ℝ) * (1 + x k) ^ (1 - γ) / (1 - γ) := by
        have h1γp : (1 - γ) ^ (1 - γ) / (1 - γ) = ((1 - γ) ^ γ)⁻¹ := by
          rw [← one_div, div_eq_div_iff h1γ.ne' (Real.rpow_pos_of_pos h1γ _).ne', one_mul,
            ← Real.rpow_add h1γ, sub_add_cancel, Real.rpow_one]
        have hkp : (k : ℝ) / (k : ℝ) ^ (1 - γ) = (k : ℝ) ^ γ := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hk_pos _).ne', ← Real.rpow_add hk_pos,
            add_sub_cancel, Real.rpow_one]
        rw [dpScaleSeq_def, show 1 + x k = dpAuxSeq γ k / k by
            dsimp [x]; field_simp [hk_pos.ne']; ring,
          Real.div_rpow (dpAuxSeq_pos hγ_hi hγ_ne hk).le hk_pos.le,
          dpAuxSeq_rpow hγ_hi hγ_ne hk, show (k : ℝ) ^ γ * (dpSeq γ k / (1 - γ) ^ γ) =
            ((k : ℝ) / (k : ℝ) ^ (1 - γ)) * dpSeq γ k * ((1 - γ) ^ (1 - γ) / (1 - γ)) by
            rw [hkp, h1γp]; ring]; ring
      rw [Real.norm_eq_abs, show ((k : ℝ) ^ γ * dpScaleSeq γ k - (k : ℝ) / (1 - γ) +
          (γ / 2) * Real.log k) - t k =
          ((k : ℝ) / (1 - γ)) * ((1 + x k) ^ (1 - γ) - (1 + (1 - γ) * x k)) by
          rw [hdp_eq]; dsimp [t, x]; field_simp [hk_pos.ne', h1γ.ne']; ring,
        abs_mul, abs_of_pos (div_pos hk_pos h1γ)]
      exact (mul_le_mul_of_nonneg_left
        (hK _ (by simpa only [Real.dist_eq, sub_zero] using (Metric.mem_ball.mp hxk).le))
        (by positivity)).trans_eq (by ring)
    exact ((hdiff.add hdDP).congr fun k ↦ by dsimp [t]; ring).trans (by simp)
  let S : ℕ → ℝ := fun k ↦
    ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ)
  have hSk_lim : Tendsto (fun k : ℕ ↦ S k / k) atTop (𝓝 1) := by
    have hS0 : Tendsto (fun k : ℕ ↦ (S k - k + (γ * (1 - γ) / 2) * Real.log k) / k)
        atTop (𝓝 0) := by
      simpa only [S, Function.comp_def, mul_zero, ← div_eq_mul_inv] using
        hdCE.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hS1 := (hS0.sub ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (γ * (1 - γ) / 2))).add_const 1
    simp only [mul_zero, sub_zero, zero_add] at hS1
    refine hS1.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    simp only [Function.comp_def, id_eq]; field_simp [(Nat.cast_pos.mpr hk).ne']; ring
  have hce_lim : Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ γ * ceSeq γ k - (k : ℝ) / (1 - γ) + (γ / 2) * Real.log k)
      atTop (𝓝 (-(γ * (1 + γ) / 2) * (1 - γ)⁻¹ + (1 - γ)⁻¹ * dCE)) := by
    have hprod := ((gamma_ratio_one_add_tendsto hγ_lo hγ_hi).mul
      (hSk_lim.const_mul (1 - γ)⁻¹)).add (hdCE.const_mul (1 - γ)⁻¹)
    simp only [mul_one] at hprod; refine hprod.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < k := by positivity
    have hg1 : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hg2 : Real.Gamma (k + 1 + γ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < k + 1 + γ)).ne'; dsimp only
    rw [show ceSeq γ k = (Real.Gamma (k + 1) / Real.Gamma (k + 1 + γ)) * ((1 - γ)⁻¹ * S k) by
      rw [← ceSeq_eq_sum hγ_lo hγ_hi k]; field_simp [hg1, hg2]]
    dsimp [S]; field_simp [hk_pos.ne', h1γ.ne', hg1, hg2]; ring
  exact ⟨dDP - (-(γ * (1 + γ) / 2) * (1 - γ)⁻¹ + (1 - γ)⁻¹ * dCE),
    (hdp_lim.sub hce_lim).congr fun k ↦ by ring⟩

/-! ### 3. Analytic Positivity (`c_γ > 0`) and Weibull Analogue -/

private lemma log_one_add_add_one_sub_mul_log_sign {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    (0 < x → 0 < Real.log (1 + x) + (1 - x) * Real.log (1 - x)) ∧
      (x < 0 → Real.log (1 + x) + (1 - x) * Real.log (1 - x) < 0) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) + (1 - t) * Real.log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt f (-t / (1 + t) - Real.log (1 - t)) t := fun t ht ↦ by
    have ha := ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1] : 1 + t ≠ 0)
    have hb : HasDerivAt (fun u ↦ 1 - u) (-1) t :=
      ((hasDerivAt_id' t).const_sub 1).congr_deriv (by simp)
    refine (ha.fun_add (hb.mul (hb.log (by linarith [ht.2] : 1 - t ≠ 0)))).congr_deriv ?_
    field_simp [show 1 + t ≠ 0 by linarith [ht.1], show 1 - t ≠ 0 by linarith [ht.2]]; ring
  have hf_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, t ≠ 0 → 0 < deriv f t := fun t ht ht0 ↦ by
    rw [(hf_deriv t ht).deriv]; have h1t : 0 < 1 + t := by linarith [ht.1]
    have hlog := Real.log_lt_sub_one_of_pos
      (by linarith [ht.2] : 0 < 1 - t) (fun h ↦ ht0 (by linarith))
    have hsq : 0 < t ^ 2 / (1 + t) := div_pos (sq_pos_of_ne_zero ht0) h1t
    linarith [show -t / (1 + t) + t = t ^ 2 / (1 + t) by field_simp [h1t.ne']; ring]
  have hmono : ∀ a b : ℝ, -1 < a → b < 1 → (∀ t ∈ Set.Ioo a b, t ≠ 0) →
      StrictMonoOn f (Set.Icc a b) := fun a b ha hb hne ↦ by
    have hsub : Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun t ht ↦ (hf_deriv t (hsub ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; exact hf_pos t (hsub ⟨ht.1.le, ht.2.le⟩) (hne t ht)
  have hf0 : f 0 = 0 := by simp [f]
  exact ⟨fun hx0 ↦ hf0 ▸ hmono 0 x (by norm_num) hx_hi (fun _ ht ↦ ht.1.ne')
      ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0,
    fun hx0 ↦ hf0 ▸ hmono x 0 hx_lo (by norm_num) (fun _ ht ↦ ht.2.ne)
      ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0⟩

private lemma dpScaleSeq_one_eq_mul_ceSeq_one {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) :
    dpScaleSeq γ 1 = (1 + γ) * (1 - γ) ^ (1 - γ) * ceSeq γ 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_hi; have hden : 1 - γ ^ 2 ≠ 0 := by nlinarith
  rw [dpScaleSeq_def, dpSeq_one, one_div, ceSeq_one, ← Real.rpow_neg h1γ.le,
    show (1 - γ) ^ (-γ) = (1 - γ) ^ (1 - γ) * (1 - γ)⁻¹ by
      rw [← Real.rpow_neg_one (1 - γ), ← Real.rpow_add h1γ, show (1 - γ) + (-1) = -γ by ring]]
  field_simp [show 1 + γ ≠ 0 by linarith, h1γ.ne', hden]; ring

private lemma exp_log_one_add_mul_log_one_sub {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) :
    Real.exp (Real.log (1 + γ) + (1 - γ) * Real.log (1 - γ)) = (1 + γ) * (1 - γ) ^ (1 - γ) := by
  rw [Real.exp_add, Real.exp_log (by linarith), mul_comm (1 - γ),
    ← Real.rpow_def_of_pos (sub_pos.mpr hγ_hi)]

theorem ceSeq_one_lt_dpScaleSeq_one {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ceSeq γ 1 < dpScaleSeq γ 1 := by
  have h1 := Real.exp_lt_exp.mpr
    ((log_one_add_add_one_sub_mul_log_sign (by linarith [hγ.1]) hγ.2).1 hγ.1)
  rw [Real.exp_zero, exp_log_one_add_mul_log_one_sub (by linarith [hγ.1]) hγ.2] at h1
  rw [dpScaleSeq_one_eq_mul_ceSeq_one (by linarith [hγ.1]) hγ.2]
  exact lt_mul_of_one_lt_left (ceSeq_pos (by linarith [hγ.1]) hγ.2 le_rfl) h1

theorem dpScaleSeq_one_lt_ceSeq_one {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 0) :
    dpScaleSeq γ 1 < ceSeq γ 1 := by
  have h1 := Real.exp_lt_exp.mpr
    ((log_one_add_add_one_sub_mul_log_sign hγ.1 (by linarith [hγ.2])).2 hγ.2)
  rw [Real.exp_zero, exp_log_one_add_mul_log_one_sub hγ.1 (by linarith [hγ.2])] at h1
  rw [dpScaleSeq_one_eq_mul_ceSeq_one hγ.1 (by linarith [hγ.2])]
  exact mul_lt_of_lt_one_left (ceSeq_pos hγ.1 (by linarith [hγ.2]) le_rfl) h1

private lemma dpScaleSeq_rec_ineq {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (0 < γ → ((k : ℝ) + 1) * dpScaleSeq γ k + ((k : ℝ) + 1) ^ (1 - γ) / (1 - γ) ≤
      ((k : ℝ) + 1 + γ) * dpScaleSeq γ (k + 1)) ∧
    (γ < 0 → ((k : ℝ) + 1 + γ) * dpScaleSeq γ (k + 1) ≤
      ((k : ℝ) + 1) * dpScaleSeq γ k + ((k : ℝ) + 1) ^ (1 - γ) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt; let Δ : ℝ := dpScaleSeq γ (k + 1) - dpScaleSeq γ k
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]; rw [dpScaleSeq_def, dpScaleSeq_def, ← sub_div]
    exact div_pos (sub_pos.mpr (dpSeq_strictMono hγ_lt hγ_ne (Nat.lt_succ_self k)))
      (Real.rpow_pos_of_pos h1γ γ)
  let y_star : ℝ := Δ ^ (-1 / γ); have hy_pos : 0 < y_star := Real.rpow_pos_of_pos hΔ_pos _
  let φ : ℝ → ℝ := fun y ↦ -y * Δ + y ^ (1 - γ) / (1 - γ)
  have hφ_deriv : ∀ y : ℝ, 0 < y → HasDerivAt φ (y ^ (-γ) - Δ) y := fun y hy ↦ by
    have h2 := ((hasDerivAt_id' y).rpow_const (p := 1 - γ) (Or.inl hy.ne')).div_const (1 - γ)
    refine (((hasDerivAt_id' y).neg.mul_const Δ).fun_add h2).congr_deriv ?_
    rw [show (1 - γ) - 1 = -γ by ring]; field_simp [h1γ.ne']; ring
  have hy_rpow : y_star ^ (-γ) = Δ := by
    dsimp [y_star]
    rw [← Real.rpow_mul hΔ_pos.le, show (-1 / γ) * (-γ) = 1 by field_simp [hγ_ne], Real.rpow_one]
  have hφ_star : φ y_star = γ * dpScaleSeq γ (k + 1) := by
    have hrec : Δ ^ (-(1 - γ) / γ) = (1 - γ) * dpScaleSeq γ (k + 1) := by
      rw [dpScaleSeq_succ_eq hγ_lt hγ_ne hk]; field_simp [h1γ.ne']; rfl
    have hyΔ : y_star * Δ = (1 - γ) * dpScaleSeq γ (k + 1) := by
      rw [show y_star * Δ = Δ ^ (-1 / γ) * Δ ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hΔ_pos,
        show (-1 / γ) + 1 = -(1 - γ) / γ by field_simp [hγ_ne]; ring, hrec]
    have hy1γ : y_star ^ (1 - γ) = y_star * Δ := by
      rw [show (1 - γ : ℝ) = 1 + (-γ) by ring, Real.rpow_add hy_pos, Real.rpow_one, hy_rpow]
    dsimp [φ]; rw [neg_mul, hy1γ, hyΔ]; field_simp [h1γ.ne']; ring
  have h_end : ∀ a b : ℝ, 0 < a → a ≤ b → ((∀ t ∈ Set.Ioo a b, Δ ≤ t ^ (-γ)) → φ a ≤ φ b) ∧
      ((∀ t ∈ Set.Ioo a b, t ^ (-γ) ≤ Δ) → φ b ≤ φ a) := fun a b ha hab ↦
    have hcont : ContinuousOn φ (Set.Icc a b) := fun t ht ↦
      (hφ_deriv t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc a b)) := fun t ht ↦
      (hφ_deriv t (lt_of_lt_of_le ha
        (interior_subset ht).1)).differentiableAt.differentiableWithinAt
    ⟨fun hd ↦ (monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hφ_deriv t (lt_of_lt_of_le ha ht.1.le)).deriv]
        exact sub_nonneg.mpr (hd t ht)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab,
     fun hd ↦ (antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hφ_deriv t (lt_of_lt_of_le ha ht.1.le)).deriv]
        exact sub_nonpos.mpr (hd t ht)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab⟩
  let m : ℝ := (k : ℝ) + 1; have hm_pos : 0 < m := by positivity
  refine ⟨fun hγ0 ↦ ?_, fun hγ0 ↦ ?_⟩
  · suffices φ m ≤ φ y_star by rw [hφ_star] at this; dsimp [φ, Δ, m] at this; linarith
    rcases le_or_gt m y_star with hle | hgt
    · exact (h_end m y_star hm_pos hle).1 fun t ht ↦ hy_rpow ▸
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm_pos ht.1.le) ht.2.le (by linarith)
    · exact (h_end y_star m hy_pos hgt.le).2 fun t ht ↦
        hy_rpow ▸ Real.rpow_le_rpow_of_nonpos hy_pos ht.1.le (by linarith)
  · suffices φ y_star ≤ φ m by rw [hφ_star] at this; dsimp [φ, Δ, m] at this; linarith
    rcases le_or_gt m y_star with hle | hgt
    · exact (h_end m y_star hm_pos hle).2 fun t ht ↦
        hy_rpow ▸ Real.rpow_le_rpow (lt_of_lt_of_le hm_pos ht.1.le).le ht.2.le (by linarith)
    · exact (h_end y_star m hy_pos hgt.le).1 fun t ht ↦
        hy_rpow ▸ Real.rpow_le_rpow hy_pos.le ht.1.le (by linarith)

private lemma gamma_gap_mono {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) (hγ_ne : γ ≠ 0) :
    let Z : ℕ → ℝ := fun k ↦ (Real.Gamma (k + 1 + γ) / Real.Gamma (k + 1)) *
      (if 0 < γ then dpScaleSeq γ k - ceSeq γ k else ceSeq γ k - dpScaleSeq γ k)
    ∀ {k : ℕ}, 1 ≤ k → Z 1 ≤ Z k := by
  intro Z k hk; have hstep : ∀ m : ℕ, 1 ≤ m → Z m ≤ Z (m + 1) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmγ_pos : (0 : ℝ) < (m : ℝ) + 1 + γ := by linarith
    have hce_mul : ((m : ℝ) + 1 + γ) * ceSeq γ (m + 1) =
        ((m : ℝ) + 1) * ceSeq γ m + ((m : ℝ) + 1) ^ (1 - γ) / (1 - γ) := by
      rw [ceSeq_succ]; field_simp [hmγ_pos.ne']
    have hdp := dpScaleSeq_rec_ineq hγ_hi hγ_ne hm
    have hfac : Real.Gamma ((m + 1 : ℕ) + 1 + γ) / Real.Gamma ((m + 1 : ℕ) + 1) =
        (((m : ℝ) + 1 + γ) / ((m : ℝ) + 1)) * (Real.Gamma (m + 1 + γ) / Real.Gamma (m + 1)) := by
      set a : ℝ := (m : ℝ) + 1; push_cast
      rw [show (m : ℝ) + 1 = a by rfl, show a + 1 + γ = (a + γ) + 1 by ring,
        Real.Gamma_add_one hmγ_pos.ne', Real.Gamma_add_one hm_pos.ne', div_mul_div_comm]
    have hmul_step : ∀ u v : ℝ, ((m : ℝ) + 1) * u ≤ ((m : ℝ) + 1 + γ) * v →
        (Real.Gamma (m + 1 + γ) / Real.Gamma (m + 1)) * u ≤
          (((m : ℝ) + 1 + γ) / ((m : ℝ) + 1) *
            (Real.Gamma (m + 1 + γ) / Real.Gamma (m + 1))) * v := fun u v huv ↦ by
      have hdiv := div_le_div_of_nonneg_right huv hm_pos.le
      rw [mul_div_cancel_left₀ u hm_pos.ne'] at hdiv
      exact (mul_le_mul_of_nonneg_left hdiv (div_pos (Real.Gamma_pos_of_pos hmγ_pos)
        (Real.Gamma_pos_of_pos hm_pos)).le).trans_eq (by ring)
    dsimp [Z]; rw [hfac]; split_ifs with hγ0
    · exact hmul_step _ _ (by linarith [hdp.1 hγ0])
    · exact hmul_step _ _ (by linarith [hdp.2 (lt_of_le_of_ne (not_lt.mp hγ0) hγ_ne)])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc]; exact (ih (by omega)).trans (hstep (1 + m) (by omega))

private lemma pos_of_gamma_gap_mono {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) (hγ_ne : γ ≠ 0)
    {k : ℕ} (hk : 1 ≤ k)
    (h1 : 0 < if 0 < γ then dpScaleSeq γ 1 - ceSeq γ 1 else ceSeq γ 1 - dpScaleSeq γ 1) :
    0 < if 0 < γ then dpScaleSeq γ k - ceSeq γ k else ceSeq γ k - dpScaleSeq γ k := by
  have hG : ∀ n : ℕ, 0 < Real.Gamma (n + 1 + γ) / Real.Gamma (n + 1) := fun n ↦
    div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Real.Gamma_pos_of_pos (by positivity)); exact (mul_pos_iff_of_pos_left (hG k)).mp
    (lt_of_lt_of_le (mul_pos (hG 1) h1) (gamma_gap_mono hγ_lo hγ_hi hγ_ne hk))

/-- Strict positivity `ceSeq γ k < dpScaleSeq γ k` for all `γ ∈ (0, 1)` and `k ≥ 1`. -/
theorem ceSeq_lt_dpScaleSeq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    ceSeq γ k < dpScaleSeq γ k := sub_pos.mp (by
  simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hγ.1 h] using
    pos_of_gamma_gap_mono (by linarith [hγ.1]) hγ.2 hγ.1.ne' hk
      (by simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hγ.1 h] using
        sub_pos.mpr (ceSeq_one_lt_dpScaleSeq_one hγ)))

/-- Strict inequality `ceFormula γ k < dpFormula γ k` for all `γ ∈ (0, 1)` and `k ≥ 1`. -/
theorem ceFormula_lt_dpFormula {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    ceFormula γ k < dpFormula γ k := by
  rw [ceFormula_eq_mul_ceSeq (by linarith [hγ.1]) hγ.2 hk, dpFormula_eq_mul_dpScaleSeq hγ.2 k]
  exact mul_lt_mul_of_pos_left (ceSeq_lt_dpScaleSeq hγ hk) (mul_pos (sub_pos.mpr hγ.2)
    (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith [hγ.2]))))

private lemma exists_pos_tendsto_regret_gap_aux {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1)
    (hγ_ne : γ ≠ 0)
    (h1_pos : 0 < if 0 < γ then dpScaleSeq γ 1 - ceSeq γ 1 else ceSeq γ 1 - dpScaleSeq γ 1) :
    ∃ cγ > 0, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ *
      (if 0 < γ then dpScaleSeq γ k - ceSeq γ k else ceSeq γ k - dpScaleSeq γ k))
      atTop (𝓝 cγ) := by
  obtain ⟨c₀, hc₀⟩ := exists_tendsto_rpow_mul_dpScaleSeq_sub_ceSeq hγ_lo hγ_hi hγ_ne
  let cγ : ℝ := if 0 < γ then c₀ else -c₀; have hcγ : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ *
      (if 0 < γ then dpScaleSeq γ k - ceSeq γ k else ceSeq γ k - dpScaleSeq γ k))
      atTop (𝓝 cγ) := by
    by_cases hγ0 : 0 < γ
    · simpa only [cγ, ite_eq_left_iff.mpr fun h ↦ absurd hγ0 h] using hc₀
    · simpa only [cγ, ite_eq_right_iff.mpr fun h ↦ absurd h hγ0] using
        hc₀.neg.congr fun k ↦ by ring
  have hr : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ * Real.Gamma (k + 1) / Real.Gamma (k + 1 + γ))
      atTop (𝓝 1) := by
    have h1 := ((gamma_ratio_one_add_tendsto hγ_lo hγ_hi).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add_const 1
    simp only [Function.comp_def, mul_zero, zero_add] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    field_simp [(Nat.cast_pos.mpr hk).ne']; ring
  have hZ_lim : Tendsto (fun k : ℕ ↦ (Real.Gamma (k + 1 + γ) / Real.Gamma (k + 1)) *
      (if 0 < γ then dpScaleSeq γ k - ceSeq γ k else ceSeq γ k - dpScaleSeq γ k))
      atTop (𝓝 cγ) := by
    have h2 := (hr.inv₀ one_ne_zero).mul hcγ; rw [inv_one, one_mul] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hg1 : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hg2 : Real.Gamma (k + 1 + γ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < k + 1 + γ)).ne'
    field_simp [hg1, hg2, (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ).ne']
  have h1 : 0 < (Real.Gamma ((1 : ℕ) + 1 + γ) / Real.Gamma ((1 : ℕ) + 1)) *
      (if 0 < γ then dpScaleSeq γ 1 - ceSeq γ 1 else ceSeq γ 1 - dpScaleSeq γ 1) :=
    mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by norm_num)))
      h1_pos
  exact ⟨cγ, lt_of_lt_of_le h1 (ge_of_tendsto hZ_lim (eventually_atTop.mpr ⟨1, fun k hk ↦
    gamma_gap_mono hγ_lo hγ_hi hγ_ne hk⟩)), hcγ⟩

/-- Existence and strict positivity `c_γ > 0` of the third-order regret gap limit
`lim_{k → ∞} k^γ (dpScaleSeq γ k - ceSeq γ k)` for `γ ∈ (0, 1)` (`thm:regret-ce-dp`). -/
theorem exists_pos_tendsto_regret_gap {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ cγ > 0, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ * (dpScaleSeq γ k - ceSeq γ k)) atTop (𝓝 cγ) := by
  simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hγ.1 h] using
    exists_pos_tendsto_regret_gap_aux (by linarith [hγ.1]) hγ.2 hγ.1.ne'
      (by simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hγ.1 h] using
        sub_pos.mpr (ceSeq_one_lt_dpScaleSeq_one hγ))

/-- Weibull (`γ ∈ (-1, 0)`) strict inequality `dpScaleSeq γ k < ceSeq γ k` for all `k ≥ 1`. -/
theorem dpScaleSeq_lt_ceSeq_weibull {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 0) {k : ℕ} (hk : 1 ≤ k) :
    dpScaleSeq γ k < ceSeq γ k := sub_pos.mp (by
  simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ.2.le)] using
    pos_of_gamma_gap_mono hγ.1 (by linarith [hγ.2]) hγ.2.ne hk
      (by simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ.2.le)] using
        sub_pos.mpr (dpScaleSeq_one_lt_ceSeq_one hγ)))

/-- Weibull (`γ ∈ (-1, 0)`) third-order regret gap limit `c_γ > 0`. -/
theorem exists_pos_tendsto_regret_gap_weibull {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 0) :
    ∃ cγ > 0, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ * (ceSeq γ k - dpScaleSeq γ k)) atTop (𝓝 cγ) := by
  simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ.2.le)] using
    exists_pos_tendsto_regret_gap_aux hγ.1 (by linarith [hγ.2]) hγ.2.ne
      (by simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγ.2.le)] using
        sub_pos.mpr (dpScaleSeq_one_lt_ceSeq_one hγ))

end Papers.arxiv_2602_18756

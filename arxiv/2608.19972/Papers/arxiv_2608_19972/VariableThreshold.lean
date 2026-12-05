module

/- Source paper attribution (adapted work):
   Adapted from: Aimin Guo, "Exceptional sets for compositions involving Euler's
   function, the sum-of-divisors function and Dedekind's function", arXiv:2608.19972,
   https://arxiv.org/abs/2608.19972. Copyright (c) 2026 Aimin Guo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2608_19972.Preliminaries

/-!
# Variable-Threshold Exceptional Sets for φ(ψ(n)) and φ(σ(n))

This module formalizes the variable-threshold exceptional-set estimates for compositions of Euler's
totient function `Nat.totient` with Dedekind's function `ArithmeticFunction.dedekindPsi` and the
sum-of-divisors function `ArithmeticFunction.sigma 1`, together with an unbounded slow-scale
instantiation witness.

## Main declarations

- `Papers.arxiv_2608_19972.card_varPhiPsiSet_isBigO`,
  `Papers.arxiv_2608_19972.card_varPhiPsiSet_isLittleO`:
  variable-threshold bounds `|G_g(x)| = O((1 + g(x)^2) * x / (iterLog 3 x)^2)` (for positive
  non-decreasing `g : ℝ → ℝ` on `(0, ∞)`) and `|G_g(x)| = o(x)` (when `g =o[atTop] iterLog 3`).
- `Papers.arxiv_2608_19972.card_varPhiSigmaSet_isBigO`,
  `Papers.arxiv_2608_19972.card_varPhiSigmaSet_isLittleO`:
  variable-threshold bounds `|H_h(x)| = O((1 + h(x)^2) * x / (iterLog 3 x)^2)` (for positive
  non-decreasing `h : ℝ → ℝ` on `(0, ∞)`) and `|H_h(x)| = o(x)` (when `h =o[atTop] iterLog 3`).
- `Papers.arxiv_2608_19972.variable_threshold_exceptional_sets`: combined theorem pairing both
  `varPhiPsiSet` and `varPhiSigmaSet` variable-threshold estimates.
- `Papers.arxiv_2608_19972.sampleSlowScale`, `Papers.arxiv_2608_19972.sampleSlowScale_def`,
  `Papers.arxiv_2608_19972.sampleSlowScale_pos`,
  `Papers.arxiv_2608_19972.monotoneOn_sampleSlowScale`,
  `Papers.arxiv_2608_19972.sampleSlowScale_isLittleO_iterLog_three`,
  `Papers.arxiv_2608_19972.tendsto_sampleSlowScale_atTop`,
  `Papers.arxiv_2608_19972.card_varPhiPsiSet_sampleSlowScale_isLittleO`,
  `Papers.arxiv_2608_19972.card_varPhiSigmaSet_sampleSlowScale_isLittleO`: non-vacuity witness
  `t ↦ √(iterLog 3 (max t (exp (exp (exp 1)))))` jointly satisfying all hypotheses on a
  diverging scale.

## Source correspondence

- `main.tex` (`arXiv:2608.19972`):
  - Section 1 (`\label{thm-2}`, lines 280–317) and Section 4 (lines 1259–1575):
    `card_varPhiPsiSet_isBigO`, `card_varPhiPsiSet_isLittleO`, `card_varPhiSigmaSet_isBigO`,
    `card_varPhiSigmaSet_isLittleO`, `variable_threshold_exceptional_sets`.
-/

@[expose] public section

namespace Papers.arxiv_2608_19972

open Asymptotics Filter Finset
open scoped Topology

/-! ### Variable-threshold exceptional-set estimates -/

section VariableThreshold

private lemma exp_one_lt_exp_exp_exp_one :
    Real.exp 1 < Real.exp (Real.exp (Real.exp 1)) := by
  have h1 : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact Real.exp_lt_exp.mpr (h1.trans (Real.exp_lt_exp.mpr h1))

private lemma one_lt_of_exp_exp_exp_lt {x : ℝ} (hx : Real.exp (Real.exp (Real.exp 1)) < x) :
    1 < x := by
  have h1 : (1 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact h1.trans (exp_one_lt_exp_exp_exp_one.trans hx)

private lemma card_varPhiSet_isBigO_aux (f : ℕ → ℕ)
    (hf_pos : ∀ {n : ℕ}, 0 < n → 0 < f n)
    (hdiv : ∃ c₁ > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C * (x / (iterLog 3 x) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime → (p ^ a : ℝ) < c₁ * (iterLog 2 x / iterLog 3 x) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ f n)
    (hmom : ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) / (n : ℝ)) ^ 2 ≤ C * x)
    {g : ℝ → ℝ} (hg_pos : ∀ {t : ℝ}, 0 < t → 0 < g t)
    (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ ↦ (n : ℝ) / g (n : ℝ) ≤ (Nat.totient (f n) : ℝ))).card : ℝ))
      =O[atTop] (fun x : ℝ ↦ (1 + g x ^ 2) * x / (iterLog 3 x) ^ 2) := by
  obtain ⟨c₁, hc₁_pos, C_E, _, X₀, hX₀, hdiv_x⟩ := hdiv
  obtain ⟨C_f, _, hmom_x⟩ := hmom
  refine IsBigO.of_bound (C_E + 4 * C_f) ?_
  let y : ℝ → ℝ := fun x ↦ c₁ * (iterLog 2 x / iterLog 3 x)
  have hev_mert :
      ∀ᶠ x : ℝ in atTop,
        ∏ p ∈ Nat.primesBelow ⌈y x⌉₊, (1 - 1 / (p : ℝ)) < 1 / Real.log (y x) :=
    (tendsto_smallDivisorThreshold_atTop hc₁_pos).eventually
      eventually_prod_prime_lt_one_sub_inv_lt_inv_log
  have hev_half : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) * iterLog 3 x ≤ Real.log (y x) :=
    eventually_half_iterLog_three_le_log_smallDivisorThreshold hc₁_pos
  filter_upwards [eventually_ge_atTop X₀, hev_half, hev_mert] with x hxX₀ hhalf hmert
  have hx_exp : Real.exp (Real.exp (Real.exp 1)) < x := hX₀.trans_le hxX₀
  have hx1 : 1 < x := one_lt_of_exp_exp_exp_lt hx_exp
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have h3_gt1 : 1 < iterLog 3 x := one_lt_iterLog_three_of_exp_exp_exp_lt hx_exp
  have h3_pos : 0 < iterLog 3 x := zero_lt_one.trans h3_gt1
  have hlog_y_pos : 0 < Real.log (y x) := by linarith
  have hgx_pos : 0 < g x := hg_pos hx_pos
  obtain ⟨E, _, hE_card, hE_div⟩ := hdiv_x x hxX₀
  let S : Finset ℕ :=
    (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ (n : ℝ) / g (n : ℝ) ≤ (Nat.totient (f n) : ℝ))
  let B : Finset ℕ :=
    (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ Real.log (y x) / g x < (f n : ℝ) / (n : ℝ))
  have hS_sub : S ⊆ E ∪ B := by
    intro n hn
    by_cases hnE : n ∈ E
    · exact Finset.mem_union_left B hnE
    · refine Finset.mem_union_right E ?_
      rcases Finset.mem_filter.mp hn with ⟨hnI, hn_ineq⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hn_fl⟩
      have hn_pos : 0 < n := hn1
      have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hn_fl
      have hgn_pos : 0 < g (n : ℝ) := hg_pos hnr_pos
      have hgn_le_gx : g (n : ℝ) ≤ g x := hg_mono hnr_pos hx_pos hnx
      have hf_div : ∀ p : ℕ, p.Prime → (p : ℝ) < y x → p ∣ f n := by
        intro p hp hpy
        have hpa : (p : ℝ) ^ 1 < c₁ * (iterLog 2 x / iterLog 3 x) := by
          rw [pow_one]
          exact hpy
        simpa using (hE_div n hnI hnE p 1 hp hpa).2
      have hf_r_pos : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast hf_pos hn_pos
      have htot_le := totient_le_mul_prod_prime_lt (hf_pos hn_pos).ne' hf_div
      have htot_lt : (Nat.totient (f n) : ℝ) < (f n : ℝ) / Real.log (y x) := by
        calc
          (Nat.totient (f n) : ℝ)
              ≤ (f n : ℝ) * ∏ p ∈ Nat.primesBelow ⌈y x⌉₊, (1 - 1 / (p : ℝ)) := htot_le
          _ < (f n : ℝ) * (1 / Real.log (y x)) := mul_lt_mul_of_pos_left hmert hf_r_pos
          _ = (f n : ℝ) / Real.log (y x) := mul_one_div _ _
      have hdiv_g : (n : ℝ) / g x ≤ (n : ℝ) / g (n : ℝ) :=
        div_le_div_of_nonneg_left hnr_pos.le hgn_pos hgn_le_gx
      have hlt_gx : (n : ℝ) / g x < (f n : ℝ) / Real.log (y x) :=
        hdiv_g.trans_lt (hn_ineq.trans_lt htot_lt)
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      rw [div_lt_div_iff₀ hgx_pos hnr_pos]
      rw [div_lt_div_iff₀ hgx_pos hlog_y_pos] at hlt_gx
      simpa only [mul_comm (n : ℝ)] using hlt_gx
  have hS_card : (S.card : ℝ) ≤ (E.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_union_le E B)
  have hB_sum_lb :
      (B.card : ℝ) * (Real.log (y x) / g x) ^ 2 ≤ ∑ n ∈ B, ((f n : ℝ) / (n : ℝ)) ^ 2 := by
    calc
      (B.card : ℝ) * (Real.log (y x) / g x) ^ 2
          = ∑ _ ∈ B, (Real.log (y x) / g x) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, ((f n : ℝ) / (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hlt := (Finset.mem_filter.mp hn).2
          exact pow_le_pow_left₀ (div_pos hlog_y_pos hgx_pos).le hlt.le 2
  have hB_sum_ub : ∑ n ∈ B, ((f n : ℝ) / (n : ℝ)) ^ 2 ≤ C_f * x := by
    have hsub : B ⊆ Finset.Icc 1 ⌊x⌋₊ := Finset.filter_subset _ _
    calc
      ∑ n ∈ B, ((f n : ℝ) / (n : ℝ)) ^ 2
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((f n : ℝ) / (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ C_f * x := hmom_x x hx1.le
  have hthr_pos : 0 < (1 / 2 : ℝ) * iterLog 3 x / g x :=
    div_pos (mul_pos (by norm_num) h3_pos) hgx_pos
  have hthr_le : (1 / 2 : ℝ) * iterLog 3 x / g x ≤ Real.log (y x) / g x :=
    div_le_div_of_nonneg_right hhalf hgx_pos.le
  have hthr_sq_le : ((1 / 2 : ℝ) * iterLog 3 x / g x) ^ 2 ≤ (Real.log (y x) / g x) ^ 2 :=
    pow_le_pow_left₀ hthr_pos.le hthr_le 2
  have hB_mul_le : (B.card : ℝ) * ((1 / 2 : ℝ) * iterLog 3 x / g x) ^ 2 ≤ C_f * x :=
    (mul_le_mul_of_nonneg_left hthr_sq_le (Nat.cast_nonneg _)).trans
      (hB_sum_lb.trans hB_sum_ub)
  have hB_card : (B.card : ℝ) ≤ 4 * C_f * (g x ^ 2 * x / (iterLog 3 x) ^ 2) := by
    have hdiv_le : (B.card : ℝ) ≤ (C_f * x) / ((1 / 2 : ℝ) * iterLog 3 x / g x) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hthr_pos)).mpr hB_mul_le
    refine hdiv_le.trans_eq ?_
    field_simp [h3_pos.ne', hgx_pos.ne']
    ring
  let T : ℝ := (1 + g x ^ 2) * x / (iterLog 3 x) ^ 2
  have hT_nonneg : 0 ≤ T := by positivity
  have hbase_le : x / (iterLog 3 x) ^ 2 ≤ T := by
    dsimp [T]
    have h1 : 1 ≤ 1 + g x ^ 2 := by linarith [sq_nonneg (g x)]
    have hx_div_nn : 0 ≤ x / (iterLog 3 x) ^ 2 := by positivity
    calc
      x / (iterLog 3 x) ^ 2 = 1 * (x / (iterLog 3 x) ^ 2) := (one_mul _).symm
      _ ≤ (1 + g x ^ 2) * (x / (iterLog 3 x) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hx_div_nn
      _ = (1 + g x ^ 2) * x / (iterLog 3 x) ^ 2 := mul_div_assoc' _ _ _
  have hgx_le : g x ^ 2 * x / (iterLog 3 x) ^ 2 ≤ T := by
    dsimp [T]
    have h1 : g x ^ 2 ≤ 1 + g x ^ 2 := by linarith
    have hx_div_nn : 0 ≤ x / (iterLog 3 x) ^ 2 := by positivity
    calc
      g x ^ 2 * x / (iterLog 3 x) ^ 2 = g x ^ 2 * (x / (iterLog 3 x) ^ 2) :=
        (mul_div_assoc' _ _ _).symm
      _ ≤ (1 + g x ^ 2) * (x / (iterLog 3 x) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hx_div_nn
      _ = (1 + g x ^ 2) * x / (iterLog 3 x) ^ 2 := mul_div_assoc' _ _ _
  have hE_le : (E.card : ℝ) ≤ C_E * T := by
    have hCE_nn : 0 ≤ C_E := by
      have : (0 : ℝ) ≤ C_E * (x / (iterLog 3 x) ^ 2) :=
        (Nat.cast_nonneg E.card).trans hE_card
      exact nonneg_of_mul_nonneg_left this (div_pos hx_pos (sq_pos_of_pos h3_pos))
    exact hE_card.trans (mul_le_mul_of_nonneg_left hbase_le hCE_nn)
  have hB_le : (B.card : ℝ) ≤ (4 * C_f) * T := by
    have hCf_nn : 0 ≤ 4 * C_f := by
      have h0 : 0 ≤ C_f * x := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hmom_x x hx1.le)
      linarith [nonneg_of_mul_nonneg_left h0 hx_pos]
    exact hB_card.trans (mul_le_mul_of_nonneg_left hgx_le hCf_nn)
  have hS_le : (S.card : ℝ) ≤ (C_E + 4 * C_f) * T := by
    calc
      (S.card : ℝ) ≤ (E.card : ℝ) + (B.card : ℝ) := hS_card
      _ ≤ C_E * T + (4 * C_f) * T := add_le_add hE_le hB_le
      _ = (C_E + 4 * C_f) * T := (add_mul _ _ _).symm
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hT_nonneg]
  exact hS_le

private lemma scale_div_iterLog_three_sq_isLittleO {u : ℝ → ℝ}
    (hu_littleO : u =o[atTop] iterLog 3) :
    (fun x : ℝ ↦ (1 + u x ^ 2) * x / (iterLog 3 x) ^ 2) =o[atTop] (fun x : ℝ ↦ x) := by
  have ht3 : Tendsto (iterLog 3) atTop atTop := tendsto_iterLog_atTop 3
  have ht3_sq : Tendsto (fun x : ℝ ↦ (iterLog 3 x) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht3
  have ht_inv : Tendsto (fun x : ℝ ↦ 1 / (iterLog 3 x) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht3_sq
  have ht_u : Tendsto (fun x : ℝ ↦ (u x / iterLog 3 x) ^ 2) atTop (𝓝 0) := by
    simpa using (hu_littleO.tendsto_div_nhds_zero).pow 2
  have ht_coeff :
      Tendsto (fun x : ℝ ↦ 1 / (iterLog 3 x) ^ 2 + (u x / iterLog 3 x) ^ 2) atTop (𝓝 0) := by
    simpa using ht_inv.add ht_u
  have ho_coeff :
      (fun x : ℝ ↦ 1 / (iterLog 3 x) ^ 2 + (u x / iterLog 3 x) ^ 2) =o[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr ht_coeff
  have ho_mul := ho_coeff.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) atTop)
  refine ho_mul.congr' ?_ (Eventually.of_forall fun x ↦ one_mul x)
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
  have h3_ne : iterLog 3 x ≠ 0 :=
    (zero_lt_one.trans (one_lt_iterLog_three_of_exp_exp_exp_lt hx)).ne'
  field_simp [h3_ne]

/-- Variable-threshold `O`-bound for `varPhiPsiSet`: if `g : ℝ → ℝ` is positive and
non-decreasing on `(0, ∞)` (noting the `o(iterLog 3)` growth hypothesis is needed only for the
subsequent `o(x)` deduction), then `|G_g(x)| = O((1 + g(x)^2) * x / (iterLog 3 x)^2)` as `x → +∞`.
-/
theorem card_varPhiPsiSet_isBigO {g : ℝ → ℝ} (hg_pos : ∀ {t : ℝ}, 0 < t → 0 < g t)
    (hg_mono : MonotoneOn g (Set.Ioi 0)) :
    (fun x : ℝ ↦ ((varPhiPsiSet g x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ (1 + g x ^ 2) * x / (iterLog 3 x) ^ 2) := by
  have hmain :=
    card_varPhiSet_isBigO_aux ArithmeticFunction.dedekindPsi
      (fun hn ↦ dedekindPsi_pos hn) div_lemma second_moment_dedekindPsi_le hg_pos hg_mono
  refine hmain.congr_left fun x ↦ ?_
  rw [varPhiPsiSet_def]

/-- Variable-threshold `o(x)` density-zero bound for `varPhiPsiSet`: if `g : ℝ → ℝ` is positive
and non-decreasing on `(0, ∞)` and satisfies `g = o(iterLog 3)`, then `|G_g(x)| = o(x)` as
`x → +∞`. -/
theorem card_varPhiPsiSet_isLittleO {g : ℝ → ℝ} (hg_pos : ∀ {t : ℝ}, 0 < t → 0 < g t)
    (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_littleO : g =o[atTop] iterLog 3) :
    (fun x : ℝ ↦ ((varPhiPsiSet g x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  (card_varPhiPsiSet_isBigO hg_pos hg_mono).trans_isLittleO
    (scale_div_iterLog_three_sq_isLittleO hg_littleO)

/-- Variable-threshold `O`-bound for `varPhiSigmaSet`: if `h : ℝ → ℝ` is positive and
non-decreasing on `(0, ∞)` (noting the `o(iterLog 3)` growth hypothesis is needed only for the
subsequent `o(x)` deduction), then `|H_h(x)| = O((1 + h(x)^2) * x / (iterLog 3 x)^2)` as `x → +∞`.
-/
theorem card_varPhiSigmaSet_isBigO {h : ℝ → ℝ} (hh_pos : ∀ {t : ℝ}, 0 < t → 0 < h t)
    (hh_mono : MonotoneOn h (Set.Ioi 0)) :
    (fun x : ℝ ↦ ((varPhiSigmaSet h x).card : ℝ)) =O[atTop]
      (fun x : ℝ ↦ (1 + h x ^ 2) * x / (iterLog 3 x) ^ 2) := by
  have hmain :=
    card_varPhiSet_isBigO_aux (ArithmeticFunction.sigma 1)
      (fun hn ↦ hn.trans_le (self_le_sigma_one _)) div_lemma1 second_moment_sigma_one_le
      hh_pos hh_mono
  refine hmain.congr_left fun x ↦ ?_
  rw [varPhiSigmaSet_def]

/-- Variable-threshold `o(x)` density-zero bound for `varPhiSigmaSet`: if `h : ℝ → ℝ` is positive
and non-decreasing on `(0, ∞)` and satisfies `h = o(iterLog 3)`, then `|H_h(x)| = o(x)` as
`x → +∞`. -/
theorem card_varPhiSigmaSet_isLittleO {h : ℝ → ℝ} (hh_pos : ∀ {t : ℝ}, 0 < t → 0 < h t)
    (hh_mono : MonotoneOn h (Set.Ioi 0)) (hh_littleO : h =o[atTop] iterLog 3) :
    (fun x : ℝ ↦ ((varPhiSigmaSet h x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  (card_varPhiSigmaSet_isBigO hh_pos hh_mono).trans_isLittleO
    (scale_div_iterLog_three_sq_isLittleO hh_littleO)

/-- Combined variable-threshold exceptional-set theorem for `varPhiPsiSet` and
`varPhiSigmaSet`: for positive non-decreasing `g, h : ℝ → ℝ` on `(0, ∞)` satisfying
`g = o(iterLog 3)` and `h = o(iterLog 3)`, both `|G_g(x)| = O((1 + g(x)^2) * x / (iterLog 3 x)^2) =
o(x)` and `|H_h(x)| = O((1 + h(x)^2) * x / (iterLog 3 x)^2) = o(x)` hold as `x → +∞`. -/
theorem variable_threshold_exceptional_sets {g h : ℝ → ℝ}
    (hg_pos : ∀ {t : ℝ}, 0 < t → 0 < g t) (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hg_littleO : g =o[atTop] iterLog 3)
    (hh_pos : ∀ {t : ℝ}, 0 < t → 0 < h t) (hh_mono : MonotoneOn h (Set.Ioi 0))
    (hh_littleO : h =o[atTop] iterLog 3) :
    ((fun x : ℝ ↦ ((varPhiPsiSet g x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ (1 + g x ^ 2) * x / (iterLog 3 x) ^ 2)) ∧
      ((fun x : ℝ ↦ ((varPhiPsiSet g x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x)) ∧
      ((fun x : ℝ ↦ ((varPhiSigmaSet h x).card : ℝ)) =O[atTop]
        (fun x : ℝ ↦ (1 + h x ^ 2) * x / (iterLog 3 x) ^ 2)) ∧
      ((fun x : ℝ ↦ ((varPhiSigmaSet h x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x)) :=
  ⟨card_varPhiPsiSet_isBigO hg_pos hg_mono,
    card_varPhiPsiSet_isLittleO hg_pos hg_mono hg_littleO,
    card_varPhiSigmaSet_isBigO hh_pos hh_mono,
    card_varPhiSigmaSet_isLittleO hh_pos hh_mono hh_littleO⟩

end VariableThreshold

/-! ### Non-vacuity instantiation witness on a diverging slow scale -/

section NonVacuityWitness

/-- Concrete diverging slow-scale witness `t ↦ √(iterLog 3 (max t (exp (exp (exp 1)))))`
satisfying all variable-threshold hypotheses on `(0, ∞)`. -/
noncomputable def sampleSlowScale (t : ℝ) : ℝ :=
  Real.sqrt (iterLog 3 (max t (Real.exp (Real.exp (Real.exp 1)))))

/-- Definitional formula for `sampleSlowScale`. -/
theorem sampleSlowScale_def (t : ℝ) :
    sampleSlowScale t =
      Real.sqrt (iterLog 3 (max t (Real.exp (Real.exp (Real.exp 1))))) := rfl

private lemma iterLog_three_exp_exp_exp_one :
    iterLog 3 (Real.exp (Real.exp (Real.exp 1))) = 1 := by
  rw [iterLog_three, Real.log_exp, Real.log_exp, Real.log_exp]

private lemma one_le_iterLog_three_max_exp (t : ℝ) :
    1 ≤ iterLog 3 (max t (Real.exp (Real.exp (Real.exp 1)))) := by
  simpa [iterLog_three_exp_exp_exp_one] using
    iterLog_three_le_iterLog_three exp_one_lt_exp_exp_exp_one (le_max_right t _)

/-- Strict positivity `0 < sampleSlowScale t` for all `t : ℝ`. -/
theorem sampleSlowScale_pos (t : ℝ) : 0 < sampleSlowScale t := by
  rw [sampleSlowScale_def]
  exact Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_iterLog_three_max_exp t))

/-- Monotonicity of `sampleSlowScale` on `(0, ∞)`. -/
theorem monotoneOn_sampleSlowScale : MonotoneOn sampleSlowScale (Set.Ioi 0) := by
  intro a _ b _ hab
  rw [sampleSlowScale_def, sampleSlowScale_def]
  refine Real.sqrt_le_sqrt (iterLog_three_le_iterLog_three ?_ (max_le_max_right _ hab))
  exact exp_one_lt_exp_exp_exp_one.trans_le (le_max_right _ _)

/-- Asymptotic growth bound `sampleSlowScale =o[atTop] iterLog 3`. -/
theorem sampleSlowScale_isLittleO_iterLog_three : sampleSlowScale =o[atTop] iterLog 3 := by
  have ht_inv : Tendsto (fun x : ℝ ↦ 1 / Real.sqrt (iterLog 3 x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_iterLog_atTop 3))
  have ht_div : Tendsto (fun x : ℝ ↦ sampleSlowScale x / iterLog 3 x) atTop (𝓝 0) := by
    refine ht_inv.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
    have h3_pos : 0 < iterLog 3 x :=
      zero_lt_one.trans (one_lt_iterLog_three_of_exp_exp_exp_lt hx)
    have hsqrt_pos : 0 < Real.sqrt (iterLog 3 x) := Real.sqrt_pos.mpr h3_pos
    rw [sampleSlowScale_def, max_eq_left hx.le]
    calc
      1 / Real.sqrt (iterLog 3 x)
          = Real.sqrt (iterLog 3 x) / (Real.sqrt (iterLog 3 x) ^ 2) := by
            field_simp [hsqrt_pos.ne']
      _ = Real.sqrt (iterLog 3 x) / iterLog 3 x := by rw [Real.sq_sqrt h3_pos.le]
  refine Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ht_div
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx h0
  linarith [one_lt_iterLog_three_of_exp_exp_exp_lt hx]

/-- Divergence `sampleSlowScale t → +∞` as `t → +∞`, confirming `sampleSlowScale` is unbounded. -/
theorem tendsto_sampleSlowScale_atTop : Tendsto sampleSlowScale atTop atTop := by
  have ht_sqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (iterLog 3 t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_iterLog_atTop 3)
  refine ht_sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with t ht
  rw [sampleSlowScale_def, max_eq_left ht.le]

/-- Non-vacuity instantiation of `card_varPhiPsiSet_isLittleO` at `sampleSlowScale`. -/
theorem card_varPhiPsiSet_sampleSlowScale_isLittleO :
    (fun x : ℝ ↦ ((varPhiPsiSet sampleSlowScale x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  card_varPhiPsiSet_isLittleO (fun {t} _ ↦ sampleSlowScale_pos t) monotoneOn_sampleSlowScale
    sampleSlowScale_isLittleO_iterLog_three

/-- Non-vacuity instantiation of `card_varPhiSigmaSet_isLittleO` at `sampleSlowScale`. -/
theorem card_varPhiSigmaSet_sampleSlowScale_isLittleO :
    (fun x : ℝ ↦ ((varPhiSigmaSet sampleSlowScale x).card : ℝ)) =o[atTop] (fun x : ℝ ↦ x) :=
  card_varPhiSigmaSet_isLittleO (fun {t} _ ↦ sampleSlowScale_pos t) monotoneOn_sampleSlowScale
    sampleSlowScale_isLittleO_iterLog_three

end NonVacuityWitness

end Papers.arxiv_2608_19972

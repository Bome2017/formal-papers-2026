module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21107.ClosedFormulas
public import Papers.arxiv_2604_21107.PalindromesAndChiral

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Central Limit Theorem for Signatures of 2-Bridge Knots

This module formalizes the Ernst–Sumners counting formula (Theorem 2.1), the even- and
odd-crossing central limit theorems for 2-bridge word representations (Theorem 4.2), and the main
central limit theorem for 2-bridge knots (Theorem 1.1) of
Baker–Cohen–Dam–Felber–Madras–Saha–Thackrah (`arXiv:2604.21107`), proved entirely under standard
Lean axioms:

1. Positivity of `|T(c)|` and `|K(c)|`, the four-case Ernst–Sumners closed formula for `|K(c)|`,
   and the asymptotic normalization ratios for `|T(c)|`, `|K(c)|`, and `|T_p(c)|`.
2. The cumulative binomial expansion `cumSigCount_even_eq_sum_binCum`, the summands `rhoTerm`,
   convergence of each summand via De Moivre–Laplace, geometric-series tail control, and the even
   subsequence CLT `tendsto_cumSigCount_even`.
3. The cumulative odd-plus-even binomial identity `cumSigCount_odd_add_even_eq_binCum`, limits of
   the auxiliary sequences `oddTermA` and `oddTermB`, the odd subsequence CLT
   `tendsto_cumSigCount_odd`, and Theorem 4.2 (`clt_twoBridgeSet`).
4. The Burnside-averaged comparison bound, Theorem 1.1 in three complementary forms
   (`clt_avgKnotSig`, `clt_chiralKnotSig`, and `clt_absKnotSig`), and an explicit non-vacuity
   verification at crossing number `10`.
-/

public section

namespace Papers.arxiv_2604_21107

open Filter
open scoped Topology

/-! ### Private Convergence Helpers -/

private theorem sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem tendsto_of_even_odd {f : ℕ → ℝ} {L : ℝ}
    (heven : Tendsto (fun m : ℕ ↦ f (2 * m)) atTop (𝓝 L))
    (hodd : Tendsto (fun m : ℕ ↦ f (2 * m + 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := heven ε hε
  obtain ⟨N₁, hN₁⟩ := hodd ε hε
  refine ⟨max (2 * N₀) (2 * N₁ + 1), fun c hc ↦ ?_⟩
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]
    exact hN₀ m (by omega)
  · exact hN₁ m (by omega)

private theorem tendsto_of_eventually_le_ge_continuous {f l : ℕ → ℝ} {u : ℝ → ℕ → ℝ} {g : ℝ → ℝ}
    {L : ℝ} (hl : Tendsto l atTop (𝓝 L))
    (hge : ∀ᶠ n in atTop, l n ≤ f n)
    (hle : ∀ δ > 0, ∀ᶠ n in atTop, f n ≤ u δ n)
    (hu : ∀ δ > 0, Tendsto (u δ) atTop (𝓝 (g δ)))
    (hg : ContinuousAt g 0) (hg0 : g 0 = L) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (half_pos hε)
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hgδ : g δ < L + ε / 2 := by
    have hdist : dist (g δ) (g 0) < ε / 2 := by
      apply hcont
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      dsimp [δ]
      linarith
    rw [hg0, Real.dist_eq, abs_lt] at hdist
    linarith
  have hlow : ∀ᶠ n in atTop, L - ε < l n := hl.eventually (Ioi_mem_nhds (by linarith))
  have hhigh : ∀ᶠ n in atTop, u δ n < L + ε := (hu δ hδ).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlow.and (hge.and ((hle δ hδ).and hhigh)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨h1, h2, h3, h4⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem eventually_linear_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0 < a * (m : ℝ) + b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|b| / a + 1)
  filter_upwards [Filter.eventually_ge_atTop N] with m hm
  have hmR : |b| / a + 1 < (m : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hm)
  have hmul : |b| + a < a * (m : ℝ) := by
    have := mul_lt_mul_of_pos_left hmR ha
    field_simp [ha.ne'] at this
    linarith
  linarith [neg_abs_le b]

private theorem tendsto_sqrt_linear_ratio {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (a * (m : ℝ) + b) / Real.sqrt (a * (m : ℝ) + d))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun m : ℕ ↦ a + b * (m : ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (hinv.const_mul b)
  have hden : Tendsto (fun m : ℕ ↦ a + d * (m : ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (hinv.const_mul d)
  have hquot : Tendsto (fun m : ℕ ↦ (a + b * (m : ℝ)⁻¹) / (a + d * (m : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := hnum.div hden ha.ne'
    rwa [div_self ha.ne'] at h
  have hsqrt :
      Tendsto (fun m : ℕ ↦ Real.sqrt ((a + b * (m : ℝ)⁻¹) / (a + d * (m : ℝ)⁻¹)))
        atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hquot
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_linear_pos ha b,
    eventually_linear_pos ha d] with m hm hbn hdn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : (a + b * (m : ℝ)⁻¹) / (a + d * (m : ℝ)⁻¹) = (a * (m : ℝ) + b) / (a * (m : ℝ) + d) := by
    field_simp [hm_pos.ne']
  rw [heq, Real.sqrt_div hbn.le]

private theorem tendsto_inv_sqrt_linear {a : ℝ} (ha : 0 < a) (d : ℝ) :
    Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (a * (m : ℝ) + d)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun m : ℕ ↦ a * (m : ℝ) + d) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (a * (m : ℝ) + d)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlin ((max B 0) ^ 2)
    refine ⟨N, fun m hm ↦ ?_⟩
    calc
      B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt (a * (m : ℝ) + d) := Real.sqrt_le_sqrt (hN m hm)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt

private theorem tendsto_sum_range {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ i, Tendsto (fun m ↦ f i m) atTop (𝓝 (L i))) (K : ℕ) :
    Tendsto (fun m ↦ ∑ i ∈ Finset.range K, f i m) atTop (𝓝 (∑ i ∈ Finset.range K, L i)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simpa only [Finset.sum_range_succ] using ih.add (hf K)

/-! ### 1. Ernst–Sumners Counting Formula and Asymptotic Ratios -/

/-- For every crossing number `c ≥ 3`, the set `T(c)` of 2-bridge word representations is
nonempty. -/
theorem card_twoBridgeSet_pos {c : ℕ} (hc : 3 ≤ c) : 0 < (twoBridgeSet c).card := by
  rw [card_twoBridgeSet_eq_jacobsthal (by omega)]
  exact jacobsthal_pos (by omega)

/-- For every crossing number `c ≥ 3`, the set `K(c)` of unoriented 2-bridge knots is nonempty. -/
theorem card_twoBridgeK_pos {c : ℕ} (hc : 3 ≤ c) : 0 < (twoBridgeK c).card := by
  have hK := two_mul_card_twoBridgeK c
  have hT := card_twoBridgeSet_pos hc
  omega

/-- Integer-scaled Ernst–Sumners four-case formula for `3 * |K(c)|` modulo `4`. -/
theorem three_mul_card_twoBridgeK_mod_four {c : ℕ} (hc : 3 ≤ c) :
    (3 : ℤ) * ((twoBridgeK c).card : ℤ) =
      if c % 4 = 0 then (2 : ℤ) ^ (c - 3) + (2 : ℤ) ^ ((c - 4) / 2)
      else if c % 4 = 1 then (2 : ℤ) ^ (c - 3) + (2 : ℤ) ^ ((c - 3) / 2)
      else if c % 4 = 2 then (2 : ℤ) ^ (c - 3) + (2 : ℤ) ^ ((c - 4) / 2) - 1
      else (2 : ℤ) ^ (c - 3) + (2 : ℤ) ^ ((c - 3) / 2) + 1 := by
  have h6 : (6 : ℤ) * ((twoBridgeK c).card : ℤ) =
      ((2 : ℤ) ^ (c - 2) - (-1 : ℤ) ^ (c - 2)) +
        ((2 : ℤ) ^ ((c - 1) / 2) - (-1 : ℤ) ^ ((c - 1) / 2)) := by
    have hK : (2 : ℤ) * ((twoBridgeK c).card : ℤ) =
        ((twoBridgeSet c).card : ℤ) + ((twoBridgePalindromes c).card : ℤ) := by
      exact_mod_cast two_mul_card_twoBridgeK c
    rw [card_twoBridgeSet_eq_jacobsthal (by omega),
      card_twoBridgePalindromes_eq_jacobsthal hc] at hK
    have hJ1 := three_mul_jacobsthal_int (c - 2)
    have hJ2 := three_mul_jacobsthal_int ((c - 1) / 2)
    linarith
  have h2pow : (2 : ℤ) ^ (c - 2) = 2 * (2 : ℤ) ^ (c - 3) := by
    rw [show c - 2 = (c - 3) + 1 by omega, pow_succ]; ring
  rcases (show c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · simp only [h0, ↓reduceIte]
    have hhalf : (2 : ℤ) ^ ((c - 1) / 2) = 2 * (2 : ℤ) ^ ((c - 4) / 2) := by
      rw [show (c - 1) / 2 = (c - 4) / 2 + 1 by omega, pow_succ]; ring
    rw [h2pow, hhalf, Even.neg_one_pow ⟨2 * (c / 4) - 1, by omega⟩,
      Odd.neg_one_pow ⟨c / 4 - 1, by omega⟩] at h6
    linarith
  · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hhalf : (2 : ℤ) ^ ((c - 1) / 2) = 2 * (2 : ℤ) ^ ((c - 3) / 2) := by
      rw [show (c - 1) / 2 = (c - 3) / 2 + 1 by omega, pow_succ]; ring
    rw [h2pow, hhalf, Odd.neg_one_pow ⟨2 * (c / 4) - 1, by omega⟩,
      Even.neg_one_pow ⟨c / 4, by omega⟩] at h6
    linarith
  · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hhalf : (2 : ℤ) ^ ((c - 1) / 2) = 2 * (2 : ℤ) ^ ((c - 4) / 2) := by
      rw [show (c - 1) / 2 = (c - 4) / 2 + 1 by omega, pow_succ]; ring
    rw [h2pow, hhalf, Even.neg_one_pow ⟨2 * (c / 4), by omega⟩,
      Even.neg_one_pow ⟨c / 4, by omega⟩] at h6
    linarith
  · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hhalf : (2 : ℤ) ^ ((c - 1) / 2) = 2 * (2 : ℤ) ^ ((c - 3) / 2) := by
      rw [show (c - 1) / 2 = (c - 3) / 2 + 1 by omega, pow_succ]; ring
    rw [h2pow, hhalf, Odd.neg_one_pow ⟨2 * (c / 4), by omega⟩,
      Odd.neg_one_pow ⟨c / 4, by omega⟩] at h6
    linarith

/-- The Ernst–Sumners closed-form counting formula for the number `|K(c)|` of unoriented 2-bridge
knots of crossing number `c ≥ 3`. -/
theorem card_twoBridgeK_ernst_sumners {c : ℕ} (hc : 3 ≤ c) :
    ((twoBridgeK c).card : ℝ) =
      if c % 4 = 0 then ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2)) / 3
      else if c % 4 = 1 then ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2)) / 3
      else if c % 4 = 2 then ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1) / 3
      else ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1) / 3 := by
  have h := three_mul_card_twoBridgeK_mod_four hc
  have hR : (3 : ℝ) * ((twoBridgeK c).card : ℝ) =
      if c % 4 = 0 then (2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2)
      else if c % 4 = 1 then (2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2)
      else if c % 4 = 2 then (2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 4) / 2) - 1
      else (2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1 := by
    split_ifs at h ⊢ <;> exact_mod_cast h
  split_ifs at hR ⊢ <;> linarith

/-- Asymptotic normalization limit `2 ^ c / |T(c)| → 12` as `c → ∞`. -/
theorem tendsto_two_pow_div_card_twoBridgeSet :
    Tendsto (fun c : ℕ ↦ (2 : ℝ) ^ c / ((twoBridgeSet c).card : ℝ)) atTop (𝓝 12) := by
  refine tendsto_two_pow_div_jacobsthal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with c hc
  rw [card_twoBridgeSet_eq_jacobsthal hc]

/-- Consecutive even-to-odd crossing-number cardinality ratio `|T(2 m + 2)| / |T(2 m + 1)| → 2`. -/
theorem tendsto_card_twoBridgeSet_even_div_odd :
    Tendsto
      (fun m : ℕ ↦ ((twoBridgeSet (2 * m + 2)).card : ℝ) / ((twoBridgeSet (2 * m + 1)).card : ℝ))
      atTop (𝓝 2) := by
  refine tendsto_jacobsthal_succ_div.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [card_twoBridgeSet_eq_jacobsthal (by omega), card_twoBridgeSet_eq_jacobsthal (by omega),
    show 2 * m + 2 - 2 = 2 * m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega]

/-- Asymptotic equivalence `|T(c)| / (2 * |K(c)|) → 1` as `c → ∞`. -/
theorem tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK :
    Tendsto (fun c : ℕ ↦ ((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)))
      atTop (𝓝 1) := by
  refine tendsto_jacobsthal_div_add_half.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with c hc
  have hK : (2 : ℝ) * ((twoBridgeK c).card : ℝ) =
      ((twoBridgeSet c).card : ℝ) + ((twoBridgePalindromes c).card : ℝ) := by
    exact_mod_cast two_mul_card_twoBridgeK c
  rw [hK, card_twoBridgeSet_eq_jacobsthal (by omega), card_twoBridgePalindromes_eq_jacobsthal hc]

/-- Palindromes are asymptotically negligible: `|T_p(c)| / (2 * |K(c)|) → 0` as `c → ∞`. -/
theorem tendsto_card_twoBridgePalindromes_div_two_mul_card_twoBridgeK :
    Tendsto (fun c : ℕ ↦ ((twoBridgePalindromes c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)))
      atTop (𝓝 0) := by
  have hlim :
      Tendsto (fun c : ℕ ↦ (1 : ℝ) - ((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)))
        atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with c hc
  have hK_pos : (0 : ℝ) < ((twoBridgeK c).card : ℝ) := Nat.cast_pos.mpr (card_twoBridgeK_pos hc)
  have hK : (2 : ℝ) * ((twoBridgeK c).card : ℝ) =
      ((twoBridgeSet c).card : ℝ) + ((twoBridgePalindromes c).card : ℝ) := by
    exact_mod_cast two_mul_card_twoBridgeK c
  have h2K_ne : (2 : ℝ) * ((twoBridgeK c).card : ℝ) ≠ 0 := by positivity
  field_simp [h2K_ne]
  linarith

/-! ### 2. Even Subsequence Central Limit Theorem -/

/-- Exact cumulative binomial expansion for even crossing numbers `2 * m` at nonpositive even
thresholds `2 * n`. -/
theorem cumSigCount_even_eq_sum_binCum {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (hn : n ≤ 0) :
    cumSigCount (2 * m) ((2 * n : ℤ) : ℝ) =
      ∑ i ∈ Finset.range ((m : ℤ) + n - 1).toNat,
        binCum (2 * m - 2 * i - 4) (((m : ℤ) + n - (i : ℤ) - 2 : ℤ) : ℝ) := by
  classical
  rw [cumSigCount_eq_sum_sigCount]
  by_cases hlow : (m : ℤ) + n - 1 ≤ 0
  · rw [Int.toNat_of_nonpos hlow, Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hσ_le : σ ≤ 2 * n := by exact_mod_cast (Finset.mem_filter.mp hσ).2
    rcases Int.even_or_odd σ with ⟨r, rfl⟩ | hodd
    · rw [show r + r = 2 * r by omega]
      exact sigCount_even_eq_zero_of_gt hm (by omega)
    · exact sigCount_eq_zero_of_odd hodd
  · push Not at hlow
    have hstep1 :
        ∑ σ ∈ (Finset.Icc (-(2 * m : ℕ) : ℤ) (2 * m : ℕ)).filter
            (fun σ : ℤ ↦ (σ : ℝ) ≤ ((2 * n : ℤ) : ℝ)), sigCount (2 * m) σ =
          ∑ r ∈ Finset.Icc (-(m : ℤ) + 2) n, sigCount (2 * m) (2 * r) := by
      have himg :
          ∑ r ∈ Finset.Icc (-(m : ℤ) + 2) n, sigCount (2 * m) (2 * r) =
            ∑ σ ∈ (Finset.Icc (-(m : ℤ) + 2) n).image (fun r : ℤ ↦ 2 * r),
              sigCount (2 * m) σ := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      rw [himg]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨r, hr, rfl⟩
        rw [Finset.mem_Icc] at hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact_mod_cast (show 2 * r ≤ 2 * n by omega)
      · intro σ hσ hnot
        have hσ_le : σ ≤ 2 * n := by exact_mod_cast (Finset.mem_filter.mp hσ).2
        rcases Int.even_or_odd σ with ⟨r, rfl⟩ | hodd
        · rw [show r + r = 2 * r by omega]
          refine sigCount_even_eq_zero_of_gt hm ?_
          by_contra hle'
          exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr (by omega), by omega⟩)
        · exact sigCount_eq_zero_of_odd hodd
    rw [hstep1]
    have hstep2 :
        ∑ r ∈ Finset.Icc (-(m : ℤ) + 2) n, sigCount (2 * m) (2 * r) =
          ∑ r ∈ Finset.Icc (-(m : ℤ) + 2) n,
            ∑ i ∈ Finset.range ((m : ℤ) + n - 1).toNat,
              if i < ((m : ℤ) + r - 1).toNat then
                Nat.choose (2 * m - 4 - 2 * i) ((m : ℤ) + r - 2 - i).toNat
              else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [sigCount_even_eq_sum_range_of_nonpos hm (by omega), ← Finset.sum_filter]
      congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    set u : ℕ := ((m : ℤ) + n - (i : ℤ) - 2).toNat
    have huR : (u : ℝ) = (((m : ℤ) + n - (i : ℤ) - 2 : ℤ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega) : (u : ℤ) = (m : ℤ) + n - (i : ℤ) - 2)
    have hbin :
        binCum (2 * m - 2 * i - 4) (((m : ℤ) + n - (i : ℤ) - 2 : ℤ) : ℝ) =
          ∑ j ∈ Finset.range (u + 1), Nat.choose (2 * m - 2 * i - 4) j := by
      rw [← huR, binCum_eq_sum_range_add_one, min_eq_right (by omega)]
    rw [hbin, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ ((m : ℤ) + r - 2 - (i : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hIcc, hlt⟩
      rw [Finset.mem_Icc] at hIcc; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h
      rcases Finset.mem_filter.mp hr₁ with ⟨_, hlt₁⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨_, hlt₂⟩
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨(j : ℤ) - (m : ℤ) + 2 + (i : ℤ), Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro r _; congr 1; omega

/-- Normalized cumulative binomial summand `ρ(m, i, n)` appearing in the even crossing-number
expansion. -/
noncomputable def rhoTerm (m i : ℕ) (n : ℤ) : ℝ :=
  (binCum (2 * m - 2 * i - 4) (((m : ℤ) + n - (i : ℤ) - 2 : ℤ) : ℝ) : ℝ) /
    (2 : ℝ) ^ (2 * m - 2 * i - 4)

/-- Definitional equation for `rhoTerm`. -/
theorem rhoTerm_def (m i : ℕ) (n : ℤ) :
    rhoTerm m i n =
      (binCum (2 * m - 2 * i - 4) (((m : ℤ) + n - (i : ℤ) - 2 : ℤ) : ℝ) : ℝ) /
        (2 : ℝ) ^ (2 * m - 2 * i - 4) := by
  rfl

private theorem rhoTerm_nonneg (m i : ℕ) (n : ℤ) : 0 ≤ rhoTerm m i n := by
  rw [rhoTerm_def]; positivity

private theorem rhoTerm_le_one (m i : ℕ) (n : ℤ) : rhoTerm m i n ≤ 1 := by
  rw [rhoTerm_def, div_le_one (by positivity)]
  exact_mod_cast binCum_le_two_pow (2 * m - 2 * i - 4) _

/-- Identification of `rhoTerm m i n` with the standardized symmetric binomial CDF for
`i + 2 < m`. -/
theorem rhoTerm_eq_stdBinomialCdf {m i : ℕ} (hmi : i + 2 < m) (n : ℤ) :
    rhoTerm m i n =
      stdBinomialCdf (2 * m - 2 * i - 4)
        ((n : ℝ) * Real.sqrt 2 / Real.sqrt ((m : ℝ) - (i : ℝ) - 2)) := by
  rw [rhoTerm_def, stdBinomialCdf_apply]
  congr 2
  have hM : ((2 * m - 2 * i - 4 : ℕ) : ℝ) = 2 * ((m : ℝ) - (i : ℝ) - 2) := by
    have h1 : ((2 * m - 2 * i - 4 : ℕ) : ℝ) = (2 * m : ℕ) - (2 * i + 4 : ℕ) := by
      rw [show 2 * m - 2 * i - 4 = 2 * m - (2 * i + 4) by omega, Nat.cast_sub (by omega)]
    push_cast at h1; linarith
  have hpos : 0 < (m : ℝ) - (i : ℝ) - 2 := by
    have : (i : ℝ) + 2 < (m : ℝ) := by exact_mod_cast hmi
    linarith
  have hsqrt4 : Real.sqrt (((2 * m - 2 * i - 4 : ℕ) : ℝ) / 4) =
      Real.sqrt ((m : ℝ) - (i : ℝ) - 2) / Real.sqrt 2 := by
    rw [hM, show 2 * ((m : ℝ) - (i : ℝ) - 2) / 4 = ((m : ℝ) - (i : ℝ) - 2) / 2 by ring,
      Real.sqrt_div hpos.le]
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) - (i : ℝ) - 2) := Real.sqrt_pos.mpr hpos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hsqrt4, hM]
  push_cast
  field_simp [hsqrt_pos.ne', hsqrt2_pos.ne']
  ring

/-- Each summand `rhoTerm m i ⌊t √(m / 2)⌋` converges to `Φ(t)` as `m → ∞`. -/
theorem tendsto_rhoTerm (i : ℕ) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ rhoTerm m i ⌊t * Real.sqrt ((m : ℝ) / 2)⌋) atTop (𝓝 (stdNormalCdf t)) := by
  let u : ℕ → ℝ := fun m ↦
    (⌊t * Real.sqrt ((m : ℝ) / 2)⌋ : ℝ) * Real.sqrt 2 / Real.sqrt ((m : ℝ) - (i : ℝ) - 2)
  have hidx : Tendsto (fun m : ℕ ↦ 2 * m - 2 * i - 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + i + 2, fun m hm ↦ by omega⟩
  have hlimG : ∀ s : ℝ, Tendsto (fun m ↦ stdBinomialCdf (2 * m - 2 * i - 4) s)
      atTop (𝓝 (stdNormalCdf s)) :=
    fun s ↦ (tendsto_stdBinomialCdf s).comp hidx
  have hu : Tendsto u atTop (𝓝 t) := by
    have hmain :
        Tendsto (fun m : ℕ ↦ t * (Real.sqrt (1 * (m : ℝ) + 0) /
            Real.sqrt (1 * (m : ℝ) + (-((i : ℝ) + 2))))) atTop (𝓝 t) := by
      simpa using (tendsto_sqrt_linear_ratio (a := 1) one_pos 0 (-((i : ℝ) + 2))).const_mul t
    have herr :
        Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (1 / Real.sqrt (1 * (m : ℝ) + (-((i : ℝ) + 2)))))
          atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_sqrt_linear (a := 1) one_pos (-((i : ℝ) + 2))).const_mul (Real.sqrt 2)
    have hdiff : Tendsto (fun m : ℕ ↦ u m -
        t * (Real.sqrt (1 * (m : ℝ) + 0) / Real.sqrt (1 * (m : ℝ) + (-((i : ℝ) + 2)))))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [Filter.eventually_ge_atTop (i + 3)] with m hm
      have hpos : 0 < (m : ℝ) - (i : ℝ) - 2 := by
        have : (i : ℝ) + 3 ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) - (i : ℝ) - 2) := Real.sqrt_pos.mpr hpos
      have hsqrt_m2 : Real.sqrt ((m : ℝ) / 2) * Real.sqrt 2 = Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
      have hsub_eq :
          u m - t * (Real.sqrt (1 * (m : ℝ) + 0) / Real.sqrt (1 * (m : ℝ) + (-((i : ℝ) + 2)))) =
            ((⌊t * Real.sqrt ((m : ℝ) / 2)⌋ : ℝ) - t * Real.sqrt ((m : ℝ) / 2)) *
              Real.sqrt 2 / Real.sqrt ((m : ℝ) - (i : ℝ) - 2) := by
        simp only [u, one_mul, add_zero]
        rw [show (m : ℝ) + -((i : ℝ) + 2) = (m : ℝ) - (i : ℝ) - 2 by ring, ← hsqrt_m2]
        ring
      rw [Real.norm_eq_abs, hsub_eq, abs_div, abs_mul, abs_of_pos hsqrt_pos,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        show 1 * (m : ℝ) + -((i : ℝ) + 2) = (m : ℝ) - (i : ℝ) - 2 by ring]
      have habs : |(⌊t * Real.sqrt ((m : ℝ) / 2)⌋ : ℝ) - t * Real.sqrt ((m : ℝ) / 2)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [Int.lt_floor_add_one (t * Real.sqrt ((m : ℝ) / 2))],
          by linarith [Int.floor_le (t * Real.sqrt ((m : ℝ) / 2))]⟩
      calc
        |(⌊t * Real.sqrt ((m : ℝ) / 2)⌋ : ℝ) - t * Real.sqrt ((m : ℝ) / 2)| * Real.sqrt 2 /
            Real.sqrt ((m : ℝ) - (i : ℝ) - 2)
            ≤ 1 * Real.sqrt 2 / Real.sqrt ((m : ℝ) - (i : ℝ) - 2) := by gcongr
        _ = Real.sqrt 2 * (1 / Real.sqrt ((m : ℝ) - (i : ℝ) - 2)) := by ring
    simpa only [zero_add, sub_add_cancel] using hdiff.add hmain
  refine (tendsto_apply_of_tendsto_stdNormalCdf (fun m ↦ monotone_stdBinomialCdf _) hlimG hu).congr'
    ?_
  filter_upwards [Filter.eventually_ge_atTop (i + 3)] with m hm
  exact (rhoTerm_eq_stdBinomialCdf (by omega) _).symm

/-- Normalized geometric-series representation of `cumSigCount (2 * m) (2 * n) / |T(2 * m)|` for
nonpositive `n`. -/
theorem cumSigCount_even_div_card_eq_sum {m : ℕ} (hm : 2 ≤ m) {n : ℤ} (hn : n ≤ 0) :
    (cumSigCount (2 * m) ((2 * n : ℤ) : ℝ) : ℝ) / ((twoBridgeSet (2 * m)).card : ℝ) =
      ((2 : ℝ) ^ (2 * m - 4) / ((twoBridgeSet (2 * m)).card : ℝ)) *
        ∑ i ∈ Finset.range ((m : ℤ) + n - 1).toNat, ((1 / 4 : ℝ) ^ i) * rhoTerm m i n := by
  rw [cumSigCount_even_eq_sum_binCum hm hn, Nat.cast_sum, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [rhoTerm_def]
  have hpow : (2 : ℝ) ^ (2 * m - 4) * (1 / 4 : ℝ) ^ i = (2 : ℝ) ^ (2 * m - 2 * i - 4) := by
    have h4 : (1 / 4 : ℝ) ^ i = ((2 : ℝ) ^ (2 * i))⁻¹ := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul]
    rw [h4, show 2 * m - 4 = (2 * m - 2 * i - 4) + 2 * i by omega, pow_add,
      mul_inv_cancel_right₀ (by positivity)]
  rw [← mul_assoc, hpow, mul_div_cancel₀ _ (by positivity)]

/-- Even subsequence CLT for nonpositive thresholds `t ≤ 0`. -/
theorem tendsto_cumSigCount_even_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    Tendsto
      (fun m : ℕ ↦
        (cumSigCount (2 * m) (t * Real.sqrt ((2 * m : ℕ) : ℝ)) : ℝ) /
          ((twoBridgeSet (2 * m)).card : ℝ))
      atTop (𝓝 (stdNormalCdf t)) := by
  let n : ℕ → ℤ := fun m ↦ ⌊t * Real.sqrt ((m : ℝ) / 2)⌋
  let S : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.range ((m : ℤ) + n m - 1).toNat, ((1 / 4 : ℝ) ^ i) * rhoTerm m i (n m)
  let C : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (2 * m - 4) / ((twoBridgeSet (2 * m)).card : ℝ)
  have hC : Tendsto C atTop (𝓝 (3 / 4 : ℝ)) := by
    have h2m : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / ((twoBridgeSet (2 * m)).card : ℝ))
        atTop (𝓝 12) :=
      tendsto_two_pow_div_card_twoBridgeSet.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
    have hdiv : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (2 * m) / ((twoBridgeSet (2 * m)).card : ℝ)) / 16)
        atTop (𝓝 (3 / 4 : ℝ)) := by
      simpa [show (12 : ℝ) / 16 = 3 / 4 by norm_num] using h2m.div_const (16 : ℝ)
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have h2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 4) * 16 := by
      rw [show 2 * m = (2 * m - 4) + 4 by omega, pow_add]; norm_num
    simp only [C, h2]; ring
  have hS : Tendsto S atTop (𝓝 ((4 / 3 : ℝ) * stdNormalCdf t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom0 : Tendsto (fun K : ℕ ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).const_mul (4 / 3 : ℝ)
    obtain ⟨K, hK_lt⟩ :=
      (hgeom0.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).exists
    have hsum_geom : ∀ M : ℕ, ∑ i ∈ Finset.range M, (1 / 4 : ℝ) ^ i =
        (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := fun M ↦ by rw [geom_sum_eq (by norm_num)]; ring
    have hpref :
        Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ i * rhoTerm m i (n m))
          atTop (𝓝 ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) * stdNormalCdf t)) := by
      have h1 := tendsto_sum_range (fun i ↦ (tendsto_rhoTerm i t).const_mul ((1 / 4 : ℝ) ^ i)) K
      rwa [← Finset.sum_mul, hsum_geom K] at h1
    have hpref_ev :
        ∀ᶠ m : ℕ in atTop,
          |∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ i * rhoTerm m i (n m) -
            (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) * stdNormalCdf t| < ε / 3 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpref (ε / 3) (by linarith)
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      simpa [Real.dist_eq] using hN m hm
    have hL_ge : ∀ᶠ m : ℕ in atTop, K ≤ ((m : ℤ) + n m - 1).toNat := by
      obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * t ^ 2 + 2 * (K : ℝ) + 4)
      filter_upwards [Filter.eventually_ge_atTop N0] with m hm
      have hmR : 2 * t ^ 2 + 2 * (K : ℝ) + 4 < (m : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hm)
      have hsq : (|t| * Real.sqrt ((m : ℝ) / 2)) ^ 2 ≤ ((m : ℝ) / 2) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      have habs_le : |t| * Real.sqrt ((m : ℝ) / 2) ≤ (m : ℝ) / 2 := by
        nlinarith [sq_nonneg ((m : ℝ) / 2 - |t| * Real.sqrt ((m : ℝ) / 2)),
          abs_nonneg t, Real.sqrt_nonneg ((m : ℝ) / 2)]
      have hfl : t * Real.sqrt ((m : ℝ) / 2) - 1 < (n m : ℝ) := by
        linarith [Int.lt_floor_add_one (t * Real.sqrt ((m : ℝ) / 2))]
      have ht_ge : -((m : ℝ) / 2) ≤ t * Real.sqrt ((m : ℝ) / 2) := by
        nlinarith [neg_abs_le t, Real.sqrt_nonneg ((m : ℝ) / 2)]
      have hKZ : (K : ℤ) ≤ (m : ℤ) + n m - 1 := by
        have hKR : (K : ℝ) < (m : ℝ) + (n m : ℝ) - 1 := by linarith [sq_nonneg t]
        exact_mod_cast hKR.le
      omega
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpref_ev.and hL_ge)
    refine ⟨N, fun m hm ↦ ?_⟩
    rcases hN m hm with ⟨hp, hKL⟩
    set L := ((m : ℤ) + n m - 1).toNat
    set P := ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ i * rhoTerm m i (n m)
    set T := ∑ i ∈ Finset.Ico K L, (1 / 4 : ℝ) ^ i * rhoTerm m i (n m)
    set Q := (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) * stdNormalCdf t
    have hsplit : S m = P + T := by simp only [S, P, T]; rw [← Finset.sum_range_add_sum_Ico _ hKL]
    have htail_nn : 0 ≤ T :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (rhoTerm_nonneg m i (n m))
    have htail_abs : |T| < ε / 3 := by
      rw [abs_of_nonneg htail_nn]
      have hT_le : T ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K := by
        calc
          T ≤ ∑ i ∈ Finset.Ico K L, (1 / 4 : ℝ) ^ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (rhoTerm_le_one m i (n m)) (by positivity)
          _ = (∑ i ∈ Finset.range L, (1 / 4 : ℝ) ^ i) - ∑ i ∈ Finset.range K, (1 / 4 : ℝ) ^ i := by
            rw [← Finset.sum_range_add_sum_Ico _ hKL]; ring
          _ = (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ K - (1 / 4 : ℝ) ^ L) := by
            rw [hsum_geom L, hsum_geom K]; ring
          _ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) L]
      linarith
    have hrem : |Q - (4 / 3 : ℝ) * stdNormalCdf t| < ε / 3 := by
      have heq : Q - (4 / 3 : ℝ) * stdNormalCdf t =
          -((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K * stdNormalCdf t) := by simp only [Q]; ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (stdNormalCdf_nonneg t))]
      have hle1 : (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K * stdNormalCdf t ≤
          (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K * 1 :=
        mul_le_mul_of_nonneg_left (stdNormalCdf_le_one t) (by positivity)
      linarith
    rw [Real.dist_eq, hsplit,
      show P + T - (4 / 3 : ℝ) * stdNormalCdf t =
        (P - Q) + T + (Q - (4 / 3 : ℝ) * stdNormalCdf t) by ring]
    have h1 := abs_add_le ((P - Q) + T) (Q - (4 / 3 : ℝ) * stdNormalCdf t)
    have h2 := abs_add_le (P - Q) T
    linarith
  have hprod : Tendsto (fun m ↦ C m * S m) atTop (𝓝 (stdNormalCdf t)) := by
    simpa [show (3 / 4 : ℝ) * ((4 / 3 : ℝ) * stdNormalCdf t) = stdNormalCdf t by ring] using
      hC.mul hS
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hsqrt : t * Real.sqrt ((2 * m : ℕ) : ℝ) / 2 = t * Real.sqrt ((m : ℝ) / 2) := by
    have h2 : Real.sqrt ((2 * m : ℕ) : ℝ) / 2 = Real.sqrt ((m : ℝ) / 2) := by
      have : ((2 * m : ℕ) : ℝ) / 4 = (m : ℝ) / 2 := by push_cast; ring
      rw [← this, Real.sqrt_div (by positivity), sqrt_four_eq_two]
    rw [mul_div_assoc, h2]
  have hn_nonpos : n m ≤ 0 :=
    Int.floor_nonpos (mul_nonpos_of_nonpos_of_nonneg ht (Real.sqrt_nonneg _))
  rw [cumSigCount_eq_two_mul_floor (2 * m) (t * Real.sqrt ((2 * m : ℕ) : ℝ)), hsqrt]
  exact (cumSigCount_even_div_card_eq_sum hm hn_nonpos).symm

private theorem cumSigCount_even_ge_sub {c : ℕ} (hc : Even c) (x : ℝ) :
    (twoBridgeSet c).card - cumSigCount c (-x) ≤ cumSigCount c x := by
  classical
  rw [cumSigCount_def, cumSigCount_def]
  set A := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ x)
  set B := (twoBridgeSet c).filter (fun b ↦ x < (knotSig b : ℝ))
  set C := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x)
  have hAB : A.card + B.card = (twoBridgeSet c).card := by
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun b hbA hbB ↦ by
      linarith [(Finset.mem_filter.mp hbA).2, (Finset.mem_filter.mp hbB).2]
    have hunion : A ∪ B = twoBridgeSet c := by
      ext b; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hb ↦
        (le_or_gt (knotSig b : ℝ) x).elim (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hBC : B.card ≤ C.card := by
    refine Finset.card_le_card_of_injOn revInv ?_ (fun _ _ _ _ h ↦ revInv_injective h)
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hbx⟩
    have hcross : Even (KnotTheory.TwoBridge.evenCFCrossing b.val) :=
      (mem_twoBridgeSet_iff.mp hbT).symm ▸ hc
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨revInv_mem_twoBridgeSet_iff.mpr hbT, ?_⟩)
    rw [knotSig_revInv_of_even hcross]; push_cast; linarith
  omega

private theorem cumSigCount_even_le_sub {c : ℕ} (hc : Even c) (x ε : ℝ) (hε : 0 < ε) :
    cumSigCount c x ≤ (twoBridgeSet c).card - cumSigCount c (-x - ε) := by
  classical
  rw [cumSigCount_def, cumSigCount_def]
  set A := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ x)
  set B := (twoBridgeSet c).filter (fun b ↦ x < (knotSig b : ℝ))
  set C := (twoBridgeSet c).filter (fun b ↦ (knotSig b : ℝ) ≤ -x - ε)
  have hAB : A.card + B.card = (twoBridgeSet c).card := by
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun b hbA hbB ↦ by
      linarith [(Finset.mem_filter.mp hbA).2, (Finset.mem_filter.mp hbB).2]
    have hunion : A ∪ B = twoBridgeSet c := by
      ext b; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hb ↦
        (le_or_gt (knotSig b : ℝ) x).elim (fun h ↦ Or.inl ⟨hb, h⟩) (fun h ↦ Or.inr ⟨hb, h⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hCB : C.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn revInv ?_ (fun _ _ _ _ h ↦ revInv_injective h)
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbT, hbx⟩
    have hcross : Even (KnotTheory.TwoBridge.evenCFCrossing b.val) :=
      (mem_twoBridgeSet_iff.mp hbT).symm ▸ hc
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨revInv_mem_twoBridgeSet_iff.mpr hbT, ?_⟩)
    rw [knotSig_revInv_of_even hcross]; push_cast; linarith
  omega

/-- Even subsequence CLT for all real thresholds `t : ℝ`. -/
theorem tendsto_cumSigCount_even (t : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        (cumSigCount (2 * m) (t * Real.sqrt ((2 * m : ℕ) : ℝ)) : ℝ) /
          ((twoBridgeSet (2 * m)).card : ℝ))
      atTop (𝓝 (stdNormalCdf t)) := by
  by_cases ht : t ≤ 0
  · exact tendsto_cumSigCount_even_of_nonpos ht
  · push Not at ht
    let l : ℕ → ℝ := fun m ↦
      1 - (cumSigCount (2 * m) ((-t) * Real.sqrt ((2 * m : ℕ) : ℝ)) : ℝ) /
        ((twoBridgeSet (2 * m)).card : ℝ)
    let u : ℝ → ℕ → ℝ := fun δ m ↦
      1 - (cumSigCount (2 * m) ((-t - δ) * Real.sqrt ((2 * m : ℕ) : ℝ)) : ℝ) /
        ((twoBridgeSet (2 * m)).card : ℝ)
    have hl : Tendsto l atTop (𝓝 (stdNormalCdf t)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_cumSigCount_even_of_nonpos (t := -t) (by linarith))
      rwa [stdNormalCdf_neg, sub_sub_cancel] at h
    have hu : ∀ δ > 0, Tendsto (u δ) atTop (𝓝 (stdNormalCdf (t + δ))) := by
      intro δ hδ
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_cumSigCount_even_of_nonpos (t := -t - δ) (by linarith))
      have hlim : 1 - stdNormalCdf (-t - δ) = stdNormalCdf (t + δ) := by
        rw [show -t - δ = -(t + δ) by ring, stdNormalCdf_neg, sub_sub_cancel]
      rwa [hlim] at h
    refine tendsto_of_eventually_le_ge_continuous hl ?_ ?_ hu
      (continuous_stdNormalCdf.comp (continuous_const.add continuous_id)).continuousAt
      (by simp)
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      set x := t * Real.sqrt ((2 * m : ℕ) : ℝ)
      have hT_pos : (0 : ℝ) < ((twoBridgeSet (2 * m)).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))
      have hge := cumSigCount_even_ge_sub (⟨m, by omega⟩ : Even (2 * m)) x
      have hcast : (((twoBridgeSet (2 * m)).card - cumSigCount (2 * m) (-x) : ℕ) : ℝ) ≤
          (cumSigCount (2 * m) x : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_sub (cumSigCount_le_card _ _)] at hcast
      have hneg : (-t) * Real.sqrt ((2 * m : ℕ) : ℝ) = -x := by simp only [x]; ring
      simp only [l, hneg]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hT_pos]
      linarith
    · intro δ hδ
      filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      set x := t * Real.sqrt ((2 * m : ℕ) : ℝ)
      set e := δ * Real.sqrt ((2 * m : ℕ) : ℝ)
      have hT_pos : (0 : ℝ) < ((twoBridgeSet (2 * m)).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))
      have hε : 0 < e := mul_pos hδ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      have hle := cumSigCount_even_le_sub (⟨m, by omega⟩ : Even (2 * m)) x e hε
      have hcast : (cumSigCount (2 * m) x : ℝ) ≤
          (((twoBridgeSet (2 * m)).card - cumSigCount (2 * m) (-x - e) : ℕ) : ℝ) := by
        exact_mod_cast hle
      rw [Nat.cast_sub (cumSigCount_le_card _ _)] at hcast
      have harg : (-t - δ) * Real.sqrt ((2 * m : ℕ) : ℝ) = -x - e := by simp only [x, e]; ring
      simp only [u, harg]
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hT_pos]
      linarith

/-! ### 3. Odd Subsequence CLT and Theorem 4.2 -/

/-- Exact cumulative odd-plus-even binomial identity for `m ≥ 1`. -/
theorem cumSigCount_odd_add_even_eq_binCum {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    cumSigCount (2 * m + 1) x + cumSigCount (2 * m + 2) x =
      binCum (2 * m - 1) (x / 2 + (m : ℝ) - 1) := by
  classical
  rw [cumSigCount_eq_sum_sigCount, cumSigCount_eq_sum_sigCount, binCum_apply]
  have hexpand :
      ∑ σ ∈ (Finset.Icc (-(2 * m + 1 : ℕ) : ℤ) (2 * m + 1 : ℕ)).filter
          (fun σ : ℤ ↦ (σ : ℝ) ≤ x), sigCount (2 * m + 1) σ =
        ∑ σ ∈ (Finset.Icc (-(2 * m + 2 : ℕ) : ℤ) (2 * m + 2 : ℕ)).filter
          (fun σ : ℤ ↦ (σ : ℝ) ≤ x), sigCount (2 * m + 1) σ := by
    refine Finset.sum_subset ?_ ?_
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hIcc, hle⟩
      rw [Finset.mem_Icc] at hIcc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
    · intro σ hσ hnot
      rcases Finset.mem_filter.mp hσ with ⟨hIcc, hle⟩
      rw [Finset.mem_Icc] at hIcc
      refine sigCount_eq_zero_of_lt_natAbs ?_
      by_contra hle'; push Not at hle'
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hle⟩)
  rw [hexpand, ← Finset.sum_add_distrib]
  let f : ℕ → ℤ := fun k ↦ 2 * (k : ℤ) - 2 * (m : ℤ) + 2
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by dsimp [f] at h; omega
  have hmap :
      ∑ k ∈ (Finset.range (2 * m - 1 + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x / 2 + (m : ℝ) - 1),
          Nat.choose (2 * m - 1) k =
        ∑ σ ∈ ((Finset.range (2 * m - 1 + 1)).filter
            (fun k : ℕ ↦ (k : ℝ) ≤ x / 2 + (m : ℝ) - 1)).image f,
          (sigCount (2 * m + 1) σ + sigCount (2 * m + 2) σ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    exact Finset.sum_congr rfl fun k _ ↦ (sigCount_odd_add_even_eq_choose hm k).symm
  rw [hmap]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkR, hkle⟩
    rw [Finset.mem_range] at hkR
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ?_⟩
    dsimp [f]; push_cast; linarith
  · intro σ hσ hnot
    rcases Finset.mem_filter.mp hσ with ⟨_, hle⟩
    rcases Int.even_or_odd σ with ⟨r, rfl⟩ | hodd
    · by_cases hlt : r + r < 2 - 2 * (m : ℤ)
      · exact sigCount_odd_add_even_eq_zero_of_lt hm hlt
      · push Not at hlt
        set k : ℕ := (r + (m : ℤ) - 1).toNat
        have hfk : f k = r + r := by dsimp [f, k]; omega
        rw [← hfk, sigCount_odd_add_even_eq_choose hm k]
        refine Nat.choose_eq_zero_of_lt ?_
        by_contra hk_le; push Not at hk_le
        apply hnot
        refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
          hfk⟩
        have hfkR : ((f k : ℤ) : ℝ) ≤ x := hfk.symm ▸ hle
        dsimp [f] at hfkR; push_cast at hfkR; linarith
    · rw [sigCount_eq_zero_of_odd hodd, sigCount_eq_zero_of_odd hodd]
      rfl

/-- First auxiliary sequence `A_m(t)` in the odd crossing-number CLT decomposition. -/
noncomputable def oddTermA (m : ℕ) (t : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * m - 1) / ((twoBridgeSet (2 * m + 1)).card : ℝ)) *
    ((binCum (2 * m - 1) ((t / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (m : ℝ) - 1) : ℝ) /
      (2 : ℝ) ^ (2 * m - 1))

/-- Definitional equation for `oddTermA`. -/
theorem oddTermA_def (m : ℕ) (t : ℝ) :
    oddTermA m t =
      ((2 : ℝ) ^ (2 * m - 1) / ((twoBridgeSet (2 * m + 1)).card : ℝ)) *
        ((binCum (2 * m - 1) ((t / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (m : ℝ) - 1) : ℝ) /
          (2 : ℝ) ^ (2 * m - 1)) := by
  rfl

/-- Second auxiliary sequence `B_m(t)` in the odd crossing-number CLT decomposition. -/
noncomputable def oddTermB (m : ℕ) (t : ℝ) : ℝ :=
  (((twoBridgeSet (2 * m + 2)).card : ℝ) / ((twoBridgeSet (2 * m + 1)).card : ℝ)) *
    ((cumSigCount (2 * m + 2) (t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
      ((twoBridgeSet (2 * m + 2)).card : ℝ))

/-- Definitional equation for `oddTermB`. -/
theorem oddTermB_def (m : ℕ) (t : ℝ) :
    oddTermB m t =
      (((twoBridgeSet (2 * m + 2)).card : ℝ) / ((twoBridgeSet (2 * m + 1)).card : ℝ)) *
        ((cumSigCount (2 * m + 2) (t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
          ((twoBridgeSet (2 * m + 2)).card : ℝ)) := by
  rfl

/-- Asymptotic limit `A_m(t) → 3 Φ(t)` as `m → ∞`. -/
theorem tendsto_oddTermA (t : ℝ) :
    Tendsto (fun m ↦ oddTermA m t) atTop (𝓝 (3 * stdNormalCdf t)) := by
  have h1 :
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m - 1) / ((twoBridgeSet (2 * m + 1)).card : ℝ))
        atTop (𝓝 3) := by
    have hodd :
        Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m + 1) / ((twoBridgeSet (2 * m + 1)).card : ℝ))
          atTop (𝓝 12) :=
      tendsto_two_pow_div_card_twoBridgeSet.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
    have hdiv :
        Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ (2 * m + 1) / ((twoBridgeSet (2 * m + 1)).card : ℝ)) / 4)
          atTop (𝓝 3) := by
      simpa [show (12 : ℝ) / 4 = 3 by norm_num] using hodd.div_const (4 : ℝ)
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have h2 : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (2 * m - 1) * 4 := by
      rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add]; norm_num
    rw [h2]; ring
  have h2 :
      Tendsto
        (fun m : ℕ ↦
          (binCum (2 * m - 1) ((t / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (m : ℝ) - 1) : ℝ) /
            (2 : ℝ) ^ (2 * m - 1))
        atTop (𝓝 (stdNormalCdf t)) := by
    let u : ℕ → ℝ := fun m ↦
      t * (Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (2 * (m : ℝ) + (-1))) -
        1 / Real.sqrt (2 * (m : ℝ) + (-1))
    have hu : Tendsto u atTop (𝓝 t) := by
      have hu1 :
          Tendsto (fun m : ℕ ↦ t * (Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (2 * (m : ℝ) + (-1))))
            atTop (𝓝 t) := by
        simpa using (tendsto_sqrt_linear_ratio (a := 2) (by norm_num) 1 (-1)).const_mul t
      simpa only [u, sub_zero] using hu1.sub (tendsto_inv_sqrt_linear (a := 2) (by norm_num) (-1))
    have hidx : Tendsto (fun m : ℕ ↦ 2 * m - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
    have hlimG : ∀ s : ℝ, Tendsto (fun m : ℕ ↦ stdBinomialCdf (2 * m - 1) s)
        atTop (𝓝 (stdNormalCdf s)) :=
      fun s ↦ (tendsto_stdBinomialCdf s).comp hidx
    refine (tendsto_apply_of_tendsto_stdNormalCdf
      (fun m ↦ monotone_stdBinomialCdf _) hlimG hu).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [stdBinomialCdf_apply]
    congr 2
    have hM : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hM_pos : 0 < 2 * (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hsqrt4 : Real.sqrt (((2 * m - 1 : ℕ) : ℝ) / 4) = Real.sqrt (2 * (m : ℝ) - 1) / 2 := by
      rw [hM, Real.sqrt_div hM_pos.le, sqrt_four_eq_two]
    have hsqrt_pos : 0 < Real.sqrt (2 * (m : ℝ) - 1) := Real.sqrt_pos.mpr hM_pos
    rw [hsqrt4, hM]
    simp only [u, show 2 * (m : ℝ) + (-1) = 2 * (m : ℝ) - 1 by ring]
    push_cast
    field_simp [hsqrt_pos.ne']
    ring
  simpa only [oddTermA_def] using h1.mul h2

/-- Asymptotic limit `B_m(t) → 2 Φ(t)` as `m → ∞`. -/
theorem tendsto_oddTermB (t : ℝ) :
    Tendsto (fun m ↦ oddTermB m t) atTop (𝓝 (2 * stdNormalCdf t)) := by
  let G : ℕ → ℝ → ℝ := fun m s ↦
    (cumSigCount (2 * (m + 1)) (s * Real.sqrt ((2 * (m + 1) : ℕ) : ℝ)) : ℝ) /
      ((twoBridgeSet (2 * (m + 1))).card : ℝ)
  have hG_mono : ∀ m, Monotone (G m) := fun m _ _ hs ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (cumSigCount_mono (2 * (m + 1))
        (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)))) (Nat.cast_nonneg _)
  have hG_lim : ∀ s : ℝ, Tendsto (fun m ↦ G m s) atTop (𝓝 (stdNormalCdf s)) :=
    fun s ↦ (tendsto_cumSigCount_even s).comp (tendsto_add_atTop_nat 1)
  let u : ℕ → ℝ := fun m ↦ t * (Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (2 * (m : ℝ) + 2))
  have hu : Tendsto u atTop (𝓝 t) := by
    simpa only [u, mul_one] using
      (tendsto_sqrt_linear_ratio (a := 2) (by norm_num) 1 2).const_mul t
  have h2 :
      Tendsto
        (fun m : ℕ ↦
          (cumSigCount (2 * m + 2) (t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
            ((twoBridgeSet (2 * m + 2)).card : ℝ))
        atTop (𝓝 (stdNormalCdf t)) := by
    refine (tendsto_apply_of_tendsto_stdNormalCdf hG_mono hG_lim hu).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m _
    simp only [G, u, show 2 * (m + 1) = 2 * m + 2 by omega]
    have hpos : 0 < Real.sqrt (2 * (m : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    rw [show ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 by push_cast; ring,
      show ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 by push_cast; ring,
      mul_assoc, div_mul_cancel₀ _ hpos.ne']
  simpa only [oddTermB_def] using tendsto_card_twoBridgeSet_even_div_odd.mul h2

/-- Odd subsequence CLT for 2-bridge word representations. -/
theorem tendsto_cumSigCount_odd (t : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        (cumSigCount (2 * m + 1) (t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
          ((twoBridgeSet (2 * m + 1)).card : ℝ))
      atTop (𝓝 (stdNormalCdf t)) := by
  have hdiff : Tendsto (fun m ↦ oddTermA m t - oddTermB m t) atTop (𝓝 (stdNormalCdf t)) := by
    simpa [show 3 * stdNormalCdf t - 2 * stdNormalCdf t = stdNormalCdf t by ring] using
      (tendsto_oddTermA t).sub (tendsto_oddTermB t)
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  set x := t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
  set T1 : ℝ := ((twoBridgeSet (2 * m + 1)).card : ℝ)
  set T2 : ℝ := ((twoBridgeSet (2 * m + 2)).card : ℝ)
  set B : ℝ := (binCum (2 * m - 1) ((t / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (m : ℝ) - 1) : ℝ)
  have hT1_ne : T1 ≠ 0 := (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  have hT2_ne : T2 ≠ 0 := (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  have hsum : (cumSigCount (2 * m + 1) x : ℝ) + (cumSigCount (2 * m + 2) x : ℝ) = B := by
    have hN := cumSigCount_odd_add_even_eq_binCum hm x
    rw [show x / 2 + (m : ℝ) - 1 = (t / 2) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + (m : ℝ) - 1 by
      simp only [x]; ring] at hN
    dsimp only [B]
    exact_mod_cast hN
  rw [oddTermA_def, oddTermB_def]
  change ((2 : ℝ) ^ (2 * m - 1) / T1) * (B / (2 : ℝ) ^ (2 * m - 1)) -
      (T2 / T1) * ((cumSigCount (2 * m + 2) x : ℝ) / T2) = (cumSigCount (2 * m + 1) x : ℝ) / T1
  have h2pow_ne : (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
  field_simp [hT1_ne, hT2_ne, h2pow_ne]
  linarith

/-- Central limit theorem for signatures of 2-bridge word representations `T(c)`. -/
theorem clt_twoBridgeSet (t : ℝ) :
    Tendsto
      (fun c : ℕ ↦
        (cumSigCount c (t * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeSet c).card : ℝ))
      atTop (𝓝 (stdNormalCdf t)) :=
  tendsto_of_even_odd (tendsto_cumSigCount_even t) (tendsto_cumSigCount_odd t)

/-! ### 4. Main Central Limit Theorem for 2-Bridge Knots and Non-Vacuity -/

/-- Comparison bound between the Burnside-averaged knot CDF `k(c, ≤ x) / |K(c)|` and the word-level
CDF `s(c, ≤ x) / |T(c)|`. -/
theorem abs_avgKnotCumSigCount_div_sub_cumSigCount_div_le {c : ℕ} (hc : 3 ≤ c) (x : ℝ) :
    |avgKnotCumSigCount c x / ((twoBridgeK c).card : ℝ) -
        (cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ)| ≤
      |((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) - 1| +
        |(2 * ((twoBridgeK c).card : ℝ) - ((twoBridgeSet c).card : ℝ)) /
          (2 * ((twoBridgeK c).card : ℝ))| := by
  have hT_pos : (0 : ℝ) < ((twoBridgeSet c).card : ℝ) :=
    Nat.cast_pos.mpr (card_twoBridgeSet_pos hc)
  have hK_pos : (0 : ℝ) < ((twoBridgeK c).card : ℝ) :=
    Nat.cast_pos.mpr (card_twoBridgeK_pos hc)
  have hdecomp :
      avgKnotCumSigCount c x / ((twoBridgeK c).card : ℝ) -
          (cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ) =
        ((cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ)) *
          (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) - 1) +
        (palCumSigCount c x : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) := by
    rw [avgKnotCumSigCount_def]
    field_simp [hT_pos.ne', hK_pos.ne']
    ring
  rw [hdecomp]
  have h1 :
      |((cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ)) *
          (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) - 1)| ≤
        |((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) - 1| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hT_pos.le)]
    have hle1 : (cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ) ≤ 1 := by
      rw [div_le_one hT_pos]
      exact_mod_cast cumSigCount_le_card c x
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
  have h2 :
      |(palCumSigCount c x : ℝ) / (2 * ((twoBridgeK c).card : ℝ))| ≤
        |(2 * ((twoBridgeK c).card : ℝ) - ((twoBridgeSet c).card : ℝ)) /
          (2 * ((twoBridgeK c).card : ℝ))| := by
    have hK : (2 : ℝ) * ((twoBridgeK c).card : ℝ) - ((twoBridgeSet c).card : ℝ) =
        ((twoBridgePalindromes c).card : ℝ) := by
      have hR : (2 : ℝ) * ((twoBridgeK c).card : ℝ) =
          ((twoBridgeSet c).card : ℝ) + ((twoBridgePalindromes c).card : ℝ) := by
        exact_mod_cast two_mul_card_twoBridgeK c
      linarith
    rw [hK, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (palCumSigCount_le_card c x)) (by positivity)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Central limit theorem for the Burnside-averaged cumulative signature count `k(c, ≤ t √c)` on
2-bridge knots `K(c)`. -/
theorem clt_avgKnotSig (t : ℝ) :
    Tendsto
      (fun c : ℕ ↦
        avgKnotCumSigCount c (t * Real.sqrt (c : ℝ)) / ((twoBridgeK c).card : ℝ))
      atTop (𝓝 (stdNormalCdf t)) := by
  have hb1 :
      Tendsto (fun c : ℕ ↦ |((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) - 1|)
        atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using
      (tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK.sub
        (tendsto_const_nhds (x := (1 : ℝ)))).abs
  have hb2 :
      Tendsto
        (fun c : ℕ ↦
          |(2 * ((twoBridgeK c).card : ℝ) - ((twoBridgeSet c).card : ℝ)) /
            (2 * ((twoBridgeK c).card : ℝ))|)
        atTop (𝓝 0) := by
    have hp := tendsto_card_twoBridgePalindromes_div_two_mul_card_twoBridgeK.abs
    simp only [abs_zero] at hp
    refine hp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with c _
    have hK : (2 : ℝ) * ((twoBridgeK c).card : ℝ) =
        ((twoBridgeSet c).card : ℝ) + ((twoBridgePalindromes c).card : ℝ) := by
      exact_mod_cast two_mul_card_twoBridgeK c
    congr 2; linarith
  have hdiff :
      Tendsto
        (fun c : ℕ ↦
          avgKnotCumSigCount c (t * Real.sqrt (c : ℝ)) / ((twoBridgeK c).card : ℝ) -
            (cumSigCount c (t * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeSet c).card : ℝ))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using hb1.add hb2)
    filter_upwards [Filter.eventually_ge_atTop 3] with c hc
    rw [Real.norm_eq_abs]
    exact abs_avgKnotCumSigCount_div_sub_cumSigCount_div_le hc _
  simpa only [zero_add, sub_add_cancel] using hdiff.add (clt_twoBridgeSet t)

/-- Central limit theorem for signed signatures on the chiral quotient `K_chiral(c)` of 2-bridge
knots. -/
theorem clt_chiralKnotSig (t : ℝ) :
    Tendsto
      (fun c : ℕ ↦
        (chiralKnotCumSigCount c (t * Real.sqrt (c : ℝ)) : ℝ) /
          ((twoBridgeChiralK c).card : ℝ))
      atTop (𝓝 (stdNormalCdf t)) := by
  refine tendsto_of_even_odd ?_ ?_
  · refine (tendsto_cumSigCount_even t).congr fun m ↦ ?_
    have hev : Even (2 * m) := ⟨m, by omega⟩
    rw [card_twoBridgeChiralK_of_even hev, chiralKnotCumSigCount_of_even hev]
  · let l : ℕ → ℝ := fun m ↦
      (((twoBridgeSet (2 * m + 1)).card : ℝ) / (2 * ((twoBridgeK (2 * m + 1)).card : ℝ))) *
        ((1 / 2 : ℝ) *
          ((cumSigCount (2 * m + 1) (t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
              ((twoBridgeSet (2 * m + 1)).card : ℝ) +
            1 -
            (cumSigCount (2 * m + 1) ((-t) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
              ((twoBridgeSet (2 * m + 1)).card : ℝ)))
    let u : ℝ → ℕ → ℝ := fun δ m ↦
      (((twoBridgeSet (2 * m + 1)).card : ℝ) / (2 * ((twoBridgeK (2 * m + 1)).card : ℝ))) *
        ((1 / 2 : ℝ) *
          ((cumSigCount (2 * m + 1) (t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
              ((twoBridgeSet (2 * m + 1)).card : ℝ) +
            1 -
            (cumSigCount (2 * m + 1) ((-t - δ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) : ℝ) /
              ((twoBridgeSet (2 * m + 1)).card : ℝ))) +
        ((twoBridgePalindromes (2 * m + 1)).card : ℝ) / (2 * ((twoBridgeK (2 * m + 1)).card : ℝ))
    have hidx : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have hratio : Tendsto (fun m : ℕ ↦ ((twoBridgeSet (2 * m + 1)).card : ℝ) /
        (2 * ((twoBridgeK (2 * m + 1)).card : ℝ))) atTop (𝓝 1) :=
      tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK.comp hidx
    have hpal : Tendsto (fun m : ℕ ↦ ((twoBridgePalindromes (2 * m + 1)).card : ℝ) /
        (2 * ((twoBridgeK (2 * m + 1)).card : ℝ))) atTop (𝓝 0) :=
      tendsto_card_twoBridgePalindromes_div_two_mul_card_twoBridgeK.comp hidx
    have hl : Tendsto l atTop (𝓝 (stdNormalCdf t)) := by
      have h := hratio.mul
        ((((tendsto_cumSigCount_odd t).add (tendsto_const_nhds (x := (1 : ℝ)))).sub
          (tendsto_cumSigCount_odd (-t))).const_mul (1 / 2 : ℝ))
      rwa [stdNormalCdf_neg,
        show (1 : ℝ) * ((1 / 2 : ℝ) * (stdNormalCdf t + 1 - (1 - stdNormalCdf t))) =
          stdNormalCdf t by ring] at h
    have hu : ∀ δ > 0, Tendsto (u δ) atTop (𝓝 ((stdNormalCdf t + stdNormalCdf (t + δ)) / 2)) := by
      intro δ _
      have h := (hratio.mul
        ((((tendsto_cumSigCount_odd t).add (tendsto_const_nhds (x := (1 : ℝ)))).sub
          (tendsto_cumSigCount_odd (-t - δ))).const_mul (1 / 2 : ℝ))).add hpal
      have hlim : (1 : ℝ) * ((1 / 2 : ℝ) * (stdNormalCdf t + 1 - stdNormalCdf (-t - δ))) + 0 =
          (stdNormalCdf t + stdNormalCdf (t + δ)) / 2 := by
        rw [show -t - δ = -(t + δ) by ring, stdNormalCdf_neg]; ring
      rwa [hlim] at h
    have hg : ContinuousAt (fun δ ↦ (stdNormalCdf t + stdNormalCdf (t + δ)) / 2) 0 :=
      ((continuous_const.add
        (continuous_stdNormalCdf.comp
          (continuous_const.add continuous_id))).div_const 2).continuousAt
    refine tendsto_of_eventually_le_ge_continuous hl ?_ ?_ hu hg (by simp)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      set c := 2 * m + 1
      set x := t * Real.sqrt (c : ℝ)
      have hodd : Odd c := ⟨m, rfl⟩
      have hT_pos : (0 : ℝ) < ((twoBridgeSet c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))
      have hK_pos : (0 : ℝ) < ((twoBridgeK c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeK_pos (by omega))
      have hge := chiralKnotCumSigCount_of_odd_ge hodd x
      have hcast : (cumSigCount c x : ℝ) +
          (((twoBridgeSet c).card - cumSigCount c (-x) : ℕ) : ℝ) ≤
          2 * (chiralKnotCumSigCount c x : ℝ) := by exact_mod_cast hge
      rw [Nat.cast_sub (cumSigCount_le_card _ _)] at hcast
      have hneg : (-t) * Real.sqrt (c : ℝ) = -x := by simp only [x]; ring
      rw [card_twoBridgeChiralK_of_odd hodd]
      simp only [l, c, hneg, Nat.cast_mul, Nat.cast_ofNat]
      have hl_eq :
          (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))) *
            ((1 / 2 : ℝ) *
              ((cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ) + 1 -
                (cumSigCount c (-x) : ℝ) / ((twoBridgeSet c).card : ℝ))) =
          ((cumSigCount c x : ℝ) + (((twoBridgeSet c).card : ℝ) - (cumSigCount c (-x) : ℝ))) /
            (4 * ((twoBridgeK c).card : ℝ)) := by
        field_simp [hT_pos.ne', hK_pos.ne']; ring
      rw [hl_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · intro δ hδ
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      set c := 2 * m + 1
      set x := t * Real.sqrt (c : ℝ)
      set e := δ * Real.sqrt (c : ℝ)
      have hodd : Odd c := ⟨m, rfl⟩
      have hT_pos : (0 : ℝ) < ((twoBridgeSet c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))
      have hK_pos : (0 : ℝ) < ((twoBridgeK c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeK_pos (by omega))
      have hε : 0 < e := mul_pos hδ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      have hle := chiralKnotCumSigCount_of_odd_le hodd x e hε
      have hle_card : cumSigCount c (-x - e) ≤ cumSigCount c x + (twoBridgeSet c).card :=
        (cumSigCount_le_card _ _).trans (Nat.le_add_left _ _)
      have hcast : 2 * (chiralKnotCumSigCount c x : ℝ) ≤
          (((cumSigCount c x + (twoBridgeSet c).card - cumSigCount c (-x - e) : ℕ) : ℝ) +
            2 * ((twoBridgePalindromes c).card : ℝ)) := by exact_mod_cast hle
      rw [Nat.cast_sub hle_card, Nat.cast_add] at hcast
      have harg : (-t - δ) * Real.sqrt (c : ℝ) = -x - e := by simp only [x, e]; ring
      rw [card_twoBridgeChiralK_of_odd hodd]
      simp only [u, c, harg, Nat.cast_mul, Nat.cast_ofNat]
      have hu_eq :
          (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))) *
            ((1 / 2 : ℝ) *
              ((cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ) + 1 -
                (cumSigCount c (-x - e) : ℝ) / ((twoBridgeSet c).card : ℝ))) +
            ((twoBridgePalindromes c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) =
          ((cumSigCount c x : ℝ) + ((twoBridgeSet c).card : ℝ) - (cumSigCount c (-x - e) : ℝ) +
            2 * ((twoBridgePalindromes c).card : ℝ)) / (4 * ((twoBridgeK c).card : ℝ)) := by
        field_simp [hT_pos.ne', hK_pos.ne']; ring
      rw [hu_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- Central limit theorem for the absolute signature `|σ(K)|` on the unoriented quotient `K(c)`,
converging to the folded (half-normal) distribution `2 Φ(t) - 1` for `t ≥ 0` and `0` for `t < 0`. -/
theorem clt_absKnotSig (t : ℝ) :
    Tendsto
      (fun c : ℕ ↦
        (absKnotCumSigCount c (t * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeK c).card : ℝ))
      atTop (𝓝 (if 0 ≤ t then 2 * stdNormalCdf t - 1 else 0)) := by
  split_ifs with ht
  · let l : ℕ → ℝ := fun c ↦
      (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))) *
        ((cumSigCount c (t * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeSet c).card : ℝ) -
          (cumSigCount c ((-t) * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeSet c).card : ℝ))
    let u : ℝ → ℕ → ℝ := fun δ c ↦
      (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))) *
        ((cumSigCount c (t * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeSet c).card : ℝ) -
          (cumSigCount c ((-t - δ) * Real.sqrt (c : ℝ)) : ℝ) / ((twoBridgeSet c).card : ℝ)) +
        ((twoBridgePalindromes c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))
    have hl : Tendsto l atTop (𝓝 (2 * stdNormalCdf t - 1)) := by
      have h := tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK.mul
        ((clt_twoBridgeSet t).sub (clt_twoBridgeSet (-t)))
      rwa [stdNormalCdf_neg,
        show (1 : ℝ) * (stdNormalCdf t - (1 - stdNormalCdf t)) =
          2 * stdNormalCdf t - 1 by ring] at h
    have hu : ∀ δ > 0, Tendsto (u δ) atTop (𝓝 (stdNormalCdf t + stdNormalCdf (t + δ) - 1)) := by
      intro δ _
      have h := (tendsto_card_twoBridgeSet_div_two_mul_card_twoBridgeK.mul
        ((clt_twoBridgeSet t).sub (clt_twoBridgeSet (-t - δ)))).add
        tendsto_card_twoBridgePalindromes_div_two_mul_card_twoBridgeK
      have hlim : (1 : ℝ) * (stdNormalCdf t - stdNormalCdf (-t - δ)) + 0 =
          stdNormalCdf t + stdNormalCdf (t + δ) - 1 := by
        rw [show -t - δ = -(t + δ) by ring, stdNormalCdf_neg]; ring
      rwa [hlim] at h
    have hg : ContinuousAt (fun δ ↦ stdNormalCdf t + stdNormalCdf (t + δ) - 1) 0 :=
      ((continuous_const.add
        (continuous_stdNormalCdf.comp (continuous_const.add continuous_id))).sub
        continuous_const).continuousAt
    refine tendsto_of_eventually_le_ge_continuous hl ?_ ?_ hu hg (by simp; ring)
    · filter_upwards [Filter.eventually_ge_atTop 3] with c hc
      set x := t * Real.sqrt (c : ℝ)
      have hT_pos : (0 : ℝ) < ((twoBridgeSet c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos hc)
      have hK_pos : (0 : ℝ) < ((twoBridgeK c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeK_pos hc)
      have hx : 0 ≤ x := mul_nonneg ht (Real.sqrt_nonneg _)
      have hcast : ((cumSigCount c x - cumSigCount c (-x) : ℕ) : ℝ) ≤
          2 * (absKnotCumSigCount c x : ℝ) := by exact_mod_cast two_mul_absKnotCumSigCount_ge hx
      rw [Nat.cast_sub (cumSigCount_mono c (by linarith))] at hcast
      have hneg : (-t) * Real.sqrt (c : ℝ) = -x := by simp only [x]; ring
      simp only [l, hneg]
      have hl_eq :
          (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))) *
            ((cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ) -
              (cumSigCount c (-x) : ℝ) / ((twoBridgeSet c).card : ℝ)) =
          ((cumSigCount c x : ℝ) - (cumSigCount c (-x) : ℝ)) / (2 * ((twoBridgeK c).card : ℝ)) := by
        field_simp [hT_pos.ne', hK_pos.ne']
      rw [hl_eq, div_le_div_iff₀ (by positivity) hK_pos]
      nlinarith
    · intro δ hδ
      filter_upwards [Filter.eventually_ge_atTop 3] with c hc
      set x := t * Real.sqrt (c : ℝ)
      set e := δ * Real.sqrt (c : ℝ)
      have hT_pos : (0 : ℝ) < ((twoBridgeSet c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos hc)
      have hK_pos : (0 : ℝ) < ((twoBridgeK c).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeK_pos hc)
      have hx : 0 ≤ x := mul_nonneg ht (Real.sqrt_nonneg _)
      have hε : 0 < e := mul_pos hδ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      have hcast : 2 * (absKnotCumSigCount c x : ℝ) ≤
          ((cumSigCount c x - cumSigCount c (-x - e) : ℕ) : ℝ) +
            ((twoBridgePalindromes c).card : ℝ) := by
        exact_mod_cast two_mul_absKnotCumSigCount_le hx hε
      rw [Nat.cast_sub (cumSigCount_mono c (by linarith))] at hcast
      have harg : (-t - δ) * Real.sqrt (c : ℝ) = -x - e := by simp only [x, e]; ring
      simp only [u, harg]
      have hu_eq :
          (((twoBridgeSet c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ))) *
            ((cumSigCount c x : ℝ) / ((twoBridgeSet c).card : ℝ) -
              (cumSigCount c (-x - e) : ℝ) / ((twoBridgeSet c).card : ℝ)) +
            ((twoBridgePalindromes c).card : ℝ) / (2 * ((twoBridgeK c).card : ℝ)) =
          ((cumSigCount c x : ℝ) - (cumSigCount c (-x - e) : ℝ) +
            ((twoBridgePalindromes c).card : ℝ)) / (2 * ((twoBridgeK c).card : ℝ)) := by
        field_simp [hT_pos.ne', hK_pos.ne']
      rw [hu_eq, div_le_div_iff₀ hK_pos (by positivity)]
      nlinarith
  · push Not at ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with c hc
    have hneg : t * Real.sqrt (c : ℝ) < 0 :=
      mul_neg_of_neg_of_pos ht (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    rw [absKnotCumSigCount_eq_zero_of_neg hneg]
    simp

/-- Explicit non-vacuity sanity check at crossing number `10`, confirming that `T(10)`, `K(10)`,
`K_chiral(10)`, and `T_p(10)` are nonempty and match their closed-form cardinalities. -/
theorem nonvacuity_twoBridge_clt :
    0 < (twoBridgeSet 10).card ∧
      0 < (twoBridgeK 10).card ∧
      0 < (twoBridgeChiralK 10).card ∧
      (twoBridgeSet 10).card = 85 ∧
      (twoBridgeK 10).card = 45 ∧
      (twoBridgePalindromes 10).card = 5 := by
  have hT : (twoBridgeSet 10).card = 85 := by
    rw [card_twoBridgeSet_eq_jacobsthal (by omega)]
    have hJ := three_mul_jacobsthal_int 8
    norm_num at hJ
    change jacobsthal 8 = 85
    omega
  have hP : (twoBridgePalindromes 10).card = 5 := by
    rw [card_twoBridgePalindromes_eq_jacobsthal (by omega)]
    have hJ := three_mul_jacobsthal_int 4
    norm_num at hJ
    change jacobsthal 4 = 5
    omega
  have hK : (twoBridgeK 10).card = 45 := by
    have h2 := two_mul_card_twoBridgeK 10
    omega
  have hC : (twoBridgeChiralK 10).card = 85 := by
    rw [card_twoBridgeChiralK_of_even ⟨5, rfl⟩, hT]
  omega

end Papers.arxiv_2604_21107

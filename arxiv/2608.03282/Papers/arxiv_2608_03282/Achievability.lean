module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicheng Liu, Liuquan Yao, Guiying Yan,
   Zhiming Ma, Zechun Hu, "Reliability-Dependent Scaling Laws of Deterministic Identification
   over Binary Symmetric Channels", arXiv:2608.03282 (v1), https://arxiv.org/abs/2608.03282.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03282.CodingBounds
public import Papers.arxiv_2608_03282.Concentration
public import Papers.arxiv_2608_03282.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Achievability Scaling Laws for Deterministic Identification over Binary Symmetric Channels

Finite-blocklength and asymptotic achievability bounds for deterministic identification (DID) codes
over $\mathrm{BSC}(\delta)$ ($0 < \delta < 1 / 2$) across all polynomial reliability regimes
$-\log \eta_n \le c_{\mathrm{hi}} n^\alpha$ ($\alpha \in [0, 1]$). Combining Hamming-shell codes,
Gilbert–Varshamov rate bounds (`optimalDIDRate_ge_of_bscHammingShell`), and support-splitting
type-II bounds (`didTypeIIError_bscHammingShell_le_binomial_add`), we establish the large-deviation
($\alpha = 1$), moderate-deviation ($0 < \alpha < 1$), and central-limit ($\alpha = 0$) scaling laws
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_03282.achievable_bscHammingShell_of_tail_bounds`,
  `Papers.arxiv_2608_03282.maxHammingCodeCard_le_maxDIDCard_of_tail_bounds`,
  `Papers.arxiv_2608_03282.optimalDIDRate_ge_of_tail_bounds`.
- `Papers.arxiv_2608_03282.achievability_case_one`: large-deviation regime ($\alpha = 1$).
- `Papers.arxiv_2608_03282.achievability_case_two`: moderate-deviation regime ($0 < \alpha < 1$).
- `Papers.arxiv_2608_03282.achievability_case_three`: central-limit regime ($\alpha = 0$).
- `Papers.arxiv_2608_03282.achievability_second_order_asymptotics`,
  `Papers.arxiv_2608_03282.achievability_second_order_asymptotics_lt_one`.

## Source correspondence

In `arXiv:2608.03282v1`, Section III, Proof of achievability of
 (lines 492–935): Case 1 (lines 511–637), Case 2 (lines 643–774),
Case 3 (lines 778–932), and combined achievability (lines 323–343, 935).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators unitInterval Topology

/-! ### 1. Unified Hamming-Shell Achievability Criterion and Tail Monotonicity Helpers -/

section HammingShellCriterion

/-- Unified Hamming-shell achievability criterion over $\mathrm{BSC}(\delta)$: if the `Bin(n, δ)`
strict two-sided tail at radius `r` is at most `lam1` and, for every Hamming weight `m` with
`d ≤ m ≤ n`, the sum of the `Bin(n - m, δ)` two-sided tail at `r` and the `Bin(m, 1 - δ)` lower
fluctuation tail at `2 * r - (1 - 2 * δ) * m` is at most `lam2`, then
`bscHammingShellDIDCode δ n d r` is `(lam1, lam2)`-achievable. -/
theorem achievable_bscHammingShell_of_tail_bounds (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n d : ℕ} {r lam1 lam2 : ℝ}
    (htypeI :
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * δ|} ≤ lam1)
    (htypeII : ∀ m : ℕ, d ≤ m → m ≤ n →
      Bin(n - m, bscUnitInterval δ hδ0 hδ1).real
          {k : ℕ | r ≤ |(k : ℝ) - ((n - m : ℕ) : ℝ) * δ|} +
        Bin(m, unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
          {k : ℕ | (k : ℝ) - (m : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m : ℝ)} ≤ lam2) :
    IsAchievableDID (bsc δ hδ0 hδ1) (bscHammingShellDIDCode δ n d r) lam1 lam2 := by
  let C := bscHammingShellDIDCode δ n d r
  refine ⟨fun i ↦ (didTypeIError_bscHammingShellDIDCode δ hδ0 hδ1 n d r i).trans_le htypeI,
    fun i j hij ↦ ?_⟩
  let m := hammingDist (C.codewords i) (C.codewords j)
  have hdm : d ≤ m := le_hammingDist_bscHammingShellDIDCode δ n d r hij
  have hmn : m ≤ n := by
    simpa [Fintype.card_fin] using
      hammingDist_le_card_fintype (x := C.codewords i) (y := C.codewords j)
  exact (didTypeIIError_bscHammingShell_le_binomial_add δ hδ0 hδ1 C i j
    (bscHammingShellDIDCode_regions δ n d r i)).trans (htypeII m hdm hmn)

/-- Codeword-count corollary of `achievable_bscHammingShell_of_tail_bounds`: under the Hamming-shell
binomial tail bounds, `A₂(n, d) ≤ N*(BSC(δ), n, lam1, lam2)`. -/
theorem maxHammingCodeCard_le_maxDIDCard_of_tail_bounds (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n d : ℕ} {r lam1 lam2 : ℝ}
    (htypeI :
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * δ|} ≤ lam1)
    (htypeII : ∀ m : ℕ, d ≤ m → m ≤ n →
      Bin(n - m, bscUnitInterval δ hδ0 hδ1).real
          {k : ℕ | r ≤ |(k : ℝ) - ((n - m : ℕ) : ℝ) * δ|} +
        Bin(m, unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
          {k : ℕ | (k : ℝ) - (m : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m : ℝ)} ≤ lam2) :
    TauCeti.maxHammingCodeCard 2 n d ≤ maxDIDCard (bsc δ hδ0 hδ1) n lam1 lam2 :=
  card_le_maxDIDCard (bscHammingShellDIDCode δ n d r)
    (injective_bscHammingShellDIDCode_codewords δ n d r)
    (achievable_bscHammingShell_of_tail_bounds δ hδ0 hδ1 htypeI htypeII)

/-- Normalized DID rate corollary of `achievable_bscHammingShell_of_tail_bounds`: when `1 ≤ d` and
`2 * d ≤ n`, the Hamming-shell binomial tail bounds imply
`1 - h₂(d / n) ≤ R*(BSC(δ), n, lam1, lam2)`. -/
theorem optimalDIDRate_ge_of_tail_bounds (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n d : ℕ} (hd : 1 ≤ d) (hdn : 2 * d ≤ n) {r lam1 lam2 : ℝ}
    (htypeI :
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * δ|} ≤ lam1)
    (htypeII : ∀ m : ℕ, d ≤ m → m ≤ n →
      Bin(n - m, bscUnitInterval δ hδ0 hδ1).real
          {k : ℕ | r ≤ |(k : ℝ) - ((n - m : ℕ) : ℝ) * δ|} +
        Bin(m, unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
          {k : ℕ | (k : ℝ) - (m : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m : ℝ)} ≤ lam2) :
    1 - Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) ≤
      optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2 :=
  optimalDIDRate_ge_of_bscHammingShell δ hδ0 hδ1 hd hdn
    (achievable_bscHammingShell_of_tail_bounds δ hδ0 hδ1 htypeI htypeII)

/-- At `m = 0`, `{k | r ≤ |k - 0 * c|}` has zero `Bin(0, p)` probability whenever `0 < r`. -/
private lemma binomial_zero_twoSided_tail_eq_zero (p : unitInterval) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    Bin(0, p).real {k : ℕ | r ≤ |(k : ℝ) - ((0 : ℕ) : ℝ) * c|} = 0 := by
  have hnot : (0 : ℕ) ∉ {k : ℕ | r ≤ |(k : ℝ) - ((0 : ℕ) : ℝ) * c|} := by
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_mul, sub_zero, abs_zero, not_le]; exact hr
  rw [binomial_zero, measureReal_def, Measure.dirac_apply' _ .of_discrete,
    Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

/-- Uniform Hoeffding bound across all sub-blocklengths `m ≤ n` (`0 < r`). -/
private lemma binomial_twoSided_tail_le_hoeffding_of_le {n m : ℕ} (hmn : m ≤ n)
    (p : unitInterval) {r : ℝ} (hr : 0 < r) :
    Bin(m, p).real {k : ℕ | r ≤ |(k : ℝ) - (m : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * r ^ 2 / (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [binomial_zero_twoSided_tail_eq_zero p (p : ℝ) hr]; positivity
  · refine (binomial_twoSided_tail_le_hoeffding hm_pos p hr.le).trans ?_
    have hdiv : 2 * r ^ 2 / (n : ℝ) ≤ 2 * r ^ 2 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hm_pos) (Nat.cast_le.mpr hmn)
    have hneg : -2 * r ^ 2 / (m : ℝ) ≤ -2 * r ^ 2 / (n : ℝ) := by
      linarith [show -2 * r ^ 2 / (m : ℝ) = -(2 * r ^ 2 / (m : ℝ)) by ring,
        show -2 * r ^ 2 / (n : ℝ) = -(2 * r ^ 2 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) zero_le_two

/-- Normalized fluctuation `(γ * m - 2 * r) / √m` is nondecreasing in `m ≥ d`. -/
private lemma fluctuation_div_sqrt_mono {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) {d m : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) :
    (γ * (d : ℝ) - 2 * r) / Real.sqrt (d : ℝ) ≤
      (γ * (m : ℝ) - 2 * r) / Real.sqrt (m : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hd.trans hdm)
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsd_le : Real.sqrt (d : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hdm)
  have heq_d : (γ * (d : ℝ) - 2 * r) / Real.sqrt (d : ℝ) =
      γ * Real.sqrt (d : ℝ) - 2 * r / Real.sqrt (d : ℝ) := by
    rw [sub_div]; congr 1; rw [div_eq_iff hsd_pos.ne', mul_assoc, Real.mul_self_sqrt hd_pos.le]
  have heq_m : (γ * (m : ℝ) - 2 * r) / Real.sqrt (m : ℝ) =
      γ * Real.sqrt (m : ℝ) - 2 * r / Real.sqrt (m : ℝ) := by
    rw [sub_div]; congr 1; rw [div_eq_iff hsm_pos.ne', mul_assoc, Real.mul_self_sqrt hm_pos.le]
  rw [heq_d, heq_m]
  linarith [mul_le_mul_of_nonneg_left hsd_le hγ,
    div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * r) hsd_pos hsd_le]

/-- Twice the squared-fluctuation ratio `2 * (γ * m - 2 * r) ^ 2 / m` is nondecreasing in `m ≥ d`
whenever the numerator at `d` is nonnegative. -/
private lemma fluctuation_two_mul_sq_div_mono {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) {d m : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) (hnum : 0 ≤ γ * (d : ℝ) - 2 * r) :
    2 * (γ * (d : ℝ) - 2 * r) ^ 2 / (d : ℝ) ≤ 2 * (γ * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hd.trans hdm)
  have hsq := pow_le_pow_left₀ (div_nonneg hnum (Real.sqrt_nonneg _))
    (fluctuation_div_sqrt_mono hγ hr hd hdm) 2
  rw [div_pow, Real.sq_sqrt hd_pos.le, div_pow, Real.sq_sqrt hm_pos.le] at hsq
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsq zero_le_two

/-- Two-sided reduction of `optimalDIDRate_ge_of_tail_bounds` combined with binary-entropy
monotonicity on `[0, 1 / 2]`: when `d = ⌊x * n⌋₊` with `1 ≤ x * n`, `x ≤ 1 / 2`, and two-sided
binomial tails bounded by `η`, `η / 2`, and `η / 2` for `η = min lam1 lam2`, the optimal DID rate
is at least `1 - h₂(x)`. -/
private lemma optimalDIDRate_ge_of_twoSided_floor (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (r : ℝ) {n : ℕ} {x lam1 lam2 : ℝ} (hn : 1 ≤ n) (hx_ge : 1 ≤ x * (n : ℝ))
    (hx_half : x ≤ 1 / 2)
    (htypeI :
      Bin(n, bscUnitInterval δ hδ0 hδ1).real
        {k : ℕ | r ≤ |(k : ℝ) - (n : ℝ) * δ|} ≤ min lam1 lam2)
    (htypeII_1 : ∀ m : ℕ, ⌊x * (n : ℝ)⌋₊ ≤ m → m ≤ n →
      Bin(n - m, bscUnitInterval δ hδ0 hδ1).real
        {k : ℕ | r ≤ |(k : ℝ) - ((n - m : ℕ) : ℝ) * δ|} ≤ min lam1 lam2 / 2)
    (htypeII_2 : ∀ m : ℕ, ⌊x * (n : ℝ)⌋₊ ≤ m → m ≤ n →
      Bin(m, unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
        {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (1 - δ)|} ≤
          min lam1 lam2 / 2) :
    1 - Real.qaryEntropyBase 2 x ≤ optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := pos_of_mul_pos_left (zero_lt_one.trans_le hx_ge) hn_pos.le
  set d : ℕ := ⌊x * (n : ℝ)⌋₊
  have hd1 : 1 ≤ d := Nat.le_floor (by simpa using hx_ge)
  have hd_le_xn : (d : ℝ) ≤ x * (n : ℝ) := Nat.floor_le (by positivity)
  have hdn_div : (d : ℝ) / (n : ℝ) ≤ x := (div_le_iff₀ hn_pos).mpr hd_le_xn
  have hdn2 : 2 * d ≤ n := by
    have h2 : 2 * (d : ℝ) ≤ (n : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hx_half hn_pos.le]
    exact_mod_cast h2
  have hrate_d : 1 - Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) ≤
      optimalDIDRate (bsc δ hδ0 hδ1) n lam1 lam2 := by
    refine optimalDIDRate_ge_of_tail_bounds δ hδ0 hδ1 hd1 hdn2 (r := r) ?_ fun m hdm hmn ↦ ?_
    · exact ((binomial_strict_tail_le_twoSided_tail n (bscUnitInterval δ hδ0 hδ1) r).trans
        htypeI).trans (min_le_left _ _)
    · let p₂ := unitInterval.symm (bscUnitInterval δ hδ0 hδ1)
      have hp₂_coe : (p₂ : ℝ) = 1 - δ := by simp [p₂]
      have hlow : Bin(m, p₂).real
          {k : ℕ | (k : ℝ) - (m : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m : ℝ)} ≤
          Bin(m, p₂).real
            {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (1 - δ)|} := by
        have hset1 : {k : ℕ | (k : ℝ) - (m : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m : ℝ)} =
            {k : ℕ | (k : ℝ) - (m : ℝ) * (p₂ : ℝ) ≤ -((1 - 2 * δ) * (m : ℝ) - 2 * r)} := by
          ext k; simp only [Set.mem_ofPred_eq, hp₂_coe]; constructor <;> intro h <;> linarith
        have hset2 : {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (1 - δ)|} =
            {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (p₂ : ℝ)|} := by
          simp only [hp₂_coe]
        rw [hset1, hset2]
        exact binomial_lower_tail_le_twoSided_tail m p₂ ((1 - 2 * δ) * (m : ℝ) - 2 * r)
      linarith [htypeII_1 m hdm hmn, hlow.trans (htypeII_2 m hdm hmn), min_le_right lam1 lam2]
  linarith [qaryEntropyBase_two_monoOn ⟨by positivity, hdn_div.trans hx_half⟩
    ⟨hx_pos.le, hx_half⟩ hdn_div]

private lemma exp_neg_le_reliabilityParam {η B : ℝ} (hpos : 0 < η) (hlog : -Real.log η ≤ B) :
    Real.exp (-B) ≤ η := by
  rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (by linarith)

end HammingShellCriterion

/-! ### 2. Case 1 — Large-Deviation Regime ($\alpha = 1$) -/

section CaseOneLargeDeviation

/-- **Large-deviation achievability bound ($\alpha = 1$)**: for $0 < \delta < 1 / 2$ and
$0 < c_{\mathrm{hi}} < (1 - 2\delta)^2 / 32$, there exists a constant $C_1 \in (0, 1 / 2)$
(explicitly $C_1 = \sqrt{8 c_{\mathrm{hi}}} / (1 - 2\delta)$, depending only on $\delta$ and
$c_{\mathrm{hi}}$) such that for any sequences $\lambda_{1, n}, \lambda_{2, n}$ whose reliability
parameter $\eta_n = \min(\lambda_{1, n}, \lambda_{2, n})$ is eventually positive and satisfies
$-\log \eta_n \le c_{\mathrm{hi}} n$, we eventually have
$1 - h_2(C_1) \le R^*(\mathrm{BSC}(\delta), n, \lambda_{1, n}, \lambda_{2, n})$. -/
theorem achievability_case_one (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {c_hi : ℝ} (hc_hi : 0 < c_hi) (hc_small : c_hi < (1 - 2 * δ) ^ 2 / 32) :
    ∃ C₁ > 0, C₁ < 1 / 2 ∧ ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n) →
      (∀ᶠ n : ℕ in Filter.atTop, -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ)) →
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.qaryEntropyBase 2 C₁ ≤ optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) := by
  have hγ_pos : 0 < 1 - 2 * δ := by linarith
  let u : ℝ := Real.sqrt (2 * c_hi)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = 2 * c_hi := Real.sq_sqrt (by positivity)
  let C₁ : ℝ := (2 * u) / (1 - 2 * δ)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_lt_half : C₁ < 1 / 2 := by
    have h4u : (2 * u) ^ 2 < ((1 - 2 * δ) / 2) ^ 2 := by
      calc (2 * u) ^ 2 = 8 * c_hi := by linear_combination 4 * hu_sq
        _ < (1 - 2 * δ) ^ 2 / 4 := by linarith
        _ = ((1 - 2 * δ) / 2) ^ 2 := by ring
    have hlt : 2 * u < (1 - 2 * δ) / 2 := by nlinarith [sq_nonneg (2 * u - (1 - 2 * δ) / 2)]
    rw [show C₁ = (2 * u) / (1 - 2 * δ) from rfl, div_lt_iff₀ hγ_pos]; linarith
  refine ⟨C₁, hC₁_pos, hC₁_lt_half, fun {lam1 lam2} hpos hrel ↦ ?_⟩
  let N₀ : ℝ := max (8 / C₁) ((16 * Real.log 4) / (9 * c_hi))
  filter_upwards [Filter.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀, hpos, hrel] with n hn1 hnN hη_pos hη_rel
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hC₁_n_ge8 : 8 ≤ C₁ * (n : ℝ) := by
    have := (div_le_iff₀ hC₁_pos).mp ((le_max_left _ _).trans hnN); linarith
  have hη_lb : Real.exp (-(c_hi * (n : ℝ))) ≤ min (lam1 n) (lam2 n) := by
    rw [reliabilityParam_apply] at hη_pos hη_rel
    exact exp_neg_le_reliabilityParam hη_pos hη_rel
  have hexp_bound : 2 * Real.exp (-((25 / 16) * c_hi * (n : ℝ))) ≤ min (lam1 n) (lam2 n) / 2 := by
    have hlog4 : Real.log 4 ≤ (9 / 16) * c_hi * (n : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 9 * c_hi)).mp ((le_max_right _ _).trans hnN)
      linarith
    have h4 : 4 * Real.exp (-((25 / 16) * c_hi * (n : ℝ))) ≤ Real.exp (-(c_hi * (n : ℝ))) := by
      rw [show (4 : ℝ) = Real.exp (Real.log 4) from (Real.exp_log (by norm_num)).symm,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  let r : ℝ := (5 / 8) * u * (n : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_exp : -2 * r ^ 2 / (n : ℝ) = -((25 / 16) * c_hi * (n : ℝ)) := by
    dsimp only [r]
    calc -2 * ((5 / 8) * u * (n : ℝ)) ^ 2 / (n : ℝ)
        = -(25 / 32) * u ^ 2 * ((n : ℝ) ^ 2 / (n : ℝ)) := by ring
      _ = -((25 / 16) * c_hi * (n : ℝ)) := by
          rw [hu_sq, sq, mul_div_cancel_right₀ _ hn_pos.ne']; ring
  refine optimalDIDRate_ge_of_twoSided_floor δ hδ0 hδ1 r hn1 (by linarith) hC₁_lt_half.le
    ?_ (fun m _ _ ↦ ?_) (fun m hdm _ ↦ ?_)
  · have h1 := binomial_twoSided_tail_le_hoeffding_of_le (le_rfl : n ≤ n)
      (bscUnitInterval δ hδ0 hδ1) hr_pos
    simp only [coe_bscUnitInterval, hr_exp] at h1
    have hη_nn : 0 ≤ min (lam1 n) (lam2 n) := le_of_lt (by rwa [reliabilityParam_apply] at hη_pos)
    linarith
  · have h1 := binomial_twoSided_tail_le_hoeffding_of_le (Nat.sub_le n m)
      (bscUnitInterval δ hδ0 hδ1) hr_pos
    simp only [coe_bscUnitInterval, hr_exp] at h1
    exact h1.trans hexp_bound
  · set d : ℕ := ⌊C₁ * (n : ℝ)⌋₊
    have hd1 : 1 ≤ d := Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ C₁ * (n : ℝ)))
    have hm1 : 1 ≤ m := hd1.trans hdm
    have hd_lb : (7 / 8) * C₁ * (n : ℝ) ≤ (d : ℝ) := by
      linarith [Nat.sub_one_lt_floor (C₁ * (n : ℝ))]
    have hd_ub : (d : ℝ) ≤ (1 / 2) * (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hC₁_lt_half.le hn_pos.le)
    have hγC₁ : (1 - 2 * δ) * C₁ = 2 * u := mul_div_cancel₀ (2 * u) hγ_pos.ne'
    have hsd_lb : (1 / 2) * u * (n : ℝ) ≤ (1 - 2 * δ) * (d : ℝ) - 2 * r := by
      have hmul := mul_le_mul_of_nonneg_left hd_lb hγ_pos.le
      have h74 : (1 - 2 * δ) * ((7 / 8) * C₁ * (n : ℝ)) = (7 / 4) * u * (n : ℝ) := by
        calc (1 - 2 * δ) * ((7 / 8) * C₁ * (n : ℝ))
            = (7 / 8) * ((1 - 2 * δ) * C₁) * (n : ℝ) := by ring
          _ = (7 / 4) * u * (n : ℝ) := by rw [hγC₁]; ring
      dsimp only [r]; linarith
    have hsd_pos : 0 < (1 - 2 * δ) * (d : ℝ) - 2 * r :=
      (by positivity : 0 < (1 / 2) * u * (n : ℝ)).trans_le hsd_lb
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hsq_d : 2 * c_hi * (n : ℝ) ≤
        2 * ((1 - 2 * δ) * (d : ℝ) - 2 * r) ^ 2 / (d : ℝ) := by
      have hnum : ((1 / 2) * u * (n : ℝ)) ^ 2 ≤ ((1 - 2 * δ) * (d : ℝ) - 2 * r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsd_lb 2
      calc 2 * c_hi * (n : ℝ) = 2 * ((1 / 2) * u * (n : ℝ)) ^ 2 / ((1 / 2) * (n : ℝ)) := by
            rw [show ((1 / 2) * u * (n : ℝ)) ^ 2 = (1 / 4) * u ^ 2 * (n : ℝ) ^ 2 by ring, hu_sq]
            field_simp [hn_pos.ne']; ring
        _ ≤ 2 * ((1 / 2) * u * (n : ℝ)) ^ 2 / (d : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hd_pos hd_ub
        _ ≤ 2 * ((1 - 2 * δ) * (d : ℝ) - 2 * r) ^ 2 / (d : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hsq_m :=
      hsq_d.trans (fluctuation_two_mul_sq_div_mono hγ_pos.le hr_pos.le hd1 hdm hsd_pos.le)
    have hsm_nonneg : 0 ≤ (1 - 2 * δ) * (m : ℝ) - 2 * r := by
      have : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hdm
      nlinarith
    let p₂ := unitInterval.symm (bscUnitInterval δ hδ0 hδ1)
    have hp₂_coe : (p₂ : ℝ) = 1 - δ := by simp [p₂]
    have hhoeff : Bin(m, p₂).real
        {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (1 - δ)|} ≤
        2 * Real.exp (-2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ)) := by
      simpa only [hp₂_coe] using binomial_twoSided_tail_le_hoeffding hm1 p₂ hsm_nonneg
    have hexp_le : 2 * Real.exp (-2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ)) ≤
        2 * Real.exp (-((25 / 16) * c_hi * (n : ℝ))) := by
      gcongr
      linarith [mul_pos hc_hi hn_pos, show -2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ) =
        -(2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ)) by ring]
    exact (hhoeff.trans hexp_le).trans hexp_bound

end CaseOneLargeDeviation

/-! ### 3. Case 2 — Moderate-Deviation Regime ($0 < \alpha < 1$) -/

section CaseTwoModerateDeviation

private lemma tendsto_moderate_scale_div_lin {α : ℝ} (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 + α) / 2) / (n : ℝ)) atTop (nhds 0) := by
  have hexp : 0 < (1 - α) / 2 := by linarith
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 - α) / 2))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [inv_eq_one_div, div_eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne' hn_pos.ne', one_mul,
    ← Real.rpow_add hn_pos, show (1 + α) / 2 + (1 - α) / 2 = 1 by ring, Real.rpow_one]

private lemma tendsto_moderate_scale_div_sqrt {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 + α) / 2) / Real.sqrt (n : ℝ)) atTop atTop := by
  have hexp : 0 < α / 2 := by linarith
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne',
    ← Real.rpow_add hn_pos, show α / 2 + 1 / 2 = (1 + α) / 2 by ring]

/-- **Moderate-deviation achievability bound ($0 < \alpha < 1$)**: for $0 < \delta < 1 / 2$,
$\alpha \in (0, 1)$, and $c_{\mathrm{hi}} > 0$, there exists $C_1 > 0$ (depending only on
$\delta$ and $c_{\mathrm{hi}}$) such that for any sequences $\lambda_{1, n}, \lambda_{2, n}$ whose
reliability parameter $\eta_n = \min(\lambda_{1, n}, \lambda_{2, n})$ is eventually positive and
satisfies $-\log \eta_n \le c_{\mathrm{hi}} n^\alpha$, we eventually have
$1 - h_2(C_1 / n^{(1 - \alpha) / 2}) \le
R^*(\mathrm{BSC}(\delta), n, \lambda_{1, n}, \lambda_{2, n})$. -/
theorem achievability_case_two (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_hi : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hc_hi : 0 < c_hi) :
    ∃ C₁ > 0, ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n) →
      (∀ᶠ n : ℕ in Filter.atTop,
        -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) →
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)) ≤
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) := by
  have hγ_pos : 0 < 1 - 2 * δ := by linarith
  let σ2 : ℝ := δ * (1 - δ)
  have hσ2_pos : 0 < σ2 := mul_pos hδ0 (by linarith)
  let a : ℝ := Real.sqrt (4 * c_hi * σ2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 4 * c_hi * σ2 := Real.sq_sqrt (by positivity)
  let C₁ : ℝ := (2 * a + 2) / (1 - 2 * δ)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun {lam1 lam2} hpos hrel ↦ ?_⟩
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((1 + α) / 2)
  let p₁ : unitInterval := bscUnitInterval δ hδ0 hδ1
  have hp₁0 : 0 < (p₁ : ℝ) := hδ0
  have hp₁1 : (p₁ : ℝ) < 1 := by simp [p₁]; linarith
  have hmd := binomial_moderate_deviation_bound p₁ hp₁0 hp₁1 ha_pos
    (show 0 < c_hi / 2 by positivity)
    (tendsto_moderate_scale_div_lin hα.2) (tendsto_moderate_scale_div_sqrt hα.1)
  have hlin_small : ∀ᶠ n : ℕ in Filter.atTop, b n / (n : ℝ) < σ2 / a :=
    (tendsto_moderate_scale_div_lin hα.2).eventually (Iio_mem_nhds (by positivity))
  have htend_pos : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - α) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hα.2] : 0 < (1 - α) / 2)).comp tendsto_natCast_atTop_atTop
  have htend_b : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hα.1] : 0 < (1 + α) / 2)).comp tendsto_natCast_atTop_atTop
  have htend_α : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα.1).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, hmd, hlin_small,
    htend_pos.eventually_ge_atTop (max (2 * C₁) ((3 / 4) * C₁ * c_hi)),
    htend_b.eventually_ge_atTop (max (1 / C₁) 1),
    htend_α.eventually_ge_atTop ((2 * Real.log 4) / c_hi),
    hpos, hrel] with n hn1 hmd_n hlin_n hn_gap hb_ge hn_α hη_pos hη_rel
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hb_pos : 0 < b n := Real.rpow_pos_of_pos hn_pos _
  have hb_sq_div : b n ^ 2 / (n : ℝ) = (n : ℝ) ^ α := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      show (1 + α) / 2 * ((2 : ℕ) : ℝ) = 1 + α by push_cast; ring,
      div_eq_iff hn_pos.ne', Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
  let x : ℝ := C₁ / (n : ℝ) ^ ((1 - α) / 2)
  have hx_mul_n : x * (n : ℝ) = C₁ * b n := by
    dsimp only [x, b]
    rw [div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', mul_assoc,
      ← Real.rpow_add hn_pos, show (1 + α) / 2 + (1 - α) / 2 = 1 by ring, Real.rpow_one]
  have hx_ge1 : 1 ≤ x * (n : ℝ) := by
    rw [hx_mul_n]
    have := (div_le_iff₀ hC₁_pos).mp ((le_max_left _ _).trans hb_ge)
    linarith
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    have h1 : 2 * C₁ ≤ (n : ℝ) ^ ((1 - α) / 2) := (le_max_left _ _).trans hn_gap
    linarith
  have hη_lb : Real.exp (-(c_hi * (n : ℝ) ^ α)) ≤ min (lam1 n) (lam2 n) := by
    rw [reliabilityParam_apply] at hη_pos hη_rel
    exact exp_neg_le_reliabilityParam hη_pos hη_rel
  have hexp_bound : 2 * Real.exp (-((3 / 2) * c_hi * (n : ℝ) ^ α)) ≤
      min (lam1 n) (lam2 n) / 2 := by
    have hlog4 : Real.log 4 ≤ (1 / 2) * c_hi * (n : ℝ) ^ α := by
      have := (div_le_iff₀ hc_hi).mp hn_α; linarith
    have h4 : 4 * Real.exp (-((3 / 2) * c_hi * (n : ℝ) ^ α)) ≤
        Real.exp (-(c_hi * (n : ℝ) ^ α)) := by
      rw [show (4 : ℝ) = Real.exp (Real.log 4) from (Real.exp_log (by norm_num)).symm,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  let r : ℝ := a * b n
  have hr_pos : 0 < r := mul_pos ha_pos hb_pos
  refine optimalDIDRate_ge_of_twoSided_floor δ hδ0 hδ1 r hn1 hx_ge1 hx_half
    ?_ (fun m _ _ ↦ ?_) (fun m hdm _ ↦ ?_)
  · have hcoef : a ^ 2 / (2 * ((p₁ : ℝ) * (1 - (p₁ : ℝ)))) - c_hi / 2 = (3 / 2) * c_hi := by
      simp only [p₁, coe_bscUnitInterval]
      rw [show δ * (1 - δ) = σ2 from rfl, ha_sq]; field_simp [hσ2_pos.ne']; ring
    rw [hcoef, hb_sq_div, show -(3 / 2 * c_hi) * (n : ℝ) ^ α = -((3 / 2) * c_hi * (n : ℝ) ^ α)
      by ring] at hmd_n
    dsimp only [p₁, r, b] at hmd_n ⊢
    simp only [coe_bscUnitInterval] at hmd_n
    have hη_nn : 0 ≤ min (lam1 n) (lam2 n) := le_of_lt (by rwa [reliabilityParam_apply] at hη_pos)
    linarith
  · rcases Nat.eq_zero_or_pos (n - m) with hzero | hpos_nm
    · rw [hzero, binomial_zero_twoSided_tail_eq_zero _ δ hr_pos]
      have hη_nn : 0 ≤ min (lam1 n) (lam2 n) := le_of_lt (by rwa [reliabilityParam_apply] at hη_pos)
      linarith
    · have hbern := binomial_twoSided_tail_le_bernstein p₁ hp₁0 hp₁1 hpos_nm hr_pos.le
      simp only [p₁, coe_bscUnitInterval, show δ * (1 - δ) = σ2 from rfl] at hbern
      have hr_lt : r < (n : ℝ) * σ2 := by
        dsimp only [r]; linarith [(div_lt_div_iff₀ hn_pos ha_pos).mp hlin_n]
      have hden : 2 * (((n - m : ℕ) : ℝ) * σ2 + r / 3) ≤ (8 / 3) * (n : ℝ) * σ2 := by
        have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n m)
        nlinarith
      have hquot : (3 / 2) * c_hi * (n : ℝ) ^ α ≤
          r ^ 2 / (2 * (((n - m : ℕ) : ℝ) * σ2 + r / 3)) := by
        calc (3 / 2) * c_hi * (n : ℝ) ^ α = r ^ 2 / ((8 / 3) * (n : ℝ) * σ2) := by
              dsimp only [r]; rw [mul_pow, ha_sq, ← hb_sq_div]
              field_simp [hn_pos.ne', hσ2_pos.ne']; ring
          _ ≤ r ^ 2 / (2 * (((n - m : ℕ) : ℝ) * σ2 + r / 3)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have hexp_le : 2 * Real.exp (-r ^ 2 / (2 * (((n - m : ℕ) : ℝ) * σ2 + r / 3))) ≤
          2 * Real.exp (-((3 / 2) * c_hi * (n : ℝ) ^ α)) := by
        gcongr
        linarith [show -r ^ 2 / (2 * (((n - m : ℕ) : ℝ) * σ2 + r / 3)) =
          -(r ^ 2 / (2 * (((n - m : ℕ) : ℝ) * σ2 + r / 3))) by ring]
      exact (hbern.trans hexp_le).trans hexp_bound
  · set d : ℕ := ⌊x * (n : ℝ)⌋₊
    have hd1 : 1 ≤ d := Nat.le_floor (by simpa using hx_ge1)
    have hm1 : 1 ≤ m := hd1.trans hdm
    have hb1 : 1 ≤ b n := (le_max_right _ _).trans hb_ge
    have hd_gt : C₁ * b n - 1 < (d : ℝ) := by
      rw [← hx_mul_n]; exact Nat.sub_one_lt_floor (x * (n : ℝ))
    have hd_ub : (d : ℝ) ≤ C₁ * b n := by
      rw [← hx_mul_n]; exact Nat.floor_le (by positivity)
    have hγC₁ : (1 - 2 * δ) * C₁ = 2 * a + 2 := mul_div_cancel₀ (2 * a + 2) hγ_pos.ne'
    have hsd_lb : b n ≤ (1 - 2 * δ) * (d : ℝ) - 2 * r := by
      have hmul : (1 - 2 * δ) * (C₁ * b n - 1) ≤ (1 - 2 * δ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd_gt.le hγ_pos.le
      have hexp1 : (1 - 2 * δ) * (C₁ * b n - 1) = (2 * a + 2) * b n - (1 - 2 * δ) := by
        calc (1 - 2 * δ) * (C₁ * b n - 1) = ((1 - 2 * δ) * C₁) * b n - (1 - 2 * δ) := by ring
          _ = (2 * a + 2) * b n - (1 - 2 * δ) := by rw [hγC₁]
      dsimp only [r]; linarith
    have hsd_pos : 0 < (1 - 2 * δ) * (d : ℝ) - 2 * r := hb_pos.trans_le hsd_lb
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hbn_split : b n = (n : ℝ) ^ ((1 - α) / 2) * (n : ℝ) ^ α := by
      dsimp only [b]; rw [← Real.rpow_add hn_pos, show (1 - α) / 2 + α = (1 + α) / 2 by ring]
    have hgap_c : (3 / 4) * C₁ * c_hi ≤ (n : ℝ) ^ ((1 - α) / 2) := (le_max_right _ _).trans hn_gap
    have hsq_d : (3 / 2) * c_hi * (n : ℝ) ^ α ≤
        2 * ((1 - 2 * δ) * (d : ℝ) - 2 * r) ^ 2 / (d : ℝ) := by
      have hnum : b n ^ 2 ≤ ((1 - 2 * δ) * (d : ℝ) - 2 * r) ^ 2 :=
        pow_le_pow_left₀ hb_pos.le hsd_lb 2
      have h1 : (3 / 2) * c_hi * (n : ℝ) ^ α ≤ (2 / C₁) * b n := by
        calc (3 / 2) * c_hi * (n : ℝ) ^ α
            = ((2 / C₁) * ((3 / 4) * C₁ * c_hi)) * (n : ℝ) ^ α := by field_simp [hC₁_pos.ne']; ring
          _ ≤ ((2 / C₁) * (n : ℝ) ^ ((1 - α) / 2)) * (n : ℝ) ^ α := by gcongr
          _ = (2 / C₁) * b n := by rw [hbn_split]; ring
      calc (3 / 2) * c_hi * (n : ℝ) ^ α ≤ (2 / C₁) * b n := h1
        _ = 2 * b n ^ 2 / (C₁ * b n) := by field_simp [hC₁_pos.ne', hb_pos.ne']
        _ ≤ 2 * b n ^ 2 / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd_pos hd_ub
        _ ≤ 2 * ((1 - 2 * δ) * (d : ℝ) - 2 * r) ^ 2 / (d : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hsq_m :=
      hsq_d.trans (fluctuation_two_mul_sq_div_mono hγ_pos.le hr_pos.le hd1 hdm hsd_pos.le)
    have hsm_nonneg : 0 ≤ (1 - 2 * δ) * (m : ℝ) - 2 * r := by
      have : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hdm
      nlinarith
    let p₂ := unitInterval.symm p₁
    have hp₂_coe : (p₂ : ℝ) = 1 - δ := by simp [p₂, p₁]
    have hhoeff : Bin(m, p₂).real
        {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (1 - δ)|} ≤
        2 * Real.exp (-2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ)) := by
      simpa only [hp₂_coe] using binomial_twoSided_tail_le_hoeffding hm1 p₂ hsm_nonneg
    have hexp_le : 2 * Real.exp (-2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ)) ≤
        2 * Real.exp (-((3 / 2) * c_hi * (n : ℝ) ^ α)) := by
      gcongr
      linarith [show -2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ) =
        -(2 * ((1 - 2 * δ) * (m : ℝ) - 2 * r) ^ 2 / (m : ℝ)) by ring]
    exact (hhoeff.trans hexp_le).trans hexp_bound

end CaseTwoModerateDeviation

/-! ### 4. Case 3 — Central-Limit / Bounded-Error Regime ($\alpha = 0$) -/

section CaseThreeCentralLimit

/-- **Central-limit and bounded-error achievability bound ($\alpha = 0$)**: for
$0 < \delta < 1 / 2$ and $c_{\mathrm{hi}} > 0$, there exists $C_1 > 0$ (depending only on
$\delta$ and $c_{\mathrm{hi}}$) such that for any sequences $\lambda_{1, n}, \lambda_{2, n}$ whose
reliability parameter $\eta_n = \min(\lambda_{1, n}, \lambda_{2, n})$ is eventually positive and
satisfies $-\log \eta_n \le c_{\mathrm{hi}}$ (equivalently $\eta_n \ge e^{-c_{\mathrm{hi}}}$),
we eventually have
$1 - h_2(C_1 / \sqrt{n}) \le R^*(\mathrm{BSC}(\delta), n, \lambda_{1, n}, \lambda_{2, n})$. -/
theorem achievability_case_three (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {c_hi : ℝ} (hc_hi : 0 < c_hi) :
    ∃ C₁ > 0, ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n) →
      (∀ᶠ n : ℕ in Filter.atTop, -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi) →
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.qaryEntropyBase 2 (C₁ / Real.sqrt (n : ℝ)) ≤
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) := by
  have hγ_pos : 0 < 1 - 2 * δ := by linarith
  let l : ℝ := Real.exp (-c_hi)
  have hl_pos : 0 < l := Real.exp_pos _
  let sdev : ℝ := Real.sqrt (δ * (1 - δ))
  have hsdev_pos : 0 < sdev := Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith))
  let M : ℝ := max (2 * (c_hi + Real.log 4)) ((c_hi + Real.log 4) / (4 * sdev ^ 2))
  have hM_pos : 0 < M := lt_max_of_lt_left (by positivity)
  let a : ℝ := Real.sqrt M
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hM_pos
  have ha_sq : a ^ 2 = M := Real.sq_sqrt hM_pos.le
  have hQ_bound : 2 * gaussianQ a ≤ l / 4 := by
    have hmills := (gaussianQ_lt_half_mul_exp_neg_sq_div_two ha_pos).le
    have ha2 : 2 * (c_hi + Real.log 4) ≤ a ^ 2 := ha_sq.symm ▸ le_max_left _ _
    have hexp : Real.exp (-a ^ 2 / 2) ≤ l / 4 := by
      have h1 : l / 4 = Real.exp (-c_hi - Real.log 4) := by
        dsimp only [l]; rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      rw [h1]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hhoeff_const : 2 * Real.exp (-4 * a ^ 2 * sdev ^ 2) ≤ l / 2 := by
    have ha4 : (c_hi + Real.log 4) / (4 * sdev ^ 2) ≤ a ^ 2 := ha_sq.symm ▸ le_max_right _ _
    have hmul : c_hi + Real.log 4 ≤ 4 * a ^ 2 * sdev ^ 2 := by
      have := (div_le_iff₀ (by positivity : 0 < 4 * sdev ^ 2)).mp ha4; linarith
    have h4 : 4 * Real.exp (-4 * a ^ 2 * sdev ^ 2) ≤ l := by
      dsimp only [l]
      nth_rw 1 [show (4 : ℝ) = Real.exp (Real.log 4) from (Real.exp_log (by norm_num)).symm]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  let C₁ : ℝ := (3 * a * sdev + 1) / (1 - 2 * δ)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun {lam1 lam2} hpos hrel ↦ ?_⟩
  have h1mδ : 0 < 1 - δ := by linarith
  let B_BE : ℝ := 54 * (δ * (1 - δ) ^ 3 + (1 - δ) * δ ^ 3) / sdev ^ 3
  have hB_pos : 0 < B_BE := by positivity
  let S₀ : ℝ := max (max 1 (1 / C₁))
    (max (max (2 * C₁) (Real.sqrt 2 * (4 * B_BE / l))) (((4 * B_BE / l) ^ 2 + 1) / C₁))
  have htend_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
  filter_upwards [Filter.eventually_ge_atTop 1, htend_sqrt.eventually_ge_atTop S₀,
    hpos, hrel] with n hn1 hsq_ge hη_pos hη_rel
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge1 : 1 ≤ Real.sqrt (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hsq_ge)
  have hsq_C₁_inv : 1 / C₁ ≤ Real.sqrt (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hsq_ge)
  have hsq_2C₁ : 2 * C₁ ≤ Real.sqrt (n : ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hsq_ge))
  have hsq_BE : Real.sqrt 2 * (4 * B_BE / l) ≤ Real.sqrt (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hsq_ge))
  have hsq_dBE : ((4 * B_BE / l) ^ 2 + 1) / C₁ ≤ Real.sqrt (n : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hsq_ge)
  have hl_le_η : l ≤ min (lam1 n) (lam2 n) := by
    rw [reliabilityParam_apply] at hη_pos hη_rel
    exact exp_neg_le_reliabilityParam hη_pos hη_rel
  let x : ℝ := C₁ / Real.sqrt (n : ℝ)
  have hx_mul_n : x * (n : ℝ) = C₁ * Real.sqrt (n : ℝ) := by
    dsimp only [x]
    rw [div_mul_eq_mul_div, div_eq_iff hsqn_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le]
  have hx_ge1 : 1 ≤ x * (n : ℝ) := by
    rw [hx_mul_n]; linarith [(div_le_iff₀ hC₁_pos).mp hsq_C₁_inv]
  have hx_half : x ≤ 1 / 2 := by dsimp only [x]; rw [div_le_iff₀ hsqn_pos]; linarith
  let r : ℝ := a * (sdev * Real.sqrt (n : ℝ))
  have hr_pos : 0 < r := by positivity
  let p₁ : unitInterval := bscUnitInterval δ hδ0 hδ1
  have hp₁0 : 0 < (p₁ : ℝ) := hδ0
  have hp₁1 : (p₁ : ℝ) < 1 := by simp [p₁]; linarith
  refine optimalDIDRate_ge_of_twoSided_floor δ hδ0 hδ1 r hn1 hx_ge1 hx_half
    ?_ (fun m _ _ ↦ ?_) (fun m hdm hmn ↦ ?_)
  · have hbe := binomial_berry_esseen_twoSided_bound p₁ hp₁0 hp₁1 hn1 ha_pos.le
    simp only [p₁, coe_bscUnitInterval, show Real.sqrt (δ * (1 - δ)) = sdev from rfl] at hbe
    have hrem : 54 * (δ * (1 - δ) ^ 3 + (1 - δ) * δ ^ 3) / (sdev ^ 3 * Real.sqrt (n : ℝ)) =
        B_BE / Real.sqrt (n : ℝ) := by dsimp only [B_BE]; rw [div_div]
    rw [hrem] at hbe
    have hB_le : B_BE / Real.sqrt (n : ℝ) ≤ l / 4 := by
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
        Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt one_lt_two.le)
      have h1 : 4 * B_BE / l ≤ Real.sqrt (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hsqrt2 (by positivity : 0 ≤ 4 * B_BE / l)]
      rw [div_le_iff₀ hsqn_pos]; linarith [(div_le_iff₀ hl_pos).mp h1]
    linarith
  · rcases Nat.eq_zero_or_pos (n - m) with hzero | hk_pos
    · rw [hzero, binomial_zero_twoSided_tail_eq_zero _ δ hr_pos]; linarith
    · rcases le_or_gt ((n - m : ℕ) : ℝ) ((n : ℝ) / 2) with hk_small | hk_large
      · have hhoeff := binomial_twoSided_tail_le_hoeffding hk_pos p₁ hr_pos.le
        simp only [p₁, coe_bscUnitInterval] at hhoeff
        have hk_real_pos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr hk_pos
        have hr_sq : r ^ 2 = a ^ 2 * sdev ^ 2 * (n : ℝ) := by
          dsimp only [r]; rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
        have hquot : 4 * a ^ 2 * sdev ^ 2 ≤ 2 * r ^ 2 / ((n - m : ℕ) : ℝ) := by
          calc 4 * a ^ 2 * sdev ^ 2 = 2 * r ^ 2 / ((n : ℝ) / 2) := by
                rw [hr_sq]; field_simp [hn_pos.ne']; ring
            _ ≤ 2 * r ^ 2 / ((n - m : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hk_real_pos hk_small
        have hexp_le : 2 * Real.exp (-2 * r ^ 2 / ((n - m : ℕ) : ℝ)) ≤
            2 * Real.exp (-4 * a ^ 2 * sdev ^ 2) := by
          gcongr
          linarith [show -2 * r ^ 2 / ((n - m : ℕ) : ℝ) =
            -(2 * r ^ 2 / ((n - m : ℕ) : ℝ)) by ring]
        exact ((hhoeff.trans hexp_le).trans hhoeff_const).trans
          (div_le_div_of_nonneg_right hl_le_η zero_le_two)
      · have hsub : {k : ℕ | r ≤ |(k : ℝ) - ((n - m : ℕ) : ℝ) * δ|} ⊆
            {k : ℕ | a * (sdev * Real.sqrt ((n - m : ℕ) : ℝ)) ≤
              |(k : ℝ) - ((n - m : ℕ) : ℝ) * (p₁ : ℝ)|} := fun k hk ↦ by
          simp only [Set.mem_ofPred_eq, p₁, coe_bscUnitInterval] at hk ⊢
          have hsq_le : Real.sqrt ((n - m : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le n m))
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_le hsdev_pos.le) ha_pos.le).trans hk
        have hbe := (measureReal_mono hsub).trans
          (binomial_berry_esseen_twoSided_bound p₁ hp₁0 hp₁1 hk_pos ha_pos.le)
        simp only [p₁, coe_bscUnitInterval, show Real.sqrt (δ * (1 - δ)) = sdev from rfl] at hbe
        have hrem : 54 * (δ * (1 - δ) ^ 3 + (1 - δ) * δ ^ 3) /
            (sdev ^ 3 * Real.sqrt ((n - m : ℕ) : ℝ)) = B_BE / Real.sqrt ((n - m : ℕ) : ℝ) := by
          dsimp only [B_BE]; rw [div_div]
        rw [hrem] at hbe
        have hsqk_pos : 0 < Real.sqrt ((n - m : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
        have hsqk_ge : 4 * B_BE / l ≤ Real.sqrt ((n - m : ℕ) : ℝ) := by
          have hdiv_sq : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((n - m : ℕ) : ℝ) := by
            rw [← Real.sqrt_div hn_pos.le]; exact Real.sqrt_le_sqrt hk_large.le
          exact ((le_div_iff₀ (Real.sqrt_pos.mpr two_pos)).mpr (by linarith)).trans hdiv_sq
        have hB_le : B_BE / Real.sqrt ((n - m : ℕ) : ℝ) ≤ l / 4 := by
          rw [div_le_iff₀ hsqk_pos]; linarith [(div_le_iff₀ hl_pos).mp hsqk_ge]
        linarith
  · set d : ℕ := ⌊x * (n : ℝ)⌋₊
    have hd1 : 1 ≤ d := Nat.le_floor (by simpa using hx_ge1)
    have hm1 : 1 ≤ m := hd1.trans hdm
    have hd_gt : C₁ * Real.sqrt (n : ℝ) - 1 < (d : ℝ) := by
      rw [← hx_mul_n]; exact Nat.sub_one_lt_floor (x * (n : ℝ))
    have hd_le_n : d ≤ n := hdm.trans hmn
    have hγC₁ : (1 - 2 * δ) * C₁ = 3 * a * sdev + 1 :=
      mul_div_cancel₀ (3 * a * sdev + 1) hγ_pos.ne'
    have hsd_lb : a * (sdev * Real.sqrt (n : ℝ)) ≤ (1 - 2 * δ) * (d : ℝ) - 2 * r := by
      have hmul : (1 - 2 * δ) * (C₁ * Real.sqrt (n : ℝ) - 1) ≤ (1 - 2 * δ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd_gt.le hγ_pos.le
      have hexp1 : (1 - 2 * δ) * (C₁ * Real.sqrt (n : ℝ) - 1) =
          (3 * a * sdev + 1) * Real.sqrt (n : ℝ) - (1 - 2 * δ) := by
        calc (1 - 2 * δ) * (C₁ * Real.sqrt (n : ℝ) - 1)
            = ((1 - 2 * δ) * C₁) * Real.sqrt (n : ℝ) - (1 - 2 * δ) := by ring
          _ = (3 * a * sdev + 1) * Real.sqrt (n : ℝ) - (1 - 2 * δ) := by rw [hγC₁]
      dsimp only [r]; linarith
    have hsd_div : a * sdev ≤ ((1 - 2 * δ) * (d : ℝ) - 2 * r) / Real.sqrt (d : ℝ) := by
      have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
      have hsqd_le : Real.sqrt (d : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hd_le_n)
      rw [le_div_iff₀ hsqd_pos]
      exact (mul_le_mul_of_nonneg_left hsqd_le (by positivity : 0 ≤ a * sdev)).trans
        (by linarith : a * sdev * Real.sqrt (n : ℝ) ≤ (1 - 2 * δ) * (d : ℝ) - 2 * r)
    have hsm_div := hsd_div.trans (fluctuation_div_sqrt_mono hγ_pos.le hr_pos.le hd1 hdm)
    have hsqm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1)
    have hsm_lb : a * (sdev * Real.sqrt (m : ℝ)) ≤ (1 - 2 * δ) * (m : ℝ) - 2 * r := by
      linarith [(le_div_iff₀ hsqm_pos).mp hsm_div]
    let p₂ := unitInterval.symm p₁
    have hp₂_coe : (p₂ : ℝ) = 1 - δ := by simp [p₂, p₁]
    have hp₂0 : 0 < (p₂ : ℝ) := by rw [hp₂_coe]; linarith
    have hp₂1 : (p₂ : ℝ) < 1 := by rw [hp₂_coe]; linarith
    have hp₂_var : (p₂ : ℝ) * (1 - (p₂ : ℝ)) = δ * (1 - δ) := by rw [hp₂_coe]; ring
    have hsub : {k : ℕ | (1 - 2 * δ) * (m : ℝ) - 2 * r ≤ |(k : ℝ) - (m : ℝ) * (1 - δ)|} ⊆
        {k : ℕ | a * (Real.sqrt ((p₂ : ℝ) * (1 - (p₂ : ℝ))) * Real.sqrt (m : ℝ)) ≤
          |(k : ℝ) - (m : ℝ) * (p₂ : ℝ)|} := fun k hk ↦ by
      rw [hp₂_var, show Real.sqrt (δ * (1 - δ)) = sdev from rfl, hp₂_coe]
      exact hsm_lb.trans hk
    have hbe := (measureReal_mono hsub).trans
      (binomial_berry_esseen_twoSided_bound p₂ hp₂0 hp₂1 hm1 ha_pos.le)
    have hp₂_cube : (p₂ : ℝ) * (1 - (p₂ : ℝ)) ^ 3 + (1 - (p₂ : ℝ)) * (p₂ : ℝ) ^ 3 =
        δ * (1 - δ) ^ 3 + (1 - δ) * δ ^ 3 := by rw [hp₂_coe]; ring
    rw [hp₂_cube, hp₂_var, show Real.sqrt (δ * (1 - δ)) = sdev from rfl] at hbe
    have hrem : 54 * (δ * (1 - δ) ^ 3 + (1 - δ) * δ ^ 3) / (sdev ^ 3 * Real.sqrt (m : ℝ)) =
        B_BE / Real.sqrt (m : ℝ) := by dsimp only [B_BE]; rw [div_div]
    rw [hrem] at hbe
    have hd_ge_BE : (4 * B_BE / l) ^ 2 ≤ (d : ℝ) := by
      linarith [(div_le_iff₀ hC₁_pos).mp hsq_dBE]
    have hsqm_ge : 4 * B_BE / l ≤ Real.sqrt (m : ℝ) := by
      calc 4 * B_BE / l = Real.sqrt ((4 * B_BE / l) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd_ge_BE
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hdm)
    have hB_le : B_BE / Real.sqrt (m : ℝ) ≤ l / 4 := by
      rw [div_le_iff₀ hsqm_pos]; linarith [(div_le_iff₀ hl_pos).mp hsqm_ge]
    linarith

end CaseThreeCentralLimit

/-! ### 5. Unified Second-Order Achievability Scaling across $\alpha \in [0, 1]$ -/

section CombinedAchievability

/-- **Unified second-order achievability bound** across all reliability scaling exponents
$\alpha \in [0, 1]$: for $0 < \delta < 1 / 2$ and $c_{\mathrm{hi}} > 0$ (satisfying
$c_{\mathrm{hi}} < (1 - 2\delta)^2 / 32$ when $\alpha = 1$), there exists $C_1 > 0$ (depending
only on $\delta$, $\alpha$, and $c_{\mathrm{hi}}$) such that for any sequences
$\lambda_{1, n}, \lambda_{2, n}$ whose reliability parameter
$\eta_n = \min(\lambda_{1, n}, \lambda_{2, n})$ is eventually positive and satisfies
$-\log \eta_n \le c_{\mathrm{hi}} n^\alpha$, we eventually have
$C_1 / n^{(1 - \alpha) / 2} < 1 / 2$ and $1 - h_2(C_1 / n^{(1 - \alpha) / 2}) \le
R^*(\mathrm{BSC}(\delta), n, \lambda_{1, n}, \lambda_{2, n})$. -/
theorem achievability_second_order_asymptotics (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_hi : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hc_hi : 0 < c_hi)
    (hc_small : α = 1 → c_hi < (1 - 2 * δ) ^ 2 / 32) :
    ∃ C₁ > 0, ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n) →
      (∀ᶠ n : ℕ in Filter.atTop,
        -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) →
      ∀ᶠ n : ℕ in Filter.atTop,
        C₁ / (n : ℝ) ^ ((1 - α) / 2) < 1 / 2 ∧
          1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)) ≤
            optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · obtain ⟨C₁, hC₁_pos, hcase⟩ := achievability_case_three δ hδ0 hδ1 hc_hi
    have hlt : ∀ᶠ n : ℕ in Filter.atTop, C₁ / (n : ℝ) ^ ((1 - (0 : ℝ)) / 2) < 1 / 2 :=
      (tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 - 0) / 2)).comp
          tendsto_natCast_atTop_atTop)).eventually (Iio_mem_nhds (by norm_num))
    refine ⟨C₁, hC₁_pos, fun {lam1 lam2} hpos hrel ↦ ?_⟩
    have hev := hcase hpos (by filter_upwards [hrel] with n hn; simpa using hn)
    filter_upwards [hlt, hev] with n hn_lt hn
    exact ⟨hn_lt, by simpa [Real.sqrt_eq_rpow] using hn⟩
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · obtain ⟨C₁, hC₁_pos, hC₁_lt_half, hcase⟩ :=
        achievability_case_one δ hδ0 hδ1 hc_hi (hc_small rfl)
      refine ⟨C₁, hC₁_pos, fun {lam1 lam2} hpos hrel ↦ ?_⟩
      have hev := hcase hpos (by filter_upwards [hrel] with n hn; simpa using hn)
      filter_upwards [hev] with n hn
      exact ⟨by simpa using hC₁_lt_half, by simpa using hn⟩
    · obtain ⟨C₁, hC₁_pos, hcase⟩ := achievability_case_two δ hδ0 hδ1 ⟨hα0, hα1⟩ hc_hi
      have hlt : ∀ᶠ n : ℕ in Filter.atTop, C₁ / (n : ℝ) ^ ((1 - α) / 2) < 1 / 2 :=
        (tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by linarith : 0 < (1 - α) / 2)).comp
            tendsto_natCast_atTop_atTop)).eventually (Iio_mem_nhds (by norm_num))
      refine ⟨C₁, hC₁_pos, fun {lam1 lam2} hpos hrel ↦ ?_⟩
      have hev := hcase hpos hrel
      filter_upwards [hlt, hev] with n hn_lt hn
      exact ⟨hn_lt, hn⟩

/-- Subexponential specialization of `achievability_second_order_asymptotics` for all
$\alpha \in [0, 1)$, holding unconditionally for every $c_{\mathrm{hi}} > 0$ with $C_1 > 0$
depending only on $\delta$, $\alpha$, and $c_{\mathrm{hi}}$. -/
theorem achievability_second_order_asymptotics_lt_one (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {α c_hi : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hc_hi : 0 < c_hi) :
    ∃ C₁ > 0, ∀ {lam1 lam2 : ℕ → ℝ},
      (∀ᶠ n : ℕ in Filter.atTop, 0 < reliabilityParam lam1 lam2 n) →
      (∀ᶠ n : ℕ in Filter.atTop,
        -Real.log (reliabilityParam lam1 lam2 n) ≤ c_hi * (n : ℝ) ^ α) →
      ∀ᶠ n : ℕ in Filter.atTop,
        C₁ / (n : ℝ) ^ ((1 - α) / 2) < 1 / 2 ∧
          1 - Real.qaryEntropyBase 2 (C₁ / (n : ℝ) ^ ((1 - α) / 2)) ≤
            optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) :=
  achievability_second_order_asymptotics δ hδ0 hδ1 ⟨hα.1, hα.2.le⟩ hc_hi
    (fun h1 ↦ False.elim (hα.2.ne h1))

end CombinedAchievability

end Papers.arxiv_2608_03282

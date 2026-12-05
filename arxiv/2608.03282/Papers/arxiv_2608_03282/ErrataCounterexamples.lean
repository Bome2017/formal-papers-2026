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

public import Papers.arxiv_2608_03282.Defs
public import Papers.arxiv_2608_03282.CodingBounds
public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2608_03282.Achievability
import Papers.arxiv_2608_03282.Concentration
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Counterexamples Supporting Source Discrepancies for `arXiv:2608.03282v1`

Formal counterexamples verifying each statement discrepancy documented in
`README.md#formalization-notes` on the canonical carriers used throughout the formalization,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_03282.eq_coding_bounds_upper_counterexample_four_two`:
  At `n = 4, d_m = 2`, the normalized code rate `log₂ A₂(4, 2) / 4 ≥ 3 / 4` strictly exceeds
  `1 - h₂(d_m / (2 n)) = 1 - h₂(1 / 4)`.
- `Papers.arxiv_2608_03282.nearest_neighbor_typeII_shell_counterexample`:
  At `δ = 2 / 5, n = 4, r = 2 / 5`, a `3`-codeword Hamming-shell DID code attains minimum distance
  `1` at `(1, 0)` while `P_II(1, 0) = 234 / 625 < 241 / 625 = P_II(2, 0)`.
- `Papers.arxiv_2608_03282.large_deviation_lemma_counterexample`:
  At `δ = 1 / 4, a = 1 / 4, n = 8`, the two-sided binomial tail exceeds `2 exp(-8 c_L(1 / 4))`
  for the natural-logarithm entropy rate `c_L`.
- `Papers.arxiv_2608_03282.large_deviation_lemma_base2_counterexample`:
  At `δ = 1 / 4, a = 1 / 4, n = 8`, the two-sided binomial tail also exceeds
  `2 exp(-8 c_{L,2}(1 / 4))` when `c_{L,2}` uses base-`2` binary entropy `h₂`.
- `Papers.arxiv_2608_03282.exponential_error_zero_rate_counterexample`:
  For `0 < δ < 1 / 2` and `λ_n = (1 / 4) δ ^ (2 n)`, `-ln η_n = 2 (-ln δ) n + ln 4 = Θ(n)` and
  `2 λ_n ≤ 1 / 2`, yet `R*(BSC(δ), n, λ_n, λ_n) = 0 < 1 - h₂(C₁)` for all `n ≥ 1` and
  `C₁ ∈ (0, 1) \ {1 / 2}`.
- `Papers.arxiv_2608_03282.moderate_deviation_lemma_zero_eps_counterexample`:
  At `δ = 1 / 4, a = 1, c_M = 8 / 3, b_n = n ^ (4 / 5)`, eventually
  `exp(-c_M b_n ^ 2 / n) < Bin(n, 1 / 4).real {k | a ≤ |k - n δ| / b_n}` without `-ε` exponent
  slack.
- `Papers.arxiv_2608_03282.clt_berry_esseen_missing_variance_counterexample`:
  At `δ = 1 / 10000, n = 1000, a = 1 / 10000`, the variance-unnormalized Berry–Esseen bound
  `2 Q(a) + c_C / √n` is strictly less than `1 = ℙ(|∑ N_i - n δ| / √n ≥ a)`.
- `Papers.arxiv_2608_03282.converse_tv_zero_weight_counterexample`:
  At Hamming weight `0`, `(1 / 2) ‖B_0 - B_0‖_TV = 0 > 1 - 2 exp(0) = -1`.
- `Papers.arxiv_2608_03282.asymmetric_error_minDist_counterexample`:
  An achievable `(n, 2, λ₁, λ₂)` DID code over `BSC(1 / 4)` with `λ₁ + λ₂ < 1` and minimum
  distance `1` while `min(λ₁, λ₂) = (1 / 3) (3 / 4) ^ n` decays exponentially.
- `Papers.arxiv_2608_03282.theorem_one_converse_asymmetric_counterexample`:
  With `λ_{1,n} = 1 - (3 / 4) ^ n` and `λ_{2,n} = (1 / 3) (3 / 4) ^ n` (`λ_{1,n} + λ_{2,n} < 1`,
  `-ln η_n = ln(4 / 3) n + ln 3`), `R*(BSC(1 / 4), n, λ_{1,n}, λ_{2,n}) = 1 > 1 - h₂(C₂)` for all
  `n ≥ 1` and `C₂ ∈ (0, 1)`.
- `Papers.arxiv_2608_03282.theorem_one_constants_depend_on_scaling_counterexample`:
  For any `0 < δ < 1 / 2` and `C₂ ∈ (0, 1)`, there exist `c > 0` and symmetric error thresholds
  `λ_n = (1 / 4) exp(-c n)` (`2 λ_n ≤ 1 / 2`, `-ln η_n = c n + ln 4 = Θ(n)`) such that eventually
  `1 - h₂(C₂) < R*(BSC(δ), n, λ_n, λ_n)`.

## Source correspondence

In `arXiv:2608.03282v1`:
- Section II-C, Eq. (1) (, L310–318):
  `eq_coding_bounds_upper_counterexample_four_two`.
- Section III, Geometric Preparation & Proposition 1 (, L454–488):
  `nearest_neighbor_typeII_shell_counterexample`.
- Section III, Case 1, Large Deviation Bound Lemma (L514–550):
  `large_deviation_lemma_counterexample`, `large_deviation_lemma_base2_counterexample`.
- Section III, Theorem 1 (, L323–343) & Case 1 (L511–637)
  at `α = 1`: `exponential_error_zero_rate_counterexample`,
  `theorem_one_constants_depend_on_scaling_counterexample`.
- Section III, Case 2, Moderate Deviation Bound Lemma (L646–659):
  `moderate_deviation_lemma_zero_eps_counterexample`.
- Section III, Case 3, Central Limit Theorem Lemma (L785–812):
  `clt_berry_esseen_missing_variance_counterexample`.
- Section III, Converse TV Lemma (L941–1003):
  `converse_tv_zero_weight_counterexample`.
- Section III, Minimum-Distance Proposition (L1033–1044) & Theorem 1 Converse (L323–343,
  L1046–1056): `asymmetric_error_minDist_counterexample`,
  `theorem_one_converse_asymmetric_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators unitInterval Topology

section CodingUpperBoundCounterexample

/-- For blocklength `n = 4` and minimum distance `d_m = 2` (satisfying `d_m ≤ n / 2`), the binary
even-weight code witnesses `3 / 4 ≤ log₂ A₂(4, 2) / 4`, strictly exceeding
`1 - h₂(2 / (2 * 4)) = 1 - h₂(1 / 4)`. -/
theorem eq_coding_bounds_upper_counterexample_four_two :
    1 - Real.qaryEntropyBase 2 ((2 : ℝ) / (2 * (4 : ℕ))) <
      Real.logb 2 (TauCeti.maxHammingCodeCard 2 4 2 : ℝ) / (4 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let evenSet : Finset (Fin 4 → Fin 2) :=
    Finset.univ.filter fun x : Fin 4 → Fin 2 ↦ (∑ i : Fin 4, x i) = 0
  have heven_dist : ∀ x ∈ evenSet, ∀ y ∈ evenSet, x ≠ y → 2 ≤ hammingDist x y := by
    intro x hx y hy hne
    have hx0 : (∑ i : Fin 4, x i) = 0 := (Finset.mem_filter.mp hx).2
    have hy0 : (∑ i : Fin 4, y i) = 0 := (Finset.mem_filter.mp hy).2
    have hdiff : ∃ i₀ : Fin 4, x i₀ ≠ y i₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hdiff
    by_contra hlt
    have hle1 : hammingDist x y ≤ 1 := by omega
    have hsub : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ y i) ⊆ {i₀} := by
      intro i hi
      have hne_i : x i ≠ y i := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_singleton]
      by_contra hne_i₀
      have hcard2 : 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ x j ≠ y j).card := by
        refine (Finset.card_pair hne_i₀).symm.trans_le (Finset.card_le_card ?_)
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩
        · rw [Finset.mem_singleton] at hj'; subst hj'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
      have hd_eq : (Finset.univ.filter fun j : Fin 4 ↦ x j ≠ y j).card = hammingDist x y := rfl
      omega
    have hsum_eq : (∑ i : Fin 4, x i) - (∑ i : Fin 4, y i) = x i₀ - y i₀ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · intro i _ hne_i
        have hnot : i ∉ Finset.univ.filter (fun j : Fin 4 ↦ x j ≠ y j) :=
          fun hm ↦ hne_i (Finset.mem_singleton.mp (hsub hm))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
    rw [hx0, hy0, sub_self] at hsum_eq
    exact hi₀ (sub_eq_zero.mp hsum_eq.symm)
  have heven_card : evenSet.card = 8 := by decide
  have hcard_ge : 8 ≤ TauCeti.maxHammingCodeCard 2 4 2 := by
    rw [← heven_card]
    exact TauCeti.card_le_maxHammingCodeCard heven_dist (Fintype.card_fin 4) (Fintype.card_fin 2)
  have hrate_ge : (3 : ℝ) / 4 ≤ Real.logb 2 (TauCeti.maxHammingCodeCard 2 4 2 : ℝ) / (4 : ℝ) := by
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    have h8 : (3 : ℝ) = Real.logb 2 (8 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [h8]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hcard_ge)
  have hlog3_lt : Real.logb 2 (3 : ℝ) < 5 / 3 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have h27 : Real.log ((3 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h27
    push_cast at h27
    linarith
  have hent_gt : (1 : ℝ) / 4 < Real.qaryEntropyBase 2 ((2 : ℝ) / (2 * (4 : ℕ))) := by
    rw [show (2 : ℝ) / (2 * (4 : ℕ)) = 1 / 4 by norm_num, qaryEntropyBase_two_eq_logb]
    have h14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      rw [one_div, Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    have h34 : Real.logb 2 (1 - 1 / 4 : ℝ) = Real.logb 2 3 - 2 := by
      rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.logb_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      ring
    rw [h14, h34]
    linarith
  linarith

end CodingUpperBoundCounterexample

section NearestNeighborShellCounterexample

/-- For `δ = 2 / 5`, blocklength `n = 4`, and fluctuation radius `r = 2 / 5`, the `3`-codeword
Hamming-shell deterministic identification code `C` with distinct codewords `0000`, `1000`, and
`1100` has minimum pairwise Hamming distance `1` attained by `(1000, 0000)`, yet the nearest pair
`(1, 0)` has strictly smaller type-II identification error than the distance-`2` pair `(2, 0)`
(`234 / 625 < 241 / 625`). -/
theorem nearest_neighbor_typeII_shell_counterexample :
    let δ : ℝ := 2 / 5
    let hδ0 : 0 < δ := by norm_num
    let hδ1 : δ < 1 / 2 := by norm_num
    let r : ℝ := 2 / 5
    let cw : Fin 3 → (Fin 4 → Bool) :=
      ![![false, false, false, false],
        ![true, false, false, false],
        ![true, true, false, false]]
    let C : DIDCode Bool Bool 4 3 :=
      { codewords := cw
        regions := fun i ↦ bscHammingShell δ r (cw i) }
    Function.Injective C.codewords ∧
      hammingDist (C.codewords 1) (C.codewords 0) = 1 ∧
      (∀ i j : Fin 3, i ≠ j → 1 ≤ hammingDist (C.codewords i) (C.codewords j)) ∧
      didTypeIIError (bsc δ hδ0 hδ1) C 1 0 < didTypeIIError (bsc δ hδ0 hδ1) C 2 0 := by
  dsimp only
  let δ : ℝ := 2 / 5
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 / 2 := by norm_num
  let r : ℝ := 2 / 5
  let cw : Fin 3 → (Fin 4 → Bool) :=
    ![![false, false, false, false],
      ![true, false, false, false],
      ![true, true, false, false]]
  let C : DIDCode Bool Bool 4 3 :=
    { codewords := cw
      regions := fun i ↦ bscHammingShell δ r (cw i) }
  have hinj : Function.Injective C.codewords := by decide
  have hd10 : hammingDist (C.codewords 1) (C.codewords 0) = 1 := by decide
  have hd_ge1 : ∀ i j : Fin 3, i ≠ j → 1 ≤ hammingDist (C.codewords i) (C.codewords j) :=
    fun i j hij ↦ hammingDist_pos.mpr (hinj.ne hij)
  have hshell_iff : ∀ k : ℕ, |(k : ℝ) - (4 : ℕ) * δ| ≤ r ↔ k = 2 := by
    intro k
    constructor
    · intro hk
      rw [abs_le] at hk
      dsimp [δ, r] at hk
      have hk_le2 : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
      have hk_gt1 : 1 < k := by
        by_contra hle1; push Not at hle1
        linarith [show (k : ℝ) ≤ 1 by exact_mod_cast hle1]
      omega
    · rintro rfl; norm_num [δ, r]
  have hprob : ∀ y : Fin 4 → Bool,
      (dmcExtend 4 (bsc δ hδ0 hδ1) (C.codewords 0) y).toReal =
        ((2 ^ hammingDist (cw 0) y * 3 ^ (4 - hammingDist (cw 0) y) : ℕ) : ℝ) / 625 := by
    intro y
    rw [← bscOutputPMF_def, toReal_bscOutputPMF_apply]
    have hw : hammingDist (cw 0) y ≤ 4 := by
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := cw 0) (y := y)
    change (2 / 5 : ℝ) ^ hammingDist (cw 0) y * (1 - 2 / 5 : ℝ) ^ (4 - hammingDist (cw 0) y) =
      ((2 ^ hammingDist (cw 0) y * 3 ^ (4 - hammingDist (cw 0) y) : ℕ) : ℝ) / 625
    rw [show (1 - 2 / 5 : ℝ) = 3 / 5 by norm_num, div_pow, div_pow, div_mul_div_comm,
      ← pow_add, show hammingDist (cw 0) y + (4 - hammingDist (cw 0) y) = 4 by omega]
    push_cast; norm_num
  have heval : ∀ i : Fin 3,
      didTypeIIError (bsc δ hδ0 hδ1) C i 0 =
        ((∑ y : Fin 4 → Bool,
          if hammingDist (cw i) y = 2
          then 2 ^ hammingDist (cw 0) y * 3 ^ (4 - hammingDist (cw 0) y) else 0 : ℕ) : ℝ) /
          625 := by
    intro i
    rw [didTypeIIError_def, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmem : y ∈ C.regions i ↔ hammingDist (cw i) y = 2 := by
      simpa [C, bscHammingShell_def] using hshell_iff (hammingDist (cw i) y)
    by_cases h2 : hammingDist (cw i) y = 2
    · simp only [hmem.mpr h2, h2, ↓reduceIte, hprob y]
    · simp [show y ∉ C.regions i from fun h ↦ h2 (hmem.mp h), h2]
  have h1_num : (∑ y : Fin 4 → Bool,
      if hammingDist (cw 1) y = 2
      then 2 ^ hammingDist (cw 0) y * 3 ^ (4 - hammingDist (cw 0) y) else 0) = 234 := by decide
  have h2_num : (∑ y : Fin 4 → Bool,
      if hammingDist (cw 2) y = 2
      then 2 ^ hammingDist (cw 0) y * 3 ^ (4 - hammingDist (cw 0) y) else 0) = 241 := by decide
  refine ⟨hinj, hd10, hd_ge1, ?_⟩
  rw [heval 1, heval 2, h1_num, h2_num]; norm_num

end NearestNeighborShellCounterexample

section LargeDeviationCounterexamples

/-- For `δ = 1 / 4`, `a = 1 / 4`, and `n = 8`, the natural-logarithm lower-tail Cramér rate
`c_L = binEntropy δ - binEntropy (δ - a) - a * log ((1 - δ) / δ)` equals `-log (3 / 4)` and gives
`2 exp(-8 c_L) = 13122 / 65536`, strictly below the two-sided binomial tail probability
`Bin(8, 1 / 4).real {k | 1 / 4 ≤ |k / 8 - 1 / 4|} ≥ 13743 / 65536`. -/
theorem large_deviation_lemma_counterexample :
    let δ : ℝ := 1 / 4
    let a : ℝ := 1 / 4
    let n : ℕ := 8
    let p : unitInterval := ⟨δ, by norm_num, by norm_num⟩
    let cL : ℝ := Real.binEntropy δ - Real.binEntropy (δ - a) - a * Real.log ((1 - δ) / δ)
    2 * Real.exp (-(n : ℝ) * cL) <
      Bin(n, p).real {k : ℕ | a ≤ |(k : ℝ) / (n : ℝ) - δ|} := by
  dsimp only
  have hcL : Real.binEntropy (1 / 4 : ℝ) - Real.binEntropy (1 / 4 - 1 / 4) -
      (1 / 4 : ℝ) * Real.log ((1 - 1 / 4) / (1 / 4)) = -Real.log (3 / 4 : ℝ) := by
    rw [sub_self, Real.binEntropy_zero, sub_zero,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_pow]
      push_cast; ring
    have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num,
      show (3 / 4 : ℝ) / (1 / 4 : ℝ) = 3 by norm_num, hlog34, hlog14]
    ring
  rw [hcL]
  have hrhs_val : 2 * Real.exp (-(8 : ℕ) * -Real.log (3 / 4 : ℝ)) = 13122 / 65536 := by
    rw [show -(8 : ℕ) * -Real.log (3 / 4 : ℝ) = ((8 : ℕ) : ℝ) * Real.log (3 / 4 : ℝ) by
      push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  rw [hrhs_val]
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let S : Finset ℕ := {0, 4, 5}
  have hsub : (S : Set ℕ) ⊆ {k : ℕ | (1 / 4 : ℝ) ≤ |(k : ℝ) / (8 : ℕ) - 1 / 4|} := by
    intro k hk
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num
  have hmeas_ge : Bin(8, p).real (S : Set ℕ) ≤
      Bin(8, p).real {k : ℕ | (1 / 4 : ℝ) ≤ |(k : ℝ) / (8 : ℕ) - 1 / 4|} :=
    measureReal_mono hsub
  have hS_val : Bin(8, p).real (S : Set ℕ) = 13743 / 65536 := by
    rw [← @Finset.biUnion_singleton_eq_self ℕ S, Finset.coe_biUnion]
    simp only [Finset.coe_singleton, Finset.mem_coe]
    rw [measureReal_biUnion_finset (s := S) (f := fun k : ℕ ↦ ({k} : Set ℕ))
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ .of_discrete)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, or_self,
      not_false_eq_true, Finset.sum_insert, binomial_real_singleton, p]
    norm_num [Nat.choose]
  linarith

/-- For `δ = 1 / 4`, `a = 1 / 4`, and `n = 8`, replacing `Real.binEntropy` by the base-`2` binary
entropy `Real.qaryEntropyBase 2` in the lower-tail rate `c_{L,2}` still yields
`2 exp(-8 c_{L,2}) < Bin(8, 1 / 4).real {k | 1 / 4 ≤ |k / 8 - 1 / 4|}`. -/
theorem large_deviation_lemma_base2_counterexample :
    let δ : ℝ := 1 / 4
    let a : ℝ := 1 / 4
    let n : ℕ := 8
    let p : unitInterval := ⟨δ, by norm_num, by norm_num⟩
    let cL2 : ℝ :=
      Real.qaryEntropyBase 2 δ - Real.qaryEntropyBase 2 (δ - a) - a * Real.log ((1 - δ) / δ)
    2 * Real.exp (-(n : ℝ) * cL2) <
      Bin(n, p).real {k : ℕ | a ≤ |(k : ℝ) / (n : ℝ) - δ|} := by
  dsimp only
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    simpa using Real.log_le_log zero_lt_two h2
  have hent_nn : 0 ≤ Real.qaryEntropyBase 2 (1 / 4 : ℝ) :=
    Real.qaryEntropyBase_nonneg 2 (by norm_num) (by norm_num)
  have hent_le : Real.binEntropy (1 / 4 : ℝ) ≤ Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
    have heq := qaryEntropyBase_two_eq_binEntropy_div_log (1 / 4 : ℝ)
    have hmul : Real.binEntropy (1 / 4 : ℝ) =
        Real.qaryEntropyBase 2 (1 / 4 : ℝ) * Real.log 2 := by
      rw [heq, div_mul_cancel₀ _ hlog2_pos.ne']
    nlinarith
  have hexp_le :
      -(8 : ℕ) * (Real.qaryEntropyBase 2 (1 / 4 : ℝ) - Real.qaryEntropyBase 2 (1 / 4 - 1 / 4) -
          (1 / 4 : ℝ) * Real.log ((1 - 1 / 4) / (1 / 4))) ≤
        -(8 : ℕ) * (Real.binEntropy (1 / 4 : ℝ) - Real.binEntropy (1 / 4 - 1 / 4) -
          (1 / 4 : ℝ) * Real.log ((1 - 1 / 4) / (1 / 4))) := by
    rw [sub_self, Real.binEntropy_zero, Real.qaryEntropyBase_zero]
    push_cast
    linarith
  have hmul_le :
      2 * Real.exp (-(8 : ℕ) * (Real.qaryEntropyBase 2 (1 / 4 : ℝ) -
          Real.qaryEntropyBase 2 (1 / 4 - 1 / 4) -
          (1 / 4 : ℝ) * Real.log ((1 - 1 / 4) / (1 / 4)))) ≤
        2 * Real.exp (-(8 : ℕ) * (Real.binEntropy (1 / 4 : ℝ) -
          Real.binEntropy (1 / 4 - 1 / 4) -
          (1 / 4 : ℝ) * Real.log ((1 - 1 / 4) / (1 / 4)))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
  exact hmul_le.trans_lt large_deviation_lemma_counterexample

/-- For any crossover probability `δ` with `0 < δ < 1 / 2`, choosing symmetric error thresholds
`λ_n = (1 / 4) δ ^ (2 n)` yields positive thresholds with `λ_n + λ_n ≤ 1 - 1 / 2` and linear
negative log-reliability `-log η_n = 2 (-log δ) n + log 4`, while for every `n ≥ 1` the optimal
deterministic identification rate over `BSC(δ)` vanishes and lies strictly below `1 - h₂(C₁)` for
every `C₁ ∈ (0, 1) \ {1 / 2}`. -/
theorem exponential_error_zero_rate_counterexample (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let lam : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) * δ ^ (2 * n)
    (∀ n : ℕ, 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ)) ∧
      (∀ n : ℕ,
        -Real.log (reliabilityParam lam lam n) = 2 * (-Real.log δ) * (n : ℝ) + Real.log 4) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) = 0 ∧
          ∀ {C₁ : ℝ}, 0 < C₁ → C₁ < 1 → C₁ ≠ 1 / 2 →
            optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) <
              1 - Real.qaryEntropyBase 2 C₁) := by
  dsimp only
  let lam : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) * δ ^ (2 * n)
  have hlam_bounds : ∀ n : ℕ, 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ) := by
    intro n
    have hpow_pos : 0 < δ ^ (2 * n) := pow_pos hδ0 _
    have hpow_le : δ ^ (2 * n) ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
    exact ⟨by dsimp [lam]; positivity, by dsimp [lam]; linarith⟩
  have hrel_eq : ∀ n : ℕ,
      -Real.log (reliabilityParam lam lam n) = 2 * (-Real.log δ) * (n : ℝ) + Real.log 4 := by
    intro n
    simp only [reliabilityParam_apply, min_self, lam]
    rw [Real.log_mul (by norm_num) (pow_pos hδ0 _).ne', one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  refine ⟨hlam_bounds, hrel_eq, ?_⟩
  intro n hn1
  have hcard_eq : maxDIDCard (bsc δ hδ0 hδ1) n (lam n) (lam n) = 1 := by
    have hge1 : 1 ≤ maxDIDCard (bsc δ hδ0 hδ1) n (lam n) (lam n) :=
      one_le_maxDIDCard (bsc δ hδ0 hδ1) n (hlam_bounds n).1.le (lam n)
    obtain ⟨C, -, hC⟩ :=
      exists_didCode_card_eq_maxDIDCard (bsc δ hδ0 hδ1) n (hlam_bounds n).1.le (lam n)
    by_contra hne1
    have hge2 : 2 ≤ maxDIDCard (bsc δ hδ0 hδ1) n (lam n) (lam n) := by omega
    let i0 : Fin (maxDIDCard (bsc δ hδ0 hδ1) n (lam n) (lam n)) := ⟨0, by omega⟩
    let i1 : Fin (maxDIDCard (bsc δ hδ0 hδ1) n (lam n) (lam n)) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    rcases Set.eq_empty_or_nonempty (C.regions i0) with hempty | ⟨y, hy⟩
    · have hsub := one_sub_didTypeIError (bsc δ hδ0 hδ1) C i0
      have hsum0 : (@Finset.sum (Fin n → Bool) ℝ _ Finset.univ fun z ↦
          @ite ℝ (z ∈ C.regions i0) (Classical.propDecidable _)
            (dmcExtend n (bsc δ hδ0 hδ1) (C.codewords i0) z).toReal 0) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by simp [hempty]
      have htypeI_one : didTypeIError (bsc δ hδ0 hδ1) C i0 = 1 := by linarith
      have hle := hC.1 i0
      have hlam_lt1 : lam n < 1 := by linarith [(hlam_bounds n).2, (hlam_bounds n).1]
      linarith
    · have hsingle : (dmcExtend n (bsc δ hδ0 hδ1) (C.codewords i1) y).toReal ≤
          didTypeIIError (bsc δ hδ0 hδ1) C i0 i1 := by
        let g : (Fin n → Bool) → ℝ := fun z ↦
          @ite ℝ (z ∈ C.regions i0) (Classical.propDecidable _)
            (dmcExtend n (bsc δ hδ0 hδ1) (C.codewords i1) z).toReal 0
        have hgy : (dmcExtend n (bsc δ hδ0 hδ1) (C.codewords i1) y).toReal = g y := by
          simp [g, hy]
        rw [didTypeIIError_def, hgy]
        exact Finset.single_le_sum (f := g)
          (fun z _ ↦ by dsimp [g]; split_ifs <;> positivity) (Finset.mem_univ y)
      have hprob_ge : δ ^ n ≤ (dmcExtend n (bsc δ hδ0 hδ1) (C.codewords i1) y).toReal := by
        rw [← bscOutputPMF_def, toReal_bscOutputPMF_apply]
        set d := hammingDist (C.codewords i1) y
        have hd_le : d ≤ n := by
          simpa [Fintype.card_fin] using
            hammingDist_le_card_fintype (x := C.codewords i1) (y := y)
        calc δ ^ n = δ ^ d * δ ^ (n - d) := by rw [← pow_add, Nat.add_sub_cancel' hd_le]
          _ ≤ δ ^ d * (1 - δ) ^ (n - d) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le (by linarith) _)
              (pow_nonneg hδ0.le _)
      have h2n_le : δ ^ (2 * n) ≤ δ ^ n := by
        rw [Nat.two_mul, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hδ0.le n) (pow_le_one₀ hδ0.le (by linarith))
      have hle_lam := hC.2 i0 i1 hi01
      dsimp [lam] at hle_lam; linarith [pow_pos hδ0 n]
  have hrate_zero : optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n) = 0 := by
    rw [optimalDIDRate_def, hcard_eq, Nat.cast_one, Real.logb_one, zero_div]
  refine ⟨hrate_zero, fun {C₁} hC₁0 hC₁1 hC₁_ne ↦ ?_⟩
  rw [hrate_zero]
  linarith [Real.qaryEntropyBase_lt_one (q := 2) (by decide) hC₁0.le hC₁1.le
    (by norm_num; exact hC₁_ne)]

end LargeDeviationCounterexamples

section ModerateDeviationCounterexample

private noncomputable def klQuarterDiff (t : ℝ) : ℝ :=
  (8 / 3 : ℝ) * t ^ 2 - t ^ 3 -
    ((1 / 4 + t) * (Real.log (1 / 4 + t) - Real.log (1 / 4)) +
      (3 / 4 - t) * (Real.log (3 / 4 - t) - Real.log (3 / 4)))

private noncomputable def klQuarterDiffDeriv (t : ℝ) : ℝ :=
  (16 / 3 : ℝ) * t - 3 * t ^ 2 -
    (Real.log (1 / 4 + t) - Real.log (1 / 4) - (Real.log (3 / 4 - t) - Real.log (3 / 4)))

private lemma kl_quarter_le_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    (1 / 4 + x) * Real.log ((1 / 4 + x) / (1 / 4)) +
        (3 / 4 - x) * Real.log ((3 / 4 - x) / (3 / 4)) ≤
      (8 / 3 : ℝ) * x ^ 2 - x ^ 3 := by
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8),
      HasDerivAt klQuarterDiff (klQuarterDiffDeriv t) t := fun t ht ↦ by
    have ht1 : 0 < 1 / 4 + t := by linarith [ht.1]
    have ht2 : 0 < 3 / 4 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 / 4 + u) 1 t := (hasDerivAt_id t).const_add (1 / 4 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ 3 / 4 - u) (-1) t := (hasDerivAt_id t).const_sub (3 / 4 : ℝ)
    have hl1 := (h1.log ht1.ne').sub_const (Real.log (1 / 4))
    have hl2 := (h2.log ht2.ne').sub_const (Real.log (3 / 4))
    have hpoly := ((hasDerivAt_pow 2 t).const_mul (8 / 3 : ℝ)).sub (hasDerivAt_pow 3 t)
    refine (hpoly.sub ((h1.mul hl1).add (h2.mul hl2))).congr_deriv ?_
    dsimp [klQuarterDiffDeriv]
    have h41 : 1 + t * 4 ≠ 0 := by linarith
    have h43 : 3 - t * 4 ≠ 0 := by linarith
    field_simp [ht1.ne', ht2.ne', h41, h43]; ring
  have hf'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8),
      HasDerivAt klQuarterDiffDeriv
        ((16 / 3 : ℝ) - 6 * t - (1 / (1 / 4 + t) - -1 / (3 / 4 - t))) t := fun t ht ↦ by
    have ht1 : 0 < 1 / 4 + t := by linarith [ht.1]
    have ht2 : 0 < 3 / 4 - t := by linarith [ht.2]
    have hl1 :=
      (((hasDerivAt_id t).const_add (1 / 4 : ℝ)).log ht1.ne').sub_const (Real.log (1 / 4))
    have hl2 :=
      (((hasDerivAt_id t).const_sub (3 / 4 : ℝ)).log ht2.ne').sub_const (Real.log (3 / 4))
    have hpoly := ((hasDerivAt_id t).const_mul (16 / 3 : ℝ)).sub
      ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
    exact (hpoly.sub (hl1.sub hl2)).congr_deriv (by dsimp only [id]; ring)
  have hf'_mono : MonotoneOn klQuarterDiffDeriv (Set.Icc 0 (1 / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 8))
      (fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hf'_deriv t (interior_subset ht)).deriv, interior_Icc] at *
    have ht1 : 0 < 1 / 4 + t := by linarith [ht.1]
    have ht2 : 0 < 3 / 4 - t := by linarith [ht.2]
    rw [← mul_nonneg_iff_of_pos_right (mul_pos ht1 ht2)]
    have hident :
        ((16 / 3 : ℝ) - 6 * t - (1 / (1 / 4 + t) - -1 / (3 / 4 - t))) *
            ((1 / 4 + t) * (3 / 4 - t)) =
          t * (37 / 24 - (25 / 3) * t + 6 * t ^ 2) := by
      have h41 : 1 + t * 4 ≠ 0 := by linarith
      have h43 : 3 - t * 4 ≠ 0 := by linarith
      field_simp [ht1.ne', ht2.ne', h41, h43]; ring
    rw [hident]
    exact mul_nonneg ht.1.le (by nlinarith [ht.1, ht.2])
  have hf_mono : MonotoneOn klQuarterDiff (Set.Icc 0 (1 / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 8))
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hf_deriv t (interior_subset ht)).deriv]
    have h0 : klQuarterDiffDeriv 0 = 0 := by norm_num [klQuarterDiffDeriv]
    exact h0 ▸ hf'_mono ⟨le_rfl, by norm_num⟩ (interior_subset ht) (interior_subset ht).1
  have hfx : klQuarterDiff 0 ≤ klQuarterDiff x := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  rw [show klQuarterDiff 0 = 0 by norm_num [klQuarterDiff]] at hfx
  rw [Real.log_div (x := 1 / 4 + x) (y := 1 / 4) (by linarith) (by norm_num),
    Real.log_div (x := 3 / 4 - x) (y := 3 / 4) (by linarith) (by norm_num)]
  exact sub_nonneg.mp hfx

/-- For `δ = 1 / 4`, threshold `a = 1`, variance-normalized moderate-deviation constant
`c_M = a ^ 2 / (2 δ (1 - δ)) = 8 / 3`, and scale sequence `b_n = n ^ (4 / 5)`, one has
`b_n / n → 0` and `b_n / √n → +∞`, yet eventually the two-sided binomial tail probability
strictly exceeds the un-slackened bound `exp(-c_M b_n ^ 2 / n)`. -/
theorem moderate_deviation_lemma_zero_eps_counterexample :
    let δ : ℝ := 1 / 4
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let a : ℝ := 1
    let cM : ℝ := a ^ 2 / (2 * (δ * (1 - δ)))
    let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (4 / 5 : ℝ)
    Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.exp (-cM * b n ^ 2 / (n : ℝ)) <
          Bin(n, p).real {k : ℕ | a ≤ |(k : ℝ) - (n : ℝ) * δ| / b n} := by
  dsimp only
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (4 / 5 : ℝ)
  have hb_lin : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp [b]
    rw [inv_eq_one_div, div_eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne' hn_pos.ne', one_mul,
      ← Real.rpow_add hn_pos, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num, Real.rpow_one]
  have hb_sqrt : Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp [b]
    rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne',
      ← Real.rpow_add hn_pos, show (3 / 10 : ℝ) + 1 / 2 = 4 / 5 by norm_num]
  refine ⟨hb_lin, hb_sqrt, ?_⟩
  have ht_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 5 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, ht_top.eventually_ge_atTop 16] with n hn1 ht16
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set t : ℝ := (n : ℝ) ^ (1 / 5 : ℝ)
  have ht_pos : 0 < t := by linarith
  have ht5 : t ^ (5 : ℕ) = (n : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hb_t4 : b n = t ^ (4 : ℕ) := by
    dsimp [b, t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hb_pos : 0 < b n := hb_t4 ▸ pow_pos ht_pos 4
  have ht5_ge16 : (16 : ℝ) ≤ t ^ (5 : ℕ) :=
    ht16.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by decide : 1 ≤ 5))
  let k : ℕ := ⌈(n : ℝ) / 4 + b n⌉₊
  have hk_ge : (n : ℝ) / 4 + b n ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (n : ℝ) / 4 + b n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_mem : k ∈ {m : ℕ | (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ) * (1 / 4)| / b n} := by
    simp only [Set.mem_ofPred_eq]; rw [le_div_iff₀ hb_pos, one_mul]
    exact (by linarith : b n ≤ (k : ℝ) - (n : ℝ) * (1 / 4)).trans (le_abs_self _)
  let x : ℝ := (k : ℝ) / (n : ℝ) - 1 / 4
  have hx_lo : 1 / t ≤ x := by
    have hdiv : ((n : ℝ) / 4 + b n) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hk_ge hn_pos.le
    have hsplit : ((n : ℝ) / 4 + b n) / (n : ℝ) - 1 / 4 = 1 / t := by
      rw [hb_t4, ← ht5]; field_simp [ht_pos.ne']; ring
    dsimp [x]; linarith
  have hx_hi : x ≤ 1 / t + 1 / t ^ (5 : ℕ) := by
    have hdiv : (k : ℝ) / (n : ℝ) ≤ ((n : ℝ) / 4 + b n + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right hk_lt.le hn_pos.le
    have hsplit : ((n : ℝ) / 4 + b n + 1) / (n : ℝ) - 1 / 4 = 1 / t + 1 / t ^ (5 : ℕ) := by
      rw [hb_t4, ← ht5]; field_simp [ht_pos.ne']; ring
    dsimp [x]; linarith
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ 1 / t).trans hx_lo
  have hx_le8 : x ≤ 1 / 8 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) ht16,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) ht5_ge16]
  have hkn : k ≤ n := by
    have hq : (k : ℝ) / (n : ℝ) ≤ 3 / 8 := by dsimp [x] at hx_le8; linarith
    exact_mod_cast (by linarith [(div_le_iff₀ hn_pos).mp hq] : (k : ℝ) ≤ (n : ℝ))
  have hchoose := Real.exp_mul_binEntropy_div_le_choose (Nat.pos_of_ne_zero (by omega)) hkn
  have hq_eq : (k : ℝ) / (n : ℝ) = 1 / 4 + x := by dsimp [x]; ring
  have hbin_k :
      Real.exp (-(n : ℝ) * ((1 / 4 + x) * Real.log ((1 / 4 + x) / (1 / 4)) +
          (3 / 4 - x) * Real.log ((3 / 4 - x) / (3 / 4))) - Real.log ((n : ℝ) + 1)) ≤
        Bin(n, p).real {k} := by
    rw [binomial_real_singleton, show (p : ℝ) = 1 / 4 from rfl,
      show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
    have hpow1 : (1 / 4 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (1 / 4 : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hpow2 : (3 / 4 : ℝ) ^ (n - k) = Real.exp (((n - k : ℕ) : ℝ) * Real.log (3 / 4 : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hchoose (by positivity)) (by positivity))
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    rw [Real.exp_sub, Real.exp_log hn1_pos, hpow1, hpow2, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hn1_pos.le
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [hq_eq, show (1 : ℝ) - (1 / 4 + x) = 3 / 4 - x by ring,
      Real.log_div (x := 1 / 4 + x) (y := 1 / 4) (by linarith) (by norm_num),
      Real.log_div (x := 3 / 4 - x) (y := 3 / 4) (by linarith) (by norm_num),
      Nat.cast_sub hkn, show (k : ℝ) = (n : ℝ) * (1 / 4 + x) by
        rw [← hq_eq, mul_div_cancel₀ _ hn_pos.ne']]
    ring
  have hkl_le := kl_quarter_le_cubic hx0 hx_le8
  have hlog_ub : Real.log ((n : ℝ) + 1) ≤ 10 * t := by
    have hn1_le : (n : ℝ) + 1 ≤ (2 * t) ^ (5 : ℕ) := by
      have ht5_ge1 : (1 : ℝ) ≤ t ^ (5 : ℕ) := one_le_pow₀ (by linarith)
      rw [← ht5, mul_pow]; norm_num; linarith
    have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((2 * t) ^ (5 : ℕ)) :=
      Real.log_le_log (by positivity) hn1_le
    rw [Real.log_pow] at h1
    have h2 : Real.log (2 * t) ≤ 2 * t - 1 := Real.log_le_sub_one_of_pos (by positivity)
    push_cast at h1; linarith
  have hexp_strict :
      -((1 : ℝ) ^ 2 / (2 * ((1 / 4 : ℝ) * (1 - 1 / 4)))) * b n ^ 2 / (n : ℝ) <
        -(n : ℝ) * ((1 / 4 + x) * Real.log ((1 / 4 + x) / (1 / 4)) +
          (3 / 4 - x) * Real.log ((3 / 4 - x) / (3 / 4))) - Real.log ((n : ℝ) + 1) := by
    have hlhs_eq :
        -((1 : ℝ) ^ 2 / (2 * ((1 / 4 : ℝ) * (1 - 1 / 4)))) * b n ^ 2 / (n : ℝ) =
          -(8 / 3 : ℝ) * t ^ (3 : ℕ) := by
      rw [hb_t4, ← ht5]; field_simp [ht_pos.ne']; ring
    rw [hlhs_eq]
    have hnk_le : (n : ℝ) * ((1 / 4 + x) * Real.log ((1 / 4 + x) / (1 / 4)) +
        (3 / 4 - x) * Real.log ((3 / 4 - x) / (3 / 4))) ≤
        (n : ℝ) * ((8 / 3 : ℝ) * x ^ 2 - x ^ 3) :=
      mul_le_mul_of_nonneg_left hkl_le hn_pos.le
    have hx2_le : x ^ 2 ≤ (1 / t + 1 / t ^ (5 : ℕ)) ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
    have hx3_ge : (1 / t) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx_lo 3
    have hpoly_ub : (n : ℝ) * ((8 / 3 : ℝ) * x ^ 2 - x ^ 3) ≤
        (8 / 3 : ℝ) * t ^ (3 : ℕ) - t ^ (2 : ℕ) + (16 / 3 : ℝ) / t +
          (8 / 3 : ℝ) / t ^ (5 : ℕ) := by
      have hstep : (n : ℝ) * ((8 / 3 : ℝ) * x ^ 2 - x ^ 3) ≤
          t ^ (5 : ℕ) * ((8 / 3 : ℝ) * (1 / t + 1 / t ^ (5 : ℕ)) ^ 2 - (1 / t) ^ 3) := by
        rw [← ht5]
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ht_pos.le 5)
      have hid : t ^ (5 : ℕ) * ((8 / 3 : ℝ) * (1 / t + 1 / t ^ (5 : ℕ)) ^ 2 - (1 / t) ^ 3) =
          (8 / 3 : ℝ) * t ^ (3 : ℕ) - t ^ (2 : ℕ) + (16 / 3 : ℝ) / t +
            (8 / 3 : ℝ) / t ^ (5 : ℕ) := by
        field_simp [ht_pos.ne']; ring
      linarith
    have hsmall1 : (16 / 3 : ℝ) / t ≤ 1 := by rw [div_le_one ht_pos]; linarith
    have hsmall2 : (8 / 3 : ℝ) / t ^ (5 : ℕ) ≤ 1 := by
      rw [div_le_one (pow_pos ht_pos 5)]; linarith
    have ht2_gt : 10 * t + 2 < t ^ (2 : ℕ) := by nlinarith [ht16]
    linarith
  exact (Real.exp_lt_exp.mpr hexp_strict).trans_le
    (hbin_k.trans (measureReal_mono (Set.singleton_subset_iff.mpr hk_mem)))

end ModerateDeviationCounterexample

section CLTCounterexample

/-- For `δ = 1 / 10000`, `n = 1000`, and `a = 1 / 10000`, every integer `k : ℕ` satisfies
`|k - n δ| / √n ≥ a` so the two-sided binomial tail probability equals `1`, strictly exceeding the
unnormalized Gaussian approximation bound `2 Q(a) + c_C / √n` with
`c_C = 9.4 (δ (1 - δ) ^ 3 + (1 - δ) δ ^ 3)`. -/
theorem clt_berry_esseen_missing_variance_counterexample :
    let δ : ℝ := 1 / 10000
    let n : ℕ := 1000
    let a : ℝ := 1 / 10000
    let p : unitInterval := ⟨δ, by norm_num, by norm_num⟩
    let cC : ℝ := 9.4 * (δ * (1 - δ) ^ 3 + (1 - δ) * δ ^ 3)
    2 * ProbabilityTheory.gaussianQ a + cC / Real.sqrt (n : ℝ) <
      Bin(n, p).real {k : ℕ | a ≤ |(k : ℝ) - (n : ℝ) * δ| / Real.sqrt (n : ℝ)} := by
  dsimp only
  let p : unitInterval := ⟨1 / 10000, by norm_num, by norm_num⟩
  have hsqrt1000_lt : Real.sqrt (1000 : ℝ) < 32 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt1000_gt : (31 : ℝ) < Real.sqrt (1000 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have huniv : {k : ℕ | (1 / 10000 : ℝ) ≤ |(k : ℝ) - (1000 : ℕ) * (1 / 10000)| /
      Real.sqrt (1000 : ℕ)} = Set.univ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_ofNat]
    have habs : (1 / 10 : ℝ) ≤ |(k : ℝ) - 1000 * (1 / 10000)| := by
      rcases k with _ | k
      · norm_num
      · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  have hlhs_one :
      Bin(1000, p).real {k : ℕ | (1 / 10000 : ℝ) ≤ |(k : ℝ) - (1000 : ℕ) * (1 / 10000)| /
        Real.sqrt (1000 : ℕ)} = 1 := by
    rw [huniv, probReal_univ]
  have hQ_lt : ProbabilityTheory.gaussianQ (1 / 10000 : ℝ) ≤ 1 / 2 - 99 / 2600000 := by
    rw [ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral]
    have hint_ge :
        (99 / 1000000 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 10000 : ℝ), Real.exp (-u ^ 2 / 2) := by
      have hmono : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 10000 : ℝ),
          (99 / 100 : ℝ) ≤ Real.exp (-u ^ 2 / 2) := fun u hu ↦ by
        have hlin : (-u ^ 2 / 2) + 1 ≤ Real.exp (-u ^ 2 / 2) := Real.add_one_le_exp _
        nlinarith [hu.1, hu.2]
      calc (99 / 1000000 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 10000 : ℝ), (99 / 100 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        _ ≤ ∫ u in (0 : ℝ)..(1 / 10000 : ℝ), Real.exp (-u ^ 2 / 2) :=
            intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
              ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _) hmono
    have hsqrt2pi_lt : Real.sqrt (2 * Real.pi) < 13 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d2]
    have hinv_gt : (5 / 13 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [show (5 / 13 : ℝ) = (13 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt2pi_lt
    nlinarith
  have hcC_lt : (9.4 : ℝ) * ((1 / 10000 : ℝ) * (1 - 1 / 10000) ^ 3 +
      (1 - 1 / 10000) * (1 / 10000) ^ 3) / Real.sqrt (1000 : ℕ) < 7 / 100000 := by
    rw [Nat.cast_ofNat, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  linarith

end CLTCounterexample

section ConverseCounterexamples

/-- For the all-`false` codeword of Hamming weight `0`, half the `ℓ₁` total-variation distance
between identical `BSC(δ)` output distributions vanishes, strictly exceeding
`1 - 2 exp(-c₀ * 0) = -1` for every `c₀ : ℝ`. -/
theorem converse_tv_zero_weight_counterexample (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (n : ℕ) (c₀ : ℝ) :
    1 - 2 * Real.exp (-c₀ * (hammingDist (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ false) : ℝ)) <
      (1 / 2) * pmfL1Dist (bscOutputPMF δ hδ0 hδ1 (fun _ : Fin n ↦ false))
        (bscOutputPMF δ hδ0 hδ1 (fun _ : Fin n ↦ false)) := by
  simp [pmfL1Dist_self]

private lemma achievable_singleton_bsc_quarter {n N : ℕ} (hn : 1 ≤ n)
    (cw : Fin N → (Fin n → Bool)) (hinj : Function.Injective cw) :
    IsAchievableDID (bsc (1 / 4) (by norm_num) (by norm_num))
      ⟨cw, fun i ↦ {cw i}⟩ (1 - (3 / 4 : ℝ) ^ n) ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ n) := by
  let C : DIDCode Bool Bool n N := ⟨cw, fun i ↦ {cw i}⟩
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsub := one_sub_didTypeIError (bsc (1 / 4) (by norm_num) (by norm_num)) C i
    have hsum : (@Finset.sum (Fin n → Bool) ℝ _ Finset.univ fun y ↦
        @ite ℝ (y ∈ C.regions i) (Classical.propDecidable _)
          (dmcExtend n (bsc (1 / 4) (by norm_num) (by norm_num)) (C.codewords i) y).toReal 0) =
        (3 / 4 : ℝ) ^ n := by
      rw [Finset.sum_eq_single (cw i)]
      · simp only [C, Set.mem_singleton_iff, ↓reduceIte, ← bscOutputPMF_def,
          toReal_bscOutputPMF_apply, hammingDist_self]; norm_num
      · intro y _ hy; simp [C, hy]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ (cw i)))
    linarith
  · rw [didTypeIIError_def, Finset.sum_eq_single (cw i)]
    · simp only [Set.mem_singleton_iff, ↓reduceIte, ← bscOutputPMF_def,
        toReal_bscOutputPMF_apply]
      set d := hammingDist (cw j) (cw i)
      have hd_ge1 : 1 ≤ d := hammingDist_pos.mpr (hinj.ne hij.symm)
      have hd_le : d ≤ n := by
        simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := cw j) (y := cw i)
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_ge1).symm
      have hsplit : (1 / 4 : ℝ) ^ d * (3 / 4 : ℝ) ^ (n - d) =
          (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (n - d)) := by
        nth_rw 1 [hd_eq]; rw [pow_succ]; ring
      rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, hsplit]
      calc (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (n - d))
          ≤ (1 / 4 : ℝ) * ((3 / 4 : ℝ) ^ (d - 1) * (3 / 4 : ℝ) ^ (n - d)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
              (by norm_num)
        _ = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (n - 1) := by
            rw [← pow_add, show d - 1 + (n - d) = n - 1 by omega]
        _ = (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ n := by
            have hpow : (3 / 4 : ℝ) ^ (n - 1) * (3 / 4 : ℝ) = (3 / 4 : ℝ) ^ n := by
              rw [← pow_succ, Nat.sub_add_cancel hn]
            linarith
    · intro y _ hy; simp [hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ (cw i)))

/-- For every blocklength `n ≥ 1`, there exists an achievable `(n, 2, λ₁, λ₂)` deterministic
identification code over `BSC(1 / 4)` with injective codewords at Hamming distance `1`,
`λ₁ = 1 - (3 / 4) ^ n`, `λ₂ = (1 / 3) (3 / 4) ^ n`, and `λ₁ + λ₂ < 1`, even though
`min(λ₁, λ₂) = (1 / 3) (3 / 4) ^ n` decays exponentially in `n`. -/
theorem asymmetric_error_minDist_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let δ : ℝ := 1 / 4
    let hδ0 : 0 < δ := by norm_num
    let hδ1 : δ < 1 / 2 := by norm_num
    let lam1 : ℝ := 1 - (3 / 4 : ℝ) ^ n
    let lam2 : ℝ := (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ n
    ∃ C : DIDCode Bool Bool n 2,
      Function.Injective C.codewords ∧
      lam1 + lam2 < 1 ∧
      IsAchievableDID (bsc δ hδ0 hδ1) C lam1 lam2 ∧
      hammingDist (C.codewords 0) (C.codewords 1) = 1 := by
  dsimp only
  let i₀ : Fin n := ⟨0, hn⟩
  let u0 : Fin n → Bool := fun _ ↦ false
  let u1 : Fin n → Bool := fun i ↦ decide (i = i₀)
  let cw : Fin 2 → (Fin n → Bool) := ![u0, u1]
  have hinj : Function.Injective cw := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; have h := congrFun hab i₀; simp [cw, u0, u1] at h
    · exfalso; have h := congrFun hab i₀; simp [cw, u0, u1] at h
    · rfl
  have hdist01 : hammingDist u0 u1 = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ u0 i ≠ u1 i) = {i₀} := by
      ext i; simp [u0, u1]
    simp [hammingDist, hfilt]
  refine ⟨⟨cw, fun i ↦ {cw i}⟩, hinj, by linarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 4) n],
    achievable_singleton_bsc_quarter hn cw hinj, hdist01⟩

/-- Over `BSC(1 / 4)`, choosing `λ_{1,n} = 1 - (3 / 4) ^ n` and `λ_{2,n} = (1 / 3) (3 / 4) ^ n`
gives positive error bounds satisfying `λ_{1,n} + λ_{2,n} < 1` and linear negative log-reliability
`-log η_n = log(4 / 3) n + log 3` for every `n ≥ 1`, yet the singleton-region code containing all
`2 ^ n` binary words achieves optimal deterministic identification rate `1`, strictly exceeding
`1 - h₂(C₂)` for every `C₂ ∈ (0, 1)`. -/
theorem theorem_one_converse_asymmetric_counterexample :
    let δ : ℝ := 1 / 4
    let hδ0 : 0 < δ := by norm_num
    let hδ1 : δ < 1 / 2 := by norm_num
    let lam1 : ℕ → ℝ := fun n ↦ 1 - (3 / 4 : ℝ) ^ n
    let lam2 : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ n
    (∀ {n : ℕ}, 1 ≤ n → 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n < 1) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        -Real.log (reliabilityParam lam1 lam2 n) = Real.log (4 / 3) * (n : ℝ) + Real.log 3) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) = 1 ∧
          ∀ {C₂ : ℝ}, 0 < C₂ → C₂ < 1 →
            1 - Real.qaryEntropyBase 2 C₂ <
              optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n)) := by
  dsimp only
  let δ : ℝ := 1 / 4
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 / 2 := by norm_num
  let lam1 : ℕ → ℝ := fun n ↦ 1 - (3 / 4 : ℝ) ^ n
  let lam2 : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ n
  have hpow_le : ∀ {n : ℕ}, 1 ≤ n → (3 / 4 : ℝ) ^ n ≤ 3 / 4 := fun {n} hn ↦ by
    calc (3 / 4 : ℝ) ^ n = (3 / 4 : ℝ) ^ (n - 1) * (3 / 4 : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ 1 * (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 3 / 4 := one_mul _
  have hbounds : ∀ {n : ℕ}, 1 ≤ n → 0 < lam1 n ∧ 0 < lam2 n ∧ lam1 n + lam2 n < 1 := by
    intro n hn
    have hle := hpow_le hn
    have hpos : 0 < (3 / 4 : ℝ) ^ n := by positivity
    exact ⟨by dsimp [lam1]; linarith, by dsimp [lam2]; positivity,
      by dsimp [lam1, lam2]; linarith⟩
  have hrel : ∀ {n : ℕ}, 1 ≤ n →
      -Real.log (reliabilityParam lam1 lam2 n) = Real.log (4 / 3) * (n : ℝ) + Real.log 3 := by
    intro n hn
    have hmin : min (lam1 n) (lam2 n) = lam2 n :=
      min_eq_right (by dsimp [lam1, lam2]; linarith [hpow_le hn])
    rw [reliabilityParam_apply, hmin]
    dsimp [lam2]
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow,
      show Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) by rw [← Real.log_inv]; norm_num]
    ring
  refine ⟨hbounds, hrel, fun {n} hn ↦ ?_⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hmax_ge : 2 ^ n ≤ maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) :=
    card_le_maxDIDCard ⟨e, fun i ↦ {e i}⟩ e.injective
      (achievable_singleton_bsc_quarter hn e e.injective)
  have hmax_le : maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) ≤ 2 ^ n := by
    simpa [Fintype.card_bool] using maxDIDCard_le_card_pow (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n)
  have hmax_eq : maxDIDCard (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) = 2 ^ n :=
    le_antisymm hmax_le hmax_ge
  have hrate_one : optimalDIDRate (bsc δ hδ0 hδ1) n (lam1 n) (lam2 n) = 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [optimalDIDRate_def, hmax_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, div_self hn_pos.ne']
  refine ⟨hrate_one, fun {C₂} hC₂0 hC₂1 ↦ ?_⟩
  rw [hrate_one]
  linarith [Real.qaryEntropyBase_pos (q := 2) (by decide) hC₂0 hC₂1]

/-- For any `0 < δ < 1 / 2` and any proposed upper-bound constant `C₂ ∈ (0, 1)` depending only on
`δ`, there exist a positive linear scaling rate `c > 0` and symmetric error thresholds
`λ_n = (1 / 4) exp(-c n)` satisfying `0 < λ_n`, `λ_n + λ_n ≤ 1 - 1 / 2`, and
`-ln η_n = c n + ln 4 = Θ(n)` (`α = 1`), yet eventually
`1 - h₂(C₂) < R*(BSC(δ), n, λ_n, λ_n)`. Hence the upper-bound constant `C₂` cannot depend solely
on `δ` independently of the multiplicative constant in `-ln η_n ≍ n`. -/
theorem theorem_one_constants_depend_on_scaling_counterexample
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {C₂ : ℝ} (hC₂0 : 0 < C₂) (hC₂1 : C₂ < 1) :
    ∃ (c : ℝ) (lam : ℕ → ℝ), 0 < c ∧
      (∀ n : ℕ, 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ)) ∧
      (∀ n : ℕ, -Real.log (reliabilityParam lam lam n) = c * (n : ℝ) + Real.log 4) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.qaryEntropyBase 2 C₂ <
          optimalDIDRate (bsc δ hδ0 hδ1) n (lam n) (lam n)) := by
  let γ : ℝ := 1 - 2 * δ
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let u : ℝ := min C₂ (1 - C₂)
  have hu_pos : 0 < u := lt_min hC₂0 (sub_pos.mpr hC₂1)
  have hu_half : u ≤ 1 / 2 := by
    rcases le_or_gt C₂ (1 / 2) with hle | hgt
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (by linarith)
  have hu_ent : Real.qaryEntropyBase 2 u = Real.qaryEntropyBase 2 C₂ := by
    dsimp [u]
    rcases le_total C₂ (1 - C₂) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, qaryEntropyBase_two_symm]
  let m : ℝ := u / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hm_lt_u : m < u := by dsimp [m]; linarith
  have hm_quarter : m ≤ 1 / 4 := by dsimp [m]; linarith
  have hm_half : m ≤ 1 / 2 := by linarith
  have hm_ent_lt : Real.qaryEntropyBase 2 m < Real.qaryEntropyBase 2 C₂ := by
    rw [← hu_ent]
    exact qaryEntropyBase_two_strictMonoOn ⟨hm_pos.le, hm_half⟩ ⟨hu_pos.le, hu_half⟩ hm_lt_u
  let c : ℝ := γ ^ 2 * m ^ 2 / 32
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let lam : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) * Real.exp (-c * (n : ℝ))
  have hlam_bounds : ∀ n : ℕ, 0 < lam n ∧ lam n + lam n ≤ 1 - (1 / 2 : ℝ) := fun n ↦ by
    have hexp_le : Real.exp (-c * (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [lam]; positivity, by dsimp [lam]; linarith⟩
  have hrel_eq : ∀ n : ℕ,
      -Real.log (reliabilityParam lam lam n) = c * (n : ℝ) + Real.log 4 := fun n ↦ by
    simp only [reliabilityParam_apply, min_self, lam]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp]
    ring
  refine ⟨c, lam, hc_pos, hlam_bounds, hrel_eq, ?_⟩
  let N₀ : ℝ := max (4 / m) (4 * Real.log 2 / (3 * c))
  filter_upwards [Filter.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀] with n hn1 hnN
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmn_ge4 : 4 ≤ m * (n : ℝ) := by
    have := (div_le_iff₀ hm_pos).mp ((le_max_left _ _).trans hnN); linarith
  have hlog2_le : 4 * Real.log 2 ≤ 3 * c * (n : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 3 * c)).mp ((le_max_right _ _).trans hnN); linarith
  have hexp_lam : 2 * Real.exp (-4 * c * (n : ℝ)) ≤ lam n / 2 := by
    have h16 : (16 : ℝ) * Real.exp (-4 * c * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
      have h16_eq : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
        rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log two_pos]
        norm_num
      rw [h16_eq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp [lam]; linarith
  let d : ℕ := ⌊m * (n : ℝ)⌋₊
  have hd_ge4 : 4 ≤ d := Nat.le_floor (by simpa using hmn_ge4)
  have hd1 : 1 ≤ d := by omega
  have hd_le_mn : (d : ℝ) ≤ m * (n : ℝ) := Nat.floor_le (by positivity)
  have hd_div_le : (d : ℝ) / (n : ℝ) ≤ m := (div_le_iff₀ hn_pos).mpr hd_le_mn
  have hdn2 : 2 * d ≤ n := by
    have h2 : 2 * (d : ℝ) ≤ (n : ℝ) := by
      have hm_n_le : m * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hm_quarter hn_pos.le
      linarith
    exact_mod_cast h2
  have hd_gt : (3 / 4 : ℝ) * (m * (n : ℝ)) ≤ (d : ℝ) := by
    have hfl : m * (n : ℝ) - 1 < (d : ℝ) := Nat.sub_one_lt_floor (m * (n : ℝ))
    linarith
  let r : ℝ := (γ * m / 4) * (n : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_exp : -2 * r ^ 2 / (n : ℝ) = -4 * c * (n : ℝ) := by
    dsimp only [r, c]; field_simp [hn_pos.ne']; ring
  have htypeI :
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * δ|} ≤ lam n := by
    have h1 := binomial_strict_tail_le_twoSided_tail n (bscUnitInterval δ hδ0 hδ1) r
    have h2 := binomial_twoSided_tail_le_hoeffding hn1 (bscUnitInterval δ hδ0 hδ1) hr_pos.le
    simp only [coe_bscUnitInterval] at h1 h2
    rw [hr_exp] at h2
    linarith [(hlam_bounds n).1]
  have htypeII : ∀ m' : ℕ, d ≤ m' → m' ≤ n →
      Bin(n - m', bscUnitInterval δ hδ0 hδ1).real
          {k : ℕ | r ≤ |(k : ℝ) - ((n - m' : ℕ) : ℝ) * δ|} +
        Bin(m', unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
          {k : ℕ | (k : ℝ) - (m' : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m' : ℝ)} ≤ lam n := by
    intro m' hdm' hm'n
    have hterm1 :
        Bin(n - m', bscUnitInterval δ hδ0 hδ1).real
          {k : ℕ | r ≤ |(k : ℝ) - ((n - m' : ℕ) : ℝ) * δ|} ≤ lam n / 2 := by
      rcases Nat.eq_zero_or_pos (n - m') with hzero | hpos
      · rw [hzero]
        have hnot : (0 : ℕ) ∉ {k : ℕ | r ≤ |(k : ℝ) - ((0 : ℕ) : ℝ) * δ|} := by
          simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_mul, sub_zero, abs_zero, not_le]
          exact hr_pos
        rw [binomial_zero, measureReal_def, Measure.dirac_apply' _ .of_discrete,
          Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
        linarith [(hlam_bounds n).1]
      · have h2 := binomial_twoSided_tail_le_hoeffding hpos (bscUnitInterval δ hδ0 hδ1) hr_pos.le
        simp only [coe_bscUnitInterval] at h2
        have hdiv : 2 * r ^ 2 / (n : ℝ) ≤ 2 * r ^ 2 / ((n - m' : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hpos)
            (Nat.cast_le.mpr (Nat.sub_le n m'))
        have hexp_le : Real.exp (-2 * r ^ 2 / ((n - m' : ℕ) : ℝ)) ≤
            Real.exp (-4 * c * (n : ℝ)) := by
          rw [← hr_exp]
          exact Real.exp_le_exp.mpr (by
            linarith [show -2 * r ^ 2 / ((n - m' : ℕ) : ℝ) =
                -(2 * r ^ 2 / ((n - m' : ℕ) : ℝ)) by ring,
              show -2 * r ^ 2 / (n : ℝ) = -(2 * r ^ 2 / (n : ℝ)) by ring])
        exact h2.trans ((mul_le_mul_of_nonneg_left hexp_le zero_le_two).trans hexp_lam)
    have hterm2 :
        Bin(m', unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
          {k : ℕ | (k : ℝ) - (m' : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m' : ℝ)} ≤ lam n / 2 := by
      let p₂ := unitInterval.symm (bscUnitInterval δ hδ0 hδ1)
      have hp₂_coe : (p₂ : ℝ) = 1 - δ := by simp [p₂]
      let s : ℝ := γ * (m' : ℝ) - 2 * r
      have hm'_ge : (3 / 4 : ℝ) * (m * (n : ℝ)) ≤ (m' : ℝ) :=
        hd_gt.trans (Nat.cast_le.mpr hdm')
      have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr (hd1.trans hdm')
      have hs_lb : (1 / 3 : ℝ) * γ * (m' : ℝ) ≤ s := by
        have h2r : 2 * r ≤ (2 / 3 : ℝ) * γ * (m' : ℝ) := by
          have hmn_le' : m * (n : ℝ) ≤ (4 / 3 : ℝ) * (m' : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hmn_le' (by positivity : 0 ≤ (1 / 2 : ℝ) * γ)
          calc 2 * r = (1 / 2 : ℝ) * γ * (m * (n : ℝ)) := by dsimp only [r]; ring
            _ ≤ (1 / 2 : ℝ) * γ * ((4 / 3 : ℝ) * (m' : ℝ)) := hmul
            _ = (2 / 3 : ℝ) * γ * (m' : ℝ) := by ring
        dsimp only [s]; linarith
      have hs_nn : 0 ≤ s := le_trans (by positivity) hs_lb
      have hset : {k : ℕ | (k : ℝ) - (m' : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m' : ℝ)} =
          {k : ℕ | (k : ℝ) - (m' : ℝ) * (p₂ : ℝ) ≤ -s} := by
        ext k; simp only [Set.mem_ofPred_eq, hp₂_coe, s, γ]
        constructor <;> intro h <;> linarith
      have hlow : Bin(m', p₂).real
          {k : ℕ | (k : ℝ) - (m' : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (m' : ℝ)} ≤
          2 * Real.exp (-2 * s ^ 2 / (m' : ℝ)) := by
        rw [hset]
        exact (binomial_lower_tail_le_twoSided_tail m' p₂ s).trans
          (binomial_twoSided_tail_le_hoeffding (hd1.trans hdm') p₂ hs_nn)
      have hsq_ge : 4 * c * (n : ℝ) * (m' : ℝ) ≤ 2 * s ^ 2 := by
        have hm2_le : m ^ 2 ≤ m := by
          calc m ^ 2 = m * m := sq m
            _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
            _ = m := mul_one m
        have hmn_le : m ^ 2 * (n : ℝ) ≤ (4 / 3 : ℝ) * (m' : ℝ) :=
          (mul_le_mul_of_nonneg_right hm2_le hn_pos.le).trans (by linarith)
        have hstep1 : 4 * c * (n : ℝ) * (m' : ℝ) ≤ (2 / 9 : ℝ) * γ ^ 2 * (m' : ℝ) ^ 2 := by
          calc 4 * c * (n : ℝ) * (m' : ℝ)
              = (1 / 8 : ℝ) * γ ^ 2 * (m ^ 2 * (n : ℝ)) * (m' : ℝ) := by dsimp [c]; ring
            _ ≤ (1 / 8 : ℝ) * γ ^ 2 * ((4 / 3 : ℝ) * (m' : ℝ)) * (m' : ℝ) := by gcongr
            _ = (1 / 6 : ℝ) * (γ ^ 2 * (m' : ℝ) ^ 2) := by ring
            _ ≤ (2 / 9 : ℝ) * (γ ^ 2 * (m' : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (2 / 9 : ℝ) * γ ^ 2 * (m' : ℝ) ^ 2 := by ring
        have hstep2 : (2 / 9 : ℝ) * γ ^ 2 * (m' : ℝ) ^ 2 ≤ 2 * s ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hs_lb 2
          calc (2 / 9 : ℝ) * γ ^ 2 * (m' : ℝ) ^ 2
              = 2 * ((1 / 3 : ℝ) * γ * (m' : ℝ)) ^ 2 := by ring
            _ ≤ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_two
        exact hstep1.trans hstep2
      have hexp_le : -2 * s ^ 2 / (m' : ℝ) ≤ -4 * c * (n : ℝ) := by
        have hdiv : 4 * c * (n : ℝ) ≤ 2 * s ^ 2 / (m' : ℝ) := (le_div_iff₀ hm'_pos).mpr hsq_ge
        linarith [show -2 * s ^ 2 / (m' : ℝ) = -(2 * s ^ 2 / (m' : ℝ)) by ring]
      exact hlow.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
        zero_le_two).trans hexp_lam)
    exact (add_le_add hterm1 hterm2).trans_eq (add_halves (lam n))
  have hrate_d := optimalDIDRate_ge_of_tail_bounds δ hδ0 hδ1 hd1 hdn2 htypeI htypeII
  have hent_le : Real.qaryEntropyBase 2 ((d : ℝ) / (n : ℝ)) ≤ Real.qaryEntropyBase 2 m :=
    qaryEntropyBase_two_monoOn ⟨by positivity, hd_div_le.trans hm_half⟩ ⟨hm_pos.le, hm_half⟩
      hd_div_le
  linarith

end ConverseCounterexamples

end Papers.arxiv_2608_03282

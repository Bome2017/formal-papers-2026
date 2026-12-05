module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20859.SimpleLegendreJumper
public import Papers.arxiv_2606_20859.Wigner3jGauntBridge

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.IntervalCases

/-!
# Product Legendre Jumper Martingale and Gaunt Normalization Coefficients

Formalizes Section 5 (`\label{sec:plj}`) and the product-grid sufficiency result of Section 7
(`\label{sec:state-space}`) of Hallberg Szabadváry (`arXiv:2606.20859v2`) under standard Lean
axioms:

1. **Gaunt / higher-order shifted Legendre product coefficients (`\label{eq:gaunt-coeff}`)**:
   `gauntSubsetCoeff S = ∫_0^1 ∏_{k ∈ S} \widetilde{P}_k(p) dp`, vanishing for `|S| ∈ {1, 2}`
   and whenever `∑_{k ∈ S} k` is odd (`\label{eq:parity}`), exact bridge to
   `neumannAdamsVal` and squared parity-zero Wigner $3j$ symbols for
   `|S| = 3`, and Table 2 (`\label{tab:gaunt}`) for all `S ⊆ {1, 2, 3, 4}` with `|S| ≥ 3`.
2. **Product polynomial and normalization constant (`\label{eq:Z-expansion}`)**:
   `pljRawProd`, `pljNormConst`, the subset expansion `Z(ε) = 1 + ∑_{|S| ≥ 3} G_S ∏_{k ∈ S} ε_k`,
   automatic unit normalization `Z(ε) = 1` for `|K| ≤ 2`, the `K = {1, 2, 3}` formula
   `1 + (3/35) ε_1 ε_2 ε_3`, and strict positivity `0 < Z(ε)` on `[-1, 1]^K`.
3. **Product Legendre betting function and martingale (`\label{eq:product-betting-function}`,
   `\label{alg:PLJ}`)**:
   `productGrid`, `pljBettingFun`, two-degree expansion (`\label{eq:product-betting-function-k12}`),
   conformal test martingale validity (`isTestMartingale_pljMartingale`), exponential state-space
   scaling `g^{|K|}`, and the jumping-tax share `J / g^{|K|}` (`\label{eq:jump-tax}`).
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory intervalIntegral

namespace Papers.arxiv_2606_20859

/-! ### 1. Gaunt subset coefficients and Table 2 -/

/-- Higher-order shifted Legendre product integral
`G_S = \int_0^1 \prod_{k \in S} \widetilde{P}_k(p)\,dp` (`\label{eq:gaunt-coeff}`). -/
@[expose] noncomputable def gauntSubsetCoeff (S : Finset ℕ) : ℝ :=
  ∫ p in (0 : ℝ)..1, ∏ k ∈ S, paperShiftedLegendre k p

/-- Definitional expansion of `gauntSubsetCoeff`. -/
theorem gauntSubsetCoeff_def (S : Finset ℕ) :
    gauntSubsetCoeff S = ∫ p in (0 : ℝ)..1, ∏ k ∈ S, paperShiftedLegendre k p :=
  rfl

/-- Empty-subset Gaunt coefficient `G_∅ = 1`. -/
@[simp]
theorem gauntSubsetCoeff_empty : gauntSubsetCoeff ∅ = 1 := by
  simp [gauntSubsetCoeff_def]

/-- Singleton Gaunt coefficient `G_{\{k\}} = 0` for every `k ≥ 1`. -/
theorem gauntSubsetCoeff_singleton {k : ℕ} (hk : 1 ≤ k) :
    gauntSubsetCoeff {k} = 0 := by
  simpa [gauntSubsetCoeff_def] using integral_paperShiftedLegendre_eq_zero hk

/-- Pairwise Gaunt coefficient `G_{\{j, k\}} = 0` for `j ≠ k` by orthogonality. -/
theorem gauntSubsetCoeff_pair {j k : ℕ} (hjk : j ≠ k) :
    gauntSubsetCoeff {j, k} = 0 := by
  rw [gauntSubsetCoeff_def]
  simp_rw [Finset.prod_pair hjk]
  rw [integral_paperShiftedLegendre_mul]
  simp [hjk]

/-- Parity vanishing (`main.tex` line 478): `G_S = 0` whenever `\sum_{k ∈ S} k` is odd. -/
theorem gauntSubsetCoeff_eq_zero_of_odd {S : Finset ℕ} (hodd : Odd (∑ k ∈ S, k)) :
    gauntSubsetCoeff S = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ ∏ k ∈ S, paperShiftedLegendre k x) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  have hprod_symm : ∀ x : ℝ,
      (∏ k ∈ S, paperShiftedLegendre k (1 - x)) = -∏ k ∈ S, paperShiftedLegendre k x := by
    intro x
    simp_rw [paperShiftedLegendre_symm]
    have hpows : (∏ k ∈ S, (-1 : ℝ) ^ k) = (-1 : ℝ) ^ (∑ k ∈ S, k) :=
      Finset.prod_pow_eq_pow_sum S (fun k ↦ k) (-1 : ℝ)
    rw [Finset.prod_mul_distrib, hpows, hodd.neg_one_pow]
    ring
  simp_rw [hprod_symm, intervalIntegral.integral_neg] at hsub
  rw [gauntSubsetCoeff_def]
  linarith

/-- Bridge to `neumannAdamsVal` (`main.tex` line 478): for pairwise distinct `k₁, k₂, k₃`,
`G_{\{k₁, k₂, k₃\}} = \frac{1}{2} \int_{-1}^1 P_{k₁} P_{k₂} P_{k₃}`. -/
theorem gauntSubsetCoeff_triple {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃)
    (h23 : k₂ ≠ k₃) :
    gauntSubsetCoeff {k₁, k₂, k₃} =
      (1 / 2 : ℝ) * neumannAdamsVal k₁ k₂ k₃ := by
  have hnot : k₂ ∉ ({k₃} : Finset ℕ) := Finset.notMem_singleton.mpr h23
  have hnot1 : k₁ ∉ insert k₂ ({k₃} : Finset ℕ) := by
    simp [h12, h13]
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ (Polynomial.legendre k₁).eval t * (Polynomial.legendre k₂).eval t *
      (Polynomial.legendre k₃).eval t)
    (by norm_num : (2 : ℝ) ≠ 0) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring, smul_eq_mul] at hsub
  rw [gauntSubsetCoeff_def]
  simp_rw [Finset.prod_insert hnot1, Finset.prod_insert hnot, Finset.prod_singleton,
    paperShiftedLegendre_apply, ← mul_assoc]
  rw [hsub, integral_three_legendre_eq]
  ring

/-- Bridge to Wigner $3j$ symbols (`main.tex` line 478): for pairwise distinct `k₁, k₂, k₃`,
`G_{\{k₁, k₂, k₃\}}` equals the square of the parity-zero Wigner $3j$ symbol. -/
theorem gauntSubsetCoeff_triple_eq_wigner3j_sq {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃)
    (h23 : k₂ ≠ k₃) :
    gauntSubsetCoeff {k₁, k₂, k₃} =
      (SphericalHarmonic.wigner3j k₁ k₂ k₃ 0 0 0) ^ 2 := by
  rw [gauntSubsetCoeff_triple h12 h13 h23, ← integral_three_legendre_eq,
    half_integral_three_legendre_eq_wigner3j_sq]

/-- Table 2 (`\label{tab:gaunt}`, `S = {1, 2, 3}`): `G_{\{1, 2, 3\}} = 3 / 35`. -/
theorem gauntSubsetCoeff_123 :
    gauntSubsetCoeff ({1, 2, 3} : Finset ℕ) = 3 / 35 := by
  rw [gauntSubsetCoeff_triple (by omega) (by omega) (by omega), neumannAdamsVal_def]
  have hsel : SphericalHarmonic.IsTriangleTriple 1 2 3 ∧ Even (1 + 2 + 3) :=
    ⟨by simp [SphericalHarmonic.isTriangleTriple_iff_le_add], ⟨3, by omega⟩⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsel h)]
  norm_num [Nat.factorial]

/-- Table 2 (`\label{tab:gaunt}`, `S = {1, 3, 4}`): `G_{\{1, 3, 4\}} = 4 / 63`. -/
theorem gauntSubsetCoeff_134 :
    gauntSubsetCoeff ({1, 3, 4} : Finset ℕ) = 4 / 63 := by
  rw [gauntSubsetCoeff_triple (by omega) (by omega) (by omega), neumannAdamsVal_def]
  have hsel : SphericalHarmonic.IsTriangleTriple 1 3 4 ∧ Even (1 + 3 + 4) :=
    ⟨by simp [SphericalHarmonic.isTriangleTriple_iff_le_add], ⟨4, by omega⟩⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsel h)]
  norm_num [Nat.factorial]

/-- Table 2 (`\label{tab:gaunt}`, `S = {1, 2, 3, 4}`): `G_{\{1, 2, 3, 4\}} = 142 / 3465`. -/
theorem gauntSubsetCoeff_1234 :
    gauntSubsetCoeff ({1, 2, 3, 4} : Finset ℕ) = 142 / 3465 := by
  rw [gauntSubsetCoeff_def]
  let F : ℝ → ℝ := fun p ↦
    p - 20 * p ^ 2 + (634 / 3 : ℝ) * p ^ 3 - 1327 * p ^ 4 + (26434 / 5 : ℝ) * p ^ 5 -
      (41540 / 3 : ℝ) * p ^ 6 + (169000 / 7 : ℝ) * p ^ 7 - 27740 * p ^ 8 +
      (181480 / 9 : ℝ) * p ^ 9 - 8400 * p ^ 10 + (16800 / 11 : ℝ) * p ^ 11
  have hderiv (p : ℝ) :
      HasDerivAt F (∏ k ∈ ({1, 2, 3, 4} : Finset ℕ), paperShiftedLegendre k p) p := by
    have h1 : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) := by simp
    have h2 : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by simp
    have h3 : (3 : ℕ) ∉ ({4} : Finset ℕ) := by simp
    have hprod_eq : (∏ k ∈ ({1, 2, 3, 4} : Finset ℕ), paperShiftedLegendre k p) =
        1 - 40 * p + 634 * p ^ 2 - 5308 * p ^ 3 + 26434 * p ^ 4 -
          83080 * p ^ 5 + 169000 * p ^ 6 - 221920 * p ^ 7 +
          181480 * p ^ 8 - 84000 * p ^ 9 + 16800 * p ^ 10 := by
      rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
        Finset.prod_singleton, paperShiftedLegendre_one, paperShiftedLegendre_two,
        paperShiftedLegendre_three, paperShiftedLegendre_four]
      ring
    rw [hprod_eq]
    have hd := (((((((((((hasDerivAt_id p).sub ((hasDerivAt_pow 2 p).const_mul 20)).add
      ((hasDerivAt_pow 3 p).const_mul (634 / 3 : ℝ))).sub
      ((hasDerivAt_pow 4 p).const_mul 1327)).add
      ((hasDerivAt_pow 5 p).const_mul (26434 / 5 : ℝ))).sub
      ((hasDerivAt_pow 6 p).const_mul (41540 / 3 : ℝ))).add
      ((hasDerivAt_pow 7 p).const_mul (169000 / 7 : ℝ))).sub
      ((hasDerivAt_pow 8 p).const_mul 27740)).add
      ((hasDerivAt_pow 9 p).const_mul (181480 / 9 : ℝ))).sub
      ((hasDerivAt_pow 10 p).const_mul 8400)).add
      ((hasDerivAt_pow 11 p).const_mul (16800 / 11 : ℝ)))
    refine hd.congr_deriv ?_
    norm_num
    ring
  have hcont :
      Continuous (fun p : ℝ ↦ ∏ k ∈ ({1, 2, 3, 4} : Finset ℕ), paperShiftedLegendre k p) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hderiv p)
    (hcont.intervalIntegrable 0 1)]
  dsimp only [F]
  norm_num

/-- Table 2 completeness (`\label{tab:gaunt}`): `G_{\{1, 2, 4\}} = 0` by odd total degree `7`. -/
theorem gauntSubsetCoeff_124 :
    gauntSubsetCoeff ({1, 2, 4} : Finset ℕ) = 0 := by
  refine gauntSubsetCoeff_eq_zero_of_odd ?_
  decide

/-- Table 2 completeness (`\label{tab:gaunt}`): `G_{\{2, 3, 4\}} = 0` by odd total degree `9`. -/
theorem gauntSubsetCoeff_234 :
    gauntSubsetCoeff ({2, 3, 4} : Finset ℕ) = 0 := by
  refine gauntSubsetCoeff_eq_zero_of_odd ?_
  decide

/-! ### 2. Unnormalized product polynomial and normalization constant `Z(ε)` -/

/-- Unnormalized Product Legendre polynomial `\prod_{k \in K} (1 + \epsilon_k \widetilde{P}_k(p))`
(`\label{eq:product-betting-function}`). -/
@[expose] noncomputable def pljRawProd (K : Finset ℕ) (ε : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∏ k ∈ K, sljBettingFun k (ε k) p

/-- Definitional expansion of `pljRawProd`. -/
theorem pljRawProd_def (K : Finset ℕ) (ε : ℕ → ℝ) :
    pljRawProd K ε = fun p ↦ ∏ k ∈ K, sljBettingFun k (ε k) p :=
  rfl

/-- Pointwise evaluation of `pljRawProd`. -/
@[simp]
theorem pljRawProd_apply (K : Finset ℕ) (ε : ℕ → ℝ) (p : ℝ) :
    pljRawProd K ε p = ∏ k ∈ K, sljBettingFun k (ε k) p :=
  rfl

/-- Continuity of `pljRawProd K ε`. -/
@[fun_prop]
theorem continuous_pljRawProd (K : Finset ℕ) (ε : ℕ → ℝ) :
    Continuous (pljRawProd K ε) := by
  simp only [pljRawProd_def, sljBettingFun_apply]
  fun_prop

/-- Measurability of `pljRawProd K ε`. -/
@[fun_prop]
theorem measurable_pljRawProd (K : Finset ℕ) (ε : ℕ → ℝ) :
    Measurable (pljRawProd K ε) :=
  (continuous_pljRawProd K ε).measurable

/-- Product Legendre normalization constant
`Z(\boldsymbol{\epsilon}) = \int_0^1 \prod_{k \in K} (1 + \epsilon_k \widetilde{P}_k(p))\,dp`
(`\label{eq:product-betting-function}`). -/
@[expose] noncomputable def pljNormConst (K : Finset ℕ) (ε : ℕ → ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, pljRawProd K ε p

/-- Definitional expansion of `pljNormConst`. -/
theorem pljNormConst_def (K : Finset ℕ) (ε : ℕ → ℝ) :
    pljNormConst K ε = ∫ p in (0 : ℝ)..1, pljRawProd K ε p :=
  rfl

/-- At `ε = 0`, `pljNormConst K 0 = 1`. -/
@[simp]
theorem pljNormConst_zero (K : Finset ℕ) : pljNormConst K 0 = 1 := by
  simp [pljNormConst_def]

/-- Subset expansion of the normalization constant (`\label{eq:Z-expansion}`, `main.tex` line 472):
`Z(\boldsymbol{\epsilon}) = 1 + \sum_{S \subseteq K,\, |S| \ge 3} G_S \prod_{k \in S} \epsilon_k`.
-/
theorem pljNormConst_eq_one_add_sum (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (ε : ℕ → ℝ) :
    pljNormConst K ε =
      1 + ∑ S ∈ K.powerset with 3 ≤ S.card, gauntSubsetCoeff S * ∏ k ∈ S, ε k := by
  have hexp : pljRawProd K ε =
      fun p : ℝ ↦ ∑ S ∈ K.powerset,
        (∏ k ∈ S, ε k) * (∏ k ∈ S, paperShiftedLegendre k p) := by
    ext p
    rw [pljRawProd_apply]
    simp_rw [sljBettingFun_apply]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  rw [pljNormConst_def, hexp, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    have hsplit : ∑ S ∈ K.powerset, (∏ k ∈ S, ε k) * gauntSubsetCoeff S =
        (∑ S ∈ K.powerset with S.card < 3, (∏ k ∈ S, ε k) * gauntSubsetCoeff S) +
          (∑ S ∈ K.powerset with 3 ≤ S.card, (∏ k ∈ S, ε k) * gauntSubsetCoeff S) := by
      simpa [not_lt] using
        (Finset.sum_filter_add_sum_filter_not K.powerset (fun S ↦ S.card < 3)
          (fun S ↦ (∏ k ∈ S, ε k) * gauntSubsetCoeff S)).symm
    have hlt3 : ∑ S ∈ K.powerset with S.card < 3, (∏ k ∈ S, ε k) * gauntSubsetCoeff S = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro S hS hSne
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
        have hlt : S.card < 3 := hS.2
        interval_cases hcard : S.card
        · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
          have hkK : k ∈ K := Finset.singleton_subset_iff.mp hS.1
          rw [gauntSubsetCoeff_singleton (hK k hkK), mul_zero]
        · obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp hcard
          rw [gauntSubsetCoeff_pair hjk, mul_zero]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.empty_subset K, by simp⟩
    change ∑ S ∈ K.powerset, (∏ k ∈ S, ε k) * gauntSubsetCoeff S = _
    rw [hsplit, hlt3]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
  · intro S _
    have hcont :
        Continuous (fun p : ℝ ↦ (∏ k ∈ S, ε k) * ∏ k ∈ S, paperShiftedLegendre k p) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Automatic unit normalization for `|K| ≤ 2` (`main.tex` lines 387 and 580):
`Z(\boldsymbol{\epsilon}) = 1` whenever `K` has at most two positive degrees. -/
theorem pljNormConst_eq_one_of_card_le_two {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    (hcard : K.card ≤ 2) (ε : ℕ → ℝ) :
    pljNormConst K ε = 1 := by
  rw [pljNormConst_eq_one_add_sum K hK ε]
  have hemp : (K.powerset.filter fun S ↦ 3 ≤ S.card) = ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and,
      not_le]
    intro hsub
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (Nat.lt_succ_of_le hcard)
  rw [hemp, Finset.sum_empty, add_zero]

/-- Explicit normalization constant for `K = {1, 2, 3}` (`main.tex` line 468):
`Z(\epsilon_1, \epsilon_2, \epsilon_3) = 1 + \frac{3}{35} \epsilon_1 \epsilon_2 \epsilon_3`. -/
theorem pljNormConst_123 (ε : ℕ → ℝ) :
    pljNormConst ({1, 2, 3} : Finset ℕ) ε = 1 + (3 / 35 : ℝ) * (ε 1 * ε 2 * ε 3) := by
  have hK : ∀ k ∈ ({1, 2, 3} : Finset ℕ), 1 ≤ k := by decide
  rw [pljNormConst_eq_one_add_sum ({1, 2, 3} : Finset ℕ) hK ε]
  have hfilt : (({1, 2, 3} : Finset ℕ).powerset.filter fun S ↦ 3 ≤ S.card) = {{1, 2, 3}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
    · rintro rfl
      exact ⟨Finset.Subset.refl _, by decide⟩
  rw [hfilt, Finset.sum_singleton, gauntSubsetCoeff_123]
  have h1 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by simp
  have h2 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
  ring

/-- Pointwise non-negativity of `pljRawProd` on `[0, 1]` when `ε_k ∈ [-1, 1]` for all `k ∈ K`
(`main.tex` line 609). -/
theorem pljRawProd_nonneg_of_mem_Icc {K : Finset ℕ} {ε : ℕ → ℝ}
    (hε : ∀ k ∈ K, ε k ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pljRawProd K ε p := by
  rw [pljRawProd_apply]
  refine Finset.prod_nonneg fun k hk ↦ ?_
  exact (sljBettingFun_nonneg_forall_iff (ε k)).mpr (hε k hk) k p hp

/-- Strict interior positivity of `pljRawProd` on `(0, 1)` when `K ⊆ {k ≥ 1}` and
`ε_k ∈ [-1, 1]`. -/
theorem pljRawProd_pos_of_mem_Ioo {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {ε : ℕ → ℝ}
    (hε : ∀ k ∈ K, ε k ∈ Set.Icc (-1 : ℝ) 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < pljRawProd K ε p := by
  rw [pljRawProd_apply]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hlt := abs_lt.mp (abs_paperShiftedLegendre_lt_one_of_mem_Ioo (hK k hk) hp)
  have hbound := hε k hk
  simp only [sljBettingFun_apply]
  rcases lt_trichotomy (ε k) 0 with hneg | hzero | hpos
  · have hmul : ε k * 1 < ε k * paperShiftedLegendre k p := mul_lt_mul_of_neg_left hlt.2 hneg
    linarith [hbound.1]
  · rw [hzero]; norm_num
  · have hmul : ε k * (-1) < ε k * paperShiftedLegendre k p :=
      mul_lt_mul_of_pos_left hlt.1 hpos
    linarith [hbound.2]

/-- Strict positivity `0 < Z(\boldsymbol{\epsilon})` whenever `K ⊆ {k ≥ 1}` and `ε_k ∈ [-1, 1]`. -/
theorem pljNormConst_pos {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {ε : ℕ → ℝ}
    (hε : ∀ k ∈ K, ε k ∈ Set.Icc (-1 : ℝ) 1) :
    0 < pljNormConst K ε := by
  let g : ℝ → ℝ := fun p ↦ max 0 (pljRawProd K ε p)
  have hg_eq : Set.EqOn g (pljRawProd K ε) (Set.uIcc 0 1) := by
    intro p hp
    rw [Set.uIcc_of_le zero_le_one] at hp
    exact max_eq_right (pljRawProd_nonneg_of_mem_Icc hε hp)
  rw [pljNormConst_def, ← intervalIntegral.integral_congr hg_eq,
    intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun p ↦ le_max_left 0 _)
      ((continuous_const.max (continuous_pljRawProd K ε)).intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  have hopen : IsOpen {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < pljRawProd K ε p} :=
    isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_pljRawProd K ε))
  have hhalf : (1 / 2 : ℝ) ∈ {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < pljRawProd K ε p} :=
    ⟨⟨by norm_num, by norm_num⟩, pljRawProd_pos_of_mem_Ioo hK hε ⟨by norm_num, by norm_num⟩⟩
  refine lt_of_lt_of_le (hopen.measure_pos volume ⟨1 / 2, hhalf⟩) (measure_mono fun p hp ↦ ?_)
  refine ⟨?_, Set.Ioo_subset_Ioc_self hp.1⟩
  change g p ≠ 0
  have hgp : g p = pljRawProd K ε p := max_eq_right hp.2.le
  rw [hgp]
  exact hp.2.ne'

/-! ### 3. Product grid, Product Legendre betting function, and `alg:PLJ` -/

/-- Cartesian product grid `\mathcal{E}^K = \prod_{k \in K} \mathcal{E}_k`
(`\label{eq:product-betting-function-k12}`, `\label{alg:PLJ}`). -/
@[expose] noncomputable def productGrid (K : Finset ℕ) (E : Finset ℝ) : Finset (↥K → ℝ) :=
  Fintype.piFinset (fun _ : ↥K ↦ E)

/-- Definitional expansion of `productGrid`. -/
theorem productGrid_def (K : Finset ℕ) (E : Finset ℝ) :
    productGrid K E = Fintype.piFinset (fun _ : ↥K ↦ E) :=
  rfl

/-- Membership characterization for `productGrid`. -/
@[simp]
theorem mem_productGrid_iff {K : Finset ℕ} {E : Finset ℝ} {ε : ↥K → ℝ} :
    ε ∈ productGrid K E ↔ ∀ k : ↥K, ε k ∈ E := by
  simp [productGrid_def]

/-- Exponential state-space cardinality (`main.tex` line 531):
`|\mathcal{E}^K| = |E|^{|K|}`. -/
theorem productGrid_card (K : Finset ℕ) (E : Finset ℝ) :
    (productGrid K E).card = E.card ^ K.card := by
  simp [productGrid_def]

/-- `productGrid K E` is nonempty whenever `E` is nonempty. -/
theorem productGrid_nonempty (K : Finset ℕ) {E : Finset ℝ} (hE : E.Nonempty) :
    (productGrid K E).Nonempty := by
  obtain ⟨e₀, he₀⟩ := hE
  exact ⟨fun _ ↦ e₀, mem_productGrid_iff.mpr fun _ ↦ he₀⟩

/-- The zero parameter vector belongs to `productGrid K stdGrid`. -/
theorem zero_mem_productGrid_stdGrid (K : Finset ℕ) :
    (0 : ↥K → ℝ) ∈ productGrid K stdGrid :=
  mem_productGrid_iff.mpr fun _ ↦ zero_mem_stdGrid

/-- Extension of a subtype parameter vector `ε : ↥K → ℝ` by `0` outside `K`. -/
@[expose] noncomputable def extendOn (K : Finset ℕ) (ε : ↥K → ℝ) (k : ℕ) : ℝ :=
  if hk : k ∈ K then ε ⟨k, hk⟩ else 0

/-- Evaluation of `extendOn` at `k ∈ K`. -/
@[simp]
theorem extendOn_of_mem {K : Finset ℕ} (ε : ↥K → ℝ) {k : ℕ} (hk : k ∈ K) :
    extendOn K ε k = ε ⟨k, hk⟩ := by
  simp [extendOn, hk]

/-- Normalized Product Legendre betting function
`f_{\boldsymbol{\epsilon}}^K(p) = \frac{\prod_{k \in K}(1 + \epsilon_k \widetilde{P}_k(p))}
{Z(\boldsymbol{\epsilon})}` (`\label{eq:product-betting-function}`). -/
@[expose] noncomputable def pljBettingFun (K : Finset ℕ) (ε : ↥K → ℝ) (p : ℝ) : ℝ :=
  pljRawProd K (extendOn K ε) p / pljNormConst K (extendOn K ε)

/-- Definitional expansion of `pljBettingFun`. -/
theorem pljBettingFun_def (K : Finset ℕ) (ε : ↥K → ℝ) :
    pljBettingFun K ε = fun p ↦ pljRawProd K (extendOn K ε) p / pljNormConst K (extendOn K ε) :=
  rfl

/-- Pointwise evaluation of `pljBettingFun`. -/
@[simp]
theorem pljBettingFun_apply (K : Finset ℕ) (ε : ↥K → ℝ) (p : ℝ) :
    pljBettingFun K ε p = pljRawProd K (extendOn K ε) p / pljNormConst K (extendOn K ε) :=
  rfl

/-- At `ε = 0`, `pljBettingFun K 0` is identically `1`. -/
theorem pljBettingFun_zero_param (K : Finset ℕ) (p : ℝ) :
    pljBettingFun K 0 p = 1 := by
  have hext : extendOn K 0 = 0 := by
    ext k
    simp [extendOn]
  simp [pljBettingFun_apply, hext]

/-- Two-degree product factorization (`\label{eq:product-betting-function-k12}`, `main.tex`
lines 380 and 385):
for `K = {1, 2}`, `f_{\epsilon_1, \epsilon_2}^{\{1, 2\}}(p) = (1 + \epsilon_1 \widetilde{P}_1(p))
(1 + \epsilon_2 \widetilde{P}_2(p))`. -/
theorem pljBettingFun_two_degrees (ε : ↥({1, 2} : Finset ℕ) → ℝ) (p : ℝ) :
    let ε₁ : ℝ := ε ⟨1, by simp⟩
    let ε₂ : ℝ := ε ⟨2, by simp⟩
    pljBettingFun ({1, 2} : Finset ℕ) ε p =
      (1 + ε₁ * paperShiftedLegendre 1 p) * (1 + ε₂ * paperShiftedLegendre 2 p) ∧
    pljBettingFun ({1, 2} : Finset ℕ) ε p =
      1 + ε₁ * paperShiftedLegendre 1 p + ε₂ * paperShiftedLegendre 2 p +
        ε₁ * ε₂ * (paperShiftedLegendre 1 p * paperShiftedLegendre 2 p) := by
  intro ε₁ ε₂
  have hK : ∀ k ∈ ({1, 2} : Finset ℕ), 1 ≤ k := by decide
  have hZ : pljNormConst ({1, 2} : Finset ℕ) (extendOn ({1, 2} : Finset ℕ) ε) = 1 :=
    pljNormConst_eq_one_of_card_le_two hK (by decide) _
  have hraw : pljRawProd ({1, 2} : Finset ℕ) (extendOn ({1, 2} : Finset ℕ) ε) p =
      (1 + ε₁ * paperShiftedLegendre 1 p) * (1 + ε₂ * paperShiftedLegendre 2 p) := by
    rw [pljRawProd_apply, Finset.prod_pair (by omega : (1 : ℕ) ≠ 2)]
    simp [ε₁, ε₂, sljBettingFun_apply]
  rw [pljBettingFun_apply, hZ, div_one, hraw]
  refine ⟨rfl, by ring⟩

/-- `pljBettingFun K ε` is a valid betting function whenever `K ⊆ {k ≥ 1}` and
`ε k ∈ [-1, 1]` for all `k : ↥K` (`main.tex` lines 451 and 609). -/
theorem isBettingFunction_pljBettingFun {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    {ε : ↥K → ℝ} (hε : ∀ k : ↥K, ε k ∈ Set.Icc (-1 : ℝ) 1) :
    IsBettingFunction (pljBettingFun K ε) := by
  have hext : ∀ k ∈ K, extendOn K ε k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k hk
    rw [extendOn_of_mem ε hk]
    exact hε ⟨k, hk⟩
  have hZ_pos : 0 < pljNormConst K (extendOn K ε) := pljNormConst_pos hK hext
  refine ⟨(measurable_pljRawProd K (extendOn K ε)).div_const _,
    fun p hp ↦ div_nonneg (pljRawProd_nonneg_of_mem_Icc hext hp) hZ_pos.le,
    ((continuous_pljRawProd K (extendOn K ε)).div_const _).intervalIntegrable 0 1, ?_⟩
  simp only [pljBettingFun_apply]
  rw [intervalIntegral.integral_div, ← pljNormConst_def, div_self hZ_pos.ne']

/-- Every element of `productGrid K stdGrid` induces a valid Product Legendre betting function
(`main.tex` line 617). -/
theorem isBettingFunction_pljBettingFun_of_mem_productGrid {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k)
    {ε : ↥K → ℝ} (hε : ε ∈ productGrid K stdGrid) :
    IsBettingFunction (pljBettingFun K ε) :=
  isBettingFunction_pljBettingFun hK fun k ↦
    stdGrid_subset_Icc (Finset.mem_coe.mpr (mem_productGrid_iff.mp hε k))

/-- Product Legendre Jumper martingale trajectory (`\label{alg:PLJ}`). -/
@[expose] noncomputable def pljMartingale (K : Finset ℕ) (E : Finset ℝ) (J : ℝ)
    (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  jumperMartingale (productGrid K E) (pljBettingFun K) J p n

/-- Definitional expansion of `pljMartingale`. -/
theorem pljMartingale_def (K : Finset ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) :
    pljMartingale K E J p = jumperMartingale (productGrid K E) (pljBettingFun K) J p :=
  rfl

/-- Pointwise evaluation of `pljMartingale`. -/
@[simp]
theorem pljMartingale_apply (K : Finset ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    pljMartingale K E J p n = jumperMartingale (productGrid K E) (pljBettingFun K) J p n :=
  rfl

/-- Under `IsIIDUniformUnit`, the Product Legendre Jumper on `productGrid K stdGrid` is a
conformal test martingale for every `K ⊆ {k ≥ 1}` and `J ∈ [0, 1]`. -/
theorem isTestMartingale_pljMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ pljMartingale K stdGrid J (fun i ↦ X i ω) n) ℱ P :=
  isTestMartingale_jumperMartingale (productGrid_nonempty K stdGrid_nonempty)
    (fun _ hε ↦ isBettingFunction_pljBettingFun_of_mem_productGrid hK hε) hJ0 hJ1 hX

/-- Jumping tax (`\label{eq:jump-tax}`, `main.tex` lines 526–531): in each jump step of Algorithm
`alg:PLJ` on `productGrid K E`, any single target state `ε*` receives uniform jumping share
`J / |E|^{|K|}` of total wealth `C` (which equals `J / 625` when `E = stdGrid` and `|K| = 4`). -/
theorem plj_jumping_tax_share (K : Finset ℕ) (E : Finset ℝ) (J : ℝ)
    (C : (↥K → ℝ) → ℝ) (ε_star : ↥K → ℝ) :
    jumperJumpWeights (productGrid K E) J C ε_star =
      (1 - J) * C ε_star + (J / (E.card : ℝ) ^ K.card) * ∑ ε ∈ productGrid K E, C ε := by
  simp only [jumperJumpWeights_apply, productGrid_card, Nat.cast_pow]

/-- Explicit four-degree jumping tax share `J / 625` for `K = {1, 2, 3, 4}` and `E = stdGrid`
(`main.tex` line 531). -/
theorem plj_jumping_tax_four_degrees (J : ℝ)
    (C : (↥({1, 2, 3, 4} : Finset ℕ) → ℝ) → ℝ)
    (ε_star : ↥({1, 2, 3, 4} : Finset ℕ) → ℝ) :
    jumperJumpWeights (productGrid ({1, 2, 3, 4} : Finset ℕ) stdGrid) J C ε_star =
      (1 - J) * C ε_star + (J / 625) *
        ∑ ε ∈ productGrid ({1, 2, 3, 4} : Finset ℕ) stdGrid, C ε := by
  rw [plj_jumping_tax_share, stdGrid_card, show ({1, 2, 3, 4} : Finset ℕ).card = 4 by decide]
  norm_num

/-- Strict positivity of the zero-vector expert weight and total PLJ wealth `S_n` when
`J ∈ (0, 1]` and all inputs `p_i` lie in `[0, 1]`. -/
theorem pljMartingale_pos {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k) {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    {p : ℕ → ℝ} {n : ℕ} (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    0 < jumperWeights (productGrid K stdGrid) (pljBettingFun K) J p n 0 ∧
      0 < pljMartingale K stdGrid J p n := by
  have hE_ne : (productGrid K stdGrid).Nonempty := productGrid_nonempty K stdGrid_nonempty
  have hg : ∀ ε ∈ productGrid K stdGrid, ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pljBettingFun K ε q :=
    fun _ hε _ hq ↦ (isBettingFunction_pljBettingFun_of_mem_productGrid hK hε).nonneg hq
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [jumperWeights_zero, jumperInitWeights_apply]
      have hcard : (0 : ℝ) < (productGrid K stdGrid).card := Nat.cast_pos.mpr hE_ne.card_pos
      positivity
    · rw [pljMartingale_apply, jumperMartingale_zero hE_ne]
      exact zero_lt_one
  | succ n ih =>
    have hp_prev : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ hp i (Nat.lt_succ_of_lt hi)
    obtain ⟨hw0_pos, hsum_pos⟩ := ih hp_prev
    have hw_nn : ∀ ε ∈ productGrid K stdGrid,
        0 ≤ jumperWeights (productGrid K stdGrid) (pljBettingFun K) J p (n + 1) ε :=
      fun _ hε ↦ jumperWeights_nonneg hg hJ0.le hJ1 hp hε
    have hw0_succ : 0 < jumperWeights (productGrid K stdGrid) (pljBettingFun K) J p (n + 1) 0 := by
      simp only [jumperWeights_succ, jumperStepWeights_apply, jumperJumpWeights_apply,
        pljBettingFun_zero_param, mul_one]
      have hcard : (0 : ℝ) < (productGrid K stdGrid).card := Nat.cast_pos.mpr hE_ne.card_pos
      have h1 : 0 ≤ (1 - J) * jumperWeights (productGrid K stdGrid) (pljBettingFun K) J p n 0 :=
        mul_nonneg (sub_nonneg.mpr hJ1) hw0_pos.le
      have h2 : 0 < J / ((productGrid K stdGrid).card : ℝ) *
          ∑ e' ∈ productGrid K stdGrid,
            jumperWeights (productGrid K stdGrid) (pljBettingFun K) J p n e' :=
        mul_pos (div_pos hJ0 hcard) hsum_pos
      linarith
    refine ⟨hw0_succ, ?_⟩
    rw [pljMartingale_apply, jumperMartingale_apply]
    exact Finset.sum_pos' (fun ε hε ↦ hw_nn ε hε) ⟨0, zero_mem_productGrid_stdGrid K, hw0_succ⟩

end Papers.arxiv_2606_20859

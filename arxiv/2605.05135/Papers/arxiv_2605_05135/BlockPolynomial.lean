module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "de la Vallée Poussin
   Means of Walsh-Fourier Expansions", arXiv:2605.05135, https://arxiv.org/abs/2605.05135.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WalshFourier.Basic
public import Papers.arxiv_2605_05135.DeLaValleePoussin

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Auxiliary Walsh Block Polynomials

Formalization of the binary frequency index `μ(v, j) = 2^{m - γ} v + 2^{m - 2γ}(v ⊕ 2^j)`, the
auxiliary block polynomial `P_{m, γ}`, its Rademacher product-indicator representation, $L^1$ and
$L^\infty$ norm bounds, Walsh spectrum localization in `[2^{m - 2γ}, 2^m) ∩ 2^{m - 2γ} ℕ_0`, and
large Walsh partial sums at every point of `[0, 1)` for Ushangi Goginava, *"de la Vallée Poussin
Means of Walsh-Fourier Expansions"* (arXiv:2605.05135).

## Main declarations

* `Papers.arxiv_2605_05135.blockIndex`,
  `Papers.arxiv_2605_05135.blockIndex_lt_two_pow`,
  `Papers.arxiv_2605_05135.two_pow_le_blockIndex`,
  `Papers.arxiv_2605_05135.two_pow_dvd_blockIndex`,
  `Papers.arxiv_2605_05135.walshFun_blockIndex`: binary frequency map `μ(v, j)`
  (`\eqref{eq:def-mu}`) and its Walsh–Rademacher factorization.
* `Papers.arxiv_2605_05135.blockSupportSet`,
  `Papers.arxiv_2605_05135.blockPoly`,
  `Papers.arxiv_2605_05135.measurable_blockPoly`,
  `Papers.arxiv_2605_05135.blockPoly_eq_indicator_sum`: auxiliary block polynomial `P_{m, γ}`
  (`\eqref{eq:def-P}`) and its exact indicator-sum identity (`\eqref{eq:P-factor}`,
  `\eqref{eq:P-on-E}`).
* `Papers.arxiv_2605_05135.integral_abs_blockPoly_le_one`,
  `Papers.arxiv_2605_05135.abs_blockPoly_le`,
  `Papers.arxiv_2605_05135.walshSpec_blockPoly_subset`,
  `Papers.arxiv_2605_05135.exists_partialSum_blockPoly_ge`: complete formalization of
  Proposition 2.1 parts (i)–(iv).
* `Papers.arxiv_2605_05135.walshVPMean_blockPoly_eq_partialSum`,
  `Papers.arxiv_2605_05135.abs_walshVPMean_blockPoly_ge`: Corollary 2.2.

## Source correspondence

Corresponds to `walshVP.tex`:
* `\eqref{eq:def-mu}`, `\eqref{eq:def-P}`, `\eqref{eq:P-factor}`, `\eqref{eq:P-on-E}` (lines
  198–282): `blockIndex`, `blockPoly`, `blockSupportSet`, `blockPoly_eq_indicator_sum`.
* Proposition 2.1 (`\label{prop:block}`, lines 198–368):
  - (i) `integral_abs_blockPoly_le_one`
  - (ii) `abs_blockPoly_le`
  - (iii) `walshSpec_blockPoly_subset`
  - (iv) `exists_partialSum_blockPoly_ge`
* Corollary 2.2 (`\label{cor:VP-equals-partial}`, lines 370–403):
  `walshVPMean_blockPoly_eq_partialSum`, `abs_walshVPMean_blockPoly_ge`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2605_05135

section BlockPolynomial

/-- Binary frequency index `μ(v, j) = 2^{m - γ} * v + 2^{m - 2γ} * (v ⊕ 2^j)` from
`\eqref{eq:def-mu}`. -/
def blockIndex (m gamma v j : ℕ) : ℕ :=
  2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j)
theorem blockIndex_def (m gamma v j : ℕ) :
    blockIndex m gamma v j = 2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j) := (rfl)

private lemma xor_two_pow_lt_two_pow {gamma v j : ℕ} (hv : v < 2 ^ gamma) (hj : j < gamma) :
    v ^^^ 2 ^ j < 2 ^ gamma :=
  Nat.xor_lt_two_pow hv (Nat.pow_lt_pow_right one_lt_two hj)

private lemma two_pow_mul_xor_lt_two_pow_sub {m gamma v j : ℕ} (hm : 2 * gamma < m)
    (hv : v < 2 ^ gamma) (hj : j < gamma) :
    2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j) < 2 ^ (m - gamma) := by
  have hlt := xor_two_pow_lt_two_pow hv hj
  calc 2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j)
      < 2 ^ (m - 2 * gamma) * 2 ^ gamma :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos _)
    _ = 2 ^ (m - gamma) := by rw [← pow_add]; congr 1; omega

/-- Upper bound `μ(v, j) < 2 ^ m` for `2 * γ < m`, `v < 2 ^ γ`, and `j < γ`. -/
theorem blockIndex_lt_two_pow {m gamma v j : ℕ} (hm : 2 * gamma < m)
    (hv : v < 2 ^ gamma) (hj : j < gamma) :
    blockIndex m gamma v j < 2 ^ m := by
  rw [blockIndex_def]
  have hlow := two_pow_mul_xor_lt_two_pow_sub hm hv hj
  calc 2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j)
      < 2 ^ (m - gamma) * v + 2 ^ (m - gamma) := Nat.add_lt_add_left hlow _
    _ = 2 ^ (m - gamma) * (v + 1) := by ring
    _ ≤ 2 ^ (m - gamma) * 2 ^ gamma := Nat.mul_le_mul_left _ hv
    _ = 2 ^ m := by rw [← pow_add]; congr 1; omega

/-- Lower bound `2 ^ (m - 2 * γ) ≤ μ(v, j)` for `2 * γ < m`. -/
theorem two_pow_le_blockIndex {m gamma v j : ℕ} (hm : 2 * gamma < m) :
    2 ^ (m - 2 * gamma) ≤ blockIndex m gamma v j := by
  rw [blockIndex_def]
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp only [Nat.zero_xor, mul_zero, zero_add]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  · have hpow : 2 ^ (m - 2 * gamma) ≤ 2 ^ (m - gamma) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hpow.trans ((Nat.le_mul_of_pos_right _ hv).trans (Nat.le_add_right _ _))

/-- Every frequency `μ(v, j)` is a multiple of `2 ^ (m - 2 * γ)`. -/
theorem two_pow_dvd_blockIndex {m gamma v j : ℕ} (hm : 2 * gamma < m) :
    2 ^ (m - 2 * gamma) ∣ blockIndex m gamma v j := by
  rw [blockIndex_def]
  have hpow : 2 ^ (m - gamma) = 2 ^ (m - 2 * gamma) * 2 ^ gamma := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_assoc]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

private lemma blockIndex_div_two_pow_mod_two_high {m gamma v j k : ℕ} (hm : 2 * gamma < m)
    (hv : v < 2 ^ gamma) (hj : j < gamma) :
    (blockIndex m gamma v j / 2 ^ (m - gamma + k)) % 2 = (v / 2 ^ k) % 2 := by
  rw [blockIndex_def, pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv :
      (2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j)) / 2 ^ (m - gamma) = v := by
    rw [Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (two_pow_mul_xor_lt_two_pow_sub hm hv hj), add_zero]
  rw [hdiv]

private lemma blockIndex_div_two_pow_mod_two_mid {m gamma v j k : ℕ} (hm : 2 * gamma < m)
    (hk : k < gamma) :
    (blockIndex m gamma v j / 2 ^ (m - 2 * gamma + k)) % 2 = ((v ^^^ 2 ^ j) / 2 ^ k) % 2 := by
  rw [blockIndex_def, pow_add, ← Nat.div_div_eq_div_mul]
  have hpow : 2 ^ (m - gamma) = 2 ^ (m - 2 * gamma) * 2 ^ gamma := by
    rw [← pow_add]; congr 1; omega
  have hdiv :
      (2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * (v ^^^ 2 ^ j)) / 2 ^ (m - 2 * gamma) =
        2 ^ gamma * v + (v ^^^ 2 ^ j) := by
    rw [hpow, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [hdiv]
  have hpow2 : 2 ^ gamma = (2 ^ (gamma - 1 - k) * 2) * 2 ^ k := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hpow2, mul_right_comm _ (2 ^ k) v, mul_comm _ (2 ^ k),
    Nat.mul_add_div (Nat.two_pow_pos k), mul_assoc, mul_left_comm _ 2 v]
  omega

private lemma xor_two_pow_div_two_pow_mod_two (k v j : ℕ) :
    ((v ^^^ 2 ^ j) / 2 ^ k) % 2 = ((v / 2 ^ k) % 2) ^^^ (if k = j then 1 else 0) := by
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow (n := 1), pow_one]
  congr 1
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Nat.div_self (Nat.two_pow_pos k)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkj h))]
    by_cases hlt : j < k
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hlt)]
    · have hpow : 2 ^ j = (2 ^ (j - 1 - k) * 2) * 2 ^ k := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      omega

private lemma prod_range_split (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.range b, f i =
      (∏ i ∈ Finset.range a, f i) * ∏ k ∈ Finset.range (b - a), f (a + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.prod_range_succ, Finset.prod_range_succ,
      ih (Nat.le_add_right a d), mul_assoc]

/-- Walsh–Rademacher factorization of `w_{μ(v, j)}(x)`:
`w_{μ(v, j)}(x) = r_{m - 2γ + j + 1}(x) *
∏_{k < γ} (r_{m - γ + k + 1}(x) r_{m - 2γ + k + 1}(x))^{v_k}`. -/
theorem walshFun_blockIndex {m gamma v j : ℕ} (hm : 2 * gamma < m)
    (hv : v < 2 ^ gamma) (hj : j < gamma) (x : ℝ) :
    walshFun (blockIndex m gamma v j) x =
      rademacherFun (m - 2 * gamma + j + 1) x *
        ∏ k ∈ Finset.range gamma,
          (rademacherFun (m - gamma + k + 1) x * rademacherFun (m - 2 * gamma + k + 1) x) ^
            ((v / 2 ^ k) % 2) := by
  rw [walshFun_eq_prod_range (blockIndex_lt_two_pow hm hv hj)]
  rw [prod_range_split (m - gamma) m (by omega),
    prod_range_split (m - 2 * gamma) (m - gamma) (by omega)]
  have hsub1 : m - (m - gamma) = gamma := by omega
  have hsub2 : m - gamma - (m - 2 * gamma) = gamma := by omega
  rw [hsub1, hsub2]
  have hlow_prod : ∏ i ∈ Finset.range (m - 2 * gamma),
      rademacherFun (i + 1) x ^ ((blockIndex m gamma v j / 2 ^ i) % 2) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    obtain ⟨q, hq⟩ := two_pow_dvd_blockIndex (v := v) (j := j) hm
    have hpow : 2 ^ (m - 2 * gamma) = (2 ^ (m - 2 * gamma - 1 - i) * 2) * 2 ^ i := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have hmod : (blockIndex m gamma v j / 2 ^ i) % 2 = 0 := by
      rw [hq, hpow, mul_right_comm _ (2 ^ i) q, Nat.mul_div_cancel _ (Nat.two_pow_pos i),
        mul_right_comm _ 2 q]
      omega
    simp [hmod]
  have hhigh_prod : ∏ k ∈ Finset.range gamma,
      rademacherFun (m - gamma + k + 1) x ^
        ((blockIndex m gamma v j / 2 ^ (m - gamma + k)) % 2) =
      ∏ k ∈ Finset.range gamma, rademacherFun (m - gamma + k + 1) x ^ ((v / 2 ^ k) % 2) :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [blockIndex_div_two_pow_mod_two_high hm hv hj]
  have hmid_prod : ∏ k ∈ Finset.range gamma,
      rademacherFun (m - 2 * gamma + k + 1) x ^
        ((blockIndex m gamma v j / 2 ^ (m - 2 * gamma + k)) % 2) =
      rademacherFun (m - 2 * gamma + j + 1) x *
        ∏ k ∈ Finset.range gamma, rademacherFun (m - 2 * gamma + k + 1) x ^ ((v / 2 ^ k) % 2) := by
    have hterm : ∀ k ∈ Finset.range gamma,
        rademacherFun (m - 2 * gamma + k + 1) x ^
          ((blockIndex m gamma v j / 2 ^ (m - 2 * gamma + k)) % 2) =
        (if k = j then rademacherFun (m - 2 * gamma + k + 1) x else 1) *
          rademacherFun (m - 2 * gamma + k + 1) x ^ ((v / 2 ^ k) % 2) := fun k hk ↦ by
      rw [blockIndex_div_two_pow_mod_two_mid hm (Finset.mem_range.1 hk),
        xor_two_pow_div_two_pow_mod_two]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h0 | h1
        · simp [h0]
        · simp [h1, ← sq, rademacherFun_sq]
      · simp [hkj]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' (Finset.range gamma) j (fun k ↦ rademacherFun (m - 2 * gamma + k + 1) x),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.2 hj)))]
  rw [hlow_prod, one_mul, hmid_prod, hhigh_prod, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_pow, mul_comm]

private lemma prod_one_add_eq_sum_range_two_pow :
    ∀ (gamma : ℕ) (a : ℕ → ℝ),
      ∏ k ∈ Finset.range gamma, (1 + a k) =
        ∑ v ∈ Finset.range (2 ^ gamma), ∏ k ∈ Finset.range gamma, a k ^ ((v / 2 ^ k) % 2) := by
  intro gamma
  induction gamma with
  | zero => intro _; simp
  | succ gamma ih =>
    intro a
    rw [Finset.prod_range_succ, ih, pow_succ', two_mul, Finset.sum_range_add]
    have hlow : ∑ v ∈ Finset.range (2 ^ gamma),
        ∏ k ∈ Finset.range (gamma + 1), a k ^ ((v / 2 ^ k) % 2) =
        ∑ v ∈ Finset.range (2 ^ gamma), ∏ k ∈ Finset.range gamma, a k ^ ((v / 2 ^ k) % 2) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.prod_range_succ, Nat.div_eq_of_lt (Finset.mem_range.1 hv)]
      simp
    have hhigh : ∑ v ∈ Finset.range (2 ^ gamma),
        ∏ k ∈ Finset.range (gamma + 1), a k ^ (((2 ^ gamma + v) / 2 ^ k) % 2) =
        (∑ v ∈ Finset.range (2 ^ gamma), ∏ k ∈ Finset.range gamma, a k ^ ((v / 2 ^ k) % 2)) *
          a gamma := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' := Finset.mem_range.1 hv
      rw [Finset.prod_range_succ]
      have htop : ((2 ^ gamma + v) / 2 ^ gamma) % 2 = 1 := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos gamma), Nat.div_eq_of_lt hv']
      rw [htop, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hpow : 2 ^ gamma = 2 ^ k * (2 ^ (gamma - 1 - k) * 2) := by
        rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
      have hmod : ((2 ^ gamma + v) / 2 ^ k) % 2 = (v / 2 ^ k) % 2 := by
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]; omega
      rw [hmod]
    rw [hlow, hhigh]; ring

/-- The support set `E_{m, γ} ⊆ [0, 1)` where `r_{m - γ + k + 1}(x) = r_{m - 2γ + k + 1}(x)` for all
`0 ≤ k < γ`. -/
def blockSupportSet (m gamma : ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 |
    ∀ k < gamma, rademacherFun (m - gamma + k + 1) x = rademacherFun (m - 2 * gamma + k + 1) x}
theorem blockSupportSet_def (m gamma : ℕ) :
    blockSupportSet m gamma = {x ∈ Set.Ico (0 : ℝ) 1 |
      ∀ k < gamma, rademacherFun (m - gamma + k + 1) x = rademacherFun (m - 2 * gamma + k + 1) x} :=
  (rfl)
@[simp, grind =] theorem mem_blockSupportSet_iff {m gamma : ℕ} {x : ℝ} :
    x ∈ blockSupportSet m gamma ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ k < gamma, rademacherFun (m - gamma + k + 1) x = rademacherFun (m - 2 * gamma + k + 1) x :=
  Iff.rfl

/-- Auxiliary Walsh block polynomial `P_{m, γ}` from `\eqref{eq:def-P}`. -/
def blockPoly (m gamma : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (gamma : ℝ))⁻¹ *
    ∑ v ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
      walshFun (blockIndex m gamma v j) x
theorem blockPoly_def (m gamma : ℕ) (x : ℝ) :
    blockPoly m gamma x = (Real.sqrt (gamma : ℝ))⁻¹ *
      ∑ v ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
        walshFun (blockIndex m gamma v j) x := (rfl)

/-- Measurability of the auxiliary block polynomial `P_{m, γ}`. -/
theorem measurable_blockPoly (m gamma : ℕ) : Measurable (blockPoly m gamma) := by
  rw [show blockPoly m gamma = fun x ↦ (Real.sqrt (gamma : ℝ))⁻¹ *
      ∑ v ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
        walshFun (blockIndex m gamma v j) x from rfl]
  refine measurable_const.mul (Finset.measurable_sum _ fun v _ ↦ ?_)
  exact Finset.measurable_sum _ fun j _ ↦ measurable_walshFun _

/-- Exact indicator-sum representation `\eqref{eq:P-on-E}` of `P_{m, γ}` on `[0, 1)`. -/
theorem blockPoly_eq_indicator_sum {m gamma : ℕ} (hm : 2 * gamma < m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    blockPoly m gamma x =
      (blockSupportSet m gamma).indicator
        (fun y ↦ ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) *
          ∑ j ∈ Finset.range gamma, rademacherFun (m - 2 * gamma + j + 1) y) x := by
  rw [blockPoly_def, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range gamma,
      (∑ v ∈ Finset.range (2 ^ gamma), walshFun (blockIndex m gamma v j) x) =
        rademacherFun (m - 2 * gamma + j + 1) x *
          ∏ k ∈ Finset.range gamma,
            (1 + rademacherFun (m - gamma + k + 1) x * rademacherFun (m - 2 * gamma + k + 1) x) :=
    fun j hj ↦ by
      rw [prod_one_add_eq_sum_range_two_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      exact walshFun_blockIndex hm (Finset.mem_range.1 hv) (Finset.mem_range.1 hj) x
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hrad_val : ∀ i : ℕ, rademacherFun i x = 1 ∨ rademacherFun i x = -1 := fun i ↦
    (abs_eq zero_le_one).1 (abs_rademacherFun i x)
  by_cases hE : ∀ k < gamma,
      rademacherFun (m - gamma + k + 1) x = rademacherFun (m - 2 * gamma + k + 1) x
  · have hxE : x ∈ blockSupportSet m gamma := ⟨hx, hE⟩
    rw [Set.indicator_of_mem hxE]
    have hprod2 : ∏ k ∈ Finset.range gamma,
        (1 + rademacherFun (m - gamma + k + 1) x * rademacherFun (m - 2 * gamma + k + 1) x) =
        (2 : ℝ) ^ gamma := by
      have hterm2 : ∀ k ∈ Finset.range gamma,
          1 + rademacherFun (m - gamma + k + 1) x * rademacherFun (m - 2 * gamma + k + 1) x = 2 :=
        fun k hk ↦ by
          rw [hE k (Finset.mem_range.1 hk), ← sq, rademacherFun_sq]; norm_num
      rw [Finset.prod_congr rfl hterm2, Finset.prod_const, Finset.card_range]
    rw [hprod2]; ring
  · have hxE : x ∉ blockSupportSet m gamma := fun h ↦ hE h.2
    rw [Set.indicator_of_notMem hxE]
    push Not at hE
    obtain ⟨k₀, hk₀, hne⟩ := hE
    have hzero : 1 + rademacherFun (m - gamma + k₀ + 1) x *
        rademacherFun (m - 2 * gamma + k₀ + 1) x = 0 := by
      rcases hrad_val (m - gamma + k₀ + 1) with h1 | h1 <;>
        rcases hrad_val (m - 2 * gamma + k₀ + 1) with h2 | h2 <;> simp_all
    have hprod0 : ∏ k ∈ Finset.range gamma,
        (1 + rademacherFun (m - gamma + k + 1) x * rademacherFun (m - 2 * gamma + k + 1) x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hk₀) hzero
    rw [hprod0, mul_zero, mul_zero]

/-- **Proposition 2.1(ii)**: uniform bound
`|P_{m, γ}(x)| ≤ 2^γ √γ` on `[0, 1)`. -/
theorem abs_blockPoly_le {m gamma : ℕ} (hm : 2 * gamma < m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |blockPoly m gamma x| ≤ (2 : ℝ) ^ gamma * Real.sqrt (gamma : ℝ) := by
  rw [blockPoly_eq_indicator_sum hm hx]
  by_cases hxE : x ∈ blockSupportSet m gamma
  · rw [Set.indicator_of_mem hxE, abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
    have hsum_le : |∑ j ∈ Finset.range gamma, rademacherFun (m - 2 * gamma + j + 1) x| ≤
        (gamma : ℝ) := by
      calc |∑ j ∈ Finset.range gamma, rademacherFun (m - 2 * gamma + j + 1) x|
          ≤ ∑ j ∈ Finset.range gamma, |rademacherFun (m - 2 * gamma + j + 1) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = (gamma : ℝ) := by
            simp [abs_rademacherFun]
    calc ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) *
          |∑ j ∈ Finset.range gamma, rademacherFun (m - 2 * gamma + j + 1) x|
        ≤ ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) * (gamma : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by positivity) (Real.sqrt_nonneg _))
      _ = (2 : ℝ) ^ gamma * Real.sqrt (gamma : ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  · rw [Set.indicator_of_notMem hxE, abs_zero]
    positivity

private lemma sum_range_two_pow_signed_sq :
    ∀ (gamma : ℕ),
      ∑ b ∈ Finset.range (2 ^ gamma),
        (∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))) ^ 2 =
        (gamma : ℝ) * (2 : ℝ) ^ gamma := by
  intro gamma
  induction gamma with
  | zero => simp
  | succ gamma ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have hterm_split : ∀ (q b : ℕ), q < 2 → b < 2 ^ gamma →
        (∑ j ∈ Finset.range (gamma + 1),
          ((-1 : ℝ) ^ (((q * 2 ^ gamma + b) / 2 ^ (gamma + 1 - 1 - j)) % 2))) =
        (-1 : ℝ) ^ q +
          ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2)) :=
      fun q b hq hb ↦ by
        rw [Finset.sum_range_succ']
        have h0 : ((q * 2 ^ gamma + b) / 2 ^ (gamma + 1 - 1 - 0)) % 2 = q := by
          rw [show gamma + 1 - 1 - 0 = gamma by omega, mul_comm q (2 ^ gamma),
            Nat.mul_add_div (Nat.two_pow_pos gamma), Nat.div_eq_of_lt hb, add_zero]
          exact Nat.mod_eq_of_lt hq
        have htail : ∑ j ∈ Finset.range gamma,
            ((-1 : ℝ) ^ (((q * 2 ^ gamma + b) / 2 ^ (gamma + 1 - 1 - (j + 1))) % 2)) =
            ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hpow : 2 ^ gamma = (2 ^ j * 2) * 2 ^ (gamma - 1 - j) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          have heq_sub : gamma + 1 - 1 - (j + 1) = gamma - 1 - j := by omega
          rw [heq_sub, hpow, ← mul_assoc, mul_comm _ (2 ^ (gamma - 1 - j)),
            Nat.mul_add_div (Nat.two_pow_pos _), ← mul_assoc, Nat.mul_add_mod']
        rw [h0, htail, add_comm]
    have hlow : ∑ b ∈ Finset.range (2 ^ gamma),
        (∑ j ∈ Finset.range (gamma + 1),
          ((-1 : ℝ) ^ ((b / 2 ^ (gamma + 1 - 1 - j)) % 2))) ^ 2 =
        ∑ b ∈ Finset.range (2 ^ gamma),
          (1 + ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))) ^ 2 :=
      Finset.sum_congr rfl fun b hb ↦ by
        simpa using congrArg (· ^ 2) (hterm_split 0 b zero_lt_two (Finset.mem_range.1 hb))
    have hhigh : ∑ b ∈ Finset.range (2 ^ gamma),
        (∑ j ∈ Finset.range (gamma + 1),
          ((-1 : ℝ) ^ (((2 ^ gamma + b) / 2 ^ (gamma + 1 - 1 - j)) % 2))) ^ 2 =
        ∑ b ∈ Finset.range (2 ^ gamma),
          (-1 + ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))) ^ 2 :=
      Finset.sum_congr rfl fun b hb ↦ by
        simpa using congrArg (· ^ 2) (hterm_split 1 b one_lt_two (Finset.mem_range.1 hb))
    rw [hlow, hhigh, ← Finset.sum_add_distrib]
    have hquad : ∀ b ∈ Finset.range (2 ^ gamma),
        (1 + ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))) ^ 2 +
          (-1 + ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))) ^ 2 =
        2 + 2 * (∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))) ^ 2 :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hquad, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [pow_succ']
    ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, ∑ j ∈ s, f i * f j) +
            ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
              mul_assoc]
      _ = 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
            rw [Finset.sum_comm (s := s) (t := s) (f := fun _ j ↦ f j ^ 2)]
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
            ring
  linarith

private lemma neg_one_pow_eq_iff (u v : ℕ) :
    (-1 : ℝ) ^ u = (-1 : ℝ) ^ v ↔ u % 2 = v % 2 := by
  have hpow : ∀ a : ℕ, (-1 : ℝ) ^ a = if a % 2 = 0 then 1 else -1 := fun a ↦ by
    rw [← Nat.div_add_mod a 2, pow_add, pow_mul]; norm_num
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
  rw [hpow, hpow]
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [hu, hv] <;> norm_num

private lemma mod_two_pow_div_two_pow_mod_two :
    ∀ (j s u : ℕ), j < s → ((u % 2 ^ s) / 2 ^ j) % 2 = (u / 2 ^ j) % 2 := by
  intro j
  induction j with
  | zero =>
    intro s u hs
    cases s with
    | zero => omega
    | succ s =>
      simp only [pow_zero, Nat.div_one, pow_succ']
      exact Nat.mod_mod_of_dvd u (dvd_mul_right 2 (2 ^ s))
  | succ j ih =>
    intro s u hjs
    cases s with
    | zero => omega
    | succ s =>
      rw [pow_succ', pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mod_mul_right_div_self]
      exact ih s (u / 2) (by omega)

private lemma nat_eq_of_div_two_pow_mod_two_eq :
    ∀ (m a b : ℕ), a < 2 ^ m → b < 2 ^ m →
      (∀ i < m, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) → a = b := by
  intro m
  induction m with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ m ih =>
    intro a b ha hb hall
    have h0 := hall 0 (Nat.zero_lt_succ m)
    simp only [pow_zero, Nat.div_one] at h0
    have ha2 : a / 2 < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul zero_lt_two]; simpa [pow_succ] using ha
    have hb2 : b / 2 < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul zero_lt_two]; simpa [pow_succ] using hb
    have hrec := ih (a / 2) (b / 2) ha2 hb2 fun i hi ↦ by
      have h := hall (i + 1) (Nat.succ_lt_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    omega

/-- **Proposition 2.1(i)**: unit $L^1([0, 1))$ bound
`∫ x in [0, 1), |P_{m, γ}(x)| ≤ 1`. -/
theorem integral_abs_blockPoly_le_one {m gamma : ℕ} (hgamma : 1 ≤ gamma) (hm : 2 * gamma < m) :
    ∫ x in Set.Ico (0 : ℝ) 1, |blockPoly m gamma x| ≤ 1 := by
  let S : ℕ → ℝ := fun b ↦
    ∑ j ∈ Finset.range gamma, ((-1 : ℝ) ^ ((b / 2 ^ (gamma - 1 - j)) % 2))
  let A : ℕ → ℝ := fun t ↦
    if t % 2 ^ gamma = (t / 2 ^ gamma) % 2 ^ gamma then
      ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) * |S ((t / 2 ^ gamma) % 2 ^ gamma)|
    else 0
  have hstep : ∀ t < 2 ^ m, ∀ x ∈ dyadicIco m t, |blockPoly m gamma x| = A t := by
    intro t ht x hx
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := by
      rw [dyadicIco_def, Set.mem_Ico] at hx
      refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
      rw [div_le_one (by positivity)]; exact_mod_cast ht
    rw [blockPoly_eq_indicator_sum hm hxIco]
    have hrad_eq : ∀ k < gamma,
        (rademacherFun (m - gamma + k + 1) x = rademacherFun (m - 2 * gamma + k + 1) x) ↔
          ((t % 2 ^ gamma) / 2 ^ (gamma - 1 - k)) % 2 =
            (((t / 2 ^ gamma) % 2 ^ gamma) / 2 ^ (gamma - 1 - k)) % 2 := by
      intro k hk
      rw [rademacherFun_on_dyadicIco hx (by omega), rademacherFun_on_dyadicIco hx (by omega),
        neg_one_pow_eq_iff]
      have heq1 : m - 1 - (m - gamma + k) = gamma - 1 - k := by omega
      have heq2 : m - 1 - (m - 2 * gamma + k) = gamma + (gamma - 1 - k) := by omega
      rw [heq1, heq2, pow_add, ← Nat.div_div_eq_div_mul,
        mod_two_pow_div_two_pow_mod_two (gamma - 1 - k) gamma t (by omega),
        mod_two_pow_div_two_pow_mod_two (gamma - 1 - k) gamma (t / 2 ^ gamma) (by omega)]
    have hbit_eq : (∀ k < gamma,
        ((t % 2 ^ gamma) / 2 ^ (gamma - 1 - k)) % 2 =
          (((t / 2 ^ gamma) % 2 ^ gamma) / 2 ^ (gamma - 1 - k)) % 2) ↔
        t % 2 ^ gamma = (t / 2 ^ gamma) % 2 ^ gamma := by
      refine ⟨fun hall ↦ ?_, fun heq k _ ↦ by rw [heq]⟩
      have hlt1 : t % 2 ^ gamma < 2 ^ gamma := Nat.mod_lt _ (Nat.two_pow_pos gamma)
      have hlt2 : (t / 2 ^ gamma) % 2 ^ gamma < 2 ^ gamma := Nat.mod_lt _ (Nat.two_pow_pos gamma)
      refine nat_eq_of_div_two_pow_mod_two_eq gamma _ _ hlt1 hlt2 fun i hi ↦ ?_
      have h1 := hall (gamma - 1 - i) (by omega)
      have heq_i : gamma - 1 - (gamma - 1 - i) = i := by omega
      rwa [heq_i] at h1
    dsimp only [A]
    by_cases hcond : t % 2 ^ gamma = (t / 2 ^ gamma) % 2 ^ gamma
    · have hxE : x ∈ blockSupportSet m gamma :=
        ⟨hxIco, fun k hk ↦ (hrad_eq k hk).2 (hbit_eq.2 hcond k hk)⟩
      rw [Set.indicator_of_mem hxE, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), abs_mul,
        abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [rademacherFun_on_dyadicIco hx (by omega), neg_one_pow_eq_iff]
      have heq_exp : m - 1 - (m - 2 * gamma + j) = gamma + (gamma - 1 - j) := by omega
      rw [heq_exp, pow_add, ← Nat.div_div_eq_div_mul,
        mod_two_pow_div_two_pow_mod_two (gamma - 1 - j) gamma (t / 2 ^ gamma) (by omega),
        Nat.mod_mod]
    · have hxE : x ∉ blockSupportSet m gamma := fun h ↦
        hcond (hbit_eq.1 fun k hk ↦ (hrad_eq k hk).1 (h.2 k hk))
      rw [Set.indicator_of_notMem hxE, ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h)),
        abs_zero]
  have hint_eq := integral_dyadicStep_unitIntervalVolume m (fun x ↦ |blockPoly m gamma x|) A hstep
  rw [integral_unitIntervalVolume_eq] at hint_eq
  rw [hint_eq]
  have hsum_split : ∀ (p q : ℕ) (f : ℕ → ℝ),
      ∑ t ∈ Finset.range (p * q), f t =
        ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range q, f (u * q + v) := by
    intro p q f
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hpow_m : 2 ^ m = 2 ^ (m - 2 * gamma) * (2 ^ gamma * 2 ^ gamma) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hpow_m, hsum_split]
  have hsum_split2 : ∀ q ∈ Finset.range (2 ^ (m - 2 * gamma)),
      ∑ t ∈ Finset.range (2 ^ gamma * 2 ^ gamma),
        A (q * (2 ^ gamma * 2 ^ gamma) + t) =
      ∑ b ∈ Finset.range (2 ^ gamma), ∑ c ∈ Finset.range (2 ^ gamma),
        A ((q * 2 ^ gamma + b) * 2 ^ gamma + c) := by
    intro q _
    rw [hsum_split]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1; ring
  rw [Finset.sum_congr rfl hsum_split2]
  have hsum_A : ∑ q ∈ Finset.range (2 ^ (m - 2 * gamma)), ∑ b ∈ Finset.range (2 ^ gamma),
      ∑ c ∈ Finset.range (2 ^ gamma),
        A ((q * 2 ^ gamma + b) * 2 ^ gamma + c) =
      (2 : ℝ) ^ (m - 2 * gamma) * ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) *
        ∑ b ∈ Finset.range (2 ^ gamma), |S b| := by
    have hinner : ∀ (q b : ℕ), b < 2 ^ gamma →
        ∑ c ∈ Finset.range (2 ^ gamma),
          A ((q * 2 ^ gamma + b) * 2 ^ gamma + c) =
        ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) * |S b| := fun q b hb ↦ by
      have hterm_c : ∀ c ∈ Finset.range (2 ^ gamma),
          A ((q * 2 ^ gamma + b) * 2 ^ gamma + c) =
          if c = b then ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) * |S b| else 0 := fun c hc ↦ by
        have hc' := Finset.mem_range.1 hc
        dsimp only [A]
        have hmod1 : ((q * 2 ^ gamma + b) * 2 ^ gamma + c) % 2 ^ gamma = c := by
          rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hc']
        have hdiv1 : ((q * 2 ^ gamma + b) * 2 ^ gamma + c) / 2 ^ gamma = q * 2 ^ gamma + b := by
          rw [mul_comm (q * 2 ^ gamma + b) (2 ^ gamma),
            Nat.mul_add_div (Nat.two_pow_pos gamma), Nat.div_eq_of_lt hc', add_zero]
        have hmod2 : (q * 2 ^ gamma + b) % 2 ^ gamma = b := by
          rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hb]
        rw [hmod1, hdiv1, hmod2]
      rw [Finset.sum_congr rfl hterm_c,
        Finset.sum_ite_eq' (Finset.range (2 ^ gamma)) b,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.2 hb)))]
    have hsum_qb : ∑ q ∈ Finset.range (2 ^ (m - 2 * gamma)), ∑ b ∈ Finset.range (2 ^ gamma),
        ∑ c ∈ Finset.range (2 ^ gamma),
          A ((q * 2 ^ gamma + b) * 2 ^ gamma + c) =
        ∑ _q ∈ Finset.range (2 ^ (m - 2 * gamma)), ∑ b ∈ Finset.range (2 ^ gamma),
          ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) * |S b| :=
      Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun b hb ↦ hinner q b (Finset.mem_range.1 hb)
    rw [hsum_qb, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Finset.mul_sum, mul_assoc]
  rw [hsum_A]
  have hcs : (∑ b ∈ Finset.range (2 ^ gamma), |S b|) ≤ (2 : ℝ) ^ gamma * Real.sqrt (gamma : ℝ) := by
    have hsq := sq_sum_le_card_mul_sum_sq (Finset.range (2 ^ gamma)) (fun b ↦ |S b|)
    simp only [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, sq_abs] at hsq
    rw [sum_range_two_pow_signed_sq gamma] at hsq
    have hrhs_eq : (2 : ℝ) ^ gamma * ((gamma : ℝ) * (2 : ℝ) ^ gamma) =
        ((2 : ℝ) ^ gamma * Real.sqrt (gamma : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg gamma)]; ring
    rw [hrhs_eq] at hsq
    nlinarith [Finset.sum_nonneg (s := Finset.range (2 ^ gamma)) (fun b _ ↦ abs_nonneg (S b)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ gamma) (Real.sqrt_nonneg (gamma : ℝ))]
  have hgamma_pos : (0 : ℝ) < (gamma : ℝ) := Nat.cast_pos.2 hgamma
  have hsqrt_pos : 0 < Real.sqrt (gamma : ℝ) := Real.sqrt_pos.2 hgamma_pos
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_one hden_pos]
  calc (2 : ℝ) ^ (m - 2 * gamma) * ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) *
        ∑ b ∈ Finset.range (2 ^ gamma), |S b|
      ≤ (2 : ℝ) ^ (m - 2 * gamma) * ((2 : ℝ) ^ gamma / Real.sqrt (gamma : ℝ)) *
          ((2 : ℝ) ^ gamma * Real.sqrt (gamma : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (2 : ℝ) ^ (m - 2 * gamma) * ((2 : ℝ) ^ gamma * (2 : ℝ) ^ gamma) := by
        field_simp [hsqrt_pos.ne']
    _ = (2 : ℝ) ^ m := by
        rw [← pow_add, ← pow_add]; congr 1; omega

/-- **Proposition 2.1(iii)**: every Walsh frequency in
`Spec(P_{m, γ})` lies in `[2^{m - 2γ}, 2^m)` and is divisible by `2^{m - 2γ}`. -/
theorem walshSpec_blockPoly_subset {m gamma : ℕ} (hm : 2 * gamma < m) :
    walshSpec (blockPoly m gamma) ⊆
      {k : ℕ | 2 ^ (m - 2 * gamma) ≤ k ∧ k < 2 ^ m ∧ 2 ^ (m - 2 * gamma) ∣ k} := by
  intro k hk
  rw [mem_walshSpec] at hk
  have hbp : blockPoly m gamma = fun y ↦ (Real.sqrt (gamma : ℝ))⁻¹ *
      ∑ v ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
        walshFun (blockIndex m gamma v j) y := rfl
  rw [hbp, walshCoeff_const_mul,
    walshCoeff_finset_sum _ _ (fun _ _ ↦ (integrable_finsetSum _ fun _ _ ↦
      IntegrableOn.of_bound
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
        (measurable_walshFun _).aestronglyMeasurable
        1 (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact (abs_walshFun _ _).le)))] at hk
  have hex : ∃ v ∈ Finset.range (2 ^ gamma),
      walshCoeff (fun x ↦ ∑ j ∈ Finset.range gamma, walshFun (blockIndex m gamma v j) x) k ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero hall, mul_zero] at hk
    exact hk rfl
  obtain ⟨v, hv, hvk⟩ := hex
  have hvk' : walshCoeff (fun x ↦ ∑ j ∈ Finset.range gamma,
      (1 : ℝ) * walshFun (blockIndex m gamma v j) x) k ≠ 0 := by
    simpa only [one_mul] using hvk
  rw [walshCoeff_finset_sum_walshFun] at hvk'
  have hexj : ∃ j ∈ Finset.range gamma,
      (if blockIndex m gamma v j = k then (1 : ℝ) else 0) ≠ 0 := by
    by_contra! hall
    rw [Finset.sum_eq_zero hall] at hvk'
    exact hvk' rfl
  obtain ⟨j, hj, hjk⟩ := hexj
  by_cases heq : blockIndex m gamma v j = k
  · subst heq
    exact ⟨two_pow_le_blockIndex hm,
      blockIndex_lt_two_pow hm (Finset.mem_range.1 hv) (Finset.mem_range.1 hj),
      two_pow_dvd_blockIndex hm⟩
  · exact False.elim (hjk (ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h))))

private lemma max_abs_ge_half_abs_sub {A B : ℝ} :
    (1 / 2 : ℝ) * |A - B| ≤ max |A| |B| := by
  have h1 : |A - B| ≤ |A| + |B| := by
    simpa [sub_eq_add_neg] using abs_add_le A (-B)
  have h2 : |A| + |B| ≤ 2 * max |A| |B| := by
    linarith [le_max_left |A| |B|, le_max_right |A| |B|]
  linarith

private lemma sum_range_two_pow_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ']; omega

private lemma nat_lt_of_msb_diff :
    ∀ (m a b : ℕ), a < 2 ^ m → b < 2 ^ m →
      (∃ j < m, (a / 2 ^ j) % 2 < (b / 2 ^ j) % 2 ∧
        ∀ k, j < k → k < m → (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2) → a < b := by
  intro m
  induction m with
  | zero => intro _ _ _ _ ⟨j, hj, _⟩; omega
  | succ m ih =>
    intro a b ha hb ⟨j, hj, hlt_j, heq_hi⟩
    have ha_div : a / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]; simpa [pow_succ'] using ha
    have hb_div : b / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]; simpa [pow_succ'] using hb
    by_cases hjm : j = m
    · subst hjm
      rw [Nat.mod_eq_of_lt ha_div, Nat.mod_eq_of_lt hb_div] at hlt_j
      have ha_div0 : a / 2 ^ j = 0 := by
        have := Nat.zero_le (a / 2 ^ j)
        omega
      have ha_lt : a < 2 ^ j :=
        (Nat.div_eq_zero_iff.1 ha_div0).resolve_left (Nat.two_pow_pos j).ne'
      have hb_ge : 2 ^ j ≤ b := by
        have : 1 ≤ b / 2 ^ j := by omega
        have hmul := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).1 this
        linarith [one_mul (2 ^ j)]
      exact ha_lt.trans_le hb_ge
    · have htop_eq : a / 2 ^ m = b / 2 ^ m := by
        have h := heq_hi m (by omega) (Nat.lt_succ_self m)
        rwa [Nat.mod_eq_of_lt ha_div, Nat.mod_eq_of_lt hb_div] at h
      have hrec := ih (a % 2 ^ m) (b % 2 ^ m)
        (Nat.mod_lt _ (Nat.two_pow_pos m)) (Nat.mod_lt _ (Nat.two_pow_pos m))
        ⟨j, by omega, ?_, ?_⟩
      · have h1 := Nat.mod_add_div a (2 ^ m)
        have h2 := Nat.mod_add_div b (2 ^ m)
        rw [htop_eq] at h1
        linarith
      · rw [mod_two_pow_div_two_pow_mod_two j m a (by omega),
          mod_two_pow_div_two_pow_mod_two j m b (by omega)]
        exact hlt_j
      · intro k hjk hkm
        rw [mod_two_pow_div_two_pow_mod_two k m a hkm,
          mod_two_pow_div_two_pow_mod_two k m b hkm]
        exact heq_hi k hjk (hkm.trans (Nat.lt_succ_self m))

/-- **Proposition 2.1(iv)**: for every `x ∈ [0, 1)`, there exists an
integer `ℓ ∈ [2^{m - γ}, 2^m)` divisible by `2^{m - 2γ}` such that
`|S_ℓ(P_{m, γ}; x)| ≥ (1 / 4) √γ`. -/
theorem exists_partialSum_blockPoly_ge {m gamma : ℕ} (hgamma : 1 ≤ gamma) (hm : 2 * gamma < m)
    (x : ℝ) :
    ∃ l : ℕ, 2 ^ (m - gamma) ≤ l ∧ l < 2 ^ m ∧ 2 ^ (m - 2 * gamma) ∣ l ∧
      (1 / 4 : ℝ) * Real.sqrt (gamma : ℝ) ≤ |walshFunPartialSum (blockPoly m gamma) l x| := by
  let Jpos : Finset ℕ := (Finset.range gamma).filter
    (fun j ↦ rademacherFun (m - 2 * gamma + j + 1) x = 1)
  let Jneg : Finset ℕ := (Finset.range gamma).filter
    (fun j ↦ rademacherFun (m - 2 * gamma + j + 1) x = -1)
  have hpart : Jpos.card + Jneg.card = gamma := by
    have hdisj : Disjoint Jpos Jneg := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by linarith
    have hunion : Jpos ∪ Jneg = Finset.range gamma := by
      ext j
      simp only [Jpos, Jneg, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ ?_⟩
      rcases (abs_eq zero_le_one).1 (abs_rademacherFun (m - 2 * gamma + j + 1) x) with h1 | h2
      · exact Or.inl ⟨hj, h1⟩
      · exact Or.inr ⟨hj, h2⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hex_J : ∃ (J : Finset ℕ) (sigma : ℝ),
      J ⊆ Finset.range gamma ∧ gamma ≤ 2 * J.card ∧ (sigma = 1 ∨ sigma = -1) ∧
      ∀ j ∈ J, rademacherFun (m - 2 * gamma + j + 1) x = sigma := by
    rcases le_or_gt Jneg.card Jpos.card with hle | hlt
    · exact ⟨Jpos, 1, Finset.filter_subset _ _, by omega, Or.inl rfl,
        fun j hj ↦ (Finset.mem_filter.1 hj).2⟩
    · exact ⟨Jneg, -1, Finset.filter_subset _ _, by omega, Or.inr rfl,
        fun j hj ↦ (Finset.mem_filter.1 hj).2⟩
  obtain ⟨J, sigma, hJ_sub, hJ_card, hsigma, hJ_val⟩ := hex_J
  have hJ_ne : J.Nonempty := Finset.card_pos.1 (by omega)
  let v : ℕ := ∑ j ∈ J, 2 ^ j
  have hv_pos : 1 ≤ v := by
    obtain ⟨j₀, hj₀⟩ := hJ_ne
    calc 1 ≤ 2 ^ j₀ := Nat.one_le_two_pow
      _ ≤ v := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀
  have hv_lt : v < 2 ^ gamma := by
    have hsub_le : v ≤ ∑ j ∈ Finset.range gamma, 2 ^ j :=
      Finset.sum_le_sum_of_subset hJ_sub
    rw [sum_range_two_pow_eq] at hsub_le
    have h2pos : 1 ≤ 2 ^ gamma := Nat.one_le_two_pow
    omega
  have hv_bit : ∀ j < gamma, (v / 2 ^ j) % 2 = if j ∈ J then 1 else 0 := by
    intro j _
    have hsplit : ∑ i ∈ J, 2 ^ i =
        (∑ i ∈ J.filter (· = j), 2 ^ i) + (∑ i ∈ J.filter (· ≠ j), 2 ^ i) :=
      (Finset.sum_filter_add_sum_filter_not J (· = j) (fun i ↦ 2 ^ i)).symm
    have hrest_mod : ((∑ i ∈ J.filter (· ≠ j), 2 ^ i) / 2 ^ j) % 2 = 0 := by
      have hlow_sum : ∑ i ∈ J.filter (· < j), 2 ^ i < 2 ^ j := by
        calc ∑ i ∈ J.filter (· < j), 2 ^ i ≤ ∑ i ∈ Finset.range j, 2 ^ i :=
              Finset.sum_le_sum_of_subset (fun i hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
          _ = 2 ^ j - 1 := sum_range_two_pow_eq j
          _ < 2 ^ j := Nat.sub_lt (Nat.two_pow_pos j) zero_lt_one
      have hhigh_dvd : 2 ^ (j + 1) ∣ ∑ i ∈ J.filter (fun i ↦ ¬ i < j ∧ i ≠ j), 2 ^ i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hgt : j + 1 ≤ i := by
          have := (Finset.mem_filter.1 hi).2; omega
        exact Nat.pow_dvd_pow 2 hgt
      have hpart_neq : J.filter (· ≠ j) =
          J.filter (· < j) ∪ J.filter (fun i ↦ ¬ i < j ∧ i ≠ j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨hi, hne⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hlt : i < j
          · exact Or.inl ⟨hi, hlt⟩
          · exact Or.inr ⟨hi, hlt, hne⟩
        · rcases h with ⟨hi, hlt⟩ | ⟨hi, _, hne⟩
          · exact ⟨hi, Nat.ne_of_lt hlt⟩
          · exact ⟨hi, hne⟩
      have hdisj_neq : Disjoint (J.filter (· < j)) (J.filter (fun i ↦ ¬ i < j ∧ i ≠ j)) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2.1 h1
      rw [hpart_neq, Finset.sum_union hdisj_neq]
      obtain ⟨q, hq⟩ := hhigh_dvd
      have heq_mul : 2 ^ (j + 1) * q = (2 * q) * 2 ^ j := by rw [pow_succ']; ring
      rw [hq, heq_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt hlow_sum, zero_add]
      omega
    dsimp only [v]
    rw [hsplit]
    by_cases hjJ : j ∈ J
    · have hfilt : J.filter (· = j) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ ⟨h ▸ hjJ, h⟩⟩
      rw [hfilt, Finset.sum_singleton, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjJ)),
        Nat.add_div_left _ (Nat.two_pow_pos j)]
      omega
    · have hfilt : J.filter (· = j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hi, rfl⟩; exact hjJ hi
      rw [hfilt, Finset.sum_empty, zero_add, ite_eq_right_iff.mpr (fun h ↦ False.elim (hjJ h))]
      exact hrest_mod
  let l1 : ℕ := 2 ^ (m - gamma) * v
  let l2 : ℕ := 2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * v
  have hl1_ge : 2 ^ (m - gamma) ≤ l1 := Nat.le_mul_of_pos_right _ hv_pos
  have hl1_lt_l2 : l1 < l2 := by
    dsimp only [l1, l2]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) hv_pos)
  have hl2_lt : l2 < 2 ^ m := by
    dsimp only [l2]
    have hlow_lt : 2 ^ (m - 2 * gamma) * v < 2 ^ (m - gamma) := by
      calc 2 ^ (m - 2 * gamma) * v < 2 ^ (m - 2 * gamma) * 2 ^ gamma :=
            Nat.mul_lt_mul_of_pos_left hv_lt (Nat.two_pow_pos _)
        _ = 2 ^ (m - gamma) := by rw [← pow_add]; congr 1; omega
    calc 2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * v
        < 2 ^ (m - gamma) * v + 2 ^ (m - gamma) := Nat.add_lt_add_left hlow_lt _
      _ = 2 ^ (m - gamma) * (v + 1) := by ring
      _ ≤ 2 ^ (m - gamma) * 2 ^ gamma := Nat.mul_le_mul_left _ hv_lt
      _ = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hl1_dvd : 2 ^ (m - 2 * gamma) ∣ l1 := by
    dsimp only [l1]
    have hpow : 2 ^ (m - gamma) = 2 ^ (m - 2 * gamma) * 2 ^ gamma := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_assoc]; exact dvd_mul_right _ _
  have hl2_dvd : 2 ^ (m - 2 * gamma) ∣ l2 := dvd_add hl1_dvd (dvd_mul_right _ _)
  have hmem_Ico : ∀ u < 2 ^ gamma, ∀ j < gamma,
      (l1 ≤ blockIndex m gamma u j ∧ blockIndex m gamma u j < l2) ↔ (u = v ∧ j ∈ J) := by
    intro u hu j hj
    rw [blockIndex_def]
    dsimp only [l1, l2]
    rcases lt_trichotomy u v with huv | rfl | huv
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (huv.ne h.1)⟩
      have hup : 2 ^ (m - gamma) * u + 2 ^ (m - 2 * gamma) * (u ^^^ 2 ^ j) <
          2 ^ (m - gamma) * v := by
        calc 2 ^ (m - gamma) * u + 2 ^ (m - 2 * gamma) * (u ^^^ 2 ^ j)
            < 2 ^ (m - gamma) * u + 2 ^ (m - gamma) :=
              Nat.add_lt_add_left (two_pow_mul_xor_lt_two_pow_sub hm hu hj) _
          _ = 2 ^ (m - gamma) * (u + 1) := by ring
          _ ≤ 2 ^ (m - gamma) * v := Nat.mul_le_mul_left _ huv
      omega
    · simp only [true_and, Nat.add_lt_add_iff_left]
      have hpos_pow : 0 < 2 ^ (m - 2 * gamma) := Nat.two_pow_pos _
      rw [Nat.mul_lt_mul_left hpos_pow]
      have hxor_lt : (v ^^^ 2 ^ j < v) ↔ j ∈ J := by
        have hb := hv_bit j hj
        have hxor_lt_pow := xor_two_pow_lt_two_pow hv_lt hj
        have hhi : ∀ k, j < k → k < gamma →
            ((v ^^^ 2 ^ j) / 2 ^ k) % 2 = (v / 2 ^ k) % 2 := fun k hjk _ ↦ by
          rw [xor_two_pow_div_two_pow_mod_two,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_gt hjk h)), Nat.xor_zero]
        by_cases hjJ : j ∈ J
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjJ))] at hb
          simp only [hjJ, iff_true]
          refine nat_lt_of_msb_diff gamma (v ^^^ 2 ^ j) v hxor_lt_pow hv_lt ⟨j, hj, ?_, hhi⟩
          rw [xor_two_pow_div_two_pow_mod_two,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hb, Nat.xor_self]
          exact zero_lt_one
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjJ h))] at hb
          simp only [hjJ, iff_false, not_lt]
          refine (nat_lt_of_msb_diff gamma v (v ^^^ 2 ^ j) hv_lt hxor_lt_pow ⟨j, hj, ?_, ?_⟩).le
          · rw [xor_two_pow_div_two_pow_mod_two,
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hb, Nat.zero_xor]
            exact zero_lt_one
          · intro k hjk hkg; exact (hhi k hjk hkg).symm
      exact ⟨fun h ↦ hxor_lt.1 h.2, fun hjJ ↦ ⟨Nat.le_add_right _ _, hxor_lt.2 hjJ⟩⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (huv.ne' h.1)⟩
      have hlo : 2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * v <
          2 ^ (m - gamma) * u := by
        have hlow_lt : 2 ^ (m - 2 * gamma) * v < 2 ^ (m - gamma) := by
          calc 2 ^ (m - 2 * gamma) * v < 2 ^ (m - 2 * gamma) * 2 ^ gamma :=
                Nat.mul_lt_mul_of_pos_left hv_lt (Nat.two_pow_pos _)
            _ = 2 ^ (m - gamma) := by rw [← pow_add]; congr 1; omega
        calc 2 ^ (m - gamma) * v + 2 ^ (m - 2 * gamma) * v
            < 2 ^ (m - gamma) * (v + 1) := by
              have hmul_succ : 2 ^ (m - gamma) * (v + 1) =
                  2 ^ (m - gamma) * v + 2 ^ (m - gamma) := by ring
              linarith
          _ ≤ 2 ^ (m - gamma) * u := Nat.mul_le_mul_left _ huv
      omega
  have hps : ∀ n : ℕ, walshFunPartialSum (blockPoly m gamma) n x =
      (Real.sqrt (gamma : ℝ))⁻¹ *
        ∑ u ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
          if blockIndex m gamma u j < n then walshFun (blockIndex m gamma u j) x else 0 := by
    intro n
    have hbp : blockPoly m gamma = fun y ↦ (Real.sqrt (gamma : ℝ))⁻¹ *
        ∑ u ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
          walshFun (blockIndex m gamma u j) y := rfl
    rw [hbp, walshFunPartialSum_const_mul]
    congr 1
    let P : Finset (ℕ × ℕ) := Finset.range (2 ^ gamma) ×ˢ Finset.range gamma
    have hsum1 : (fun y ↦ ∑ u ∈ Finset.range (2 ^ gamma), ∑ j ∈ Finset.range gamma,
        walshFun (blockIndex m gamma u j) y) =
        fun y ↦ ∑ p ∈ P, (1 : ℝ) * walshFun (blockIndex m gamma p.1 p.2) y := by
      ext y; simp [P, Finset.sum_product]
    rw [hsum1, walshFunPartialSum_finset_sum_walshFun]
    simp [P, Finset.sum_product]
  have hdiff : walshFunPartialSum (blockPoly m gamma) l2 x -
      walshFunPartialSum (blockPoly m gamma) l1 x =
      (Real.sqrt (gamma : ℝ))⁻¹ *
        ∑ j ∈ J, walshFun (blockIndex m gamma v j) x := by
    rw [hps l2, hps l1, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hu_term : ∀ u ∈ Finset.range (2 ^ gamma),
        ((∑ j ∈ Finset.range gamma,
            if blockIndex m gamma u j < l2 then walshFun (blockIndex m gamma u j) x else 0) -
          (∑ j ∈ Finset.range gamma,
            if blockIndex m gamma u j < l1 then walshFun (blockIndex m gamma u j) x else 0)) =
        if u = v then ∑ j ∈ J, walshFun (blockIndex m gamma v j) x else 0 := fun u hu ↦ by
      rw [← Finset.sum_sub_distrib]
      have hj_term : ∀ j ∈ Finset.range gamma,
          ((if blockIndex m gamma u j < l2 then walshFun (blockIndex m gamma u j) x else 0) -
            (if blockIndex m gamma u j < l1 then walshFun (blockIndex m gamma u j) x else 0)) =
          if u = v ∧ j ∈ J then walshFun (blockIndex m gamma v j) x else 0 := fun j hj ↦ by
        have hiff := hmem_Ico u (Finset.mem_range.1 hu) j (Finset.mem_range.1 hj)
        by_cases h1 : blockIndex m gamma u j < l1
        · have h2 : blockIndex m gamma u j < l2 := h1.trans hl1_lt_l2
          have hnot : ¬ (u = v ∧ j ∈ J) := fun h ↦ (not_le.2 h1) (hiff.2 h).1
          simp [h1, h2, hnot]
        · by_cases h2 : blockIndex m gamma u j < l2
          · have hyes : u = v ∧ j ∈ J := hiff.1 ⟨not_lt.1 h1, h2⟩
            rcases hyes with ⟨rfl, hjJ⟩
            simp [h1, h2, hjJ]
          · have hnot : ¬ (u = v ∧ j ∈ J) := fun h ↦ h2 (hiff.2 h).2
            simp [h1, h2, hnot]
      rw [Finset.sum_congr rfl hj_term]
      by_cases huv : u = v
      · subst huv
        simp only [true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hJ_sub]
      · simp [huv]
    rw [Finset.sum_congr rfl hu_term,
      Finset.sum_ite_eq' (Finset.range (2 ^ gamma)) v
        (fun _ ↦ ∑ j ∈ J, walshFun (blockIndex m gamma v j) x),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_range.2 hv_lt)))]
  let c : ℝ := ∏ k ∈ Finset.range gamma,
    (rademacherFun (m - gamma + k + 1) x * rademacherFun (m - 2 * gamma + k + 1) x) ^
      ((v / 2 ^ k) % 2)
  have hc_abs : |c| = 1 := by
    dsimp only [c]
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [abs_pow, abs_mul, abs_rademacherFun, abs_rademacherFun, mul_one, one_pow]
  have hdiff_val : walshFunPartialSum (blockPoly m gamma) l2 x -
      walshFunPartialSum (blockPoly m gamma) l1 x =
      (Real.sqrt (gamma : ℝ))⁻¹ * c * sigma * (J.card : ℝ) := by
    rw [hdiff]
    have hsum_J : ∑ j ∈ J, walshFun (blockIndex m gamma v j) x = c * sigma * (J.card : ℝ) := by
      have hterm : ∀ j ∈ J, walshFun (blockIndex m gamma v j) x = sigma * c := fun j hj ↦ by
        rw [walshFun_blockIndex hm hv_lt (Finset.mem_range.1 (hJ_sub hj)) x, hJ_val j hj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_J]; ring
  have hdiff_abs : (1 / 2 : ℝ) * Real.sqrt (gamma : ℝ) ≤
      |walshFunPartialSum (blockPoly m gamma) l2 x -
        walshFunPartialSum (blockPoly m gamma) l1 x| := by
    have hsigma_abs : |sigma| = 1 := by rcases hsigma with rfl | rfl <;> norm_num
    rw [hdiff_val, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hc_abs, hsigma_abs,
      abs_of_nonneg (Nat.cast_nonneg J.card), mul_one, mul_one]
    have hgamma_pos : (0 : ℝ) < (gamma : ℝ) := Nat.cast_pos.2 hgamma
    have hsqrt_pos : 0 < Real.sqrt (gamma : ℝ) := Real.sqrt_pos.2 hgamma_pos
    have hcard_ge : (gamma : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hJ_card
    calc (1 / 2 : ℝ) * Real.sqrt (gamma : ℝ)
        = (Real.sqrt (gamma : ℝ))⁻¹ * ((gamma : ℝ) / 2) := by
          field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hgamma_pos.le]
      _ ≤ (Real.sqrt (gamma : ℝ))⁻¹ * (J.card : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hsqrt_pos.le)
  have hmax := max_abs_ge_half_abs_sub
    (A := walshFunPartialSum (blockPoly m gamma) l2 x)
    (B := walshFunPartialSum (blockPoly m gamma) l1 x)
  rcases le_max_iff.1 (by linarith : (1 / 4 : ℝ) * Real.sqrt (gamma : ℝ) ≤
      max |walshFunPartialSum (blockPoly m gamma) l2 x|
        |walshFunPartialSum (blockPoly m gamma) l1 x|) with h2 | h1
  · exact ⟨l2, hl1_ge.trans hl1_lt_l2.le, hl2_lt, hl2_dvd, h2⟩
  · exact ⟨l1, hl1_ge, hl1_lt_l2.trans hl2_lt, hl1_dvd, h1⟩

/-- **Corollary 2.2**: if `2 * γ < m` and `λ_l < 2^{m - 2γ}`,
then `V_l^{(λ)}(P_{m, γ}; x) = S_l(P_{m, γ}; x)` at every point `x`. -/
theorem walshVPMean_blockPoly_eq_partialSum {lam : ℕ → ℕ} {m gamma l : ℕ}
    (hm : 2 * gamma < m) (hlam_le : lam l ≤ l) (hlam_lt : lam l < 2 ^ (m - 2 * gamma))
    (hl_dvd : 2 ^ (m - 2 * gamma) ∣ l) (x : ℝ) :
    walshVPMean lam (blockPoly m gamma) l x = walshFunPartialSum (blockPoly m gamma) l x := by
  refine walshVPMean_eq_walshPartialSum_of_walshSpec_disjoint_Ico
    hlam_le (fun k hk1 hk2 hspec ↦ ?_) x
  have hkdvd : 2 ^ (m - 2 * gamma) ∣ k := (walshSpec_blockPoly_subset hm hspec).2.2
  obtain ⟨q, rfl⟩ := hl_dvd
  obtain ⟨r, rfl⟩ := hkdvd
  have hpos : 0 < 2 ^ (m - 2 * gamma) := Nat.two_pow_pos _
  have hrq : r < q := (Nat.mul_lt_mul_left hpos).1 hk2
  have hdiff_ge : 2 ^ (m - 2 * gamma) ≤ 2 ^ (m - 2 * gamma) * q - 2 ^ (m - 2 * gamma) * r := by
    calc 2 ^ (m - 2 * gamma) = 2 ^ (m - 2 * gamma) * 1 := by ring
      _ ≤ 2 ^ (m - 2 * gamma) * (q - r) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (m - 2 * gamma) * q - 2 ^ (m - 2 * gamma) * r := Nat.mul_sub _ _ _
  omega

/-- **Corollary 2.2** (`\label{cor:VP-equals-partial}`, lower bound): if `1 ≤ γ`, `2 * γ < m`,
`2^{m - 2γ} ∣ l`, `lam l ≤ l`, `lam l < 2^{m - 2γ}`, and
`(1 / 4) √γ ≤ |S_l(P_{m, γ}; x)|`, then `(1 / 4) √γ ≤ |V_l^{(λ)}(P_{m, γ}; x)|`. -/
theorem abs_walshVPMean_blockPoly_ge {lam : ℕ → ℕ} {m gamma l : ℕ}
    (hm : 2 * gamma < m) (hlam_le : lam l ≤ l) (hlam_lt : lam l < 2 ^ (m - 2 * gamma))
    (hl_dvd : 2 ^ (m - 2 * gamma) ∣ l) {x : ℝ}
    (hS : (1 / 4 : ℝ) * Real.sqrt (gamma : ℝ) ≤ |walshFunPartialSum (blockPoly m gamma) l x|) :
    (1 / 4 : ℝ) * Real.sqrt (gamma : ℝ) ≤ |walshVPMean lam (blockPoly m gamma) l x| := by
  rwa [walshVPMean_blockPoly_eq_partialSum hm hlam_le hlam_lt hl_dvd x]

end BlockPolynomial

end Papers.arxiv_2605_05135

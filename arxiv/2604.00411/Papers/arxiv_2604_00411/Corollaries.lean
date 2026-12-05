module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00411.BinaryScheme
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Instantiations and Asymptotic Communication Complexity (Corollaries 1–4)

This module formalizes Table 2 and Corollaries 1–4 of Ke, Zhang, Wang,
and Wang (`arXiv:2604.00411v1`), instantiating `ringEDPIR` with the state-of-the-art itDPF
schemes of Boyle, Gilboa, Ishai, and Kolobov (2022, Theorems 5 & 9) and Li, Ke, and Zhang
(2025, Theorems 6, 7, 8, & 11) and establishing the resulting asymptotic communication
complexity bounds via `Asymptotics.IsBigO`.

## Main declarations

- `Papers.arxiv_2604_00411.c₁`, `c₁_of_five_le`
- `Papers.arxiv_2604_00411.c₂`, `c₂_of_three_le`
- `Papers.arxiv_2604_00411.subpolyExp`
- `Papers.arxiv_2604_00411.corollary1_boyle2022`
- `Papers.arxiv_2604_00411.corollary1_li2025`
- `Papers.arxiv_2604_00411.corollary2`
- `Papers.arxiv_2604_00411.corollary3`
- `Papers.arxiv_2604_00411.corollary4`
-/

namespace Papers.arxiv_2604_00411

@[expose] public section

/-! ### Exponent Constants and Subpolynomial Factor `s(n)` -/

/-- Prime-dependent exponent constant `c₁(p)` from Corollary 1 and Table 2:
`c₁(2) = 6`, `c₁(3) = 10`, and `c₁(p) = 2p` for `p ≥ 5`. -/
def c₁ (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 10 else 2 * p

/-- Prime-dependent exponent constant `c₂(p)` from Corollary 2 and Table 2:
`c₂(2) = 6` and `c₂(p) = 2p` for `p ≥ 3`. -/
def c₂ (p : ℕ) : ℕ :=
  if p = 2 then 6 else 2 * p

/-- Subpolynomial growth factor `s(n) = √(log n · log log n)` from Table 2. -/
noncomputable def subpolyExp (n : ℕ) : ℝ :=
  Real.sqrt (Real.log n * Real.log (Real.log n))

@[simp]
theorem c₁_two : c₁ 2 = 6 := rfl

@[simp]
theorem c₁_three : c₁ 3 = 10 := rfl

theorem c₁_of_five_le {p : ℕ} (hp : 5 ≤ p) : c₁ p = 2 * p := by
  simp [c₁, show p ≠ 2 by omega, show p ≠ 3 by omega]

@[simp]
theorem c₂_two : c₂ 2 = 6 := rfl

theorem c₂_of_three_le {p : ℕ} (hp : 3 ≤ p) : c₂ p = 2 * p := by
  simp [c₂, show p ≠ 2 by omega]

/-! ### Asymptotic Lower Bounds on Growth Functions -/

/-- For `n ≥ 16`, `1 < Real.log n` and hence `0 ≤ subpolyExp n`. -/
private lemma subpolyExp_nonneg_of_le {n : ℕ} (hn : 16 ≤ n) : 0 ≤ subpolyExp n := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) := by
    have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hlog_gt1 : 1 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  exact Real.sqrt_nonneg _

/-- Eventually as `n → ∞`, `1 ≤ 2 ^ (c * subpolyExp n)` for every `c : ℕ`. -/
private lemma eventually_one_le_two_rpow_subpolyExp (c : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * subpolyExp n) := by
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hexp_nonneg : 0 ≤ (c : ℝ) * subpolyExp n :=
    mul_nonneg (Nat.cast_nonneg c) (subpolyExp_nonneg_of_le hn)
  exact Real.one_le_rpow (by norm_num) hexp_nonneg

/-- Any constant `B : ℝ` is `O(A * f n)` when `0 < A` and eventually `1 ≤ f n`. -/
private lemma isBigO_const_of_eventually_one_le {f : ℕ → ℝ} {A : ℝ} (B : ℝ) (hA : 0 < A)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ f n) :
    (fun _ : ℕ ↦ B) =O[Filter.atTop] (fun n : ℕ ↦ A * f n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|B| / A, ?_⟩
  filter_upwards [hf] with n hn
  have hf_nonneg : 0 ≤ f n := le_trans zero_le_one hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (le_of_lt hA) hf_nonneg)]
  calc |B| = (|B| / A) * (A * 1) := by field_simp [ne_of_gt hA]
    _ ≤ (|B| / A) * (A * f n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (le_of_lt hA)) (by positivity)

/-- Any constant `B : ℝ` is `O(A * f n + C)` when `0 < A`, `0 ≤ C`, and eventually `1 ≤ f n`. -/
private lemma isBigO_const_add_of_eventually_one_le {f : ℕ → ℝ} {A C : ℝ} (B : ℝ) (hA : 0 < A)
    (hC : 0 ≤ C) (hf : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ f n) :
    (fun _ : ℕ ↦ B) =O[Filter.atTop] (fun n : ℕ ↦ A * f n + C) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|B| / A, ?_⟩
  filter_upwards [hf] with n hn
  have hf_nonneg : 0 ≤ f n := le_trans zero_le_one hn
  have hrhs_nonneg : 0 ≤ A * f n + C := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  calc |B| = (|B| / A) * (A * 1) := by field_simp [ne_of_gt hA]
    _ ≤ (|B| / A) * (A * f n + C) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hn (le_of_lt hA)]

/-- Combining linear key-size `IsBigO` and constant answer overhead into total communication
complexity `IsBigO` for `ringEDPIR`. -/
private lemma ringEDPIR_commComplexity_isBigO_of_keyBitLen {ℓ p τ lam : ℕ} [Fact p.Prime]
    {Key : ℕ → Type*} (dpf : ∀ n : ℕ, ItDPFScheme ℓ n (ZMod (p ^ τ)) (Key n))
    {g : ℕ → ℝ}
    (hkey : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ)) =O[Filter.atTop] g)
    (hans : (fun _ : ℕ ↦ (Nat.clog 2 (p ^ τ) : ℝ)) =O[Filter.atTop] g) :
    (fun n : ℕ ↦ ((ringEDPIR (dpf n)).commComplexity lam : ℝ)) =O[Filter.atTop] g := by
  have hsum : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ) + (Nat.clog 2 (p ^ τ) : ℝ))
      =O[Filter.atTop] g := hkey.add hans
  have hmul : (fun n : ℕ ↦ (ℓ : ℝ) * (((dpf n).keyBitLen lam : ℝ) + (Nat.clog 2 (p ^ τ) : ℝ)))
      =O[Filter.atTop] g := hsum.const_mul_left (ℓ : ℝ)
  refine hmul.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [ringEDPIR_commComplexity (dpf n) hn lam]
  push_cast
  ring

/-! ### Corollaries 1–4 -/

/-- **Corollary 1, Part 1 (`\label{coro:1}`, Boyle–Gilboa–Ishai–Kolobov 2022, Theorem 9)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a `3`-server statistically `1`-private itDPF
of key size `O(λ log p · 2^{c₁(p) s(n)})` yields a `3`-server correct, statistically `1`-private,
`(1, (p - 1)⁻¹ + δ(λ))`-verifiable itED-PIR scheme with total communication complexity
`O(λ log p · 2^{c₁(p) s(n)})`. -/
theorem corollary1_boyle2022 {p lam : ℕ} [Fact p.Prime] (hlam : 1 ≤ lam)
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)]
    (dpf : ∀ n : ℕ, ItDPFScheme 3 n (ZMod (p ^ 1)) (Key n))
    {δ : ℕ → ℝ} (hδ : IsNegligible δ)
    (hcorr : ∀ n : ℕ, (dpf n).IsCorrect)
    (hpriv : ∀ n : ℕ, (dpf n).IsStatisticallyPrivateWith 1 δ)
    (hkey : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (lam : ℝ) * Real.log p * (2 : ℝ) ^ ((c₁ p : ℝ) * subpolyExp n))) :
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsCorrect) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsStatisticallyPrivate 1) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsStatisticallyVerifiable 1
      (fun l ↦ ((p - 1 : ℕ) : ℝ)⁻¹ + δ l)) ∧
    ((fun n : ℕ ↦ ((ringEDPIR (dpf n)).commComplexity lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (lam : ℝ) * Real.log p * (2 : ℝ) ^ ((c₁ p : ℝ) * subpolyExp n))) := by
  have hp : p.Prime := Fact.out
  have hA : 0 < (lam : ℝ) * Real.log p := by
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact mul_pos hlam_pos hlog_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr n)
  · intro n
    exact ringEDPIR_isStatisticallyPrivate ⟨δ, hδ, hpriv n⟩
  · intro n
    have hver := ringEDPIR_isVerifiable_of_statisticallyPrivateWith (le_refl 1) (hcorr n) (hpriv n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · exact ringEDPIR_commComplexity_isBigO_of_keyBitLen dpf hkey
      (isBigO_const_of_eventually_one_le _ hA (eventually_one_le_two_rpow_subpolyExp (c₁ p)))

/-- **Corollary 1, Part 2 (`\label{coro:1}`, Li–Ke–Zhang 2025, Theorem 11)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a `4`-server statistically `1`-private itDPF
of key size `O(λ · 2^{10 s(n)} + λ log p)` yields a `4`-server correct, statistically `1`-private,
`(1, (p - 1)⁻¹ + δ(λ))`-verifiable itED-PIR scheme with total communication complexity
`O(λ · 2^{10 s(n)} + λ log p)`. -/
theorem corollary1_li2025 {p lam : ℕ} [Fact p.Prime] (hlam : 1 ≤ lam)
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)]
    (dpf : ∀ n : ℕ, ItDPFScheme 4 n (ZMod (p ^ 1)) (Key n))
    {δ : ℕ → ℝ} (hδ : IsNegligible δ)
    (hcorr : ∀ n : ℕ, (dpf n).IsCorrect)
    (hpriv : ∀ n : ℕ, (dpf n).IsStatisticallyPrivateWith 1 δ)
    (hkey : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (lam : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + (lam : ℝ) * Real.log p)) :
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsCorrect) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsStatisticallyPrivate 1) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsStatisticallyVerifiable 1
      (fun l ↦ ((p - 1 : ℕ) : ℝ)⁻¹ + δ l)) ∧
    ((fun n : ℕ ↦ ((ringEDPIR (dpf n)).commComplexity lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (lam : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + (lam : ℝ) * Real.log p)) := by
  have hp : p.Prime := Fact.out
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hlog_nonneg : 0 ≤ (lam : ℝ) * Real.log (p : ℝ) :=
    mul_nonneg (le_of_lt hlam_pos) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr n)
  · intro n
    exact ringEDPIR_isStatisticallyPrivate ⟨δ, hδ, hpriv n⟩
  · intro n
    have hver := ringEDPIR_isVerifiable_of_statisticallyPrivateWith (le_refl 1) (hcorr n) (hpriv n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hans : (fun _ : ℕ ↦ (Nat.clog 2 (p ^ 1) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (lam : ℝ) * (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + (lam : ℝ) * Real.log p) := by
      have hev := eventually_one_le_two_rpow_subpolyExp 10
      simpa only [Nat.cast_ofNat] using
        isBigO_const_add_of_eventually_one_le (Nat.clog 2 (p ^ 1) : ℝ) hlam_pos hlog_nonneg hev
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen dpf hkey hans

/-- **Corollary 2 (`\label{coro:2}`, Boyle–Gilboa–Ishai–Kolobov 2022 Thm 5 & Li–Ke–Zhang 2025
Thm 6)**: Instantiating `ringEDPIR` over the prime-power residue ring `ZMod (p ^ τ)` (`τ ≥ 1`)
with a `4`-server perfectly `1`-private itDPF of key size `O(τ log p · 2^{c₂(p) s(n)})` yields
a `4`-server correct, perfectly `1`-private, `(1, (p ^ τ - p ^ (τ - 1))⁻¹)`-verifiable
itED-PIR scheme with total communication complexity `O(τ log p · 2^{c₂(p) s(n)})`. -/
theorem corollary2 {p τ lam : ℕ} [Fact p.Prime] (hτ : 1 ≤ τ)
    {Key : ℕ → Type*} (dpf : ∀ n : ℕ, ItDPFScheme 4 n (ZMod (p ^ τ)) (Key n))
    (hcorr : ∀ n : ℕ, (dpf n).IsCorrect)
    (hpriv : ∀ n : ℕ, (dpf n).IsPerfectPrivate 1)
    (hkey : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (τ : ℝ) * Real.log p * (2 : ℝ) ^ ((c₂ p : ℝ) * subpolyExp n))) :
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsCorrect) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsPerfectPrivate 1) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsVerifiable 1 (((p ^ τ - p ^ (τ - 1) : ℕ) : ℝ)⁻¹)) ∧
    ((fun n : ℕ ↦ ((ringEDPIR (dpf n)).commComplexity lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (τ : ℝ) * Real.log p * (2 : ℝ) ^ ((c₂ p : ℝ) * subpolyExp n))) := by
  have hp : p.Prime := Fact.out
  have hA : 0 < (τ : ℝ) * Real.log p := by
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact mul_pos hτ_pos hlog_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ringEDPIR_isCorrect hτ (hcorr n)
  · intro n
    exact ringEDPIR_isPerfectPrivate (hpriv n)
  · intro n
    exact ringEDPIR_isVerifiable_of_perfectPrivate hτ (hcorr n) (hpriv n)
  · exact ringEDPIR_commComplexity_isBigO_of_keyBitLen dpf hkey
      (isBigO_const_of_eventually_one_le _ hA (eventually_one_le_two_rpow_subpolyExp (c₂ p)))

/-- **Corollary 3 (`\label{coro:3}`, Li–Ke–Zhang 2025, Theorem 8)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with an `8`-server perfectly `1`-private itDPF of
key size `O(2^{10 s(n)} + log p)` yields an `8`-server correct, perfectly `1`-private,
`(1, (p - 1)⁻¹)`-verifiable itED-PIR scheme with total communication complexity
`O(2^{10 s(n)} + log p)`. -/
theorem corollary3 {p lam : ℕ} [Fact p.Prime]
    {Key : ℕ → Type*} (dpf : ∀ n : ℕ, ItDPFScheme 8 n (ZMod (p ^ 1)) (Key n))
    (hcorr : ∀ n : ℕ, (dpf n).IsCorrect)
    (hpriv : ∀ n : ℕ, (dpf n).IsPerfectPrivate 1)
    (hkey : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + Real.log p)) :
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsCorrect) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsPerfectPrivate 1) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsVerifiable 1 (((p - 1 : ℕ) : ℝ)⁻¹)) ∧
    ((fun n : ℕ ↦ ((ringEDPIR (dpf n)).commComplexity lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + Real.log p)) := by
  have hp : p.Prime := Fact.out
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr n)
  · intro n
    exact ringEDPIR_isPerfectPrivate (hpriv n)
  · intro n
    have hver := ringEDPIR_isVerifiable_of_perfectPrivate (le_refl 1) (hcorr n) (hpriv n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hans : (fun _ : ℕ ↦ (Nat.clog 2 (p ^ 1) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (2 : ℝ) ^ ((10 : ℝ) * subpolyExp n) + Real.log p) := by
      have h0 := isBigO_const_add_of_eventually_one_le (Nat.clog 2 (p ^ 1) : ℝ) zero_lt_one
        hlog_nonneg (eventually_one_le_two_rpow_subpolyExp 10)
      simpa only [one_mul, Nat.cast_ofNat] using h0
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen dpf hkey hans

/-- **Corollary 4 (`\label{coro:4}`, Li–Ke–Zhang 2025, Theorem 7)**:
Instantiating `ringEDPIR` over `ZMod (p ^ 1)` with a `d(t + 1)`-server perfectly `t`-private
itDPF of key size `O(log p · n^{1 / ⌊(2d + 1) / t⌋})` (for `1 ≤ d`, `1 ≤ t`, and `t ≤ 2d + 1` so
`1 ≤ ⌊(2d + 1) / t⌋`) yields a `d(t + 1)`-server correct, perfectly `t`-private,
`(t, (p - 1)⁻¹)`-verifiable itED-PIR scheme with total communication complexity
`O(log p · n^{1 / ⌊(2d + 1) / t⌋})`. -/
theorem corollary4 {p d t lam : ℕ} [Fact p.Prime] (_hd : 1 ≤ d) (_ht : 1 ≤ t)
    (_hdt : t ≤ 2 * d + 1)
    {Key : ℕ → Type*} (dpf : ∀ n : ℕ, ItDPFScheme (d * (t + 1)) n (ZMod (p ^ 1)) (Key n))
    (hcorr : ∀ n : ℕ, (dpf n).IsCorrect)
    (hpriv : ∀ n : ℕ, (dpf n).IsPerfectPrivate t)
    (hkey : (fun n : ℕ ↦ ((dpf n).keyBitLen lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log p * (n : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)))) :
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsCorrect) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsPerfectPrivate t) ∧
    (∀ n : ℕ, (ringEDPIR (dpf n)).IsVerifiable t (((p - 1 : ℕ) : ℝ)⁻¹)) ∧
    ((fun n : ℕ ↦ ((ringEDPIR (dpf n)).commComplexity lam : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log p * (n : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)))) := by
  have hp : p.Prime := Fact.out
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ringEDPIR_isCorrect (le_refl 1) (hcorr n)
  · intro n
    exact ringEDPIR_isPerfectPrivate (hpriv n)
  · intro n
    have hver := ringEDPIR_isVerifiable_of_perfectPrivate (le_refl 1) (hcorr n) (hpriv n)
    simpa only [pow_one, Nat.sub_self, pow_zero] using hver
  · have hev : ∀ᶠ n : ℕ in Filter.atTop,
        (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (((2 * d + 1) / t : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    exact ringEDPIR_commComplexity_isBigO_of_keyBitLen dpf hkey
      (isBigO_const_of_eventually_one_le _ hlog_pos hev)

end

end Papers.arxiv_2604_00411

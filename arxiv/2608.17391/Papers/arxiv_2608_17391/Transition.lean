module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abd AlRahman R. AlMomani,
"Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale
Structure", arXiv:2608.17391 (v1), https://arxiv.org/abs/2608.17391.
Original paper copyright (c) 2026 Abd AlRahman R. AlMomani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_17391.CriticalRatio
public import Papers.arxiv_2608_17391.NestedEntropy

/-!
# Entropy-Effective Transition Criterion, Ordered Admissibility, and Horizon Separation

Reduction of the one-step nested Shannon entropy increment of a nonnegative measure prefix to its
entropy-effective state `(entropyEffectiveSize μ n, entropyEffectiveScale μ n)` and the critical
ratio `criticalRatio`, linking arithmetic and entropy-effective normalization via the entropy
deficit, characterizing ordered admissibility of the formal critical incoming value, and
translating the transition criterion to accumulated logarithmic growth-rate contrast over a finite
observation horizon.

## Main declarations

- **Prefix-level transition criterion and state reduction**:
  `InformationTheory.prefixSum_pos_of_one_lt_entropyEffectiveSize`,
  `InformationTheory.nestedEntropy_appendPrefix_sub_eq`,
  `InformationTheory.nestedEntropy_appendPrefix_gt_iff`,
  `InformationTheory.nestedEntropy_appendPrefix_eq_iff`,
  `InformationTheory.nestedEntropy_appendPrefix_lt_iff`,
  `InformationTheory.nestedEntropy_transition_trichotomy`,
  `InformationTheory.nestedEntropy_appendPrefix_increment_eq_of_effectiveSize_eq`,
  `InformationTheory.nestedEntropy_succ_gt_iff`,
  `InformationTheory.nestedEntropy_succ_eq_iff`,
  `InformationTheory.nestedEntropy_succ_lt_iff`.
- **Arithmetic versus entropy-effective normalization**:
  `InformationTheory.formalCriticalValue`, `InformationTheory.formalCriticalValue_pos`,
  `InformationTheory.formalCriticalValue_smul_pos`,
  `InformationTheory.formalCriticalValue_div_prefixArithmeticMean`.
- **Ordered admissibility and homogeneous / heterogeneous prefix regimes**:
  `InformationTheory.ordered_admissibility_of_le`,
  `InformationTheory.ordered_inadmissibility_of_lt`,
  `InformationTheory.ordered_admissibility_dichotomy`,
  `InformationTheory.sortedMeasure_lt_formalCriticalValue_of_uniform`,
  `InformationTheory.exists_heterogeneous_prefix_formalCriticalValue_lt`.
- **Finite-horizon logarithmic growth-rate separation**:
  `InformationTheory.lyapunovExponent`, `InformationTheory.effectivePrefixExponent`,
  `InformationTheory.effectiveExponentContrast`,
  `InformationTheory.effectivePrefixExponent_eq_sum_weight`,
  `InformationTheory.nestedEntropy_appendPrefix_lt_iff_exponent_contrast`,
  `InformationTheory.nestedEntropy_appendPrefix_eq_iff_exponent_contrast`,
  `InformationTheory.nestedEntropy_appendPrefix_gt_iff_exponent_contrast`,
  `InformationTheory.one_lt_log_criticalRatio`,
  `InformationTheory.tendsto_log_criticalRatio_atTop`.

## Source correspondence

In `main.tex` (`arXiv:2608.17391v1`):
- , , :
  `prefixSum_pos_of_one_lt_entropyEffectiveSize`, `nestedEntropy_appendPrefix_sub_eq`,
  `nestedEntropy_appendPrefix_gt_iff`, `nestedEntropy_appendPrefix_eq_iff`,
  `nestedEntropy_appendPrefix_lt_iff`, `nestedEntropy_transition_trichotomy`,
  `nestedEntropy_appendPrefix_increment_eq_of_effectiveSize_eq`, `nestedEntropy_succ_gt_iff`,
  `nestedEntropy_succ_eq_iff`, `nestedEntropy_succ_lt_iff`.
- , : `formalCriticalValue`,
  `formalCriticalValue_def`, `formalCriticalValue_pos`, `formalCriticalValue_smul_pos`,
  `formalCriticalValue_div_prefixArithmeticMean`.
- , : `ordered_admissibility_of_le`,
  `ordered_inadmissibility_of_lt`, `ordered_admissibility_dichotomy`,
  `sortedMeasure_lt_formalCriticalValue_of_uniform`,
  `exists_heterogeneous_prefix_formalCriticalValue_lt`.
- , : `lyapunovExponent`,
  `lyapunovExponent_def`, `effectivePrefixExponent`, `effectivePrefixExponent_def`,
  `effectiveExponentContrast`, `effectiveExponentContrast_def`,
  `effectivePrefixExponent_eq_sum_weight`,
  `nestedEntropy_appendPrefix_lt_iff_exponent_contrast`,
  `nestedEntropy_appendPrefix_eq_iff_exponent_contrast`,
  `nestedEntropy_appendPrefix_gt_iff_exponent_contrast`,
  `one_lt_log_criticalRatio`, `tendsto_log_criticalRatio_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter

namespace InformationTheory

/-! ### Prefix-level transition criterion and state reduction -/

/-- Whenever a nonnegative measure prefix has entropy-effective size strictly exceeding `1`, its
cumulative prefix sum is strictly positive. -/
theorem prefixSum_pos_of_one_lt_entropyEffectiveSize {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hx : 1 < entropyEffectiveSize μ n) :
    0 < prefixSum μ n := by
  rcases (prefixSum_nonneg hμ n).eq_or_lt with hS0 | hSpos
  · exfalso
    rw [entropyEffectiveSize_def, nestedEntropy_of_prefixSum_eq_zero hS0.symm, Real.rpow_zero]
      at hx
    exact lt_irrefl 1 hx
  · exact hSpos

/-- Admitting a positive incoming value `c = ρ * entropyEffectiveScale μ n` (`0 < ρ`) into a
positive-sum prefix changes the nested Shannon entropy by
`-criticalBalanceFun (entropyEffectiveSize μ n) ρ / ((entropyEffectiveSize μ n + ρ) * ln 2)`. -/
theorem nestedEntropy_appendPrefix_sub_eq {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hS : 0 < prefixSum μ n) {ρ : ℝ} (hρ : 0 < ρ) :
    nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) -
      nestedEntropy μ n =
      -criticalBalanceFun (entropyEffectiveSize μ n) ρ /
        ((entropyEffectiveSize μ n + ρ) * Real.log 2) := by
  set x := entropyEffectiveSize μ n
  set a := entropyEffectiveScale μ n
  have hx_pos : 0 < x := entropyEffectiveSize_pos μ n
  have ha_pos : 0 < a := entropyEffectiveScale_pos hS
  have hc_pos : 0 < ρ * a := mul_pos hρ ha_pos
  have hS_eq : prefixSum μ n = x * a := by
    dsimp only [x, a]
    rw [entropyEffectiveScale_def, mul_div_cancel₀ _ hx_pos.ne']
  have hq_eq : (ρ * a) / (prefixSum μ n + ρ * a) = ρ / (x + ρ) := by
    rw [hS_eq]
    have hsum : x * a + ρ * a = (x + ρ) * a := by ring
    rw [hsum, mul_div_mul_right _ _ ha_pos.ne']
  have hlogb_x : Real.logb 2 x = nestedEntropy μ n := by
    dsimp only [x]
    rw [entropyEffectiveSize_def, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [nestedEntropy_appendPrefix_eq_recurrence hμ hn hc_pos.le (add_pos hS hc_pos), hq_eq]
  have hdiff : (1 - ρ / (x + ρ)) * nestedEntropy μ n + binEntropyBits (ρ / (x + ρ)) -
      nestedEntropy μ n =
      Real.binEntropy (ρ / (x + ρ)) / Real.log 2 - ρ / (x + ρ) * Real.logb 2 x := by
    rw [binEntropyBits_def, hlogb_x]
    ring
  rw [hdiff]
  exact binEntropy_div_log_two_sub_mul_logb hx_pos hρ

/-- For a prefix with `1 < entropyEffectiveSize μ n` and incoming ratio `0 < ρ`, nested entropy
strictly increases upon admitting `ρ * entropyEffectiveScale μ n` if and only if
`ρ < criticalRatio (entropyEffectiveSize μ n)`. -/
theorem nestedEntropy_appendPrefix_gt_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    nestedEntropy μ n <
        nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) ↔
      ρ < criticalRatio (entropyEffectiveSize μ n) := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have hden : 0 < (entropyEffectiveSize μ n + ρ) * Real.log 2 :=
    mul_pos (add_pos (entropyEffectiveSize_pos μ n) hρ) (Real.log_pos one_lt_two)
  rw [← sub_pos, nestedEntropy_appendPrefix_sub_eq hμ hn hS hρ, div_pos_iff_of_pos_right hden,
    neg_pos]
  exact criticalBalanceFun_lt_zero_iff hx hρ

/-- For a prefix with `1 < entropyEffectiveSize μ n` and incoming ratio `0 < ρ`, nested entropy is
unchanged upon admitting `ρ * entropyEffectiveScale μ n` if and only if
`ρ = criticalRatio (entropyEffectiveSize μ n)`. -/
theorem nestedEntropy_appendPrefix_eq_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) =
        nestedEntropy μ n ↔
      ρ = criticalRatio (entropyEffectiveSize μ n) := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have hden : (entropyEffectiveSize μ n + ρ) * Real.log 2 ≠ 0 :=
    (mul_pos (add_pos (entropyEffectiveSize_pos μ n) hρ) (Real.log_pos one_lt_two)).ne'
  rw [← sub_eq_zero, nestedEntropy_appendPrefix_sub_eq hμ hn hS hρ, div_eq_zero_iff,
    or_iff_left hden, neg_eq_zero]
  exact eq_criticalRatio_iff_of_pos hx hρ

/-- For a prefix with `1 < entropyEffectiveSize μ n` and incoming ratio `0 < ρ`, nested entropy
strictly decreases upon admitting `ρ * entropyEffectiveScale μ n` if and only if
`criticalRatio (entropyEffectiveSize μ n) < ρ`. -/
theorem nestedEntropy_appendPrefix_lt_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) <
        nestedEntropy μ n ↔
      criticalRatio (entropyEffectiveSize μ n) < ρ := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have hden : 0 < (entropyEffectiveSize μ n + ρ) * Real.log 2 :=
    mul_pos (add_pos (entropyEffectiveSize_pos μ n) hρ) (Real.log_pos one_lt_two)
  rw [← sub_neg, nestedEntropy_appendPrefix_sub_eq hμ hn hS hρ, div_neg_iff,
    or_iff_right (not_and_of_not_right _ hden.not_gt)]
  refine ⟨fun h ↦ (criticalBalanceFun_gt_zero_iff hx hρ).mp (neg_neg_iff_pos.mp h.1),
    fun h ↦ ⟨neg_neg_iff_pos.mpr ((criticalBalanceFun_gt_zero_iff hx hρ).mpr h), hden⟩⟩

/-- Complete one-step entropy transition trichotomy for a prefix with
`1 < entropyEffectiveSize μ n` challenged by incoming value `ρ * entropyEffectiveScale μ n`
(`0 < ρ`): entropy increases for `ρ < ρ⋆(x)`, is neutral at `ρ = ρ⋆(x)`, and decreases for
`ρ⋆(x) < ρ`. -/
theorem nestedEntropy_transition_trichotomy {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (nestedEntropy μ n <
        nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) ↔
      ρ < criticalRatio (entropyEffectiveSize μ n)) ∧
    (nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) =
        nestedEntropy μ n ↔
      ρ = criticalRatio (entropyEffectiveSize μ n)) ∧
    (nestedEntropy (appendPrefix μ n hn (ρ * entropyEffectiveScale μ n)) (n + 1) <
        nestedEntropy μ n ↔
      criticalRatio (entropyEffectiveSize μ n) < ρ) :=
  ⟨nestedEntropy_appendPrefix_gt_iff hμ hn hx hρ,
    nestedEntropy_appendPrefix_eq_iff hμ hn hx hρ,
    nestedEntropy_appendPrefix_lt_iff hμ hn hx hρ⟩

/-- State-reduction composition independence: any two positive-sum nonnegative measure prefixes
with the same entropy-effective size undergo the exact same one-step nested entropy increment when
challenged at the same dimensionless incoming ratio `0 < ρ`, regardless of raw prefix sizes,
arithmetic means, or internal measure distributions. -/
theorem nestedEntropy_appendPrefix_increment_eq_of_effectiveSize_eq
    {N₁ N₂ : ℕ} {μ₁ : Fin N₁ → ℝ} {μ₂ : Fin N₂ → ℝ} {n₁ n₂ : ℕ}
    (hμ₁ : ∀ i, 0 ≤ μ₁ i) (hn₁ : n₁ ≤ N₁) (hS₁ : 0 < prefixSum μ₁ n₁)
    (hμ₂ : ∀ i, 0 ≤ μ₂ i) (hn₂ : n₂ ≤ N₂) (hS₂ : 0 < prefixSum μ₂ n₂)
    (heff : entropyEffectiveSize μ₁ n₁ = entropyEffectiveSize μ₂ n₂)
    {ρ : ℝ} (hρ : 0 < ρ) :
    nestedEntropy (appendPrefix μ₁ n₁ hn₁ (ρ * entropyEffectiveScale μ₁ n₁)) (n₁ + 1) -
      nestedEntropy μ₁ n₁ =
    nestedEntropy (appendPrefix μ₂ n₂ hn₂ (ρ * entropyEffectiveScale μ₂ n₂)) (n₂ + 1) -
      nestedEntropy μ₂ n₂ := by
  rw [nestedEntropy_appendPrefix_sub_eq hμ₁ hn₁ hS₁ hρ,
    nestedEntropy_appendPrefix_sub_eq hμ₂ hn₂ hS₂ hρ, heff]

private lemma nestedEntropy_appendPrefix_gt_iff_div {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {c : ℝ} (hc : 0 < c) :
    nestedEntropy μ n < nestedEntropy (appendPrefix μ n hn c) (n + 1) ↔
      c / entropyEffectiveScale μ n < criticalRatio (entropyEffectiveSize μ n) := by
  have ha : 0 < entropyEffectiveScale μ n :=
    entropyEffectiveScale_pos (prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx)
  have h := nestedEntropy_appendPrefix_gt_iff hμ hn hx (div_pos hc ha)
  rwa [div_mul_cancel₀ c ha.ne'] at h

private lemma nestedEntropy_appendPrefix_eq_iff_div {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {c : ℝ} (hc : 0 < c) :
    nestedEntropy (appendPrefix μ n hn c) (n + 1) = nestedEntropy μ n ↔
      c / entropyEffectiveScale μ n = criticalRatio (entropyEffectiveSize μ n) := by
  have ha : 0 < entropyEffectiveScale μ n :=
    entropyEffectiveScale_pos (prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx)
  have h := nestedEntropy_appendPrefix_eq_iff hμ hn hx (div_pos hc ha)
  rwa [div_mul_cancel₀ c ha.ne'] at h

private lemma nestedEntropy_appendPrefix_lt_iff_div {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {c : ℝ} (hc : 0 < c) :
    nestedEntropy (appendPrefix μ n hn c) (n + 1) < nestedEntropy μ n ↔
      criticalRatio (entropyEffectiveSize μ n) < c / entropyEffectiveScale μ n := by
  have ha : 0 < entropyEffectiveScale μ n :=
    entropyEffectiveScale_pos (prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx)
  have h := nestedEntropy_appendPrefix_lt_iff hμ hn hx (div_pos hc ha)
  rwa [div_mul_cancel₀ c ha.ne'] at h

/-- Along the stably sorted sequence of a nonnegative measure `μ` at rank `n < N` with
`1 < entropyEffectiveSize μ n` and `0 < sortedMeasure μ ⟨n, hn⟩`, nested entropy strictly
increases from `n` to `n + 1` if and only if
`sortedMeasure μ ⟨n, hn⟩ / entropyEffectiveScale μ n < criticalRatio (entropyEffectiveSize μ n)`. -/
theorem nestedEntropy_succ_gt_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n < N) (hx : 1 < entropyEffectiveSize μ n)
    (hc : 0 < sortedMeasure μ ⟨n, hn⟩) :
    nestedEntropy μ n < nestedEntropy μ (n + 1) ↔
      sortedMeasure μ ⟨n, hn⟩ / entropyEffectiveScale μ n <
        criticalRatio (entropyEffectiveSize μ n) := by
  rw [← nestedEntropy_appendPrefix_sortedMeasure μ hn]
  exact nestedEntropy_appendPrefix_gt_iff_div hμ hn.le hx hc

/-- Along the stably sorted sequence of a nonnegative measure `μ` at rank `n < N` with
`1 < entropyEffectiveSize μ n` and `0 < sortedMeasure μ ⟨n, hn⟩`, nested entropy is unchanged from
`n` to `n + 1` if and only if
`sortedMeasure μ ⟨n, hn⟩ / entropyEffectiveScale μ n = criticalRatio (entropyEffectiveSize μ n)`. -/
theorem nestedEntropy_succ_eq_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n < N) (hx : 1 < entropyEffectiveSize μ n)
    (hc : 0 < sortedMeasure μ ⟨n, hn⟩) :
    nestedEntropy μ (n + 1) = nestedEntropy μ n ↔
      sortedMeasure μ ⟨n, hn⟩ / entropyEffectiveScale μ n =
        criticalRatio (entropyEffectiveSize μ n) := by
  rw [← nestedEntropy_appendPrefix_sortedMeasure μ hn]
  exact nestedEntropy_appendPrefix_eq_iff_div hμ hn.le hx hc

/-- Along the stably sorted sequence of a nonnegative measure `μ` at rank `n < N` with
`1 < entropyEffectiveSize μ n` and `0 < sortedMeasure μ ⟨n, hn⟩`, nested entropy strictly
decreases from `n` to `n + 1` if and only if
`criticalRatio (entropyEffectiveSize μ n) < sortedMeasure μ ⟨n, hn⟩ / entropyEffectiveScale μ n`. -/
theorem nestedEntropy_succ_lt_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n < N) (hx : 1 < entropyEffectiveSize μ n)
    (hc : 0 < sortedMeasure μ ⟨n, hn⟩) :
    nestedEntropy μ (n + 1) < nestedEntropy μ n ↔
      criticalRatio (entropyEffectiveSize μ n) <
        sortedMeasure μ ⟨n, hn⟩ / entropyEffectiveScale μ n := by
  rw [← nestedEntropy_appendPrefix_sortedMeasure μ hn]
  exact nestedEntropy_appendPrefix_lt_iff_div hμ hn.le hx hc

/-! ### Arithmetic versus entropy-effective normalization -/

/-- Formal entropy-neutral incoming measure value `c⋆ = ρ⋆(N_eff) * a_eff` of the `n`-th prefix
of `μ`. -/
def formalCriticalValue {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  criticalRatio (entropyEffectiveSize μ n) * entropyEffectiveScale μ n

/-- Definitional unfolding of `formalCriticalValue`. -/
lemma formalCriticalValue_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    formalCriticalValue μ n =
      criticalRatio (entropyEffectiveSize μ n) * entropyEffectiveScale μ n :=
  rfl

/-- Whenever `0 < prefixSum μ n`, the formal critical incoming value `formalCriticalValue μ n` is
strictly positive. -/
theorem formalCriticalValue_pos {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} (hS : 0 < prefixSum μ n) :
    0 < formalCriticalValue μ n := by
  rw [formalCriticalValue_def]
  have hcrit_pos : 0 < criticalRatio (entropyEffectiveSize μ n) := by
    by_cases hx : 1 < entropyEffectiveSize μ n
    · exact criticalRatio_pos hx
    · simp only [criticalRatio_def, hx, ↓reduceDIte]
      exact Real.exp_pos 1
  exact mul_pos hcrit_pos (entropyEffectiveScale_pos hS)

/-- Positive scalar rescaling `α • μ` (`0 < α`) multiplies `formalCriticalValue` by `α`. -/
@[simp]
theorem formalCriticalValue_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) :
    formalCriticalValue (α • μ) n = α * formalCriticalValue μ n := by
  rw [formalCriticalValue_def, formalCriticalValue_def, entropyEffectiveSize_smul_pos hα,
    entropyEffectiveScale_smul_pos hα]
  ring

/-- Ratio of the formal entropy-neutral incoming value `formalCriticalValue μ n` to the prefix
arithmetic mean `prefixArithmeticMean μ n`, factoring into the entropy-deficit term
`2 ^ entropyDeficit μ n` times `criticalRatio (entropyEffectiveSize μ n)`. -/
theorem formalCriticalValue_div_prefixArithmeticMean {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hS : 0 < prefixSum μ n) :
    formalCriticalValue μ n / prefixArithmeticMean μ n =
      (2 : ℝ) ^ entropyDeficit μ n * criticalRatio (entropyEffectiveSize μ n) := by
  have hx_pos : 0 < entropyEffectiveSize μ n :=
    zero_lt_one.trans_le (one_le_entropyEffectiveSize hμ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [formalCriticalValue_def, entropyEffectiveScale_def, prefixArithmeticMean_def,
    ← div_entropyEffectiveSize_eq_rpow_entropyDeficit μ hn1]
  field_simp [hS.ne', hx_pos.ne', hn_pos.ne']

/-! ### Ordered admissibility -/

/-- Ordered admissibility when `sortedMeasure μ ⟨n - 1, _⟩ ≤ formalCriticalValue μ n`: the formal
critical incoming value is order-compatible with the `n`-th sorted prefix and realizes exact nested
entropy equality `E_{n+1} = E_n`. -/
theorem ordered_admissibility_of_le {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    (hadm : sortedMeasure μ ⟨n - 1, by omega⟩ ≤ formalCriticalValue μ n) :
    sortedMeasure μ ⟨n - 1, by omega⟩ ≤ formalCriticalValue μ n ∧
      nestedEntropy (appendPrefix μ n hnN (formalCriticalValue μ n)) (n + 1) =
        nestedEntropy μ n := by
  refine ⟨hadm, ?_⟩
  rw [formalCriticalValue_def]
  exact (nestedEntropy_appendPrefix_eq_iff hμ hnN hx (criticalRatio_pos hx)).mpr rfl

/-- Ordered inadmissibility when `formalCriticalValue μ n < sortedMeasure μ ⟨n - 1, _⟩`: every
order-admissible continuation `c ≥ sortedMeasure μ ⟨n - 1, _⟩` strictly decreases nested entropy. -/
theorem ordered_inadmissibility_of_lt {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    (hinadm : formalCriticalValue μ n < sortedMeasure μ ⟨n - 1, by omega⟩)
    {c : ℝ} (hc : sortedMeasure μ ⟨n - 1, by omega⟩ ≤ c) :
    nestedEntropy (appendPrefix μ n hnN c) (n + 1) < nestedEntropy μ n := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have ha : 0 < entropyEffectiveScale μ n := entropyEffectiveScale_pos hS
  have hc_gt : formalCriticalValue μ n < c := hinadm.trans_le hc
  have hc_pos : 0 < c := (formalCriticalValue_pos hS).trans hc_gt
  refine (nestedEntropy_appendPrefix_lt_iff_div hμ hnN hx hc_pos).mpr ?_
  rw [lt_div_iff₀ ha, ← formalCriticalValue_def]
  exact hc_gt

/-- Complete ordered-admissibility dichotomy for a prefix with `1 ≤ n ≤ N` and
`1 < entropyEffectiveSize μ n`: either `formalCriticalValue μ n` is order-admissible and achieves
entropy equality, or `formalCriticalValue μ n < sortedMeasure μ ⟨n - 1, _⟩` and every
order-admissible continuation strictly lowers nested entropy. -/
theorem ordered_admissibility_dichotomy {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hx : 1 < entropyEffectiveSize μ n) :
    (sortedMeasure μ ⟨n - 1, by omega⟩ ≤ formalCriticalValue μ n ∧
      nestedEntropy (appendPrefix μ n hnN (formalCriticalValue μ n)) (n + 1) =
        nestedEntropy μ n) ∨
    (formalCriticalValue μ n < sortedMeasure μ ⟨n - 1, by omega⟩ ∧
      ∀ c, sortedMeasure μ ⟨n - 1, by omega⟩ ≤ c →
        nestedEntropy (appendPrefix μ n hnN c) (n + 1) < nestedEntropy μ n) := by
  rcases le_or_gt (sortedMeasure μ ⟨n - 1, by omega⟩) (formalCriticalValue μ n) with hadm | hinadm
  · exact Or.inl (ordered_admissibility_of_le hμ hn1 hnN hx hadm)
  · exact Or.inr ⟨hinadm, fun c hc ↦ ordered_inadmissibility_of_lt hμ hn1 hnN hx hinadm hc⟩

/-- For a homogeneous positive prefix of length `2 ≤ n ≤ N` where all first `n` sorted values
equal `0 < v`, the formal critical incoming value strictly exceeds the terminal prefix value
`sortedMeasure μ ⟨n - 1, _⟩`. -/
theorem sortedMeasure_lt_formalCriticalValue_of_uniform {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} {v : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hv : 0 < v)
    (hunif : ∀ j ∈ prefixIndices N n, sortedMeasure μ j = v) :
    sortedMeasure μ ⟨n - 1, by omega⟩ < formalCriticalValue μ n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hterm : sortedMeasure μ ⟨n - 1, by omega⟩ = v :=
    hunif ⟨n - 1, by omega⟩ (mem_prefixIndices.mpr (by dsimp; omega))
  have hS_eq : prefixSum μ n = n * v := by
    rw [prefixSum_def, Finset.sum_congr rfl fun j hj ↦ hunif j hj, Finset.sum_const,
      card_prefixIndices_of_le hnN, nsmul_eq_mul]
  have hS_pos : 0 < prefixSum μ n := by
    rw [hS_eq]
    positivity
  have hN_eq : entropyEffectiveSize μ n = n := by
    refine (entropyEffectiveSize_eq_natCast_iff hμ hn1 hnN hS_pos).mpr fun j hj ↦ ?_
    rw [hunif j hj, hS_eq, mul_div_cancel_left₀ v hn_pos.ne']
  have ha_eq : entropyEffectiveScale μ n = v := by
    rw [entropyEffectiveScale_def, hS_eq, hN_eq, mul_div_cancel_left₀ v hn_pos.ne']
  have hx1 : 1 < entropyEffectiveSize μ n := by
    rw [hN_eq]
    exact Nat.one_lt_cast.mpr hn2
  rw [hterm, formalCriticalValue_def, ha_eq]
  exact lt_mul_of_one_lt_left hv (one_lt_criticalRatio hx1)

/-- Concrete heterogeneous monotone positive prefix (`N = n = 17` with sixteen values `1` and one
elevated value `8`) for which `1 < entropyEffectiveSize μ 17` yet the formal critical incoming
value lies strictly below the terminal prefix value (`formalCriticalValue μ 17 < 8`). -/
theorem exists_heterogeneous_prefix_formalCriticalValue_lt :
    ∃ μ : Fin 17 → ℝ,
      (∀ i, 0 ≤ μ i) ∧ Monotone μ ∧ 1 < entropyEffectiveSize μ 17 ∧
        formalCriticalValue μ 17 < sortedMeasure μ ⟨16, by omega⟩ := by
  let μ : Fin 17 → ℝ := fun i ↦ if i.val < 16 then 1 else 8
  have hμ : ∀ i, 0 ≤ μ i := fun i ↦ by
    dsimp [μ]
    split_ifs <;> norm_num
  have hmono : Monotone μ := fun i j hij ↦ by
    dsimp [μ]
    split_ifs with hi hj hj
    · exact le_rfl
    · norm_num
    · exfalso
      exact hi (lt_of_le_of_lt hij hj)
    · exact le_rfl
  have hsort : sortedMeasure μ = μ := sortedMeasure_eq_self_of_monotone hmono
  have hS : prefixSum μ 17 = 24 := by
    rw [prefixSum_full μ, Fin.sum_univ_castSucc (n := 16)]
    have hinit : ∀ j : Fin 16, μ (Fin.castSucc j) = 1 := fun j ↦ by
      simp [μ, j.isLt]
    have hlast : μ (Fin.last 16) = 8 := by simp [μ]
    simp only [hinit, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hS_pos : 0 < prefixSum μ 17 := by linarith
  have hE : nestedEntropy μ 17 = Real.logb 2 12 := by
    rw [nestedEntropy_def, ite_eq_right hS_pos.ne', prefixIndices_self,
      Fin.sum_univ_castSucc (n := 16)]
    have hw_init : ∀ j : Fin 16, prefixWeight μ 17 (Fin.castSucc j) = 1 / 24 := fun j ↦ by
      rw [prefixWeight_of_mem_of_pos (by simp) hS_pos, hsort, hS]
      simp [μ, j.isLt]
    have hw_last : prefixWeight μ 17 (Fin.last 16) = 1 / 3 := by
      rw [prefixWeight_of_mem_of_pos (by simp) hS_pos, hsort, hS]
      simp [μ]
      norm_num
    simp only [hw_init, hw_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h24 : (24 : ℝ) = 2 ^ (3 : ℕ) * 3 := by norm_num
    have h12 : (12 : ℝ) = 2 ^ (2 : ℕ) * 3 := by norm_num
    rw [Real.logb, Real.logb, Real.logb, one_div, one_div, Real.log_inv, Real.log_inv,
      h24, h12, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow]
    field_simp [hlog2]
    ring
  have hNeff : entropyEffectiveSize μ 17 = 12 := by
    rw [entropyEffectiveSize_def, hE, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hx1 : 1 < entropyEffectiveSize μ 17 := by
    rw [hNeff]
    norm_num
  have haeff : entropyEffectiveScale μ 17 = 2 := by
    rw [entropyEffectiveScale_def, hS, hNeff]
    norm_num
  have hcrit_lt : criticalRatio 12 < 4 := by
    have hlt := strictAntiOn_criticalRatio (by norm_num : (4 : ℝ) ∈ Set.Ioi 1)
      (by norm_num : (12 : ℝ) ∈ Set.Ioi 1) (by norm_num : (4 : ℝ) < 12)
    rwa [criticalRatio_four] at hlt
  refine ⟨μ, hμ, hmono, hx1, ?_⟩
  rw [formalCriticalValue_def, hNeff, haeff, hsort]
  have hm16 : μ ⟨16, by omega⟩ = 8 := by simp [μ]
  rw [hm16]
  linarith

/-! ### Dynamical / multiplicative horizon criterion -/

/-- Finite-horizon logarithmic growth rate (Lyapunov exponent) `Λ = ln m / T` associated with a
positive scalar expansion measure `m` over observation horizon `T`. -/
def lyapunovExponent (T m : ℝ) : ℝ :=
  Real.log m / T

/-- Definitional unfolding of `lyapunovExponent`. -/
lemma lyapunovExponent_def (T m : ℝ) :
    lyapunovExponent T m = Real.log m / T :=
  rfl

/-- Entropy-effective prefix exponent `Λ_eff(T) = ln(entropyEffectiveScale μ n) / T` of the `n`-th
prefix over observation horizon `T`. -/
def effectivePrefixExponent {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  Real.log (entropyEffectiveScale μ n) / T

/-- Definitional unfolding of `effectivePrefixExponent`. -/
lemma effectivePrefixExponent_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (T : ℝ) :
    effectivePrefixExponent μ n T = Real.log (entropyEffectiveScale μ n) / T :=
  rfl

/-- Logarithmic growth-rate contrast
`ΔΛ_eff(T) = lyapunovExponent T c - effectivePrefixExponent μ n T` between an incoming measure
value `c` and the `n`-th entropy-effective prefix state. -/
def effectiveExponentContrast {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (T c : ℝ) : ℝ :=
  lyapunovExponent T c - effectivePrefixExponent μ n T

/-- Definitional unfolding of `effectiveExponentContrast`. -/
lemma effectiveExponentContrast_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (T c : ℝ) :
    effectiveExponentContrast μ n T c = lyapunovExponent T c - effectivePrefixExponent μ n T :=
  rfl

/-- For a nonnegative prefix with `0 < prefixSum μ n` and nonzero horizon `T ≠ 0`, the
entropy-effective prefix exponent equals the prefix-weight average of the elementwise Lyapunov
exponents over `prefixPosSupport μ n`. -/
theorem effectivePrefixExponent_eq_sum_weight {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : 0 < prefixSum μ n) {T : ℝ} (hT : T ≠ 0) :
    effectivePrefixExponent μ n T =
      ∑ j ∈ prefixPosSupport μ n, prefixWeight μ n j * lyapunovExponent T (sortedMeasure μ j) := by
  apply mul_right_cancel₀ hT
  rw [effectivePrefixExponent_def, div_mul_cancel₀ _ hT,
    entropyEffectiveScale_eq_prod_rpow hμ hS,
    Real.log_prod (fun j hj ↦ (Real.rpow_pos_of_pos (mem_prefixPosSupport.mp hj).2 _).ne'),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Real.log_rpow (mem_prefixPosSupport.mp hj).2, lyapunovExponent_def, mul_assoc,
    div_mul_cancel₀ _ hT]

private lemma effectiveExponentContrast_mul_horizon {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hS : 0 < prefixSum μ n) {T c : ℝ} (hT : T ≠ 0) (hc : 0 < c) :
    effectiveExponentContrast μ n T c * T = Real.log (c / entropyEffectiveScale μ n) := by
  have ha : 0 < entropyEffectiveScale μ n := entropyEffectiveScale_pos hS
  rw [effectiveExponentContrast_def, lyapunovExponent_def, effectivePrefixExponent_def,
    sub_mul, div_mul_cancel₀ _ hT, div_mul_cancel₀ _ hT, Real.log_div hc.ne' ha.ne']

/-- Over a positive observation horizon `0 < T`, admitting `0 < c` into a prefix with
`1 < entropyEffectiveSize μ n` strictly decreases nested entropy if and only if the accumulated
exponent contrast `effectiveExponentContrast μ n T c * T` exceeds
`ln(criticalRatio (entropyEffectiveSize μ n))`. -/
theorem nestedEntropy_appendPrefix_lt_iff_exponent_contrast {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    nestedEntropy (appendPrefix μ n hn c) (n + 1) < nestedEntropy μ n ↔
      Real.log (criticalRatio (entropyEffectiveSize μ n)) <
        effectiveExponentContrast μ n T c * T := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have ha : 0 < entropyEffectiveScale μ n := entropyEffectiveScale_pos hS
  rw [nestedEntropy_appendPrefix_lt_iff_div hμ hn hx hc,
    effectiveExponentContrast_mul_horizon hS hT.ne' hc,
    Real.log_lt_log_iff (criticalRatio_pos hx) (div_pos hc ha)]

/-- Over a positive observation horizon `0 < T`, admitting `0 < c` into a prefix with
`1 < entropyEffectiveSize μ n` leaves nested entropy unchanged if and only if the accumulated
exponent contrast `effectiveExponentContrast μ n T c * T` equals
`ln(criticalRatio (entropyEffectiveSize μ n))`. -/
theorem nestedEntropy_appendPrefix_eq_iff_exponent_contrast {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    nestedEntropy (appendPrefix μ n hn c) (n + 1) = nestedEntropy μ n ↔
      effectiveExponentContrast μ n T c * T =
        Real.log (criticalRatio (entropyEffectiveSize μ n)) := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have ha : 0 < entropyEffectiveScale μ n := entropyEffectiveScale_pos hS
  rw [nestedEntropy_appendPrefix_eq_iff_div hμ hn hx hc,
    effectiveExponentContrast_mul_horizon hS hT.ne' hc]
  exact (Real.log_injOn_pos.eq_iff (div_pos hc ha) (criticalRatio_pos hx)).symm

/-- Over a positive observation horizon `0 < T`, admitting `0 < c` into a prefix with
`1 < entropyEffectiveSize μ n` strictly increases nested entropy if and only if the accumulated
exponent contrast `effectiveExponentContrast μ n T c * T` is strictly less than
`ln(criticalRatio (entropyEffectiveSize μ n))`. -/
theorem nestedEntropy_appendPrefix_gt_iff_exponent_contrast {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) (hx : 1 < entropyEffectiveSize μ n)
    {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    nestedEntropy μ n < nestedEntropy (appendPrefix μ n hn c) (n + 1) ↔
      effectiveExponentContrast μ n T c * T <
        Real.log (criticalRatio (entropyEffectiveSize μ n)) := by
  have hS : 0 < prefixSum μ n := prefixSum_pos_of_one_lt_entropyEffectiveSize hμ hx
  have ha : 0 < entropyEffectiveScale μ n := entropyEffectiveScale_pos hS
  rw [nestedEntropy_appendPrefix_gt_iff_div hμ hn hx hc,
    effectiveExponentContrast_mul_horizon hS hT.ne' hc,
    Real.log_lt_log_iff (div_pos hc ha) (criticalRatio_pos hx)]

/-- For every finite effective prefix size `1 < x`, the logarithmic separation threshold satisfies
`1 < ln(criticalRatio x)`. -/
theorem one_lt_log_criticalRatio {x : ℝ} (hx : 1 < x) :
    1 < Real.log (criticalRatio x) := by
  have hexp := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_criticalRatio hx)
  rwa [Real.log_exp] at hexp

/-- In the large-effective-size limit `x → ∞`, the logarithmic separation threshold
`ln(criticalRatio x)` converges to `1`. -/
theorem tendsto_log_criticalRatio_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (criticalRatio x)) Filter.atTop (nhds 1) := by
  have h := (Real.continuousAt_log (Real.exp_pos 1).ne').tendsto.comp tendsto_criticalRatio_atTop
  rwa [Real.log_exp] at h

end InformationTheory

end

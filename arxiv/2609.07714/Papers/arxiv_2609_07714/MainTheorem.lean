module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan, "The spectrum of
   $(ξα^n)$ can be uncountable", arXiv:2609.07714, https://arxiv.org/abs/2609.07714. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hikmet Burak Özcan,
"The spectrum of $(\xi\alpha^n)$ can be uncountable", arXiv:2609.07714 (v1),
https://arxiv.org/abs/2609.07714. Original paper copyright (c) 2026 Hikmet Burak Özcan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2609_07714/README.md.
-/
public import PaperLib.NumberTheory.Equidistribution.MetricSpectrum
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2609_07714.ResonantTree
public import Papers.arxiv_2609_07714.Shadowing

import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Uncountability of the Mendès France Spectrum of $(\xi\alpha^n)_{n \ge 1}$

This module formalizes the main construction, the negative answer to Problem 10.4 of Bugeaud's
monograph *Distribution modulo one and Diophantine approximation*, and the uniformity and density
results from Hikmet Burak Özcan, *The spectrum of $(\xi\alpha^n)$ can be uncountable*
(`arXiv:2609.07714v1`, Sections 1, 4, and 5), proved under standard Lean axioms.

For every real $\alpha > 1$, choosing $q \ge 1$ with $\beta = \alpha^q > 2q + 1$ makes the Tijdeman
shadowing error $E = 1 / (2(\beta - 1))$ strictly smaller than $1 / (4q) \le 1/4$. Setting $R = 4$
and $\kappa = 1 / (16q)$ in the resonant-frequency binary tree gives a drift bound $D = 1 / (12q)$
with $\rho = E + D < 1 / (3q)$, forcing at least $3 / (4q)$ of the first $q N_j$ fractional parts
$\{\xi_c \alpha^m - m(\theta / q)\}$ into a short arc of length $2 / (3q)$ for infinitely many $j$.
Hence $C' = C / q \subset (0, 1) \setminus \mathbb{Q}$ lies in $\mathrm{sp}((\xi_c \alpha^n))$ for
$2^{\aleph_0}$ positive multipliers $\xi_c$, and varying $m = \lfloor t \rfloor$, $y_0 = \{t\}$
with negative-power scaling $\alpha^{-k}$ shows that counterexamples are dense in $(0, \infty)$.

## Main declarations

- `Real.exists_pow_gt_two_mul_add_one`, `Real.resonantExponent`, `Real.resonantKappa`,
  `Real.inv_two_mul_pow_sub_one_lt_inv_four_mul`, `Real.inv_two_mul_pow_sub_one_lt_quarter`,
  `Real.inv_two_mul_pow_sub_one_add_inv_twelve_mul_lt`, `Real.rescaledResonantCantorSet`,
  `Real.dimH_rescaledResonantCantorSet_eq_zero`: exponent selection, budget bounds, and $C'$.
- `Real.resonantTargetSeq`, `Real.resonantMultiplierGen`, `Real.resonantMultiplier`,
  `Real.resonantMultiplierSet`, `Real.rescaledResonantCantorSet_subset_mendesFranceSpectrum_gen`,
  `Real.injective_resonantMultiplierGen`: target sequences, Tijdeman multipliers, concentration,
  spectrum inclusion, and injectivity.
- `Real.exists_uncountable_subset_mendesFranceSpectrum_mul_pow`,
  `Real.not_forall_countable_mendesFranceSpectrum_mul_pow_of_one_lt`,
  `Real.not_forall_countable_mendesFranceSpectrum_mul_pow`: main theorem and refutation of
  Bugeaud's Problem 10.4.
- `Real.uniform_rescaledResonantCantorSet_subset_mendesFranceSpectrum`,
  `Real.exists_uniform_uncountable_subset_mendesFranceSpectrum_of_three_lt`,
  `Real.uncountableSpectrumPosSet`, `Real.Ioi_subset_closure_uncountableSpectrumPosSet`,
  `Real.volume_uncountableSpectrumPosSet_eq_zero`: uniformity, density and nullity in $(0, \infty)$,
  and concrete `Real.goldenRatio` benchmarks.

## Source correspondence

- `uncountable_spectrum.tex` (`arXiv:2609.07714v1`):
  - Section 1, Problem (`problemstar`, Bugeaud Problem 10.4) and Theorem 1.1:
    `Real.exists_uncountable_subset_mendesFranceSpectrum_mul_pow`,
    `Real.not_countable_mendesFranceSpectrum_of_mem_resonantMultiplierSet`,
    `Real.mk_mendesFranceSpectrum_of_mem_resonantMultiplierSet`,
    `Real.not_forall_countable_mendesFranceSpectrum_mul_pow_of_one_lt`,
    `Real.not_forall_countable_mendesFranceSpectrum_mul_pow`,
    `Real.exists_uncountable_subset_mendesFranceSpectrum_goldenRatio_pow`.
  - Section 4, Eqs. `\eqref{eq:q}`–`\eqref{eq:incl}`:
    `Real.exists_pow_gt_two_mul_add_one`, `Real.resonantExponent`, `Real.one_le_resonantExponent`,
    `Real.two_mul_add_one_lt_pow_resonantExponent`, `Real.resonantKappa`,
    `Real.inv_two_mul_pow_sub_one_lt_inv_four_mul`, `Real.inv_two_mul_pow_sub_one_lt_quarter`,
    `Real.inv_two_mul_pow_sub_one_add_inv_twelve_mul_lt`, `Real.rescaledResonantCantorSet`,
    `Real.resonantTargetSeq`, `Real.resonantMultiplierGen`, `Real.resonantMultiplier`,
    `Real.resonantMultiplierSet`, `Real.distInt_resonantMultiplierGen_mul_pow_sub_le`,
    `Real.distInt_resonantMultiplierGen_mul_pow_sub_le_add`,
    `Real.three_div_four_mul_le_card_filter_resonantMultiplierGen`,
    `Real.rescaledResonantCantorSet_subset_mendesFranceSpectrum_gen`,
    `Real.distInt_resonantTargetSeq_sub_eq_half`, `Real.injective_resonantMultiplierGen`,
    `Real.mk_resonantMultiplierSet_eq_two_pow_aleph0`.
  - Section 5, Remark 5.1, third Remark (density), and fourth Remark
    ($\dim_{\mathrm{H}} = 0$): `Real.uniform_rescaledResonantCantorSet_subset_mendesFranceSpectrum`,
    `Real.exists_uniform_uncountable_subset_mendesFranceSpectrum_of_three_lt`,
    `Real.uncountableSpectrumPosSet`, `Real.nonempty_uncountableSpectrumPosSet_inter_Icc`,
    `Real.mendesFranceSpectrum_zpow_neg_mul_pow`,
    `Real.image_zpow_neg_mul_uncountableSpectrumPosSet`,
    `Real.exists_mem_uncountableSpectrumPosSet_abs_sub_lt`,
    `Real.Ioi_subset_closure_uncountableSpectrumPosSet`,
    `Real.volume_uncountableSpectrumPosSet_eq_zero`, `Real.dimH_rescaledResonantCantorSet_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal

namespace Real

/-! ### Exponent selection, tree scale, budget inequalities, and rescaled Cantor-type set -/

/-- For every real number $\alpha > 1$, there exists an integer $q \ge 1$ such that
$2q + 1 < \alpha^q$. -/
theorem exists_pow_gt_two_mul_add_one {α : ℝ} (hα : 1 < α) :
    ∃ q : ℕ, 1 ≤ q ∧ 2 * (q : ℝ) + 1 < α ^ q := by
  have hdiv : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ 1 / α ^ q) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 hα
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiv (1 / 4) (by norm_num)
  let q := max N₀ 1
  have hq1 : 1 ≤ q := le_max_right N₀ 1
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  have hpow_pos : 0 < α ^ q := pow_pos (zero_lt_one.trans hα) q
  have hdist := hN₀ q (le_max_left N₀ 1)
  rw [Real.dist_eq, sub_zero, pow_one,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg q) hpow_pos.le)] at hdist
  have hmul := (div_lt_iff₀ hpow_pos).mp hdist
  exact ⟨q, hq1, by linarith⟩

/-- Minimal integer exponent $q \ge 1$ satisfying $2q + 1 < \alpha^q$ when $\alpha > 1$, and $0$
when $\alpha \le 1$. -/
noncomputable def resonantExponent (α : ℝ) : ℕ :=
  if hα : 1 < α then Nat.find (exists_pow_gt_two_mul_add_one hα) else 0

/-- Definitional equality for `Real.resonantExponent`. -/
theorem resonantExponent_def (α : ℝ) :
    resonantExponent α =
      if hα : 1 < α then Nat.find (exists_pow_gt_two_mul_add_one hα) else 0 := rfl

/-- For $\alpha > 1$, the chosen exponent `Real.resonantExponent α` is at least $1$. -/
theorem one_le_resonantExponent {α : ℝ} (hα : 1 < α) : 1 ≤ resonantExponent α := by
  rw [resonantExponent_def]; simp only [hα, ↓reduceDIte]
  exact (Nat.find_spec (exists_pow_gt_two_mul_add_one hα)).1

/-- For $\alpha > 1$, the chosen exponent $q = \mathrm{resonantExponent}(\alpha)$ satisfies
$2q + 1 < \alpha^q$. -/
theorem two_mul_add_one_lt_pow_resonantExponent {α : ℝ} (hα : 1 < α) :
    2 * (resonantExponent α : ℝ) + 1 < α ^ resonantExponent α := by
  rw [resonantExponent_def]; simp only [hα, ↓reduceDIte]
  exact (Nat.find_spec (exists_pow_gt_two_mul_add_one hα)).2

/-- Scale parameter $\kappa_q = 1 / (16q)$ for the resonant-frequency binary tree with branching
base $R = 4$. -/
noncomputable def resonantKappa (q : ℕ) : ℝ := 1 / (16 * (q : ℝ))

/-- Definitional equality for `Real.resonantKappa`. -/
theorem resonantKappa_def (q : ℕ) : resonantKappa q = 1 / (16 * (q : ℝ)) := rfl

@[simp, grind =]
theorem resonantKappa_one : resonantKappa 1 = 1 / 16 := by rw [resonantKappa_def]; norm_num

/-- For $q \ge 1$, the scale parameter $\kappa_q = 1 / (16q)$ is strictly positive. -/
theorem resonantKappa_pos {q : ℕ} (hq : 1 ≤ q) : 0 < resonantKappa q := by
  rw [resonantKappa_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  positivity

/-- For every $q \in \mathbb{N}$, the scale parameter $\kappa_q$ never exceeds $1/4$. -/
theorem resonantKappa_le_quarter (q : ℕ) : resonantKappa q ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [resonantKappa_def]; norm_num
  · rw [resonantKappa_def]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Whenever $q \ge 1$ and $2q + 1 < \alpha^q$, the Tijdeman shadowing error
$E = 1 / (2(\alpha^q - 1))$ satisfies $E < 1 / (4q)$. -/
theorem inv_two_mul_pow_sub_one_lt_inv_four_mul {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) :
    1 / (2 * (α ^ q - 1)) < 1 / (4 * (q : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Whenever $q \ge 1$ and $2q + 1 < \alpha^q$, the Tijdeman shadowing error
$E = 1 / (2(\alpha^q - 1))$ satisfies $E < 1/4$. -/
theorem inv_two_mul_pow_sub_one_lt_quarter {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) :
    1 / (2 * (α ^ q - 1)) < 1 / 4 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- Combined shadowing-and-drift budget inequality: whenever $q \ge 1$ and $2q + 1 < \alpha^q$,
$\rho = 1 / (2(\alpha^q - 1)) + 1 / (12q) < 1 / (3q)$. -/
theorem inv_two_mul_pow_sub_one_add_inv_twelve_mul_lt {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) :
    1 / (2 * (α ^ q - 1)) + 1 / (12 * (q : ℝ)) < 1 / (3 * (q : ℝ)) := by
  have hE := inv_two_mul_pow_sub_one_lt_inv_four_mul hq hβ
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hsum : 1 / (4 * (q : ℝ)) + 1 / (12 * (q : ℝ)) = 1 / (3 * (q : ℝ)) := by field_simp; ring
  linarith

/-- Rescaled Cantor-type set $C'_q = \{\theta / q : \theta \in C(4, \kappa_q)\}$ of irrational
resonant frequencies in $(0, 1)$. -/
noncomputable def rescaledResonantCantorSet (q : ℕ) : Set ℝ :=
  (fun θ : ℝ ↦ θ / (q : ℝ)) '' resonantCantorSet 4 (resonantKappa q)

/-- Definitional equality for `Real.rescaledResonantCantorSet`. -/
theorem rescaledResonantCantorSet_def (q : ℕ) :
    rescaledResonantCantorSet q =
      (fun θ : ℝ ↦ θ / (q : ℝ)) '' resonantCantorSet 4 (resonantKappa q) := rfl

@[simp, grind =]
theorem rescaledResonantCantorSet_one :
    rescaledResonantCantorSet 1 = resonantCantorSet 4 (1 / 16) := by
  rw [rescaledResonantCantorSet_def, resonantKappa_one]; simp

/-- For $q \ge 1$, the rescaled Cantor-type set $C'_q$ is contained in $(0, 1)$. -/
theorem rescaledResonantCantorSet_subset_Ioo {q : ℕ} (hq : 1 ≤ q) :
    rescaledResonantCantorSet q ⊆ Set.Ioo 0 1 := by
  rintro _ ⟨θ, hθ, rfl⟩
  have hIoo := resonantCantorSet_subset_Ioo (by decide : 3 ≤ 4) (resonantKappa_pos hq)
    (resonantKappa_le_quarter q) hθ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  exact ⟨div_pos hIoo.1 hq_pos, (div_lt_one hq_pos).mpr (hIoo.2.trans_le hq1)⟩

/-- For $q \ge 1$, every element of the rescaled Cantor-type set $C'_q$ is irrational. -/
theorem irrational_of_mem_rescaledResonantCantorSet {q : ℕ} (hq : 1 ≤ q) {θ : ℝ}
    (hθ : θ ∈ rescaledResonantCantorSet q) : Irrational θ := by
  rcases hθ with ⟨η, hη, rfl⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  rintro ⟨r, hr⟩
  refine irrational_of_mem_resonantCantorSet hη ⟨r * q, ?_⟩
  push_cast; rw [hr, div_mul_cancel₀ η hq_ne]

/-- For $q \ge 1$, the rescaled Cantor-type set $C'_q$ has the cardinality of the continuum. -/
theorem mk_rescaledResonantCantorSet_eq_continuum {q : ℕ} (hq : 1 ≤ q) :
    Cardinal.mk (rescaledResonantCantorSet q) = Cardinal.continuum := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hinj : Function.Injective (fun θ : ℝ ↦ θ / (q : ℝ)) := fun _ _ h ↦ (div_left_inj₀ hq_ne).mp h
  rw [rescaledResonantCantorSet_def, Cardinal.mk_image_eq hinj]
  exact mk_resonantCantorSet_eq_continuum (by decide : 3 ≤ 4) (resonantKappa_pos hq)

/-- For $q \ge 1$, the rescaled Cantor-type set $C'_q$ is uncountable. -/
theorem not_countable_rescaledResonantCantorSet {q : ℕ} (hq : 1 ≤ q) :
    ¬ (rescaledResonantCantorSet q).Countable := by
  intro hc
  have hle : #(rescaledResonantCantorSet q) ≤ ℵ₀ := hc.le_aleph0
  rw [mk_rescaledResonantCantorSet_eq_continuum hq] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- For $q \ge 1$, the rescaled Cantor-type set $C'_q$ has Hausdorff dimension zero. -/
theorem dimH_rescaledResonantCantorSet_eq_zero {q : ℕ} (hq : 1 ≤ q) :
    dimH (rescaledResonantCantorSet q) = 0 := by
  rw [rescaledResonantCantorSet_def]
  exact dimH_image_div_resonantCantorSet_eq_zero (by decide : 3 ≤ 4) (resonantKappa_pos hq) q

/-! ### Target sequences and Tijdeman multipliers -/

/-- Blockwise target sequence $y_n^c \in [0, 1)$ prescribed for Tijdeman shadowing: equal to $y_0$
at $n = 0$, and to $\{n \theta_j + s_{c_{j-1}}\}$ for $n \in B_j$ ($j \ge 1$), where $R = 4$,
$\kappa = 1 / (16q)$, $s_{\mathrm{false}} = 0$, and $s_{\mathrm{true}} = 1/2$. -/
noncomputable def resonantTargetSeq (q : ℕ) (y₀ : ℝ) (c : ℕ → Bool) : ℕ → ℝ
  | 0 => y₀
  | n + 1 =>
    Int.fract ((((n + 1 : ℕ) : ℝ) *
      resonantCenter 4 (resonantKappa q) (resonantBlockIndex 4 (n + 1))) +
      if c (resonantBlockIndex 4 (n + 1) - 1) then (1 / 2 : ℝ) else 0)

/-- Case-split definitional equation for `Real.resonantTargetSeq`. -/
theorem resonantTargetSeq_def (q : ℕ) (y₀ : ℝ) (c : ℕ → Bool) (n : ℕ) :
    resonantTargetSeq q y₀ c n =
      match n with
      | 0 => y₀
      | k + 1 =>
        Int.fract ((((k + 1 : ℕ) : ℝ) *
          resonantCenter 4 (resonantKappa q) (resonantBlockIndex 4 (k + 1))) +
          if c (resonantBlockIndex 4 (k + 1) - 1) then (1 / 2 : ℝ) else 0) := by
  cases n <;> rfl

@[simp, grind =]
theorem resonantTargetSeq_zero (q : ℕ) (y₀ : ℝ) (c : ℕ → Bool) :
    resonantTargetSeq q y₀ c 0 = y₀ := rfl

@[simp, grind =]
theorem resonantTargetSeq_succ (q : ℕ) (y₀ : ℝ) (c : ℕ → Bool) (n : ℕ) :
    resonantTargetSeq q y₀ c (n + 1) =
      Int.fract ((((n + 1 : ℕ) : ℝ) *
        resonantCenter 4 (resonantKappa q) (resonantBlockIndex 4 (n + 1))) +
        if c (resonantBlockIndex 4 (n + 1) - 1) then (1 / 2 : ℝ) else 0) := rfl

/-- On the $j$-th block $B_j$ ($j \ge 1$), the target sequence evaluates to
$\{n \theta_j + s_{c_{j-1}}\}$. -/
theorem resonantTargetSeq_of_mem_resonantBlock {q j n : ℕ} (hj : 1 ≤ j)
    (hn : n ∈ resonantBlock 4 j) (y₀ : ℝ) (c : ℕ → Bool) :
    resonantTargetSeq q y₀ c n =
      Int.fract ((n : ℝ) * resonantCenter 4 (resonantKappa q) j +
        if c (j - 1) then (1 / 2 : ℝ) else 0) := by
  have hn1 : 1 ≤ n := by have := mem_resonantBlock_iff.mp hn; lia
  have hn_succ : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
  conv_lhs => rw [hn_succ, resonantTargetSeq_succ, ← hn_succ]
  rw [resonantBlockIndex_eq_of_mem hj hn]

/-- Whenever $y_0 \in [0, 1)$, every term of `Real.resonantTargetSeq q y₀ c` belongs to $[0, 1)$. -/
theorem resonantTargetSeq_mem_Ico (q : ℕ) {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ico 0 1) (c : ℕ → Bool)
    (n : ℕ) : resonantTargetSeq q y₀ c n ∈ Set.Ico 0 1 := by
  cases n with
  | zero => exact hy₀
  | succ k => rw [resonantTargetSeq_succ]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- General Tijdeman shadowing multiplier $\xi = \mathrm{tijdemanLimit}(\alpha^q, m, y^c)$ with
arbitrary initial integer $x_0 = m$ and initial fractional target $y_0$. -/
noncomputable def resonantMultiplierGen (α : ℝ) (q : ℕ) (m : ℤ) (y₀ : ℝ) (c : ℕ → Bool) : ℝ :=
  tijdemanLimit (α ^ q) m (resonantTargetSeq q y₀ c)

/-- Definitional equality for `Real.resonantMultiplierGen`. -/
theorem resonantMultiplierGen_def (α : ℝ) (q : ℕ) (m : ℤ) (y₀ : ℝ) (c : ℕ → Bool) :
    resonantMultiplierGen α q m y₀ c = tijdemanLimit (α ^ q) m (resonantTargetSeq q y₀ c) := rfl

/-- Canonical Tijdeman shadowing multiplier $\xi_c$ corresponding to $x_0 = 1$ and $y_0 = 0$. -/
noncomputable def resonantMultiplier (α : ℝ) (q : ℕ) (c : ℕ → Bool) : ℝ :=
  resonantMultiplierGen α q 1 0 c

/-- Definitional equality for `Real.resonantMultiplier`. -/
theorem resonantMultiplier_def (α : ℝ) (q : ℕ) (c : ℕ → Bool) :
    resonantMultiplier α q c = resonantMultiplierGen α q 1 0 c := rfl

/-- Continuum family $\Xi_\alpha = \{\xi_c : c \in \{0, 1\}^{\mathbb{N}}\}$ of positive resonant
multipliers associated with a base $\alpha$. -/
noncomputable def resonantMultiplierSet (α : ℝ) : Set ℝ :=
  Set.range (resonantMultiplier α (resonantExponent α))

/-- Definitional equality for `Real.resonantMultiplierSet`. -/
theorem resonantMultiplierSet_def (α : ℝ) :
    resonantMultiplierSet α = Set.range (resonantMultiplier α (resonantExponent α)) := rfl

/-! ### Shadowing, block concentration, block counting, and spectrum inclusion -/

/-- Nearest-integer shadowing bound $\|\xi (\alpha^q)^n - y_n^c\| \le 1 / (2(\alpha^q - 1))$ for
every $n \in \mathbb{N}$ when $q \ge 1$ and $2q + 1 < \alpha^q$. -/
theorem distInt_resonantMultiplierGen_mul_pow_sub_le {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) (m : ℤ) (y₀ : ℝ) (c : ℕ → Bool) (n : ℕ) :
    distInt (resonantMultiplierGen α q m y₀ c * (α ^ q) ^ n - resonantTargetSeq q y₀ c n) ≤
      1 / (2 * (α ^ q - 1)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  rw [resonantMultiplierGen_def]
  exact distInt_tijdemanLimit_mul_pow_sub_le (by linarith) m (resonantTargetSeq q y₀ c) n

/-- Block concentration estimate: for $j \ge 1$, $\theta \in J_j$, and $n \in B_j$, the twisted
power $\xi (\alpha^q)^n - n\theta$ lies within nearest-integer distance
$1 / (2(\alpha^q - 1)) + 1 / (12q)$ of $s_{c_{j-1}}$. -/
theorem distInt_resonantMultiplierGen_mul_pow_sub_le_add {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) (m : ℤ) (y₀ : ℝ) (c : ℕ → Bool) {j n : ℕ} (hj : 1 ≤ j)
    {θ : ℝ} (hθ : θ ∈ resonantInterval 4 (resonantKappa q) j) (hn : n ∈ resonantBlock 4 j) :
    distInt (resonantMultiplierGen α q m y₀ c * (α ^ q) ^ n - (n : ℝ) * θ -
        (if c (j - 1) then (1 / 2 : ℝ) else 0)) ≤
      1 / (2 * (α ^ q - 1)) + 1 / (12 * (q : ℝ)) := by
  set ξ := resonantMultiplierGen α q m y₀ c
  set y := resonantTargetSeq q y₀ c n
  set θj := resonantCenter 4 (resonantKappa q) j
  set s : ℝ := if c (j - 1) then (1 / 2 : ℝ) else 0
  have hsplit : ξ * (α ^ q) ^ n - (n : ℝ) * θ - s =
      (ξ * (α ^ q) ^ n - y) + (y - (n : ℝ) * θ - s) := by ring
  have hclose : distInt (ξ * (α ^ q) ^ n - y) ≤ 1 / (2 * (α ^ q - 1)) :=
    distInt_resonantMultiplierGen_mul_pow_sub_le hq hβ m y₀ c n
  have hy_eq : y = Int.fract ((n : ℝ) * θj + s) :=
    resonantTargetSeq_of_mem_resonantBlock hj hn y₀ c
  have hdrift : distInt (y - (n : ℝ) * θ - s) ≤ 1 / (12 * (q : ℝ)) := by
    have hmod : y - (n : ℝ) * θ - s = (n : ℝ) * (θj - θ) - (⌊(n : ℝ) * θj + s⌋ : ℝ) := by
      have hf := Int.fract_add_floor ((n : ℝ) * θj + s)
      rw [hy_eq]; linarith
    have hn_le : (n : ℝ) ≤ (resonantBlockEnd 4 j : ℝ) :=
      Nat.cast_le.mpr (mem_resonantBlock_iff.mp hn).2
    have hθ_diff : |θj - θ| ≤ resonantRadius 4 (resonantKappa q) j := by
      rw [abs_sub_comm]; exact abs_sub_resonantCenter_le_of_mem hθ
    have hdrift_raw := resonantBlockEnd_mul_resonantRadius_le (j := j) (by decide : 2 ≤ 4)
      (resonantKappa_pos hq).le
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hD_eq : resonantKappa q * (4 : ℝ) / ((4 : ℝ) - 1) = 1 / (12 * (q : ℝ)) := by
      rw [resonantKappa_def]; field_simp; ring
    rw [hmod, distInt_sub_intCast]
    calc
      distInt ((n : ℝ) * (θj - θ)) ≤ |(n : ℝ) * (θj - θ)| := distInt_le_abs _
      _ = (n : ℝ) * |θj - θ| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (resonantBlockEnd 4 j : ℝ) * resonantRadius 4 (resonantKappa q) j :=
        mul_le_mul hn_le hθ_diff (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ resonantKappa q * (4 : ℝ) / ((4 : ℝ) - 1) := hdrift_raw
      _ = 1 / (12 * (q : ℝ)) := hD_eq
  rw [hsplit]
  exact (distInt_add_le _ _).trans (add_le_add hclose hdrift)

/-- Block counting estimate at $N = q N_j$: for $j \ge 1$ and $\theta \in J_j$, at least a
proportion $3 / (4q)$ of the indices $k \in \{1, \dots, q N_j\}$ satisfy
$\|(\xi \alpha^k - k(\theta / q)) - s_{c_{j-1}}\| \le 1 / (2(\alpha^q - 1)) + 1 / (12q)$. -/
theorem three_div_four_mul_le_card_filter_resonantMultiplierGen {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) (m : ℤ) (y₀ : ℝ) (c : ℕ → Bool) {j : ℕ} (hj : 1 ≤ j)
    {θ : ℝ} (hθ : θ ∈ resonantInterval 4 (resonantKappa q) j) :
    3 / (4 * (q : ℝ)) * ((q * resonantBlockEnd 4 j : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (q * resonantBlockEnd 4 j)).filter fun k : ℕ ↦
        distInt ((resonantMultiplierGen α q m y₀ c * α ^ k - (k : ℝ) * (θ / (q : ℝ))) -
          (if c (j - 1) then (1 / 2 : ℝ) else 0)) ≤
        1 / (2 * (α ^ q - 1)) + 1 / (12 * (q : ℝ))).card : ℝ) := by
  set F := (Finset.Icc 1 (q * resonantBlockEnd 4 j)).filter fun k : ℕ ↦
    distInt ((resonantMultiplierGen α q m y₀ c * α ^ k - (k : ℝ) * (θ / (q : ℝ))) -
      (if c (j - 1) then (1 / 2 : ℝ) else 0)) ≤
    1 / (2 * (α ^ q - 1)) + 1 / (12 * (q : ℝ))
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hinj : Function.Injective (fun n : ℕ ↦ q * n) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq h
  have hsub : (resonantBlock 4 j).image (fun n : ℕ ↦ q * n) ⊆ F := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn_bounds := mem_resonantBlock_iff.mp hn
    have hn1 : 1 ≤ n := by lia
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hq hn1, Nat.mul_le_mul_left q hn_bounds.2⟩, ?_⟩
    have hpow : α ^ (q * n) = (α ^ q) ^ n := pow_mul α q n
    have hmul_div : ((q * n : ℕ) : ℝ) * (θ / (q : ℝ)) = (n : ℝ) * θ := by push_cast; field_simp
    rw [hpow, hmul_div]
    exact distInt_resonantMultiplierGen_mul_pow_sub_le_add hq hβ m y₀ c hj hθ hn
  have hcard_nat : resonantBlockLen 4 j ≤ F.card := by
    rw [← card_resonantBlock hj, ← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hsub
  have hgeom := resonantBlockEnd_le_div_mul (R := 4) (j := j) (by decide : 2 ≤ 4)
  have hlhs : 3 / (4 * (q : ℝ)) * ((q * resonantBlockEnd 4 j : ℕ) : ℝ) ≤
      (resonantBlockLen 4 j : ℝ) := by
    have hsimp : 3 / (4 * (q : ℝ)) * ((q * resonantBlockEnd 4 j : ℕ) : ℝ) =
        3 / 4 * (resonantBlockEnd 4 j : ℝ) := by push_cast; field_simp
    rw [hsimp]; norm_num at hgeom; linarith
  exact hlhs.trans (Nat.cast_le.mpr hcard_nat)

private lemma le_resonantBlockEnd_four (j : ℕ) : j ≤ resonantBlockEnd 4 j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [resonantBlockEnd_succ]
    have hpow : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow (j + 1) 4 (by decide)
    lia

private lemma not_eventually_lt_of_infinite_block_le {q : ℕ} (hq : 1 ≤ q) {F : ℕ → ℝ} {L : ℝ}
    {S : Set ℕ} (hS : S.Infinite)
    (hF_lim : Filter.Tendsto F Filter.atTop (nhds L))
    (hF_ge : ∀ j ∈ S, 3 / (4 * (q : ℝ)) ≤ F (q * resonantBlockEnd 4 j))
    (hL : L = 2 / (3 * (q : ℝ))) : False := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hF_lim (1 / (12 * (q : ℝ))) (by positivity)
  obtain ⟨j, hjS, hjN₀⟩ := hS.exists_gt N₀
  have hN_ge : N₀ ≤ q * resonantBlockEnd 4 j := by
    calc
      N₀ ≤ j := hjN₀.le
      _ = 1 * j := (Nat.one_mul j).symm
      _ ≤ q * resonantBlockEnd 4 j := Nat.mul_le_mul hq (le_resonantBlockEnd_four j)
  have hlt := hN₀ (q * resonantBlockEnd 4 j) hN_ge
  rw [Real.dist_eq, hL] at hlt
  have hsum : 2 / (3 * (q : ℝ)) + 1 / (12 * (q : ℝ)) = 3 / (4 * (q : ℝ)) := by field_simp; ring
  linarith [(abs_lt.mp hlt).2, hF_ge j hjS]

private lemma not_isEquidistributedModOne_of_infinite_arc_false {u : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    {ρ : ℝ} (hρ : ρ < 1 / (3 * (q : ℝ))) {S : Set ℕ} (hS : S.Infinite)
    (hS_pos : ∀ j ∈ S, 1 ≤ j)
    (hcount : ∀ j ∈ S,
      3 / (4 * (q : ℝ)) * ((q * resonantBlockEnd 4 j : ℕ) : ℝ) ≤
        (((Finset.Icc 1 (q * resonantBlockEnd 4 j)).filter fun k ↦
          distInt (u k - 0) ≤ ρ).card : ℝ)) :
    ¬ IsEquidistributedModOne u := by
  intro hu
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  set ρ' : ℝ := 1 / (3 * (q : ℝ))
  have hρ'_pos : 0 < ρ' := by positivity
  have hρ'_le : ρ' ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlim1 := (isEquidistributedModOne_iff_Ico u).mp hu 0 ρ' le_rfl hρ'_pos (by linarith)
  have hlim2 := (isEquidistributedModOne_iff_Ico u).mp hu (1 - ρ') 1
    (by linarith) (by linarith) le_rfl
  refine not_eventually_lt_of_infinite_block_le hq hS (hlim1.add hlim2)
    (fun j hjS ↦ ?_) (by ring)
  set N := q * resonantBlockEnd 4 j
  have hN1 : 1 ≤ N := Nat.mul_pos hq (lt_of_lt_of_le Nat.zero_lt_one
    ((hS_pos j hjS).trans (le_resonantBlockEnd_four j)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hcard_le :
      ((Finset.Icc 1 N).filter fun k ↦ distInt (u k - 0) ≤ ρ).card ≤
        ((Finset.Icc 1 N).filter fun k ↦ 0 ≤ Int.fract (u k) ∧ Int.fract (u k) < ρ').card +
        ((Finset.Icc 1 N).filter fun k ↦ 1 - ρ' ≤ Int.fract (u k) ∧ Int.fract (u k) < 1).card := by
    refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hmin : min (Int.fract (u k)) (1 - Int.fract (u k)) < ρ' := by
      rw [← distInt_eq_min_fract]
      simpa only [sub_zero] using hk.2.trans_lt hρ
    rcases min_lt_iff.mp hmin with hlt1 | hlt2
    · exact Or.inl ⟨hk.1, Int.fract_nonneg (u k), hlt1⟩
    · exact Or.inr ⟨hk.1, by linarith, Int.fract_lt_one (u k)⟩
  rw [← add_div, le_div_iff₀ hN_pos]
  exact (hcount j hjS).trans (by exact_mod_cast hcard_le)

private lemma not_isEquidistributedModOne_of_infinite_arc_true {u : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    {ρ : ℝ} (hρ : ρ < 1 / (3 * (q : ℝ))) {S : Set ℕ} (hS : S.Infinite)
    (hS_pos : ∀ j ∈ S, 1 ≤ j)
    (hcount : ∀ j ∈ S,
      3 / (4 * (q : ℝ)) * ((q * resonantBlockEnd 4 j : ℕ) : ℝ) ≤
        (((Finset.Icc 1 (q * resonantBlockEnd 4 j)).filter fun k ↦
          distInt (u k - 1 / 2) ≤ ρ).card : ℝ)) :
    ¬ IsEquidistributedModOne u := by
  intro hu
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  set ρ' : ℝ := 1 / (3 * (q : ℝ))
  have hρ'_pos : 0 < ρ' := by positivity
  have hρ'_le : ρ' ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlim := (isEquidistributedModOne_iff_Ico u).mp hu (1 / 2 - ρ') (1 / 2 + ρ')
    (by linarith) (by linarith) (by linarith)
  refine not_eventually_lt_of_infinite_block_le hq hS hlim (fun j hjS ↦ ?_) (by ring)
  set N := q * resonantBlockEnd 4 j
  have hN1 : 1 ≤ N := Nat.mul_pos hq (lt_of_lt_of_le Nat.zero_lt_one
    ((hS_pos j hjS).trans (le_resonantBlockEnd_four j)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hcard_le :
      ((Finset.Icc 1 N).filter fun k ↦ distInt (u k - 1 / 2) ≤ ρ).card ≤
        ((Finset.Icc 1 N).filter fun k ↦
          1 / 2 - ρ' ≤ Int.fract (u k) ∧ Int.fract (u k) < 1 / 2 + ρ').card := by
    refine Finset.card_le_card fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    set f := Int.fract (u k)
    have hf0 : 0 ≤ f := Int.fract_nonneg (u k)
    have hf1 : f < 1 := Int.fract_lt_one (u k)
    have hf_dist : distInt (f - 1 / 2) < ρ' := by
      have heq : u k - 1 / 2 = (f - 1 / 2) + (⌊u k⌋ : ℝ) := by
        have hfl := Int.fract_add_floor (u k); linarith
      rw [heq, distInt_add_intCast] at hk
      exact hk.2.trans_lt hρ
    obtain ⟨z, hz⟩ := exists_int_distInt_eq (f - 1 / 2)
    rw [hz] at hf_dist
    have hz_bounds := abs_lt.mp hf_dist
    have hz_gt : (-1 : ℤ) < z := by
      exact_mod_cast (show ((-1 : ℤ) : ℝ) < (z : ℝ) by push_cast; linarith)
    have hz_lt : z < (1 : ℤ) := by
      exact_mod_cast (show (z : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
    have hz0 : z = 0 := by lia
    rw [hz0, Int.cast_zero, sub_zero] at hz_bounds
    exact ⟨by linarith [hz_bounds.1], by linarith [hz_bounds.2]⟩
  rw [le_div_iff₀ hN_pos]
  exact (hcount j hjS).trans (by exact_mod_cast hcard_le)

/-- For $q \ge 1$, $2q + 1 < \alpha^q$, and any initial parameters $m \in \mathbb{Z}$,
$y_0 \in \mathbb{R}$, and $c \in \{0, 1\}^{\mathbb{N}}$, the rescaled Cantor-type set $C'_q$ is
contained in the Mendès France spectrum of $n \mapsto \xi \alpha^n$, where
$\xi = \mathrm{resonantMultiplierGen}(\alpha, q, m, y_0, c)$. -/
theorem rescaledResonantCantorSet_subset_mendesFranceSpectrum_gen {α : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hβ : 2 * (q : ℝ) + 1 < α ^ q) (m : ℤ) (y₀ : ℝ) (c : ℕ → Bool) :
    rescaledResonantCantorSet q ⊆
      mendesFranceSpectrum (fun n : ℕ ↦ resonantMultiplierGen α q m y₀ c * α ^ n) := by
  intro θ' hθ'
  have hIoo : θ' ∈ Set.Ioo 0 1 := rescaledResonantCantorSet_subset_Ioo hq hθ'
  have hirr : Irrational θ' := irrational_of_mem_rescaledResonantCantorSet hq hθ'
  rcases hθ' with ⟨θ, hθ, rfl⟩
  rw [mem_mendesFranceSpectrum_iff]
  refine ⟨hIoo, hirr, ?_⟩
  have hinf := infinite_mem_resonantInterval_of_mem_resonantCantorSet (by decide : 3 ≤ 4)
    (resonantKappa_pos hq) hθ
  let S₀ : Set ℕ := {j : ℕ | 1 ≤ j ∧ θ ∈ resonantInterval 4 (resonantKappa q) j ∧
    c (j - 1) = false}
  let S₁ : Set ℕ := {j : ℕ | 1 ≤ j ∧ θ ∈ resonantInterval 4 (resonantKappa q) j ∧
    c (j - 1) = true}
  have hunion : {j : ℕ | 1 ≤ j ∧ θ ∈ resonantInterval 4 (resonantKappa q) j} ⊆ S₀ ∪ S₁ := by
    intro j hj; cases hc : c (j - 1)
    · exact Or.inl ⟨hj.1, hj.2, hc⟩
    · exact Or.inr ⟨hj.1, hj.2, hc⟩
  have hρ := inv_two_mul_pow_sub_one_add_inv_twelve_mul_lt hq hβ
  rcases Set.infinite_union.mp (hinf.mono hunion) with hS₀ | hS₁
  · refine not_isEquidistributedModOne_of_infinite_arc_false hq hρ hS₀ (fun _ hj ↦ hj.1)
      fun j hj ↦ ?_
    have hcnt := three_div_four_mul_le_card_filter_resonantMultiplierGen hq hβ m y₀ c hj.1 hj.2.1
    simpa only [hj.2.2, Bool.false_eq_true, ↓reduceIte] using hcnt
  · refine not_isEquidistributedModOne_of_infinite_arc_true hq hρ hS₁ (fun _ hj ↦ hj.1)
      fun j hj ↦ ?_
    have hcnt := three_div_four_mul_le_card_filter_resonantMultiplierGen hq hβ m y₀ c hj.1 hj.2.1
    simpa only [hj.2.2, ↓reduceIte] using hcnt

/-- Specialization of `Real.rescaledResonantCantorSet_subset_mendesFranceSpectrum_gen` to the
canonical multiplier `Real.resonantMultiplier α q c` ($m = 1, y_0 = 0$). -/
theorem rescaledResonantCantorSet_subset_mendesFranceSpectrum {α : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hβ : 2 * (q : ℝ) + 1 < α ^ q) (c : ℕ → Bool) :
    rescaledResonantCantorSet q ⊆
      mendesFranceSpectrum (fun n : ℕ ↦ resonantMultiplier α q c * α ^ n) := by
  rw [resonantMultiplier_def]
  exact rescaledResonantCantorSet_subset_mendesFranceSpectrum_gen hq hβ 1 0 c

/-! ### Antipodal separation, injectivity of $c \mapsto \xi_c$, and cardinality of $\Xi_\alpha$ -/

/-- Whenever $c_i \ne c'_i$, the target sequences $y^c$ and $y^{c'}$ are antipodal modulo $1$
($\|y_n^c - y_n^{c'}\| = 1/2$) at every index $n$ in the block $B_{i+1}$. -/
theorem distInt_resonantTargetSeq_sub_eq_half (q : ℕ) (y₀ : ℝ) {c c' : ℕ → Bool} {i n : ℕ}
    (hci : c i ≠ c' i) (hn : n ∈ resonantBlock 4 (i + 1)) :
    distInt (resonantTargetSeq q y₀ c n - resonantTargetSeq q y₀ c' n) = 1 / 2 := by
  have hj : 1 ≤ i + 1 := Nat.le_add_left 1 i
  rw [resonantTargetSeq_of_mem_resonantBlock hj hn y₀ c,
    resonantTargetSeq_of_mem_resonantBlock hj hn y₀ c', Nat.add_sub_cancel]
  set x : ℝ := (n : ℝ) * resonantCenter 4 (resonantKappa q) (i + 1)
  set s : ℝ := if c i then (1 / 2 : ℝ) else 0
  set s' : ℝ := if c' i then (1 / 2 : ℝ) else 0
  have hmod : Int.fract (x + s) - Int.fract (x + s') =
      (s - s') - ((⌊x + s⌋ - ⌊x + s'⌋ : ℤ) : ℝ) := by
    have hf1 := Int.fract_add_floor (x + s)
    have hf2 := Int.fract_add_floor (x + s')
    push_cast; linarith
  have hhalf : distInt (1 / 2 : ℝ) = 1 / 2 := by
    rw [distInt_eq_min_fract, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]; norm_num
  rw [hmod, distInt_sub_intCast]
  cases hc : c i <;> cases hc' : c' i
  · exact absurd (hc.trans hc'.symm) hci
  · simp only [s, s', hc, hc', Bool.false_eq_true, ↓reduceIte, zero_sub, distInt_neg, hhalf]
  · simp only [s, s', hc, hc', Bool.false_eq_true, ↓reduceIte, sub_zero, hhalf]
  · exact absurd (hc.trans hc'.symm) hci

/-- For $q \ge 1$ and $2q + 1 < \alpha^q$, the general Tijdeman multiplier map
$c \mapsto \mathrm{resonantMultiplierGen}(\alpha, q, m, y_0, c)$ is injective. -/
theorem injective_resonantMultiplierGen {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) (m : ℤ) (y₀ : ℝ) :
    Function.Injective (resonantMultiplierGen α q m y₀) := by
  intro c c' hξ
  by_contra hne
  obtain ⟨i, hci⟩ := Function.ne_iff.mp hne
  let n := resonantBlockEnd 4 (i + 1)
  have hn : n ∈ resonantBlock 4 (i + 1) := by
    rw [mem_resonantBlock_iff, Nat.add_sub_cancel]
    have hsucc := resonantBlockEnd_succ 4 i
    have hpow : 0 < 4 ^ (i + 1) := by positivity
    exact ⟨by lia, le_rfl⟩
  have hsep := distInt_resonantTargetSeq_sub_eq_half q y₀ hci hn
  set z := resonantMultiplierGen α q m y₀ c * (α ^ q) ^ n
  have hz' : z = resonantMultiplierGen α q m y₀ c' * (α ^ q) ^ n := by dsimp only [z]; rw [hξ]
  have h1 : distInt (resonantTargetSeq q y₀ c n - z) ≤ 1 / (2 * (α ^ q - 1)) := by
    rw [distInt_sub_comm]; exact distInt_resonantMultiplierGen_mul_pow_sub_le hq hβ m y₀ c n
  have h2 : distInt (z - resonantTargetSeq q y₀ c' n) ≤ 1 / (2 * (α ^ q - 1)) := by
    rw [hz']; exact distInt_resonantMultiplierGen_mul_pow_sub_le hq hβ m y₀ c' n
  have htri := distInt_sub_le (resonantTargetSeq q y₀ c n) z (resonantTargetSeq q y₀ c' n)
  have hE := inv_two_mul_pow_sub_one_lt_quarter hq hβ
  linarith

/-- For $q \ge 1$ and $2q + 1 < \alpha^q$, the canonical multiplier map
$c \mapsto \mathrm{resonantMultiplier}(\alpha, q, c)$ is injective. -/
theorem injective_resonantMultiplier {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) :
    Function.Injective (resonantMultiplier α q) :=
  fun _ _ h ↦ injective_resonantMultiplierGen hq hβ 1 0 h

private lemma resonantMultiplierGen_pos {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) {m : ℤ} (hm : 1 ≤ m) {y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (c : ℕ → Bool) : 0 < resonantMultiplierGen α q m y₀ c := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  rw [resonantMultiplierGen_def]
  exact tijdemanLimit_pos (by linarith) hm (by simpa only [resonantTargetSeq_zero] using hy₀)

/-- For $\alpha > 1$, every multiplier in `Real.resonantMultiplierSet α` is strictly positive. -/
theorem resonantMultiplierSet_subset_Ioi {α : ℝ} (hα : 1 < α) :
    resonantMultiplierSet α ⊆ Set.Ioi 0 := by
  rintro _ ⟨c, rfl⟩; rw [resonantMultiplier_def]
  exact resonantMultiplierGen_pos (one_le_resonantExponent hα)
    (two_mul_add_one_lt_pow_resonantExponent hα) (le_refl 1) le_rfl c

/-- For $\alpha > 1$, the multiplier family `Real.resonantMultiplierSet α` has cardinality
$\mathfrak{c}$. -/
theorem mk_resonantMultiplierSet_eq_continuum {α : ℝ} (hα : 1 < α) :
    Cardinal.mk (resonantMultiplierSet α) = Cardinal.continuum := by
  rw [resonantMultiplierSet_def,
    Cardinal.mk_range_eq _ (injective_resonantMultiplier (one_le_resonantExponent hα)
      (two_mul_add_one_lt_pow_resonantExponent hα))]
  simp

/-- For $\alpha > 1$, the multiplier family `Real.resonantMultiplierSet α` has cardinality
$2^{\aleph_0}$. -/
theorem mk_resonantMultiplierSet_eq_two_pow_aleph0 {α : ℝ} (hα : 1 < α) :
    Cardinal.mk (resonantMultiplierSet α) = 2 ^ Cardinal.aleph0 := by
  rw [mk_resonantMultiplierSet_eq_continuum hα, Cardinal.two_power_aleph0]

/-- For $\alpha > 1$ and every $\xi \in \Xi_\alpha$, the rescaled Cantor-type set
$C'_{\mathrm{resonantExponent}(\alpha)}$ is contained in $\mathrm{sp}((\xi \alpha^n)_{n \ge 1})$. -/
theorem rescaledResonantCantorSet_subset_mendesFranceSpectrum_of_mem {α : ℝ} (hα : 1 < α)
    {ξ : ℝ} (hξ : ξ ∈ resonantMultiplierSet α) :
    rescaledResonantCantorSet (resonantExponent α) ⊆
      mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n) := by
  rcases hξ with ⟨c, rfl⟩
  exact rescaledResonantCantorSet_subset_mendesFranceSpectrum (one_le_resonantExponent hα)
    (two_mul_add_one_lt_pow_resonantExponent hα) c

/-! ### Main theorem and negative answer to Bugeaud's problem -/

/-- For every real number $\alpha > 1$, there exist an uncountable set $C \subseteq (0, 1)$ of
irrational numbers and a set $\Xi \subseteq (0, \infty)$ of cardinality $2^{\aleph_0}$ such that
$C \subseteq \mathrm{sp}((\xi \alpha^n)_{n \ge 1})$ for every $\xi \in \Xi$. -/
theorem exists_uncountable_subset_mendesFranceSpectrum_mul_pow {α : ℝ} (hα : 1 < α) :
    ∃ (C Ξ : Set ℝ),
      C ⊆ Set.Ioo 0 1 ∧
      (∀ θ ∈ C, Irrational θ) ∧
      ¬ C.Countable ∧
      Ξ ⊆ Set.Ioi 0 ∧
      Cardinal.mk Ξ = 2 ^ Cardinal.aleph0 ∧
      ∀ ξ ∈ Ξ, C ⊆ mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n) := by
  have hq := one_le_resonantExponent hα
  exact ⟨rescaledResonantCantorSet (resonantExponent α), resonantMultiplierSet α,
    rescaledResonantCantorSet_subset_Ioo hq,
    fun _ hθ ↦ irrational_of_mem_rescaledResonantCantorSet hq hθ,
    not_countable_rescaledResonantCantorSet hq,
    resonantMultiplierSet_subset_Ioi hα,
    mk_resonantMultiplierSet_eq_two_pow_aleph0 hα,
    fun _ hξ ↦ rescaledResonantCantorSet_subset_mendesFranceSpectrum_of_mem hα hξ⟩

/-- For $\alpha > 1$ and every $\xi \in \Xi_\alpha$, the Mendès France spectrum of
$n \mapsto \xi \alpha^n$ is uncountable. -/
theorem not_countable_mendesFranceSpectrum_of_mem_resonantMultiplierSet {α : ℝ} (hα : 1 < α)
    {ξ : ℝ} (hξ : ξ ∈ resonantMultiplierSet α) :
    ¬ (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)).Countable :=
  fun hc ↦ not_countable_rescaledResonantCantorSet (one_le_resonantExponent hα)
    (hc.mono (rescaledResonantCantorSet_subset_mendesFranceSpectrum_of_mem hα hξ))

/-- For $\alpha > 1$ and every $\xi \in \Xi_\alpha$, the Mendès France spectrum of
$n \mapsto \xi \alpha^n$ has the cardinality of the continuum. -/
theorem mk_mendesFranceSpectrum_of_mem_resonantMultiplierSet {α : ℝ} (hα : 1 < α)
    {ξ : ℝ} (hξ : ξ ∈ resonantMultiplierSet α) :
    Cardinal.mk (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)) = Cardinal.continuum := by
  have hlower : Cardinal.continuum ≤ #(mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)) := by
    rw [← mk_rescaledResonantCantorSet_eq_continuum (one_le_resonantExponent hα)]
    exact Cardinal.mk_le_mk_of_subset
      (rescaledResonantCantorSet_subset_mendesFranceSpectrum_of_mem hα hξ)
  exact le_antisymm ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_real) hlower

/-- Per-base refutation of countability: for every real $\alpha > 1$, it is not true that the
Mendès France spectrum of $n \mapsto \xi \alpha^n$ is countable for all nonzero $\xi \in
\mathbb{R}$. -/
theorem not_forall_countable_mendesFranceSpectrum_mul_pow_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ ∀ ξ : ℝ, ξ ≠ 0 → (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)).Countable := by
  intro h
  let ξ := resonantMultiplier α (resonantExponent α) (fun _ ↦ false)
  have hξ_mem : ξ ∈ resonantMultiplierSet α := ⟨fun _ ↦ false, rfl⟩
  have hξ_pos : 0 < ξ := resonantMultiplierSet_subset_Ioi hα hξ_mem
  exact not_countable_mendesFranceSpectrum_of_mem_resonantMultiplierSet hα hξ_mem (h ξ hξ_pos.ne')

/-- Unconditional refutation of countability of exponential Mendès France spectra: it is false that
$\mathrm{sp}((\xi \alpha^n)_{n \ge 1})$ is countable for all $\xi \ne 0$ and $\alpha > 1$. -/
theorem not_forall_countable_mendesFranceSpectrum_mul_pow :
    ¬ ∀ (ξ α : ℝ), ξ ≠ 0 → 1 < α → (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)).Countable :=
  fun h ↦ not_forall_countable_mendesFranceSpectrum_mul_pow_of_one_lt (α := 2) one_lt_two
    fun ξ hξ ↦ h ξ 2 hξ one_lt_two

/-! ### Uniformity in the exponent and across $\alpha > 3$ -/

/-- For a fixed integer $q \ge 1$, the single set `Real.rescaledResonantCantorSet q` is contained
in $\mathrm{sp}((\xi \alpha^n)_{n \ge 1})$ across $2^{\aleph_0}$ positive multipliers $\xi$ for
every real base $\alpha$ satisfying $2q + 1 < \alpha^q$. -/
theorem uniform_rescaledResonantCantorSet_subset_mendesFranceSpectrum {q : ℕ} (hq : 1 ≤ q) :
    ∀ α : ℝ, 2 * (q : ℝ) + 1 < α ^ q →
      Set.range (resonantMultiplier α q) ⊆ Set.Ioi 0 ∧
      Cardinal.mk (Set.range (resonantMultiplier α q)) = 2 ^ Cardinal.aleph0 ∧
      ∀ ξ ∈ Set.range (resonantMultiplier α q),
        rescaledResonantCantorSet q ⊆ mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n) := by
  intro α hβ
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; rw [resonantMultiplier_def]
    exact resonantMultiplierGen_pos hq hβ (le_refl 1) le_rfl c
  · rw [Cardinal.mk_range_eq _ (injective_resonantMultiplier hq hβ), Cardinal.two_power_aleph0]
    simp
  · rintro _ ⟨c, rfl⟩
    exact rescaledResonantCantorSet_subset_mendesFranceSpectrum hq hβ c

/-- Uniformity for $\alpha > 3$: there exists a single uncountable set $C \subseteq (0, 1)$ of
irrational numbers such that for every real $\alpha > 3$, there exists a set $\Xi \subseteq
(0, \infty)$ of cardinality $2^{\aleph_0}$ with $C \subseteq \mathrm{sp}((\xi \alpha^n)_{n \ge 1})$
for all $\xi \in \Xi$. -/
theorem exists_uniform_uncountable_subset_mendesFranceSpectrum_of_three_lt :
    ∃ C : Set ℝ,
      C ⊆ Set.Ioo 0 1 ∧
      (∀ θ ∈ C, Irrational θ) ∧
      ¬ C.Countable ∧
      ∀ α : ℝ, 3 < α →
        ∃ Ξ : Set ℝ,
          Ξ ⊆ Set.Ioi 0 ∧
          Cardinal.mk Ξ = 2 ^ Cardinal.aleph0 ∧
          ∀ ξ ∈ Ξ, C ⊆ mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n) := by
  refine ⟨resonantCantorSet 4 (1 / 16),
    resonantCantorSet_subset_Ioo (by decide : 3 ≤ 4) (by norm_num) (by norm_num),
    fun _ hθ ↦ irrational_of_mem_resonantCantorSet hθ,
    not_countable_resonantCantorSet (by decide : 3 ≤ 4) (by norm_num),
    fun α hα ↦ ?_⟩
  have hβ : 2 * ((1 : ℕ) : ℝ) + 1 < α ^ 1 := by rw [Nat.cast_one, pow_one]; linarith
  obtain ⟨hpos, hcard, hincl⟩ :=
    uniform_rescaledResonantCantorSet_subset_mendesFranceSpectrum (le_refl 1) α hβ
  rw [rescaledResonantCantorSet_one] at hincl
  exact ⟨Set.range (resonantMultiplier α 1), hpos, hcard, hincl⟩

/-! ### Density and Lebesgue nullity of positive counterexamples in $(0, \infty)$ -/

/-- Set $S_\alpha = \{\xi > 0 : \mathrm{sp}((\xi \alpha^n)_{n \ge 1}) \text{ is uncountable}\}$ of
positive multipliers with uncountable Mendès France spectrum for base $\alpha$. -/
def uncountableSpectrumPosSet (α : ℝ) : Set ℝ :=
  {ξ : ℝ | 0 < ξ ∧ ¬ (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)).Countable}

/-- Definitional equality for `Real.uncountableSpectrumPosSet`. -/
theorem uncountableSpectrumPosSet_def (α : ℝ) :
    uncountableSpectrumPosSet α =
      {ξ : ℝ | 0 < ξ ∧ ¬ (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)).Countable} := rfl

@[simp, grind =]
theorem mem_uncountableSpectrumPosSet_iff {α ξ : ℝ} :
    ξ ∈ uncountableSpectrumPosSet α ↔
      0 < ξ ∧ ¬ (mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n)).Countable := Iff.rfl

/-- For $q \ge 1$, $2q + 1 < \alpha^q$, $t \ge 1$, and any $c \in \{0, 1\}^{\mathbb{N}}$, the
multiplier $\xi = \mathrm{resonantMultiplierGen}(\alpha, q, \lfloor t \rfloor, \{t\}, c)$ belongs
to `Real.uncountableSpectrumPosSet α`. -/
theorem resonantMultiplierGen_floor_fract_mem_uncountableSpectrumPosSet {α : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hβ : 2 * (q : ℝ) + 1 < α ^ q) {t : ℝ} (ht : 1 ≤ t) (c : ℕ → Bool) :
    resonantMultiplierGen α q ⌊t⌋ (Int.fract t) c ∈ uncountableSpectrumPosSet α := by
  have hm : (1 : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa only [Int.cast_one] using ht)
  rw [mem_uncountableSpectrumPosSet_iff]
  refine ⟨resonantMultiplierGen_pos hq hβ hm (Int.fract_nonneg t) c, fun hc ↦ ?_⟩
  exact not_countable_rescaledResonantCantorSet hq
    (hc.mono (rescaledResonantCantorSet_subset_mendesFranceSpectrum_gen hq hβ ⌊t⌋ (Int.fract t) c))

/-- For $q \ge 1$, $2q + 1 < \alpha^q$, $t \in \mathbb{R}$, and $c \in \{0, 1\}^{\mathbb{N}}$, the
multiplier $\xi = \mathrm{resonantMultiplierGen}(\alpha, q, \lfloor t \rfloor, \{t\}, c)$ lies
within distance $1 / (2(\alpha^q - 1))$ of $t$. -/
theorem abs_resonantMultiplierGen_floor_fract_sub_le {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) (t : ℝ) (c : ℕ → Bool) :
    |resonantMultiplierGen α q ⌊t⌋ (Int.fract t) c - t| ≤ 1 / (2 * (α ^ q - 1)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hbound := abs_tijdemanLimit_sub_add_le (α := α ^ q) (by linarith) ⌊t⌋
    (resonantTargetSeq q (Int.fract t) c)
  rw [resonantTargetSeq_zero, Int.floor_add_fract] at hbound
  rwa [resonantMultiplierGen_def]

/-- Whenever $q \ge 1$ and $2q + 1 < \alpha^q$, `Real.uncountableSpectrumPosSet α` meets every
closed interval $[a, b] \subseteq [1, \infty)$ of length at least $2 \cdot \frac{1}{2(\alpha^q-1)}$.
-/
theorem nonempty_uncountableSpectrumPosSet_inter_Icc {α : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hβ : 2 * (q : ℝ) + 1 < α ^ q) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a + 2 * (1 / (2 * (α ^ q - 1))) ≤ b) :
    (uncountableSpectrumPosSet α ∩ Set.Icc a b).Nonempty := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  set E : ℝ := 1 / (2 * (α ^ q - 1))
  have hE_pos : 0 < E := one_div_pos.mpr (by linarith)
  set t : ℝ := a + E
  have hmem := resonantMultiplierGen_floor_fract_mem_uncountableSpectrumPosSet hq hβ
    (by linarith : 1 ≤ t) (fun _ ↦ false)
  have habs := abs_le.mp (abs_resonantMultiplierGen_floor_fract_sub_le hq hβ t (fun _ ↦ false))
  exact ⟨_, hmem, ⟨by linarith [habs.1], by linarith [habs.2]⟩⟩

/-- Negative-power scaling invariance $\mathrm{sp}((\alpha^{-k} \eta \alpha^n)_{n \ge 1}) =
\mathrm{sp}((\eta \alpha^n)_{n \ge 1})$ for any nonzero real base $\alpha$, multiplier
$\eta \in \mathbb{R}$, and $k \in \mathbb{N}$. -/
theorem mendesFranceSpectrum_zpow_neg_mul_pow {α : ℝ} (hα : α ≠ 0) (η : ℝ) (k : ℕ) :
    mendesFranceSpectrum (fun n : ℕ ↦ α ^ (-(k : ℤ)) * η * α ^ n) =
      mendesFranceSpectrum (fun n : ℕ ↦ η * α ^ n) := by
  rw [← mendesFranceSpectrum_shift (fun n : ℕ ↦ α ^ (-(k : ℤ)) * η * α ^ n) k]
  congr 1; ext n
  have hpow_ne : α ^ k ≠ 0 := pow_ne_zero k hα
  rw [zpow_neg, zpow_natCast, pow_add]
  calc
    (α ^ k)⁻¹ * η * (α ^ n * α ^ k) = η * ((α ^ k)⁻¹ * α ^ k) * α ^ n := by ring
    _ = η * α ^ n := by rw [inv_mul_cancel₀ hpow_ne, mul_one]

/-- For $\alpha > 0$ and every $k \in \mathbb{N}$, rescaling by $\alpha^{-k}$ preserves
`Real.uncountableSpectrumPosSet α` setwise: $\alpha^{-k} S_\alpha = S_\alpha$. -/
theorem image_zpow_neg_mul_uncountableSpectrumPosSet {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (fun ξ : ℝ ↦ α ^ (-(k : ℤ)) * ξ) '' uncountableSpectrumPosSet α =
      uncountableSpectrumPosSet α := by
  ext ζ
  simp only [Set.mem_image, mem_uncountableSpectrumPosSet_iff]
  constructor
  · rintro ⟨ξ, ⟨hξ_pos, hξ_unc⟩, rfl⟩
    refine ⟨mul_pos (zpow_pos hα _) hξ_pos, ?_⟩
    rwa [mendesFranceSpectrum_zpow_neg_mul_pow hα.ne' ξ k]
  · rintro ⟨hζ_pos, hζ_unc⟩
    have hpow_ne : α ^ k ≠ 0 := pow_ne_zero k hα.ne'
    have hcancel : α ^ (-(k : ℤ)) * (α ^ k * ζ) = ζ := by
      rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
    refine ⟨α ^ k * ζ, ⟨mul_pos (pow_pos hα k) hζ_pos, ?_⟩, hcancel⟩
    have hspec := mendesFranceSpectrum_zpow_neg_mul_pow hα.ne' (α ^ k * ζ) k
    rw [hcancel] at hspec
    rwa [← hspec]

/-- Density in $(0, \infty)$: for every $\alpha > 1$, $t > 0$, and $\varepsilon > 0$, there exists
$\xi \in S_\alpha$ with $|\xi - t| < \varepsilon$. -/
theorem exists_mem_uncountableSpectrumPosSet_abs_sub_lt {α : ℝ} (hα : 1 < α) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) :
    ∃ ξ ∈ uncountableSpectrumPosSet α, |ξ - t| < ε := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hq := one_le_resonantExponent hα
  have hβ := two_mul_add_one_lt_pow_resonantExponent hα
  have hq1 : (1 : ℝ) ≤ (resonantExponent α : ℝ) := Nat.one_le_cast.mpr hq
  set E : ℝ := 1 / (2 * (α ^ resonantExponent α - 1))
  have hE_pos : 0 < E := one_div_pos.mpr (by linarith)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hα).eventually_gt_atTop
    (max (1 / t) (E / ε))).exists
  have hpow_pos : 0 < α ^ k := pow_pos hα_pos k
  have ht_scaled : 1 ≤ α ^ k * t := by
    have hmul := (div_lt_iff₀ ht).mp ((le_max_left _ _).trans_lt hk); linarith
  have hE_scaled : (α ^ k)⁻¹ * E < ε := by
    have hmul := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
    rw [inv_mul_eq_div, div_lt_iff₀ hpow_pos]; linarith
  let η := resonantMultiplierGen α (resonantExponent α) ⌊α ^ k * t⌋ (Int.fract (α ^ k * t))
    (fun _ ↦ false)
  have hη_mem := resonantMultiplierGen_floor_fract_mem_uncountableSpectrumPosSet hq hβ ht_scaled
    (fun _ ↦ false)
  have hη_dist : |η - α ^ k * t| ≤ E :=
    abs_resonantMultiplierGen_floor_fract_sub_le hq hβ (α ^ k * t) (fun _ ↦ false)
  let ξ := α ^ (-(k : ℤ)) * η
  have hξ_mem : ξ ∈ uncountableSpectrumPosSet α := by
    rw [← image_zpow_neg_mul_uncountableSpectrumPosSet hα_pos k]
    exact ⟨η, hη_mem, rfl⟩
  have hξ_diff : ξ - t = (α ^ k)⁻¹ * (η - α ^ k * t) := by
    dsimp only [ξ]; rw [zpow_neg, zpow_natCast]; field_simp [hpow_pos.ne']
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [hξ_diff, abs_mul, abs_of_pos (inv_pos.mpr hpow_pos)]
  exact (mul_le_mul_of_nonneg_left hη_dist (inv_nonneg.mpr hpow_pos.le)).trans_lt hE_scaled

/-- For every real base $\alpha > 1$, the set of positive multipliers with uncountable Mendès
France spectrum is dense in $(0, \infty)$. -/
theorem Ioi_subset_closure_uncountableSpectrumPosSet {α : ℝ} (hα : 1 < α) :
    Set.Ioi (0 : ℝ) ⊆ closure (uncountableSpectrumPosSet α) := by
  intro t ht; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨ξ, hξ, hdist⟩ := exists_mem_uncountableSpectrumPosSet_abs_sub_lt hα ht hε
  exact ⟨ξ, hξ, by rwa [Real.dist_eq, abs_sub_comm]⟩

/-- For every real base $\alpha > 1$, the set of positive multipliers with uncountable Mendès
France spectrum has Lebesgue measure zero. -/
theorem volume_uncountableSpectrumPosSet_eq_zero {α : ℝ} (hα : 1 < α) :
    MeasureTheory.volume (uncountableSpectrumPosSet α) = 0 := by
  have hae := MeasureTheory.ae_iff.mp (ae_mendesFranceSpectrum_mul_pow_eq_empty hα)
  refine MeasureTheory.measure_mono_null (fun ξ hξ ↦ ?_) hae
  intro (heq : mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n) = ∅)
  exact hξ.2 (heq ▸ Set.countable_empty)

/-! ### Concrete intended-domain benchmarks on the golden ratio -/

/-- Concrete instantiation on the irrational quadratic Pisot base $\varphi = (1 + \sqrt{5}) / 2$
(`Real.goldenRatio`): although $\mathrm{sp}((\varphi^n)_{n \ge 1}) = \emptyset$ at $\xi = 1$, there
exist an uncountable irrational set $C \subseteq (0, 1)$ and $2^{\aleph_0}$ positive multipliers
$\xi \in \Xi$ with $C \subseteq \mathrm{sp}((\xi \varphi^n)_{n \ge 1})$. -/
theorem exists_uncountable_subset_mendesFranceSpectrum_goldenRatio_pow :
    ∃ (C Ξ : Set ℝ),
      C ⊆ Set.Ioo 0 1 ∧
      (∀ θ ∈ C, Irrational θ) ∧
      ¬ C.Countable ∧
      Ξ ⊆ Set.Ioi 0 ∧
      Cardinal.mk Ξ = 2 ^ Cardinal.aleph0 ∧
      ∀ ξ ∈ Ξ, C ⊆ mendesFranceSpectrum (fun n : ℕ ↦ ξ * goldenRatio ^ n) :=
  exists_uncountable_subset_mendesFranceSpectrum_mul_pow one_lt_goldenRatio

/-- Positive multipliers $\xi > 0$ for which $\mathrm{sp}((\xi \varphi^n)_{n \ge 1})$ is
uncountable lie densely in $(0, \infty)$. -/
theorem Ioi_subset_closure_uncountableSpectrumPosSet_goldenRatio :
    Set.Ioi (0 : ℝ) ⊆ closure (uncountableSpectrumPosSet goldenRatio) :=
  Ioi_subset_closure_uncountableSpectrumPosSet one_lt_goldenRatio

/-- Positive multipliers $\xi > 0$ for which $\mathrm{sp}((\xi \varphi^n)_{n \ge 1})$ is
uncountable form a Lebesgue null set. -/
theorem volume_uncountableSpectrumPosSet_goldenRatio_eq_zero :
    MeasureTheory.volume (uncountableSpectrumPosSet goldenRatio) = 0 :=
  volume_uncountableSpectrumPosSet_eq_zero one_lt_goldenRatio

end Real

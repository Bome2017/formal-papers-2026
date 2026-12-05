module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, "Characterisations of
   Kullback--Leibler approximation by finite Gaussian mixtures", arXiv:2604.10899,
   https://arxiv.org/abs/2604.10899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10899.CountableScaleClass
public import Papers.arxiv_2604_10899.LogMomentClasses

import Mathlib.Analysis.PSeries

/-!
# Tent-Comb Counterexample Separating Finite Log-Moment and Countable-Scale Classes

This module constructs the one-dimensional tent-comb probability density $f_\natural$ on
$\mathbb{R}^1$ and proves that $f_\natural$ belongs to the bounded and finite log-moment classes
$\mathcal{F}_\infty$ and $\mathcal{F}_{\mathrm{Ent}}$, has finite second moment (and hence admits
arbitrarily accurate Kullback–Leibler approximation by finite Gaussian mixtures), yet lies outside
the countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$, formalized in Lean with
standard axioms.

## Main declarations

- **Tent-comb construction**: `tentWidth`, `tentCount`, `tentCenter`, `tentPeak`, `tentBlock`,
  `tentUnnormDensity`, `tentNormConst`, and `tentCombDensity`, together with their `_def` and
  `@[simp, grind =]` `_apply` unfolding APIs.
- **Regularity, normalization, and moments**: `continuous_tentUnnormDensity`,
  `tentUnnormDensity_pos`, `tentUnnormDensity_le_two`, `integrable_tentUnnormDensity`,
  `tentNormConst_pos`, `continuous_tentCombDensity`, `tentCombDensity_pos`,
  `isProbDensity_tentCombDensity`, `tentCombDensity_mem_boundedClass`,
  `tentCombDensity_mem_entClass`, `hasFiniteSecondMoment_tentCombDensity`, and
  `iInf_densityKL_tentCombDensity_eq_zero`.
- **Separation from support-aware classes**: `tentCombDensity_notMem_cssaClass`,
  `tentCombDensity_notMem_fssaClass`, `tentCombDensity_counterexample`,
  `exists_mem_entClass_notMem_cssaClass`, `not_entClass_subset_cssaClass`, and
  `not_boundedClass_subset_cssaClass`.

## Source correspondence

- Separation of $\mathcal{F}_{\mathrm{Ent}}$ from $\mathcal{F}_{\mathrm{CSSA}}$
  (`\label{prop:Ent-not-Scnt}` in `arXiv:2604.10899v1`): `tentWidth`, `tentCount`, `tentCenter`,
  `tentPeak`, `tentBlock`, `tentUnnormDensity`, `tentNormConst`, `tentCombDensity`,
  `isProbDensity_tentCombDensity`, `tentCombDensity_mem_boundedClass`,
  `tentCombDensity_mem_entClass`, `hasFiniteSecondMoment_tentCombDensity`,
  `iInf_densityKL_tentCombDensity_eq_zero`, `tentCombDensity_notMem_cssaClass`,
  `tentCombDensity_counterexample`, `exists_mem_entClass_notMem_cssaClass`, and
  `not_entClass_subset_cssaClass`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Construction and evaluation APIs of the tent-comb density -/

/-- Scale width $w_n = \exp(-n^4)$ of the individual tent peaks in the $n$-th block. -/
noncomputable def tentWidth (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) ^ 4))

/-- Unfolding equation for `tentWidth`. -/
theorem tentWidth_def (n : ℕ) :
    tentWidth n = Real.exp (-((n : ℝ) ^ 4)) := by
  rfl

/-- Number of tent peaks $N_n = \lceil \exp(n^4) / (32 n^4) \rceil$ in the $n$-th block. -/
noncomputable def tentCount (n : ℕ) : ℕ :=
  ⌈Real.exp ((n : ℝ) ^ 4) / (32 * (n : ℝ) ^ 4)⌉₊

/-- Unfolding equation for `tentCount`. -/
theorem tentCount_def (n : ℕ) :
    tentCount n = ⌈Real.exp ((n : ℝ) ^ 4) / (32 * (n : ℝ) ^ 4)⌉₊ := by
  rfl

/-- Center coordinate $c_{n,k} = n + (4k + 2) w_n$ of the $k$-th tent peak in the $n$-th block. -/
noncomputable def tentCenter (n k : ℕ) : ℝ :=
  (n : ℝ) + (4 * (k : ℝ) + 2) * tentWidth n

/-- Unfolding equation for `tentCenter`. -/
theorem tentCenter_def (n k : ℕ) :
    tentCenter n k = (n : ℝ) + (4 * (k : ℝ) + 2) * tentWidth n := by
  rfl

/-- Individual unit-height tent function
$\psi_{n,k}(x) = \max\{1 - |x_0 - c_{n,k}| / w_n, 0\}$ on $\mathbb{R}^1$. -/
noncomputable def tentPeak (n k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max (1 - |x 0 - tentCenter n k| / tentWidth n) 0

/-- Unfolding equation for `tentPeak`. -/
theorem tentPeak_def (n k : ℕ) :
    tentPeak n k = fun x : EuclideanSpace ℝ (Fin 1) ↦
      max (1 - |x 0 - tentCenter n k| / tentWidth n) 0 := by
  rfl

/-- Pointwise evaluation of `tentPeak`. -/
@[simp, grind =]
theorem tentPeak_apply (n k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    tentPeak n k x = max (1 - |x 0 - tentCenter n k| / tentWidth n) 0 := by
  rfl

/-- Finite sum $h_n(x) = \sum_{k=0}^{N_n - 1} \psi_{n,k}(x)$ of tent peaks in the $n$-th block. -/
noncomputable def tentBlock (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑ k ∈ Finset.range (tentCount n), tentPeak n k x

/-- Unfolding equation for `tentBlock`. -/
theorem tentBlock_def (n : ℕ) :
    tentBlock n = fun x : EuclideanSpace ℝ (Fin 1) ↦
      ∑ k ∈ Finset.range (tentCount n), tentPeak n k x := by
  rfl

/-- Pointwise evaluation of `tentBlock`. -/
@[simp, grind =]
theorem tentBlock_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    tentBlock n x = ∑ k ∈ Finset.range (tentCount n), tentPeak n k x := by
  rfl

/-- Unnormalized tent-comb profile $\nu(x) = \exp(-x_0^4) + \sum_{n=2}^\infty h_n(x)$ on
$\mathbb{R}^1$. -/
noncomputable def tentUnnormDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-((x 0) ^ 4)) + ∑' m : ℕ, tentBlock (m + 2) x

/-- Unfolding equation for `tentUnnormDensity`. -/
theorem tentUnnormDensity_def :
    tentUnnormDensity = fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-((x 0) ^ 4)) + ∑' m : ℕ, tentBlock (m + 2) x := by
  rfl

/-- Pointwise evaluation of `tentUnnormDensity`. -/
@[simp, grind =]
theorem tentUnnormDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    tentUnnormDensity x = Real.exp (-((x 0) ^ 4)) + ∑' m : ℕ, tentBlock (m + 2) x := by
  rfl

/-- Normalization constant $Z_\natural = \int_{\mathbb{R}^1} \nu(x)\,\mathrm{d}x$ of the tent-comb
profile. -/
noncomputable def tentNormConst : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 1), tentUnnormDensity x

/-- Unfolding equation for `tentNormConst`. -/
theorem tentNormConst_def :
    tentNormConst = ∫ x : EuclideanSpace ℝ (Fin 1), tentUnnormDensity x := by
  rfl

/-- Normalized tent-comb probability density $f_\natural(x) = Z_\natural^{-1} \nu(x)$ on
$\mathbb{R}^1$. -/
noncomputable def tentCombDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  tentNormConst⁻¹ * tentUnnormDensity x

/-- Unfolding equation for `tentCombDensity`. -/
theorem tentCombDensity_def :
    tentCombDensity = fun x : EuclideanSpace ℝ (Fin 1) ↦
      tentNormConst⁻¹ * tentUnnormDensity x := by
  rfl

/-- Pointwise evaluation of `tentCombDensity`. -/
@[simp, grind =]
theorem tentCombDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    tentCombDensity x = tentNormConst⁻¹ * tentUnnormDensity x := by
  rfl

/-! ### Scale, count, support disjointness, and local finiteness -/

private lemma tentWidth_pos (n : ℕ) : 0 < tentWidth n := by
  rw [tentWidth_def]
  exact Real.exp_pos _

private lemma tentWidth_le_inv_add_one (n : ℕ) :
    tentWidth n ≤ 1 / ((n : ℝ) ^ 4 + 1) := by
  rw [tentWidth_def, Real.exp_neg, one_div]
  have h1 : 0 < (n : ℝ) ^ 4 + 1 := by positivity
  have h2 : (n : ℝ) ^ 4 + 1 ≤ Real.exp ((n : ℝ) ^ 4) := Real.add_one_le_exp _
  exact inv_anti₀ h1 h2

private lemma tentWidth_le_inv_pow {n : ℕ} (hn : 1 ≤ n) :
    tentWidth n ≤ 1 / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  exact (tentWidth_le_inv_add_one n).trans
    (one_div_le_one_div_of_le hn_pos (by linarith))

private lemma exp_mul_tentWidth (n : ℕ) :
    Real.exp ((n : ℝ) ^ 4) * tentWidth n = 1 := by
  rw [tentWidth_def, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma one_div_le_tentCount_mul_tentWidth {n : ℕ} (hn : 1 ≤ n) :
    1 / (32 * (n : ℝ) ^ 4) ≤ (tentCount n : ℝ) * tentWidth n := by
  have hn_pos : (0 : ℝ) < 32 * (n : ℝ) ^ 4 := by positivity
  have hceil : Real.exp ((n : ℝ) ^ 4) / (32 * (n : ℝ) ^ 4) ≤ (tentCount n : ℝ) := by
    rw [tentCount_def]
    exact Nat.le_ceil _
  calc
    1 / (32 * (n : ℝ) ^ 4)
      = (Real.exp ((n : ℝ) ^ 4) / (32 * (n : ℝ) ^ 4)) * tentWidth n := by
          rw [div_mul_eq_mul_div, exp_mul_tentWidth]
    _ ≤ (tentCount n : ℝ) * tentWidth n :=
          mul_le_mul_of_nonneg_right hceil (tentWidth_pos n).le

private lemma tentCount_mul_tentWidth_lt {n : ℕ} (hn : 1 ≤ n) :
    (tentCount n : ℝ) * tentWidth n < 1 / (32 * (n : ℝ) ^ 4) + tentWidth n := by
  have hn_pos : (0 : ℝ) < 32 * (n : ℝ) ^ 4 := by positivity
  have hceil : (tentCount n : ℝ) < Real.exp ((n : ℝ) ^ 4) / (32 * (n : ℝ) ^ 4) + 1 := by
    rw [tentCount_def]
    exact Nat.ceil_lt_add_one (by positivity)
  calc
    (tentCount n : ℝ) * tentWidth n
      < (Real.exp ((n : ℝ) ^ 4) / (32 * (n : ℝ) ^ 4) + 1) * tentWidth n :=
          mul_lt_mul_of_pos_right hceil (tentWidth_pos n)
    _ = 1 / (32 * (n : ℝ) ^ 4) + tentWidth n := by
          rw [add_mul, one_mul, div_mul_eq_mul_div, exp_mul_tentWidth]

private lemma four_mul_tentCount_mul_tentWidth_lt_quarter {n : ℕ} (hn : 2 ≤ n) :
    4 * (tentCount n : ℝ) * tentWidth n < 1 / 4 := by
  have hn1 : 1 ≤ n := by omega
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hn_real 4
  have hw17 : tentWidth n ≤ 1 / 17 :=
    (tentWidth_le_inv_add_one n).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hdiv : 1 / (8 * (n : ℝ) ^ 4) ≤ 1 / 128 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlt := tentCount_mul_tentWidth_lt hn1
  have hmul : 4 * ((tentCount n : ℝ) * tentWidth n) <
      1 / (8 * (n : ℝ) ^ 4) + 4 * tentWidth n := by
    have h4 := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 4)
    have halg : 4 * (1 / (32 * (n : ℝ) ^ 4) + tentWidth n) =
        1 / (8 * (n : ℝ) ^ 4) + 4 * tentWidth n := by ring
    linarith
  linarith

private lemma tentCount_mul_tentWidth_le_two_div_pow_four {n : ℕ} (hn : 1 ≤ n) :
    (tentCount n : ℝ) * tentWidth n ≤ 2 / (n : ℝ) ^ 4 := by
  have hlt := (tentCount_mul_tentWidth_lt hn).le
  have hw := tentWidth_le_inv_pow hn
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have h32 : 1 / (32 * (n : ℝ) ^ 4) ≤ 1 / (n : ℝ) ^ 4 :=
    one_div_le_one_div_of_le hn4_pos (by linarith)
  calc
    (tentCount n : ℝ) * tentWidth n
      ≤ 1 / (32 * (n : ℝ) ^ 4) + tentWidth n := hlt
    _ ≤ 1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 := add_le_add h32 hw
    _ = 2 / (n : ℝ) ^ 4 := by ring

/-- Support cube $S_{n,k} = [n + (4k + 1) w_n, n + (4k + 3) w_n]$ of `tentPeak n k`. -/
private noncomputable def tentSupport (n k : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedCube (fun _ : Fin 1 ↦ tentCenter n k - tentWidth n) (2 * tentWidth n)

private lemma mem_tentSupport_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ tentSupport n k ↔
      x 0 ∈ Set.Icc ((n : ℝ) + (4 * (k : ℝ) + 1) * tentWidth n)
        ((n : ℝ) + (4 * (k : ℝ) + 3) * tentWidth n) := by
  simp only [tentSupport, mem_closedCube_iff]
  have hL : tentCenter n k - tentWidth n = (n : ℝ) + (4 * (k : ℝ) + 1) * tentWidth n := by
    rw [tentCenter_def]; ring
  have hR : tentCenter n k - tentWidth n + 2 * tentWidth n =
      (n : ℝ) + (4 * (k : ℝ) + 3) * tentWidth n := by
    rw [tentCenter_def]; ring
  constructor
  · intro hx
    have hx0 := hx 0
    rwa [hR, hL] at hx0
  · intro hx i
    rw [Subsingleton.elim i 0, hR, hL]
    exact hx

private lemma continuous_tentPeak (n k : ℕ) : Continuous (tentPeak n k) := by
  rw [tentPeak_def]
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  fun_prop

private lemma tentPeak_nonneg (n k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ tentPeak n k x :=
  le_max_right _ _

private lemma tentPeak_le_one (n k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    tentPeak n k x ≤ 1 := by
  rw [tentPeak_apply]
  have hdiv : 0 ≤ |x 0 - tentCenter n k| / tentWidth n :=
    div_nonneg (abs_nonneg _) (tentWidth_pos n).le
  exact max_le (by linarith) zero_le_one

private lemma tentPeak_eq_zero_of_notMem_tentSupport {n k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ tentSupport n k) : tentPeak n k x = 0 := by
  rw [mem_tentSupport_iff] at hx
  have hw := tentWidth_pos n
  have habs : tentWidth n < |x 0 - tentCenter n k| := by
    rw [lt_abs, tentCenter_def]
    by_contra! hle
    exact hx ⟨by linarith [hle.2], by linarith [hle.1]⟩
  have hgt : 1 < |x 0 - tentCenter n k| / tentWidth n := (one_lt_div hw).2 habs
  rw [tentPeak_apply]
  exact max_eq_right (by linarith)

private lemma pairwise_disjoint_tentSupport (n : ℕ) :
    Pairwise (fun k₁ k₂ : ℕ ↦ Disjoint (tentSupport n k₁) (tentSupport n k₂)) := by
  intro k₁ k₂ hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)).symm
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_tentSupport_iff] at hx₁ hx₂
  have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hw := tentWidth_pos n
  have hgap : (n : ℝ) + (4 * (k₁ : ℝ) + 3) * tentWidth n <
      (n : ℝ) + (4 * (k₂ : ℝ) + 1) * tentWidth n := by nlinarith
  linarith [hx₁.2, hx₂.1]

private lemma continuous_tentBlock (n : ℕ) : Continuous (tentBlock n) := by
  rw [tentBlock_def]
  have hpeak : ∀ k : ℕ, Continuous (tentPeak n k) := continuous_tentPeak n
  fun_prop

private lemma tentBlock_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ tentBlock n x :=
  Finset.sum_nonneg fun k _ ↦ tentPeak_nonneg n k x

private lemma tentBlock_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    tentBlock n x ≤ 1 := by
  classical
  rw [tentBlock_apply]
  by_cases hex : ∃ k ∈ Finset.range (tentCount n), x ∈ tentSupport n k
  · obtain ⟨k₀, hk₀_mem, hx_k₀⟩ := hex
    rw [Finset.sum_eq_single k₀
      (fun k _ hne ↦ tentPeak_eq_zero_of_notMem_tentSupport fun hx_k ↦
        (pairwise_disjoint_tentSupport n hne.symm).le_bot ⟨hx_k₀, hx_k⟩)
      (fun hnot ↦ (hnot hk₀_mem).elim)]
    exact tentPeak_le_one n k₀ x
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk ↦ tentPeak_eq_zero_of_notMem_tentSupport (hex k hk)]
    exact zero_le_one

private lemma tentBlock_eq_zero_of_notMem_blockInterval {n : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∉ Set.Icc (n : ℝ) ((n : ℝ) + 4 * (tentCount n : ℝ) * tentWidth n)) :
    tentBlock n x = 0 := by
  rw [tentBlock_apply]
  refine Finset.sum_eq_zero fun k hk ↦ tentPeak_eq_zero_of_notMem_tentSupport fun hmem ↦ hx ?_
  rw [Finset.mem_range] at hk
  rw [mem_tentSupport_iff] at hmem
  have hk_le : (k : ℝ) + 1 ≤ (tentCount n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hw := (tentWidth_pos n).le
  exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩

private lemma tentBlock_eq_zero_of_notMem_quarter {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∉ Set.Icc (n : ℝ) ((n : ℝ) + 1 / 4)) :
    tentBlock n x = 0 := by
  refine tentBlock_eq_zero_of_notMem_blockInterval fun hmem ↦ hx ?_
  have hlt := four_mul_tentCount_mul_tentWidth_lt_quarter hn
  exact ⟨hmem.1, by linarith [hmem.2]⟩

private lemma not_mem_quarter_of_ne {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) {t : ℝ}
    (h₁ : t ∈ Set.Icc ((m₁ + 2 : ℕ) : ℝ) (((m₁ + 2 : ℕ) : ℝ) + 1 / 4)) :
    t ∉ Set.Icc ((m₂ + 2 : ℕ) : ℝ) (((m₂ + 2 : ℕ) : ℝ) + 1 / 4) := by
  intro h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : ((m₁ + 2 : ℕ) : ℝ) + 1 ≤ ((m₂ + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hlt 2)
    linarith [h₁.2, h₂.1]
  · have hm : ((m₂ + 2 : ℕ) : ℝ) + 1 ≤ ((m₁ + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hgt 2)
    linarith [h₂.2, h₁.1]

private lemma tentBlock_shift_eq_zero_of_ne {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂)
    {x : EuclideanSpace ℝ (Fin 1)} (h₁ : tentBlock (m₁ + 2) x ≠ 0) :
    tentBlock (m₂ + 2) x = 0 := by
  have hx₁ : x 0 ∈ Set.Icc ((m₁ + 2 : ℕ) : ℝ) (((m₁ + 2 : ℕ) : ℝ) + 1 / 4) := by
    by_contra hnot
    exact h₁ (tentBlock_eq_zero_of_notMem_quarter (by omega) hnot)
  exact tentBlock_eq_zero_of_notMem_quarter (by omega) (not_mem_quarter_of_ne hne hx₁)

private lemma tsum_tentBlock_shift_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ ∑' m : ℕ, tentBlock (m + 2) x :=
  tsum_nonneg fun m ↦ tentBlock_nonneg (m + 2) x

private lemma tsum_tentBlock_shift_le_one (x : EuclideanSpace ℝ (Fin 1)) :
    (∑' m : ℕ, tentBlock (m + 2) x) ≤ 1 := by
  classical
  by_cases hex : ∃ m : ℕ, tentBlock (m + 2) x ≠ 0
  · obtain ⟨m₀, hm₀⟩ := hex
    rw [tsum_eq_single m₀ fun m hne ↦ tentBlock_shift_eq_zero_of_ne hne.symm hm₀]
    exact tentBlock_le_one (m₀ + 2) x
  · push Not at hex
    simp_rw [hex, tsum_zero]
    exact zero_le_one

private lemma tsum_tentBlock_shift_eq_of_mem_Icc (m : ℕ) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∈ Set.Icc ((m + 2 : ℕ) : ℝ) (((m + 2 : ℕ) : ℝ) + 1 / 4)) :
    (∑' j : ℕ, tentBlock (j + 2) x) = tentBlock (m + 2) x :=
  tsum_eq_single m fun j hj ↦
    tentBlock_eq_zero_of_notMem_quarter (by omega) (not_mem_quarter_of_ne hj.symm hx)

/-- The unnormalized tent-comb profile `tentUnnormDensity` is continuous on $\mathbb{R}^1$. -/
theorem continuous_tentUnnormDensity : Continuous tentUnnormDensity := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := exists_nat_gt (x₀ 0)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < (M : ℝ)}
  have hU_open : IsOpen U := isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
  have hx₀U : x₀ ∈ U := hM
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    Real.exp (-((x 0) ^ 4)) + ∑ m ∈ Finset.range M, tentBlock (m + 2) x
  have hg_cont : Continuous g := by
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hblk : ∀ m : ℕ, Continuous (tentBlock (m + 2)) := fun m ↦ continuous_tentBlock (m + 2)
    have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ∑ m ∈ Finset.range M, tentBlock (m + 2) x) := by fun_prop
    exact (Real.continuous_exp.comp (hx0.pow 4).neg).add hsum
  refine (hg_cont.continuousAt (x := x₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hx₀U] with x hx
  have htsum_eq : (∑' m : ℕ, tentBlock (m + 2) x) =
      ∑ m ∈ Finset.range M, tentBlock (m + 2) x := by
    refine tsum_eq_sum fun m hm ↦
      tentBlock_eq_zero_of_notMem_quarter (n := m + 2) (by omega) fun hmem ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    have hle : (M : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ m + 2)
    have hlt : x 0 < (M : ℝ) := hx
    linarith [hmem.1]
  dsimp [g]
  rw [← htsum_eq, ← tentUnnormDensity_apply]

private lemma exp_neg_pow_four_le_tentUnnormDensity (x : EuclideanSpace ℝ (Fin 1)) :
    Real.exp (-((x 0) ^ 4)) ≤ tentUnnormDensity x := by
  rw [tentUnnormDensity_apply]
  linarith [tsum_tentBlock_shift_nonneg x]

/-- The unnormalized tent-comb profile `tentUnnormDensity` is strictly positive everywhere on
$\mathbb{R}^1$. -/
theorem tentUnnormDensity_pos (x : EuclideanSpace ℝ (Fin 1)) :
    0 < tentUnnormDensity x :=
  (Real.exp_pos _).trans_le (exp_neg_pow_four_le_tentUnnormDensity x)

/-- The unnormalized tent-comb profile `tentUnnormDensity` is bounded above by $2$ everywhere on
$\mathbb{R}^1$. -/
theorem tentUnnormDensity_le_two (x : EuclideanSpace ℝ (Fin 1)) :
    tentUnnormDensity x ≤ 2 := by
  rw [tentUnnormDensity_apply]
  have hexp : Real.exp (-((x 0) ^ 4)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  linarith [tsum_tentBlock_shift_le_one x]

/-! ### Integrability, normalization, finite second moment, and class memberships -/

private lemma norm_sq_eq_apply_zero_sq (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sq_nonneg _)]

private lemma exp_neg_pow_four_le_const_mul_isotropic (x : EuclideanSpace ℝ (Fin 1)) :
    Real.exp (-((x 0) ^ 4)) ≤
      (Real.exp 1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) * isotropicGaussianPDF 1 x := by
  have hexp_le : -((x 0) ^ 4) ≤ 1 - (x 0) ^ 2 / 2 := by
    nlinarith [sq_nonneg ((x 0) ^ 2 - 1 / 4)]
  have h1 := Real.exp_le_exp.2 hexp_le
  rw [sub_eq_add_neg, Real.exp_add] at h1
  have hiso := isotropicGaussianPDF_eq (d := 1) one_pos x
  rw [one_pow, mul_one, mul_one, norm_sq_eq_apply_zero_sq, Nat.cast_one] at hiso
  have hrpow_cancel :
      (2 * Real.pi) ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ ((-1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hiso' : isotropicGaussianPDF 1 x =
      (2 * Real.pi) ^ ((-1 : ℝ) / 2) * Real.exp (-(x 0) ^ 2 / 2) := by
    simpa [neg_div] using hiso
  calc
    Real.exp (-((x 0) ^ 4))
      ≤ Real.exp 1 * Real.exp (-((x 0) ^ 2 / 2)) := h1
    _ = Real.exp 1 * Real.exp (-(x 0) ^ 2 / 2) := by rw [neg_div]
    _ = (Real.exp 1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) *
          ((2 * Real.pi) ^ ((-1 : ℝ) / 2) * Real.exp (-(x 0) ^ 2 / 2)) := by
        linear_combination -Real.exp 1 * Real.exp (-(x 0) ^ 2 / 2) * hrpow_cancel
    _ = (Real.exp 1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) * isotropicGaussianPDF 1 x := by
        rw [hiso']

private lemma integrable_exp_neg_pow_four :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-((x 0) ^ 4))) volume := by
  have hg_prob := isProbDensity_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass (d := 1) one_pos)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-((x 0) ^ 4))) := by
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    exact Real.continuous_exp.comp (hx0.pow 4).neg
  refine (hg_prob.integrable.const_mul
    (Real.exp 1 * (2 * Real.pi) ^ ((1 : ℝ) / 2))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_pow_four_le_const_mul_isotropic x

private lemma integrable_norm_sq_mul_exp_neg_pow_four :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * Real.exp (-((x 0) ^ 4))) volume := by
  have hg_mem := isotropicGaussianPDF_mem_gmmClass (d := 1) one_pos
  have hg_mom : Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * isotropicGaussianPDF 1 x) volume :=
    (hasFiniteSecondMoment_def _).1 (hasFiniteSecondMoment_of_densityKL_lt_top
      (isProbDensity_of_mem_gmmClass hg_mem) hg_mem (by simp))
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * Real.exp (-((x 0) ^ 4))) := by
    have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    exact (continuous_norm.pow 2).mul (Real.continuous_exp.comp (hx0.pow 4).neg)
  set C₀ : ℝ := Real.exp 1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)
  refine (hg_mom.const_mul C₀).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hle := mul_le_mul_of_nonneg_left (exp_neg_pow_four_le_const_mul_isotropic x) (sq_nonneg ‖x‖)
  linarith

private lemma lintegral_tentPeak_le (n k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (tentPeak n k x)) ≤ ENNReal.ofReal (2 * tentWidth n) := by
  have hpt : ∀ x, ENNReal.ofReal (tentPeak n k x) ≤
      (tentSupport n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    by_cases hx : x ∈ tentSupport n k
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_one.2 (tentPeak_le_one n k x)
    · rw [indicator_of_notMem hx, tentPeak_eq_zero_of_notMem_tentSupport hx, ENNReal.ofReal_zero]
  calc
    (∫⁻ x, ENNReal.ofReal (tentPeak n k x))
      ≤ ∫⁻ x, (tentSupport n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := lintegral_mono hpt
    _ = volume (tentSupport n k) :=
          lintegral_indicator_one (measurableSet_closedCube _ _)
    _ = ENNReal.ofReal (2 * tentWidth n) := by
          rw [tentSupport, volume_closedCube _ (mul_nonneg zero_le_two (tentWidth_pos n).le),
            pow_one]

private lemma lintegral_tentBlock_le (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (tentBlock n x)) ≤
      ENNReal.ofReal (2 * (tentCount n : ℝ) * tentWidth n) := by
  have hsum_eq : ∀ x, ENNReal.ofReal (tentBlock n x) =
      ∑ k ∈ Finset.range (tentCount n), ENNReal.ofReal (tentPeak n k x) := fun x ↦ by
    rw [tentBlock_apply, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ tentPeak_nonneg n k x]
  simp_rw [hsum_eq]
  rw [lintegral_finsetSum _ fun k _ ↦ (continuous_tentPeak n k).measurable.ennreal_ofReal]
  calc
    (∑ k ∈ Finset.range (tentCount n), ∫⁻ x, ENNReal.ofReal (tentPeak n k x))
      ≤ ∑ _k ∈ Finset.range (tentCount n), ENNReal.ofReal (2 * tentWidth n) :=
          Finset.sum_le_sum fun k _ ↦ lintegral_tentPeak_le n k
    _ = ENNReal.ofReal (2 * (tentCount n : ℝ) * tentWidth n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring

private lemma two_mul_tentCount_mul_tentWidth_nonneg (n : ℕ) :
    0 ≤ 2 * (tentCount n : ℝ) * tentWidth n :=
  mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (tentWidth_pos n).le

private lemma summable_block_area_weighted :
    Summable (fun m : ℕ ↦
      (((m + 2 : ℕ) : ℝ) + 1) ^ 2 * (2 * (tentCount (m + 2) : ℝ) * tentWidth (m + 2))) := by
  have hp2 : Summable (fun m : ℕ ↦ 16 * (1 / ((m + 2 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
      (add_left_injective 2)).mul_left 16
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (sq_nonneg _) (two_mul_tentCount_mul_tentWidth_nonneg (m + 2)))
    (fun m ↦ ?_) hp2
  set n : ℕ := m + 2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have h2 : 2 * (tentCount n : ℝ) * tentWidth n ≤ 4 / (n : ℝ) ^ 4 := by
    have hcw := tentCount_mul_tentWidth_le_two_div_pow_four (n := n) (by omega)
    linear_combination 2 * hcw
  calc
    (((n : ℝ) + 1) ^ 2) * (2 * (tentCount n : ℝ) * tentWidth n)
      ≤ (4 * (n : ℝ) ^ 2) * (4 / (n : ℝ) ^ 4) :=
        mul_le_mul h1 h2 (two_mul_tentCount_mul_tentWidth_nonneg n) (by positivity)
    _ = 16 * (1 / (n : ℝ) ^ 2) := by
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
        ring

private lemma ofReal_mul_tsum_tentBlock_shift (w : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ENNReal.ofReal (w x * ∑' m : ℕ, tentBlock (m + 2) x) =
      ∑' m : ℕ, ENNReal.ofReal (w x * tentBlock (m + 2) x) := by
  classical
  by_cases hex : ∃ m : ℕ, tentBlock (m + 2) x ≠ 0
  · obtain ⟨m₀, hm₀⟩ := hex
    rw [tsum_eq_single m₀ fun m hne ↦ tentBlock_shift_eq_zero_of_ne hne.symm hm₀,
      tsum_eq_single m₀ fun m hne ↦ by
        rw [tentBlock_shift_eq_zero_of_ne hne.symm hm₀, mul_zero, ENNReal.ofReal_zero]]
  · push Not at hex
    simp_rw [hex, mul_zero, ENNReal.ofReal_zero, tsum_zero, mul_zero, ENNReal.ofReal_zero]

private lemma continuous_tsum_tentBlock_shift :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∑' m : ℕ, tentBlock (m + 2) x) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∑' m : ℕ, tentBlock (m + 2) x) =
      fun x ↦ tentUnnormDensity x - Real.exp (-((x 0) ^ 4)) := by
    ext x; rw [tentUnnormDensity_apply]; ring
  rw [heq]
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  exact continuous_tentUnnormDensity.sub (Real.continuous_exp.comp (hx0.pow 4).neg)

private lemma integrable_tsum_tentBlock_shift :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ∑' m : ℕ, tentBlock (m + 2) x) volume := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    continuous_tsum_tentBlock_shift.aestronglyMeasurable
    (ae_of_all _ tsum_tentBlock_shift_nonneg)).1 ?_
  have hpt : ∀ x, ENNReal.ofReal (∑' m : ℕ, tentBlock (m + 2) x) =
      ∑' m : ℕ, ENNReal.ofReal (tentBlock (m + 2) x) := fun x ↦ by
    simpa using ofReal_mul_tsum_tentBlock_shift (fun _ ↦ 1) x
  simp_rw [hpt]
  rw [lintegral_tsum fun m ↦ (continuous_tentBlock (m + 2)).measurable.ennreal_ofReal.aemeasurable]
  have hsum_real : Summable (fun m : ℕ ↦ 2 * (tentCount (m + 2) : ℝ) * tentWidth (m + 2)) :=
    Summable.of_nonneg_of_le (fun m ↦ two_mul_tentCount_mul_tentWidth_nonneg (m + 2))
      (fun m ↦ le_mul_of_one_le_left (two_mul_tentCount_mul_tentWidth_nonneg (m + 2))
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 2)]))
      summable_block_area_weighted
  refine ((tsum_le_tsum fun m ↦ lintegral_tentBlock_le (m + 2)).trans_lt ?_).ne
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ two_mul_tentCount_mul_tentWidth_nonneg (m + 2)) hsum_real]
  exact ENNReal.ofReal_lt_top

/-- The unnormalized tent-comb profile `tentUnnormDensity` is Lebesgue integrable on $\mathbb{R}^1$.
-/
theorem integrable_tentUnnormDensity : Integrable tentUnnormDensity volume := by
  rw [tentUnnormDensity_def]
  exact integrable_exp_neg_pow_four.add integrable_tsum_tentBlock_shift

/-- The normalization constant `tentNormConst` is strictly positive. -/
theorem tentNormConst_pos : 0 < tentNormConst := by
  rw [tentNormConst_def]
  set Q₀ : Set (EuclideanSpace ℝ (Fin 1)) := closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_closedCube _ 1
  have hQ₀_vol : (volume Q₀).toReal = 1 := by
    rw [volume_closedCube _ zero_le_one, one_pow, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hlow : ∀ x ∈ Q₀, Real.exp (-1) ≤ tentUnnormDensity x := fun x hx ↦ by
    rcases mem_closedCube_iff.1 hx 0 with ⟨hx0, hx1⟩
    rw [zero_add] at hx1
    have hpow : (x 0) ^ 4 ≤ 1 := by
      calc
        (x 0) ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
        _ = 1 := one_pow 4
    exact (Real.exp_le_exp.2 (neg_le_neg hpow)).trans (exp_neg_pow_four_le_tentUnnormDensity x)
  calc
    0 < Real.exp (-1) := Real.exp_pos _
    _ = ∫ _x in Q₀, Real.exp (-1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hQ₀_vol, one_mul]
    _ ≤ ∫ x in Q₀, tentUnnormDensity x :=
          setIntegral_mono_on
            (integrableOn_const (hs := (isCompact_closedCube _ 1).measure_lt_top.ne))
            integrable_tentUnnormDensity.integrableOn hQ₀_meas hlow
    _ ≤ ∫ x, tentUnnormDensity x :=
          setIntegral_le_integral integrable_tentUnnormDensity
            (ae_of_all _ fun x ↦ (tentUnnormDensity_pos x).le)

/-- The normalized tent-comb density `tentCombDensity` is continuous on $\mathbb{R}^1$. -/
theorem continuous_tentCombDensity : Continuous tentCombDensity := by
  rw [tentCombDensity_def]
  exact continuous_const.mul continuous_tentUnnormDensity

/-- The normalized tent-comb density `tentCombDensity` is strictly positive everywhere on
$\mathbb{R}^1$. -/
theorem tentCombDensity_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < tentCombDensity x := by
  rw [tentCombDensity_apply]
  exact mul_pos (inv_pos.2 tentNormConst_pos) (tentUnnormDensity_pos x)

/-- The normalized tent-comb function `tentCombDensity` is a valid probability density on
$\mathbb{R}^1$. -/
theorem isProbDensity_tentCombDensity : IsProbDensity tentCombDensity := by
  rw [isProbDensity_def]
  refine ⟨continuous_tentCombDensity.measurable, fun x ↦ (tentCombDensity_pos x).le, ?_⟩
  rw [tentCombDensity_def, integral_const_mul, ← tentNormConst_def,
    inv_mul_cancel₀ tentNormConst_pos.ne']

/-- The tent-comb density `tentCombDensity` belongs to the bounded continuous strictly positive
density class $\mathcal{F}_\infty$ on $\mathbb{R}^1$. -/
theorem tentCombDensity_mem_boundedClass : tentCombDensity ∈ boundedClass 1 := by
  refine mem_boundedClass_iff.2 ⟨isProbDensity_tentCombDensity, continuous_tentCombDensity,
    tentCombDensity_pos, ?_⟩
  refine (memLp_top_of_bound continuous_tentCombDensity.aestronglyMeasurable
    (tentNormConst⁻¹ * 2) (ae_of_all _ fun x ↦ ?_)).eLpNorm_lt_top
  rw [Real.norm_of_nonneg (tentCombDensity_pos x).le, tentCombDensity_apply]
  exact mul_le_mul_of_nonneg_left (tentUnnormDensity_le_two x) (inv_nonneg.2 tentNormConst_pos.le)

/-- The tent-comb density `tentCombDensity` belongs to the finite log-moment class
$\mathcal{F}_{\mathrm{Ent}}$ on $\mathbb{R}^1$. -/
theorem tentCombDensity_mem_entClass : tentCombDensity ∈ entClass 1 :=
  boundedClass_subset_entClass 1 tentCombDensity_mem_boundedClass

private lemma norm_sq_mul_tentBlock_le {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 * tentBlock n x ≤ ((n : ℝ) + 1) ^ 2 * tentBlock n x := by
  by_cases hx : x 0 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1 / 4)
  · rw [norm_sq_eq_apply_zero_sq]
    have hx0 : 0 ≤ x 0 := by linarith [hx.1, (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    have hx1 : x 0 ≤ (n : ℝ) + 1 := by linarith [hx.2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 2) (tentBlock_nonneg n x)
  · rw [tentBlock_eq_zero_of_notMem_quarter hn hx, mul_zero, mul_zero]

private lemma integrable_norm_sq_mul_tsum_tentBlock_shift :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * ∑' m : ℕ, tentBlock (m + 2) x) volume := by
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * ∑' m : ℕ, tentBlock (m + 2) x) :=
    (continuous_norm.pow 2).mul continuous_tsum_tentBlock_shift
  refine (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (tsum_tentBlock_shift_nonneg x))).1 ?_
  simp_rw [ofReal_mul_tsum_tentBlock_shift (fun x ↦ ‖x‖ ^ 2)]
  have hmeas_term : ∀ m : ℕ,
      AEMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (‖x‖ ^ 2 * tentBlock (m + 2) x)) volume :=
    fun m ↦ ((continuous_norm.pow 2).measurable.mul
      (continuous_tentBlock (m + 2)).measurable).ennreal_ofReal.aemeasurable
  rw [lintegral_tsum hmeas_term]
  have hterm_le : ∀ m : ℕ,
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * tentBlock (m + 2) x)) ≤
        ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) ^ 2 *
          (2 * (tentCount (m + 2) : ℝ) * tentWidth (m + 2))) := fun m ↦ by
    have hpt : ∀ x, ENNReal.ofReal (‖x‖ ^ 2 * tentBlock (m + 2) x) ≤
        ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (tentBlock (m + 2) x) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (norm_sq_mul_tentBlock_le (by omega) x)
    calc
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * tentBlock (m + 2) x))
        ≤ ∫⁻ x, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) ^ 2) *
            ENNReal.ofReal (tentBlock (m + 2) x) := lintegral_mono hpt
      _ = ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) ^ 2) *
            ∫⁻ x, ENNReal.ofReal (tentBlock (m + 2) x) :=
          lintegral_const_mul _ (continuous_tentBlock (m + 2)).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) ^ 2) *
            ENNReal.ofReal (2 * (tentCount (m + 2) : ℝ) * tentWidth (m + 2)) :=
          mul_le_mul_right (lintegral_tentBlock_le (m + 2)) _
      _ = ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) + 1) ^ 2 *
            (2 * (tentCount (m + 2) : ℝ) * tentWidth (m + 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  refine ((tsum_le_tsum hterm_le).trans_lt ?_).ne
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg (sq_nonneg _) (two_mul_tentCount_mul_tentWidth_nonneg (m + 2)))
    summable_block_area_weighted]
  exact ENNReal.ofReal_lt_top

/-- The tent-comb density `tentCombDensity` has finite second moment on $\mathbb{R}^1$. -/
theorem hasFiniteSecondMoment_tentCombDensity : HasFiniteSecondMoment tentCombDensity := by
  rw [hasFiniteSecondMoment_def]
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * tentUnnormDensity x) volume := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 * tentUnnormDensity x) =
        fun x ↦ ‖x‖ ^ 2 * Real.exp (-((x 0) ^ 4)) +
          ‖x‖ ^ 2 * ∑' m : ℕ, tentBlock (m + 2) x := by
      ext x; rw [tentUnnormDensity_apply]; ring
    rw [heq]
    exact integrable_norm_sq_mul_exp_neg_pow_four.add integrable_norm_sq_mul_tsum_tentBlock_shift
  refine (hint.const_mul tentNormConst⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [tentCombDensity_apply]
  ring

/-- Because `tentCombDensity` lies in `entClass 1` and has finite second moment, its
Kullback–Leibler infimum over finite Gaussian mixtures on $\mathbb{R}^1$ vanishes. -/
theorem iInf_densityKL_tentCombDensity_eq_zero :
    (⨅ g ∈ gmmClass 1, densityKL tentCombDensity g) = 0 :=
  (iInf_densityKL_eq_zero_iff_of_mem_entClass tentCombDensity_mem_entClass).2
    hasFiniteSecondMoment_tentCombDensity

/-! ### Central high-density subsets and exclusion from support-aware classes -/

/-- Central sub-interval $J_{n,k} = [c_{n,k} - w_n / 2, c_{n,k} + w_n / 2]$ of length $w_n$ inside
the tent support $S_{n,k}$. -/
private noncomputable def tentCentralInterval (n k : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedCube (fun _ : Fin 1 ↦ tentCenter n k - tentWidth n / 2) (tentWidth n)

private lemma mem_tentCentralInterval_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ tentCentralInterval n k ↔
      x 0 ∈ Set.Icc (tentCenter n k - tentWidth n / 2) (tentCenter n k + tentWidth n / 2) := by
  simp only [tentCentralInterval, mem_closedCube_iff]
  have hR : tentCenter n k - tentWidth n / 2 + tentWidth n =
      tentCenter n k + tentWidth n / 2 := by ring
  constructor
  · intro hx
    simpa [hR] using hx 0
  · intro hx i
    rw [Subsingleton.elim i 0, hR]
    exact hx

private lemma tentCentralInterval_subset_tentSupport (n k : ℕ) :
    tentCentralInterval n k ⊆ tentSupport n k := by
  intro x hx
  rw [mem_tentCentralInterval_iff] at hx
  rw [mem_tentSupport_iff]
  rw [tentCenter_def] at hx
  have hw := (tentWidth_pos n).le
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma half_le_tentPeak_of_mem_tentCentralInterval {n k : ℕ}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ tentCentralInterval n k) :
    (1 / 2 : ℝ) ≤ tentPeak n k x := by
  rw [mem_tentCentralInterval_iff] at hx
  have hw := tentWidth_pos n
  have habs : |x 0 - tentCenter n k| ≤ tentWidth n / 2 :=
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiv : |x 0 - tentCenter n k| / tentWidth n ≤ 1 / 2 := by
    calc
      |x 0 - tentCenter n k| / tentWidth n
        ≤ (tentWidth n / 2) / tentWidth n := div_le_div_of_nonneg_right habs hw.le
      _ = 1 / 2 := by
            have hne := hw.ne'
            field_simp
  rw [tentPeak_apply]
  exact le_trans (by linarith) (le_max_left _ _)

/-- Union $H_n = \bigcup_{k=0}^{N_n - 1} J_{n,k}$ of the central high-density intervals in block
$n$. -/
private noncomputable def tentHighSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ k : Fin (tentCount n), tentCentralInterval n k.val

private lemma measurableSet_tentHighSet (n : ℕ) : MeasurableSet (tentHighSet n) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_closedCube _ _

private lemma tentHighSet_subset_quarter {n : ℕ} (hn : 2 ≤ n) :
    tentHighSet n ⊆ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1 / 4)} := by
  intro x hx
  rcases mem_iUnion.1 hx with ⟨k, hxk⟩
  have hsup := mem_tentSupport_iff.1 (tentCentralInterval_subset_tentSupport n k.val hxk)
  have hk_le : (k.val : ℝ) + 1 ≤ (tentCount n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hw := (tentWidth_pos n).le
  have hlt := four_mul_tentCount_mul_tentWidth_lt_quarter hn
  exact ⟨by nlinarith [hsup.1], by nlinarith [hsup.2]⟩

private lemma pairwise_disjoint_tentHighSet_shift :
    Pairwise (fun m₁ m₂ : ℕ ↦ Disjoint (tentHighSet (m₁ + 2)) (tentHighSet (m₂ + 2))) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact not_mem_quarter_of_ne hne
    (tentHighSet_subset_quarter (by omega) hx₁) (tentHighSet_subset_quarter (by omega) hx₂)

private lemma half_le_tentUnnormDensity_of_mem_tentHighSet (m : ℕ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ tentHighSet (m + 2)) :
    (1 / 2 : ℝ) ≤ tentUnnormDensity x := by
  rcases mem_iUnion.1 hx with ⟨k, hxk⟩
  have hpeak := half_le_tentPeak_of_mem_tentCentralInterval hxk
  have hblock : tentPeak (m + 2) k.val x ≤ tentBlock (m + 2) x := by
    rw [tentBlock_apply]
    exact Finset.single_le_sum (fun j _ ↦ tentPeak_nonneg (m + 2) j x)
      (Finset.mem_range.2 k.isLt)
  have htsum : tentBlock (m + 2) x = ∑' j : ℕ, tentBlock (j + 2) x :=
    (tsum_tentBlock_shift_eq_of_mem_Icc m (tentHighSet_subset_quarter (by omega) hx)).symm
  rw [tentUnnormDensity_apply, ← htsum]
  linarith [Real.exp_pos (-((x 0) ^ 4))]

private lemma volume_tentHighSet_ge {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (1 / (32 * (n : ℝ) ^ 4)) ≤ volume (tentHighSet n) := by
  have hdisj : Pairwise (fun i j : Fin (tentCount n) ↦
      Disjoint (tentCentralInterval n i.val) (tentCentralInterval n j.val)) :=
    fun i j hij ↦ (pairwise_disjoint_tentSupport n (Fin.val_ne_of_ne hij)).mono
      (tentCentralInterval_subset_tentSupport n i.val)
      (tentCentralInterval_subset_tentSupport n j.val)
  have hvol : volume (tentHighSet n) = ENNReal.ofReal ((tentCount n : ℝ) * tentWidth n) := by
    rw [tentHighSet, measure_iUnion hdisj (fun _ ↦ measurableSet_closedCube _ _), tsum_fintype]
    have hterm : ∀ k : Fin (tentCount n),
        volume (tentCentralInterval n k.val) = ENNReal.ofReal (tentWidth n) := fun k ↦ by
      rw [tentCentralInterval, volume_closedCube _ (tentWidth_pos n).le, pow_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hvol]
  exact ENNReal.ofReal_le_ofReal (one_div_le_tentCount_mul_tentWidth hn)

private lemma densityMeasure_tentHighSet_ge (m : ℕ) :
    ENNReal.ofReal ((64 * tentNormConst)⁻¹ * (((m + 2 : ℕ) : ℝ) ^ 4)⁻¹) ≤
      densityMeasure tentCombDensity (tentHighSet (m + 2)) := by
  set n : ℕ := m + 2
  rw [densityMeasure_apply tentCombDensity (measurableSet_tentHighSet n)]
  have hpt : ∀ x ∈ tentHighSet n,
      ENNReal.ofReal ((2 * tentNormConst)⁻¹) ≤ ENNReal.ofReal (tentCombDensity x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tentCombDensity_apply]
    have hhalf := half_le_tentUnnormDensity_of_mem_tentHighSet m hx
    have hpos := tentNormConst_pos
    calc
      (2 * tentNormConst)⁻¹ = tentNormConst⁻¹ * (1 / 2) := by ring
      _ ≤ tentNormConst⁻¹ * tentUnnormDensity x :=
            mul_le_mul_of_nonneg_left hhalf (inv_nonneg.2 hpos.le)
  calc
    ENNReal.ofReal ((64 * tentNormConst)⁻¹ * ((n : ℝ) ^ 4)⁻¹)
      = ENNReal.ofReal ((2 * tentNormConst)⁻¹) * ENNReal.ofReal (1 / (32 * (n : ℝ) ^ 4)) := by
          have hpos : 0 ≤ (2 * tentNormConst)⁻¹ := inv_nonneg.2 (by linarith [tentNormConst_pos])
          rw [← ENNReal.ofReal_mul hpos]
          congr 1; ring
    _ ≤ ENNReal.ofReal ((2 * tentNormConst)⁻¹) * volume (tentHighSet n) :=
          mul_le_mul_right (volume_tentHighSet_ge (by omega)) _
    _ = ∫⁻ _x in tentHighSet n, ENNReal.ofReal ((2 * tentNormConst)⁻¹) := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ x in tentHighSet n, ENNReal.ofReal (tentCombDensity x) :=
          lintegral_mono_ae ((ae_restrict_mem (measurableSet_tentHighSet n)).mono hpt)

/-- When a closed cube `closedCube a r` of side length `r > 2 * tentWidth (m + 2)` contains a point
`y ∈ tentCentralInterval (m + 2) k` (`k < tentCount (m + 2)`), it must also contain a point `z` in
an adjacent inter-tent gap inside `[m + 2, m + 2 + 1 / 4]`, where every block vanishes and
`tentUnnormDensity z ≤ exp (-(m + 2)^4)`. -/
private lemma exists_gap_point_in_closedCube (m : ℕ) {k : ℕ} (hk : k < tentCount (m + 2))
    {a : Fin 1 → ℝ} {r : ℝ} (hr : 2 * tentWidth (m + 2) < r)
    {y : EuclideanSpace ℝ (Fin 1)} (hyJ : y ∈ tentCentralInterval (m + 2) k)
    (hyC : y ∈ closedCube a r) :
    ∃ z ∈ closedCube a r, tentUnnormDensity z ≤ Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 4)) := by
  set n : ℕ := m + 2
  have hw_pos : 0 < tentWidth n := tentWidth_pos n
  have hr_pos : 0 < r := (mul_pos zero_lt_two hw_pos).trans hr
  rcases mem_closedCube_iff.1 hyC 0 with ⟨hy_a0, hy_ar⟩
  rcases mem_tentCentralInterval_iff.1 hyJ with ⟨hy_c1, hy_c2⟩
  rw [tentCenter_def] at hy_c1 hy_c2
  have hk_le : (k : ℝ) + 1 ≤ (tentCount n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hquarter := four_mul_tentCount_mul_tentWidth_lt_quarter (n := n) (by omega)
  have hex_z₀ : ∃ z₀ : ℝ,
      z₀ ∈ Set.Icc (a 0) (a 0 + r) ∧
      z₀ ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1 / 4) ∧
      ∀ j < tentCount n,
        z₀ ∉ Set.Icc ((n : ℝ) + (4 * (j : ℝ) + 1) * tentWidth n)
          ((n : ℝ) + (4 * (j : ℝ) + 3) * tentWidth n) := by
    have hcases : a 0 < (n : ℝ) + (4 * (k : ℝ) + 1) * tentWidth n ∨
        (n : ℝ) + (4 * (k : ℝ) + 3) * tentWidth n < a 0 + r := by
      by_contra! hboth
      linarith [hboth.1, hboth.2]
    rcases hcases with hleft | hright
    · set z₀ : ℝ := max (a 0) ((n : ℝ) + (4 * (k : ℝ) + 1 / 2) * tentWidth n)
      have hz₀_ge : (n : ℝ) + (4 * (k : ℝ) + 1 / 2) * tentWidth n ≤ z₀ := le_max_right _ _
      have hz₀_lt : z₀ < (n : ℝ) + (4 * (k : ℝ) + 1) * tentWidth n :=
        max_lt hleft (by nlinarith)
      refine ⟨z₀, ⟨le_max_left _ _, max_le (by linarith) (by nlinarith)⟩,
        ⟨by nlinarith, by nlinarith⟩, fun j _ hj_mem ↦ ?_⟩
      rcases lt_or_ge j k with hjk | hkj
      · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
        nlinarith [hj_mem.2]
      · have hkj' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
        nlinarith [hj_mem.1]
    · set z₀ : ℝ := min (a 0 + r) ((n : ℝ) + (4 * (k : ℝ) + 7 / 2) * tentWidth n)
      have hz₀_le : z₀ ≤ (n : ℝ) + (4 * (k : ℝ) + 7 / 2) * tentWidth n := min_le_right _ _
      have hz₀_gt : (n : ℝ) + (4 * (k : ℝ) + 3) * tentWidth n < z₀ :=
        lt_min hright (by nlinarith)
      refine ⟨z₀, ⟨le_min (by linarith) (by nlinarith), min_le_left _ _⟩,
        ⟨by nlinarith, by nlinarith⟩, fun j _ hj_mem ↦ ?_⟩
      rcases le_or_gt j k with hjk | hkj
      · have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        nlinarith [hj_mem.2]
      · have hkj1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
        nlinarith [hj_mem.1]
  obtain ⟨z₀, hz₀_cube, hz₀_Icc, hz₀_gap⟩ := hex_z₀
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ z₀)
  have hz0 : z 0 = z₀ := rfl
  have hzC : z ∈ closedCube a r := by
    rw [mem_closedCube_iff]
    intro i
    rw [Subsingleton.elim i 0, hz0]
    exact hz₀_cube
  have hblock_n : tentBlock n z = 0 := by
    rw [tentBlock_apply]
    refine Finset.sum_eq_zero fun j hj ↦ tentPeak_eq_zero_of_notMem_tentSupport fun hmem ↦ ?_
    rw [mem_tentSupport_iff, hz0] at hmem
    exact hz₀_gap j (Finset.mem_range.1 hj) hmem
  have htsum_z : (∑' j : ℕ, tentBlock (j + 2) z) = 0 := by
    rw [tsum_tentBlock_shift_eq_of_mem_Icc m (hz0 ▸ hz₀_Icc), hblock_n]
  refine ⟨z, hzC, ?_⟩
  rw [tentUnnormDensity_apply, htsum_z, add_zero, hz0]
  exact Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ (by positivity) hz₀_Icc.1 4))

private lemma oscillation_add_scale_ge_on_tentHighSet
    {Y : Set (EuclideanSpace ℝ (Fin 1))} (hY_meas : MeasurableSet Y)
    (hp_pos : 0 < pieceMass tentCombDensity Y) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin 1))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin 1))} {M : ℕ}
    (hw : IsFssaWitness (normalizedPieceDensity tentCombDensity Y) r C h A0 A M)
    (m : ℕ) {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ Y ∩ tentHighSet (m + 2)) :
    ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) ≤
      logOscillation (normalizedPieceDensity tentCombDensity Y) (C y) y +
        ENNReal.ofReal (Real.posLog (1 / r)) := by
  set f := tentCombDensity
  set f_ℓ := normalizedPieceDensity f Y
  set n : ℕ := m + 2
  have hf_ℓ_prob : IsProbDensity f_ℓ :=
    isProbDensity_normalizedPieceDensity isProbDensity_tentCombDensity hY_meas hp_pos
  rcases (isFssaWitness_def f_ℓ r C h A0 A M).1 hw with ⟨_, _, ⟨hr_pos, hCy, _, _⟩, _⟩
  have hy_supp : y ∈ posSupport f_ℓ := by
    rw [posSupport_normalizedPieceDensity hp_pos]
    exact ⟨hy.1, mem_posSupport_iff.2 (tentCombDensity_pos y)⟩
  obtain ⟨hyC, hC_cube⟩ := hCy y hy_supp
  rcases le_or_gt r (2 * tentWidth n) with hr_le | hr_gt
  · have hdiv_ge : Real.exp ((n : ℝ) ^ 4) / 2 ≤ 1 / r := by
      calc
        Real.exp ((n : ℝ) ^ 4) / 2
          = 1 / (2 * tentWidth n) := by
              rw [tentWidth_def, Real.exp_neg, one_div, mul_inv_rev, inv_inv, div_eq_mul_inv]
        _ ≤ 1 / r := one_div_le_one_div_of_le hr_pos hr_le
    have hexp_pos : 0 < Real.exp ((n : ℝ) ^ 4) / 2 := by positivity
    have hlog_eq : Real.log (Real.exp ((n : ℝ) ^ 4) / 2) = (n : ℝ) ^ 4 - Real.log 2 := by
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
    have hlog_le : (n : ℝ) ^ 4 - Real.log 2 ≤ Real.posLog (1 / r) := by
      rw [← hlog_eq, Real.posLog_def]
      exact (Real.log_le_log hexp_pos hdiv_ge).trans (le_max_right 0 _)
    exact (ENNReal.ofReal_le_ofReal hlog_le).trans le_add_self
  · by_cases hinf : 0 < sInf (f_ℓ '' C y)
    · obtain ⟨_, a, hC_eq⟩ := (isClosedCube_def r (C y)).1 hC_cube
      rcases mem_iUnion.1 hy.2 with ⟨k, hyk⟩
      obtain ⟨z, hza, hz_bound⟩ :=
        exists_gap_point_in_closedCube m k.isLt hr_gt hyk (hC_eq ▸ hyC)
      have hzC : z ∈ C y := hC_eq.symm ▸ hza
      have hbdd : BddBelow (f_ℓ '' C y) :=
        ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hf_ℓ_prob.nonneg w⟩
      have hinf_le_fz : sInf (f_ℓ '' C y) ≤ f_ℓ z := csInf_le hbdd ⟨z, hzC, rfl⟩
      have hfz_pos : 0 < f_ℓ z := hinf.trans_le hinf_le_fz
      have hzY : z ∈ Y := by
        by_contra hnotY
        have hzero : f_ℓ z = 0 := by simp [f_ℓ, normalizedPieceDensity_apply, hnotY]
        linarith
      set κ : ℝ := (pieceMass f Y)⁻¹ * tentNormConst⁻¹
      have hκ_pos : 0 < κ := mul_pos (inv_pos.2 hp_pos) (inv_pos.2 tentNormConst_pos)
      have hfy_eq : f_ℓ y = κ * tentUnnormDensity y := by
        simp [f_ℓ, f, κ, normalizedPieceDensity_apply, hy.1, mul_assoc]
      have hfz_eq : f_ℓ z = κ * tentUnnormDensity z := by
        simp [f_ℓ, f, κ, normalizedPieceDensity_apply, hzY, mul_assoc]
      have hy_half : (1 / 2 : ℝ) ≤ tentUnnormDensity y :=
        half_le_tentUnnormDensity_of_mem_tentHighSet m hy.2
      have hnu_z_pos : 0 < tentUnnormDensity z := tentUnnormDensity_pos z
      have hratio_ge : Real.exp ((n : ℝ) ^ 4) / 2 ≤ f_ℓ y / sInf (f_ℓ '' C y) := by
        calc
          Real.exp ((n : ℝ) ^ 4) / 2
            = (1 / 2) / Real.exp (-((n : ℝ) ^ 4)) := by
                rw [Real.exp_neg, div_inv_eq_mul, mul_comm, div_eq_mul_one_div]
          _ ≤ (1 / 2) / tentUnnormDensity z :=
                div_le_div_of_nonneg_left (by positivity) hnu_z_pos hz_bound
          _ ≤ tentUnnormDensity y / tentUnnormDensity z :=
                div_le_div_of_nonneg_right hy_half hnu_z_pos.le
          _ = f_ℓ y / f_ℓ z := by
                rw [hfy_eq, hfz_eq, mul_div_mul_left _ _ hκ_pos.ne']
          _ ≤ f_ℓ y / sInf (f_ℓ '' C y) :=
                div_le_div_of_nonneg_left (hf_ℓ_prob.nonneg y) hinf hinf_le_fz
      have hlog_le : (n : ℝ) ^ 4 - Real.log 2 ≤ Real.log (f_ℓ y / sInf (f_ℓ '' C y)) := by
        rw [← Real.log_exp ((n : ℝ) ^ 4), ← Real.log_div (Real.exp_pos _).ne' two_ne_zero]
        exact Real.log_le_log (by positivity) hratio_ge
      rw [logOscillation_of_pos hinf]
      exact (ENNReal.ofReal_le_ofReal hlog_le).trans le_self_add
    · rw [logOscillation_of_not_pos hinf, top_add]
      exact le_top

private lemma piece_tsum_tentHighSet_le
    {Y : Set (EuclideanSpace ℝ (Fin 1))} (hY_meas : MeasurableSet Y) {r : ℝ}
    {C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1))}
    {h : ℕ → ℝ} {A0 : ℕ → Set (EuclideanSpace ℝ (Fin 1))}
    {A : (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin 1))} {M : ℕ}
    (hpiece : 0 < pieceMass tentCombDensity Y →
      IsFssaWitness (normalizedPieceDensity tentCombDensity Y) r C h A0 A M) :
    (∑' m : ℕ, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
        densityMeasure tentCombDensity (Y ∩ tentHighSet (m + 2))) ≤
      ENNReal.ofReal (pieceMass tentCombDensity Y) *
        (∫⁻ y in Y, logOscillation (normalizedPieceDensity tentCombDensity Y) (C y) y
          ∂densityMeasure (normalizedPieceDensity tentCombDensity Y)) +
      ENNReal.ofReal (pieceMass tentCombDensity Y * Real.posLog (1 / r)) := by
  set f := tentCombDensity
  have hf_prob := isProbDensity_tentCombDensity
  rcases (pieceMass_nonneg hf_prob hY_meas).eq_or_lt with hp0 | hp_pos
  · have hdmY : densityMeasure f Y = 0 := by
      rw [densityMeasure_apply f hY_meas,
        ← ofReal_integral_eq_lintegral_ofReal hf_prob.integrable.integrableOn
          (ae_restrict_of_ae (ae_of_all _ hf_prob.nonneg)),
        ← pieceMass_def, ← hp0, ENNReal.ofReal_zero]
    have hzero : ∀ m : ℕ, densityMeasure f (Y ∩ tentHighSet (m + 2)) = 0 :=
      fun m ↦ measure_mono_null inter_subset_left hdmY
    simp [hzero]
  · set f_ℓ := normalizedPieceDensity f Y
    have hf_ℓ_prob : IsProbDensity f_ℓ :=
      isProbDensity_normalizedPieceDensity hf_prob hY_meas hp_pos
    have hw := hpiece hp_pos
    set c_ℓ : ℝ≥0∞ := ENNReal.ofReal (Real.posLog (1 / r))
    have hsupp_ℓ : posSupport f_ℓ = Y := by
      rw [posSupport_normalizedPieceDensity hp_pos]
      exact inter_eq_left.2 fun x _ ↦ mem_posSupport_iff.2 (tentCombDensity_pos x)
    have hdm_Y_one : densityMeasure f_ℓ Y = 1 :=
      hsupp_ℓ ▸ hf_ℓ_prob.densityMeasure_posSupport
    have hrhs_eq :
        ENNReal.ofReal (pieceMass f Y) *
            (∫⁻ y in Y, logOscillation f_ℓ (C y) y ∂densityMeasure f_ℓ) +
          ENNReal.ofReal (pieceMass f Y * Real.posLog (1 / r)) =
        ENNReal.ofReal (pieceMass f Y) *
          ∫⁻ y in Y, (logOscillation f_ℓ (C y) y + c_ℓ) ∂densityMeasure f_ℓ := by
      rw [ENNReal.ofReal_mul hp_pos.le, ← mul_add, lintegral_add_right _ measurable_const,
        setLIntegral_const, hdm_Y_one, mul_one]
    rw [hrhs_eq]
    have hE_meas : ∀ m : ℕ, MeasurableSet (Y ∩ tentHighSet (m + 2)) :=
      fun m ↦ hY_meas.inter (measurableSet_tentHighSet (m + 2))
    have hE_disj : Pairwise
        (fun m₁ m₂ : ℕ ↦ Disjoint (Y ∩ tentHighSet (m₁ + 2)) (Y ∩ tentHighSet (m₂ + 2))) :=
      fun m₁ m₂ hne ↦ (pairwise_disjoint_tentHighSet_shift hne).mono
        inter_subset_right inter_subset_right
    have hdm_inter : ∀ m : ℕ,
        ENNReal.ofReal (pieceMass f Y) * densityMeasure f_ℓ (Y ∩ tentHighSet (m + 2)) =
          densityMeasure f (Y ∩ tentHighSet (m + 2)) := fun m ↦ by
      rw [densityMeasure_apply f_ℓ (hE_meas m), densityMeasure_apply f (hE_meas m),
        ← lintegral_const_mul _ hf_ℓ_prob.measurable.ennreal_ofReal]
      refine setLIntegral_congr_fun (hE_meas m) fun y hy ↦ ?_
      rw [← ENNReal.ofReal_mul hp_pos.le]
      congr 1
      change pieceMass f Y * normalizedPieceDensity f Y y = f y
      rw [normalizedPieceDensity_apply, indicator_of_mem hy.1, mul_inv_cancel_left₀ hp_pos.ne']
    have hterm_le : ∀ m : ℕ,
        ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
            densityMeasure f (Y ∩ tentHighSet (m + 2)) ≤
          ENNReal.ofReal (pieceMass f Y) *
            ∫⁻ y in Y ∩ tentHighSet (m + 2),
              (logOscillation f_ℓ (C y) y + c_ℓ) ∂densityMeasure f_ℓ := fun m ↦ by
      rw [← hdm_inter m, ← mul_assoc, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal (pieceMass f Y)),
        mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [← setLIntegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem (hE_meas m)).mono fun y hy ↦
        oscillation_add_scale_ge_on_tentHighSet hY_meas hp_pos hw m hy)
    calc
      (∑' m : ℕ, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
          densityMeasure f (Y ∩ tentHighSet (m + 2)))
        ≤ ∑' m : ℕ, ENNReal.ofReal (pieceMass f Y) *
            ∫⁻ y in Y ∩ tentHighSet (m + 2),
              (logOscillation f_ℓ (C y) y + c_ℓ) ∂densityMeasure f_ℓ :=
            tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (pieceMass f Y) *
            ∑' m : ℕ, ∫⁻ y in Y ∩ tentHighSet (m + 2),
              (logOscillation f_ℓ (C y) y + c_ℓ) ∂densityMeasure f_ℓ :=
            ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (pieceMass f Y) *
            ∫⁻ y in ⋃ m : ℕ, (Y ∩ tentHighSet (m + 2)),
              (logOscillation f_ℓ (C y) y + c_ℓ) ∂densityMeasure f_ℓ := by
            rw [lintegral_iUnion hE_meas hE_disj]
      _ ≤ ENNReal.ofReal (pieceMass f Y) *
            ∫⁻ y in Y, (logOscillation f_ℓ (C y) y + c_ℓ) ∂densityMeasure f_ℓ :=
            mul_le_mul_right
              (lintegral_mono_set (iUnion_subset fun _ ↦ inter_subset_left)) _

/-- The tent-comb density `tentCombDensity` does not belong to the countable-scale support-aware
class $\mathcal{F}_{\mathrm{CSSA}}$ on $\mathbb{R}^1$. -/
theorem tentCombDensity_notMem_cssaClass : tentCombDensity ∉ cssaClass 1 := by
  intro hf_cssa
  set f := tentCombDensity
  obtain ⟨hf_prob, Y, r, C, h, A0, A, M, hw⟩ := mem_cssaClass_iff.1 hf_cssa
  rcases (isCssaWitness_def f Y r C h A0 A M).1 hw with
    ⟨⟨hY_meas, hY_disj, hY_union⟩, hpiece, htsum_osc, hsum_scale⟩
  have hsupp_univ : posSupport f = Set.univ :=
    eq_univ_of_forall fun x ↦ mem_posSupport_iff.2 (tentCombDensity_pos x)
  have htsum_scale :
      (∑' ℓ : ℕ, ENNReal.ofReal (pieceMass f (Y ℓ) * Real.posLog (1 / r ℓ))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun ℓ ↦ mul_nonneg (pieceMass_nonneg hf_prob (hY_meas ℓ)) Real.posLog_nonneg) hsum_scale]
    exact ENNReal.ofReal_lt_top
  have htotal_lt_top :
      (∑' ℓ : ℕ,
        (ENNReal.ofReal (pieceMass f (Y ℓ)) *
          (∫⁻ y in Y ℓ, logOscillation (normalizedPieceDensity f (Y ℓ)) (C ℓ y) y
            ∂densityMeasure (normalizedPieceDensity f (Y ℓ))) +
        ENNReal.ofReal (pieceMass f (Y ℓ) * Real.posLog (1 / r ℓ)))) < ⊤ := by
    rw [tsum_add]
    exact ENNReal.add_lt_top.2 ⟨htsum_osc, htsum_scale⟩
  have hsum_m_lt_top :
      (∑' m : ℕ, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
        densityMeasure f (tentHighSet (m + 2))) < ⊤ := by
    have h_union_m : ∀ m : ℕ,
        (∑' ℓ : ℕ, densityMeasure f (Y ℓ ∩ tentHighSet (m + 2))) =
          densityMeasure f (tentHighSet (m + 2)) := fun m ↦ by
      have hdisj : Pairwise
          (fun i j : ℕ ↦ Disjoint (Y i ∩ tentHighSet (m + 2)) (Y j ∩ tentHighSet (m + 2))) :=
        fun i j hij ↦ (hY_disj hij).mono inter_subset_left inter_subset_left
      rw [← measure_iUnion hdisj (fun ℓ ↦ (hY_meas ℓ).inter (measurableSet_tentHighSet (m + 2))),
        ← iUnion_inter, hY_union, hsupp_univ, univ_inter]
    calc
      (∑' m : ℕ, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
          densityMeasure f (tentHighSet (m + 2)))
        = ∑' m : ℕ, ∑' ℓ : ℕ, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
            densityMeasure f (Y ℓ ∩ tentHighSet (m + 2)) := by
            refine tsum_congr fun m ↦ ?_
            rw [ENNReal.tsum_mul_left, h_union_m m]
      _ = ∑' ℓ : ℕ, ∑' m : ℕ, ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
            densityMeasure f (Y ℓ ∩ tentHighSet (m + 2)) := tsum_comm
      _ ≤ ∑' ℓ : ℕ,
            (ENNReal.ofReal (pieceMass f (Y ℓ)) *
              (∫⁻ y in Y ℓ, logOscillation (normalizedPieceDensity f (Y ℓ)) (C ℓ y) y
                ∂densityMeasure (normalizedPieceDensity f (Y ℓ))) +
            ENNReal.ofReal (pieceMass f (Y ℓ) * Real.posLog (1 / r ℓ))) :=
            tsum_le_tsum fun ℓ ↦ piece_tsum_tentHighSet_le (hY_meas ℓ) (hpiece ℓ)
      _ < ⊤ := htotal_lt_top
  set c₀ : ℝ≥0∞ := ENNReal.ofReal ((128 * tentNormConst)⁻¹)
  have hc₀_ne_zero : c₀ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (by linarith [tentNormConst_pos]))).ne'
  have hterm_ge_c₀ : ∀ m : ℕ,
      c₀ ≤ ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
        densityMeasure f (tentHighSet (m + 2)) := fun m ↦ by
    set n : ℕ := m + 2
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hn4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hn_real 4
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hhalf_n4 : (1 / 2) * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 - Real.log 2 := by linarith
    calc
      c₀ = ENNReal.ofReal ((1 / 2) * (n : ℝ) ^ 4) *
            ENNReal.ofReal ((64 * tentNormConst)⁻¹ * ((n : ℝ) ^ 4)⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            dsimp [c₀]
            congr 1
            have hn4_ne : (n : ℝ) ^ 4 ≠ 0 := by positivity
            field_simp
            ring
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 4 - Real.log 2) *
            densityMeasure f (tentHighSet n) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hhalf_n4) (densityMeasure_tentHighSet_ge m)
  have htop : (⊤ : ℝ≥0∞) ≤ ∑' m : ℕ,
      ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) ^ 4) - Real.log 2) *
        densityMeasure f (tentHighSet (m + 2)) := by
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc₀_ne_zero]
    exact tsum_le_tsum hterm_ge_c₀
  exact hsum_m_lt_top.not_ge htop

/-- Consequently, `tentCombDensity` also lies outside the fixed-scale support-aware class
$\mathcal{F}_{\mathrm{FSSA}}$ on $\mathbb{R}^1$. -/
theorem tentCombDensity_notMem_fssaClass : tentCombDensity ∉ fssaClass 1 :=
  fun hf ↦ tentCombDensity_notMem_cssaClass (fssaClass_subset_cssaClass hf)

/-- Complete summary of the tent-comb counterexample: `tentCombDensity` belongs to the finite
log-moment class $\mathcal{F}_{\mathrm{Ent}}$ on $\mathbb{R}^1$ and has finite second moment, yet
does not belong to the countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem tentCombDensity_counterexample :
    tentCombDensity ∈ entClass 1 ∧
      HasFiniteSecondMoment tentCombDensity ∧
      tentCombDensity ∉ cssaClass 1 :=
  ⟨tentCombDensity_mem_entClass, hasFiniteSecondMoment_tentCombDensity,
    tentCombDensity_notMem_cssaClass⟩

/-- Existence of a one-dimensional density in $\mathcal{F}_{\mathrm{Ent}}$ with finite second moment
that lies outside $\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem exists_mem_entClass_notMem_cssaClass :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      f ∈ entClass 1 ∧ HasFiniteSecondMoment f ∧ f ∉ cssaClass 1 :=
  ⟨tentCombDensity, tentCombDensity_counterexample⟩

/-- The finite log-moment class $\mathcal{F}_{\mathrm{Ent}}$ on $\mathbb{R}^1$ is not contained in
the countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem not_entClass_subset_cssaClass : ¬ (entClass 1 ⊆ cssaClass 1) :=
  fun hsub ↦ tentCombDensity_notMem_cssaClass (hsub tentCombDensity_mem_entClass)

/-- Even the bounded strictly positive density class $\mathcal{F}_\infty$ on $\mathbb{R}^1$ is not
contained in the countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem not_boundedClass_subset_cssaClass : ¬ (boundedClass 1 ⊆ cssaClass 1) :=
  fun hsub ↦ tentCombDensity_notMem_cssaClass (hsub tentCombDensity_mem_boundedClass)

end Papers.arxiv_2604_10899

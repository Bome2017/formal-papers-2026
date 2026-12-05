module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Data.ZMod.FinEquiv

/-!
# Mathematical Setup: Population Moments, Multi-Factor Domains, and Function Algebra

Formalizes Sections 2.1 through 2.4 of Matthew A. Herman and Stephen Doro,
*Statistics of a multi-factor function from its Fourier transform* (`arXiv:2605.02248`), under
standard Lean axioms:

1. **General, raw, central, and standardized population moments** (`mean`, `generalMoment`,
   `rawMoment`, `centralMoment`, `variance`, `stdDev`, `standardizedMoment`, `skewness`,
   `kurtosis`, `hyperskewness`, `hyperkurtosis`), base cases $m = 0, 1$, real-valued
   specialization $\mu_2 = \sigma^2$, and bridges to `ProbabilityTheory.sampleMean`,
   `ProbabilityTheory.sampleCentralMoment`, `ProbabilityTheory.sampleVariance`,
   `ProbabilityTheory.sampleStdDev`, `ProbabilityTheory.sampleSkewness`, and
   `ProbabilityTheory.sampleExcessKurtosis`.
2. **Multi-factor cyclic product groups** (`MultiFactorGroup`), cardinality
   $|G| = \prod_{\ell=1}^n N_\ell$, componentwise modular arithmetic, and mixed-radix decimal
   encoding (`mixedRadixEquiv`, `mixedRadixEquiv_val`, plus uniform base-$M$ specialization).
3. **Function-space algebra and operators** (`groupInner`, `groupNorm`, `dotProduct`,
   `circulantShift`, `negOrder`, `stdBasis`, `allOnes`, `circularConv`, `iterConv`, and the
   combinatorial mixing property of `Matrix.kronecker`).

## Main declarations

* `Papers.arxiv_2605_02248.mean`, `Papers.arxiv_2605_02248.generalMoment`,
  `Papers.arxiv_2605_02248.rawMoment`, `Papers.arxiv_2605_02248.centralMoment`,
  `Papers.arxiv_2605_02248.variance`, `Papers.arxiv_2605_02248.standardizedMoment`:
  population moments on a finite index domain.
* `Papers.arxiv_2605_02248.MultiFactorGroup`, `Papers.arxiv_2605_02248.mixedRadixEquiv`:
  finite abelian product $G = \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$ and mixed-radix bijection.
* `Papers.arxiv_2605_02248.circulantShift`, `Papers.arxiv_2605_02248.negOrder`,
  `Papers.arxiv_2605_02248.circularConv`, `Papers.arxiv_2605_02248.iterConv`: shifts,
  index-negation, circular convolution, and $m$-fold autoconvolution.
* `Papers.arxiv_2605_02248.kronecker_finProdFinEquiv_apply`: combinatorial mixing property of
  the Kronecker product.

## Source correspondence

* `Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`, `\label{Sec:MathSetup}`:
  - `\label{Def:mthMoment_a}`, `\label{Def:Variance}` (lines 59–92): `mean`,
    `generalMoment`, `rawMoment`, `centralMoment`, `variance`, `stdDev`, `standardizedMoment`,
    `skewness`, `kurtosis`, `hyperskewness`, `hyperkurtosis`.
  - `\label{Eq:FiniteAbelianGroup_G}`, `\label{Eq:i_n-tuple}` (lines 94–118): `MultiFactorGroup`,
    `card_multiFactorGroup`, `mixedRadixEquiv`, `mixedRadixEquiv_val`, `mixedRadixEquiv_const_val`.
  - `\label{Sec:Space_of_functions}`, `\label{Rem:Mixing_property}` (lines 120–163): `groupInner`,
    `groupNorm`, `circulantShift`, `negOrder`, `stdBasis`, `allOnes`, `circularConv`, `iterConv`,
    `kronecker_finProdFinEquiv_apply`.

## Formalization Notes

None in these sections.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2605_02248

/-! ### Section 2.1: Population Moments and Standardized Moments -/

section MomentsDefs

variable {G : Type*} [Fintype G]

/-- The population mean $\mu(\boldsymbol{f}) = |G|^{-1} \sum_{i \in G} f_i$ of a complex-valued
function on a finite population $G$. -/
noncomputable def mean (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i

theorem mean_def (f : G → ℂ) :
    mean f = (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i := by rfl

/-- The $m$-th general population moment $\mu_m^{(a)}(\boldsymbol{f}) =
|G|^{-1} \sum_{i \in G} (f_i - a)^m$ centered at $a \in \mathbb{C}$. -/
noncomputable def generalMoment (m : ℕ) (a : ℂ) (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ i : G, (f i - a) ^ m

theorem generalMoment_def (m : ℕ) (a : ℂ) (f : G → ℂ) :
    generalMoment m a f = (Fintype.card G : ℂ)⁻¹ * ∑ i : G, (f i - a) ^ m := by rfl

/-- The $m$-th raw population moment $\mu'_m(\boldsymbol{f}) = |G|^{-1} \sum_{i \in G} f_i^m$. -/
noncomputable def rawMoment (m : ℕ) (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i ^ m

theorem rawMoment_def (m : ℕ) (f : G → ℂ) :
    rawMoment m f = (Fintype.card G : ℂ)⁻¹ * ∑ i : G, f i ^ m := by rfl

/-- Raw moments coincide with general moments centered at the origin $a = 0$. -/
theorem rawMoment_eq_generalMoment_zero (m : ℕ) (f : G → ℂ) :
    rawMoment m f = generalMoment m 0 f := by
  simp [rawMoment_def, generalMoment_def]

/-- The $m$-th central population moment $\mu_m(\boldsymbol{f}) =
|G|^{-1} \sum_{i \in G} (f_i - \mu(\boldsymbol{f}))^m$. -/
noncomputable def centralMoment (m : ℕ) (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ i : G, (f i - mean f) ^ m

theorem centralMoment_def (m : ℕ) (f : G → ℂ) :
    centralMoment m f = (Fintype.card G : ℂ)⁻¹ * ∑ i : G, (f i - mean f) ^ m := by rfl

/-- Central moments coincide with general moments centered at the population mean. -/
theorem centralMoment_eq_generalMoment_mean (m : ℕ) (f : G → ℂ) :
    centralMoment m f = generalMoment m (mean f) f := by rfl

/-- The real nonnegative population variance
$\sigma^2(\boldsymbol{f}) = |G|^{-1} \sum_{i \in G} |f_i - \mu(\boldsymbol{f})|^2$. -/
noncomputable def variance (f : G → ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ i : G, ‖f i - mean f‖ ^ 2

theorem variance_def (f : G → ℂ) :
    variance f = (Fintype.card G : ℝ)⁻¹ * ∑ i : G, ‖f i - mean f‖ ^ 2 := by rfl

/-- The population variance is always nonnegative. -/
theorem variance_nonneg (f : G → ℂ) : 0 ≤ variance f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The population standard deviation $\sigma(\boldsymbol{f}) = \sqrt{\sigma^2(\boldsymbol{f})}$. -/
noncomputable def stdDev (f : G → ℂ) : ℝ :=
  Real.sqrt (variance f)

theorem stdDev_def (f : G → ℂ) : stdDev f = Real.sqrt (variance f) := by rfl

theorem stdDev_nonneg (f : G → ℂ) : 0 ≤ stdDev f :=
  Real.sqrt_nonneg _

@[simp]
theorem stdDev_sq (f : G → ℂ) : stdDev f ^ 2 = variance f :=
  Real.sq_sqrt (variance_nonneg f)

/-- The $m$-th standardized population moment $\mu_m(\boldsymbol{f}) / \sigma(\boldsymbol{f})^m$. -/
noncomputable def standardizedMoment (m : ℕ) (f : G → ℂ) : ℂ :=
  centralMoment m f / (stdDev f : ℂ) ^ m

theorem standardizedMoment_def (m : ℕ) (f : G → ℂ) :
    standardizedMoment m f = centralMoment m f / (stdDev f : ℂ) ^ m := by rfl

/-- Population skewness $\gamma(\boldsymbol{f}) =
\mu_3(\boldsymbol{f}) / \sigma(\boldsymbol{f})^3$. -/
noncomputable def skewness (f : G → ℂ) : ℂ := standardizedMoment 3 f

theorem skewness_def (f : G → ℂ) :
    skewness f = centralMoment 3 f / (stdDev f : ℂ) ^ 3 := by rfl

/-- Population Pearson kurtosis $\kappa(\boldsymbol{f}) =
\mu_4(\boldsymbol{f}) / \sigma(\boldsymbol{f})^4$. -/
noncomputable def kurtosis (f : G → ℂ) : ℂ := standardizedMoment 4 f

theorem kurtosis_def (f : G → ℂ) :
    kurtosis f = centralMoment 4 f / (stdDev f : ℂ) ^ 4 := by rfl

/-- Population hyperskewness $\gamma_5(\boldsymbol{f}) =
\mu_5(\boldsymbol{f}) / \sigma(\boldsymbol{f})^5$. -/
noncomputable def hyperskewness (f : G → ℂ) : ℂ := standardizedMoment 5 f

theorem hyperskewness_def (f : G → ℂ) :
    hyperskewness f = centralMoment 5 f / (stdDev f : ℂ) ^ 5 := by rfl

/-- Population hyperkurtosis $\kappa_6(\boldsymbol{f}) =
\mu_6(\boldsymbol{f}) / \sigma(\boldsymbol{f})^6$. -/
noncomputable def hyperkurtosis (f : G → ℂ) : ℂ := standardizedMoment 6 f

theorem hyperkurtosis_def (f : G → ℂ) :
    hyperkurtosis f = centralMoment 6 f / (stdDev f : ℂ) ^ 6 := by rfl

/-- Bridge from `mean` on a coerced real function to `ProbabilityTheory.sampleMean`. -/
theorem mean_ofReal (r : G → ℝ) :
    mean (fun i ↦ (r i : ℂ)) = (ProbabilityTheory.sampleMean r : ℂ) := by
  rw [mean_def, ProbabilityTheory.sampleMean_apply, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, div_eq_inv_mul]

/-- Bridge from `centralMoment` on a coerced real function to
`ProbabilityTheory.sampleCentralMoment`. -/
theorem centralMoment_ofReal (m : ℕ) (r : G → ℝ) :
    centralMoment m (fun i ↦ (r i : ℂ)) = (ProbabilityTheory.sampleCentralMoment m r : ℂ) := by
  rw [centralMoment_def, mean_ofReal, ProbabilityTheory.sampleCentralMoment_def,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, div_eq_inv_mul]
  congr 2 with i
  rw [← Complex.ofReal_sub, ← Complex.ofReal_pow]

/-- Bridge from `variance` on a coerced real function to `ProbabilityTheory.sampleVariance`. -/
theorem variance_ofReal (r : G → ℝ) :
    variance (fun i ↦ (r i : ℂ)) = ProbabilityTheory.sampleVariance r := by
  rw [variance_def, mean_ofReal, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For any real-valued function on $G$, the second central moment coincides with the variance:
$\mu_2(\boldsymbol{f}) = \sigma^2(\boldsymbol{f})$. -/
theorem centralMoment_two_ofReal (r : G → ℝ) :
    centralMoment 2 (fun i ↦ (r i : ℂ)) = (variance (fun i ↦ (r i : ℂ)) : ℂ) := by
  rw [centralMoment_ofReal, variance_ofReal, ProbabilityTheory.sampleVariance_def]

/-- Bridge from `stdDev` on a coerced real function to `ProbabilityTheory.sampleStdDev`. -/
theorem stdDev_ofReal (r : G → ℝ) :
    stdDev (fun i ↦ (r i : ℂ)) = ProbabilityTheory.sampleStdDev r := by
  rw [stdDev_def, variance_ofReal, ProbabilityTheory.sampleStdDev_def]

/-- Bridge from `skewness` on a coerced real function to `ProbabilityTheory.sampleSkewness`. -/
theorem skewness_ofReal (r : G → ℝ) :
    skewness (fun i ↦ (r i : ℂ)) = (ProbabilityTheory.sampleSkewness r : ℂ) := by
  rw [skewness_def, centralMoment_ofReal, stdDev_ofReal, ProbabilityTheory.sampleSkewness_def,
    Complex.ofReal_div, Complex.ofReal_pow]

/-- Bridge from Pearson `kurtosis` on a coerced real function to
`ProbabilityTheory.sampleExcessKurtosis + 3`. -/
theorem kurtosis_ofReal (r : G → ℝ) :
    kurtosis (fun i ↦ (r i : ℂ)) = ((ProbabilityTheory.sampleExcessKurtosis r + 3 : ℝ) : ℂ) := by
  rw [kurtosis_def, centralMoment_ofReal, stdDev_ofReal,
    ProbabilityTheory.sampleExcessKurtosis_def, sub_add_cancel]
  have hsq : ProbabilityTheory.sampleStdDev r ^ 4 = ProbabilityTheory.sampleVariance r ^ 2 := by
    calc ProbabilityTheory.sampleStdDev r ^ 4
        = (ProbabilityTheory.sampleStdDev r ^ 2) ^ 2 := by ring
      _ = ProbabilityTheory.sampleVariance r ^ 2 := by rw [ProbabilityTheory.sampleStdDev_sq]
  rw [Complex.ofReal_div, ← hsq, Complex.ofReal_pow]

end MomentsDefs

section MomentsNonempty

variable {G : Type*} [Fintype G] [Nonempty G]

private lemma card_complex_ne_zero : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

@[simp]
theorem mean_const (c : ℂ) : mean (fun _ : G ↦ c) = c := by
  rw [mean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ card_complex_ne_zero]

theorem mean_sub_const (f : G → ℂ) (c : ℂ) :
    mean (fun i : G ↦ f i - c) = mean f - c := by
  rw [mean_def, Finset.sum_sub_distrib, mul_sub, ← mean_def, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, inv_mul_cancel_left₀ card_complex_ne_zero]

/-- Zeroth general moment identity: $\mu_0^{(a)}(\boldsymbol{f}) = 1$. -/
@[simp, grind =]
theorem generalMoment_zero (a : ℂ) (f : G → ℂ) : generalMoment 0 a f = 1 := by
  rw [generalMoment_def]
  simp

/-- First general moment identity: $\mu_1^{(a)}(\boldsymbol{f}) = \mu(\boldsymbol{f}) - a$. -/
@[simp, grind =]
theorem generalMoment_one (a : ℂ) (f : G → ℂ) : generalMoment 1 a f = mean f - a := by
  simp only [generalMoment_def, pow_one]
  exact mean_sub_const f a

@[simp, grind =]
theorem rawMoment_zero (f : G → ℂ) : rawMoment 0 f = 1 := by
  rw [rawMoment_eq_generalMoment_zero, generalMoment_zero]

@[simp, grind =]
theorem rawMoment_one (f : G → ℂ) : rawMoment 1 f = mean f := by
  rw [rawMoment_eq_generalMoment_zero, generalMoment_one, sub_zero]

@[simp, grind =]
theorem centralMoment_zero (f : G → ℂ) : centralMoment 0 f = 1 := by
  rw [centralMoment_eq_generalMoment_mean, generalMoment_zero]

@[simp, grind =]
theorem centralMoment_one (f : G → ℂ) : centralMoment 1 f = 0 := by
  rw [centralMoment_eq_generalMoment_mean, generalMoment_one, sub_self]

end MomentsNonempty

/-! ### Section 2.2: Multi-Factor Cyclic Product Domain -/

/-- The finite abelian group $G = \mathbb{Z}_{N_1} \times \cdots \times \mathbb{Z}_{N_n}$
modeling $n$ factors with $N_\ell$ levels along the $\ell$-th factor. -/
abbrev MultiFactorGroup {n : ℕ} (N : Fin n → ℕ) : Type :=
  ∀ ℓ : Fin n, ZMod (N ℓ)

/-- Cardinality $|G| = \prod_{\ell=1}^n N_\ell$ of the multi-factor cyclic product group. -/
theorem card_multiFactorGroup {n : ℕ} (N : Fin n → ℕ) [∀ ℓ, NeZero (N ℓ)] :
    Fintype.card (MultiFactorGroup N) = ∏ ℓ : Fin n, N ℓ := by
  simp [MultiFactorGroup]

/-- Coordinatewise modular addition $(i \oplus j)_\ell = i_\ell + j_\ell$ in `MultiFactorGroup`. -/
@[simp]
theorem multiFactorGroup_add_apply {n : ℕ} {N : Fin n → ℕ}
    (i j : MultiFactorGroup N) (ℓ : Fin n) :
    (i + j) ℓ = i ℓ + j ℓ := rfl

/-- Coordinatewise modular subtraction $(i \ominus j)_\ell = i_\ell - j_\ell$ in
`MultiFactorGroup`. -/
@[simp]
theorem multiFactorGroup_sub_apply {n : ℕ} {N : Fin n → ℕ}
    (i j : MultiFactorGroup N) (ℓ : Fin n) :
    (i - j) ℓ = i ℓ - j ℓ := rfl

/-- Coordinatewise additive inverse $(\ominus j)_\ell = -j_\ell$ in `MultiFactorGroup`. -/
@[simp]
theorem multiFactorGroup_neg_apply {n : ℕ} {N : Fin n → ℕ}
    (j : MultiFactorGroup N) (ℓ : Fin n) :
    (-j) ℓ = -(j ℓ) := rfl

/-- Canonical mixed-radix equivalence identifying an $n$-tuple
$i = [i_1, \ldots, i_n] \in \prod_{\ell=1}^n \mathbb{Z}_{N_\ell}$ with its sequential integer in
$\{0, \ldots, \prod_{\ell=1}^n N_\ell - 1\}$ via $\sum_{\ell=1}^n i_\ell \prod_{k > \ell} N_k$. -/
def mixedRadixEquiv : ∀ {n : ℕ} (N : Fin n → ℕ) [∀ ℓ, NeZero (N ℓ)],
    MultiFactorGroup N ≃ Fin (∏ ℓ : Fin n, N ℓ)
  | 0, _, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ℓ ↦ Fin.elim0 ℓ
      left_inv := fun _ ↦ funext fun ℓ ↦ Fin.elim0 ℓ
      right_inv := fun k ↦ Fin.ext (by
        have hk := k.isLt
        simp only [Fin.prod_univ_zero] at hk
        exact (Nat.lt_one_iff.mp hk).symm) }
  | n + 1, N, hN =>
    have h0 : NeZero (N 0) := hN 0
    have htail : ∀ ℓ : Fin n, NeZero (N ℓ.succ) := fun ℓ ↦ hN ℓ.succ
    ((Fin.consEquiv (fun ℓ : Fin (n + 1) ↦ ZMod (N ℓ))).symm.trans
      ((ZMod.finEquiv (N 0)).toEquiv.symm.prodCongr
        (@mixedRadixEquiv n (fun ℓ ↦ N ℓ.succ) htail))).trans
      (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ N).symm))

/-- Explicit mixed-radix value formula $\sum_{\ell=1}^n i_\ell \prod_{k > \ell} N_k$ for
`mixedRadixEquiv`. -/
theorem mixedRadixEquiv_val :
    ∀ {n : ℕ} (N : Fin n → ℕ) [∀ ℓ, NeZero (N ℓ)] (i : MultiFactorGroup N),
      ((mixedRadixEquiv N i : Fin (∏ ℓ : Fin n, N ℓ)) : ℕ) =
        ∑ ℓ : Fin n, ZMod.val (i ℓ) * ∏ k ∈ Finset.univ.filter (ℓ < ·), N k
  | 0, _, _, _ => by simp [mixedRadixEquiv]
  | n + 1, N, hN, i => by
    have h0 : NeZero (N 0) := hN 0
    have htail : ∀ ℓ : Fin n, NeZero (N ℓ.succ) := fun ℓ ↦ hN ℓ.succ
    have ih := @mixedRadixEquiv_val n (fun ℓ ↦ N ℓ.succ) htail (fun ℓ ↦ i ℓ.succ)
    have hstep :
        ((mixedRadixEquiv N i : Fin (∏ ℓ : Fin (n + 1), N ℓ)) : ℕ) =
          ((@mixedRadixEquiv n (fun ℓ ↦ N ℓ.succ) htail (fun ℓ ↦ i ℓ.succ) :
              Fin (∏ ℓ : Fin n, N ℓ.succ)) : ℕ) +
            (∏ ℓ : Fin n, N ℓ.succ) * ZMod.val (i 0) := by
      simp [mixedRadixEquiv, ZMod.finEquiv_symm_apply_val]
      rfl
    rw [hstep, ih, Fin.sum_univ_succ, Nat.add_comm]
    congr 1
    · rw [Nat.mul_comm]
      congr 1
      have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ (0 : Fin (n + 1)) < k) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact Fin.pos_iff_ne_zero.trans ⟨fun hk ↦ ⟨k.pred hk, Fin.succ_pred k hk⟩,
          by rintro ⟨j, rfl⟩; exact Fin.succ_ne_zero j⟩
      rw [hfilt, Finset.prod_map]
      rfl
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      congr 1
      have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ ℓ.succ < k) =
          (Finset.univ.filter fun k : Fin n ↦ ℓ < k).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hk
          have hk0 : k ≠ 0 := ((Fin.pos_of_ne_zero (Fin.succ_ne_zero ℓ)).trans hk).ne'
          exact ⟨k.pred hk0, Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred k hk0] using hk),
            Fin.succ_pred k hk0⟩
        · rintro ⟨j, hj, rfl⟩
          exact Fin.succ_lt_succ_iff.mpr hj
      rw [hfilt, Finset.prod_map]
      rfl

/-- Uniform base-$M$ specialization of `mixedRadixEquiv_val`: when $N_\ell = M$ for every factor,
the mixed-radix encoding reduces to standard base-$M$ positional value
$\sum_{\ell=0}^{n-1} i_\ell M^{n - 1 - \ell}$. -/
theorem mixedRadixEquiv_const_val {n : ℕ} (M : ℕ) [NeZero M]
    (i : MultiFactorGroup (fun _ : Fin n ↦ M)) :
    ((mixedRadixEquiv (fun _ : Fin n ↦ M) i : Fin (∏ _ : Fin n, M)) : ℕ) =
      ∑ ℓ : Fin n, ZMod.val (i ℓ) * M ^ (n - 1 - (ℓ : ℕ)) := by
  rw [mixedRadixEquiv_val]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1
  rw [Finset.prod_const]
  congr 1
  have hbij : (Finset.univ.filter fun k : Fin n ↦ ℓ < k).card =
      (Finset.Ico ((ℓ : ℕ) + 1) n).card := by
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hklt : (ℓ : ℕ) < (k : ℕ) := hk
      exact Finset.mem_Ico.mpr ⟨by omega, k.isLt⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
      refine ⟨⟨m, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change (ℓ : ℕ) < m
      omega
  rw [hbij, Nat.card_Ico]
  omega

/-! ### Sections 2.3 & 2.4: Function Space, Shifts, Convolution, and Kronecker Mixing -/

section PointwiseBasis

variable {G : Type*}

/-- The $j$-th standard basis function $\boldsymbol{e}_j \in L(G)$ taking value $1$ at $j$ and $0$
elsewhere. -/
noncomputable def stdBasis (j : G) : G → ℂ := by
  classical exact Pi.single j 1

theorem stdBasis_eq_piSingle [DecidableEq G] (j : G) :
    stdBasis j = Pi.single j (1 : ℂ) := by
  ext i
  rw [stdBasis]
  convert rfl

@[simp, grind =]
theorem stdBasis_self (j : G) : stdBasis j j = 1 := by
  classical simp [stdBasis]

theorem stdBasis_of_ne {i j : G} (h : i ≠ j) : stdBasis j i = 0 := by
  classical simp [stdBasis, Pi.single_eq_of_ne h]

/-- The constant all-ones vector $\boldsymbol{1} \in L(G)$. -/
def allOnes : G → ℂ := fun _ ↦ 1

theorem allOnes_def : (allOnes : G → ℂ) = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem allOnes_apply (i : G) : (allOnes : G → ℂ) i = 1 := by rfl

end PointwiseBasis

section InnerAndNorm

variable {G : Type*} [Fintype G]

/-- The Hermitian inner product $\langle \boldsymbol{f}, \boldsymbol{g} \rangle =
\sum_{i \in G} f_i \overline{g_i}$ (conjugate-linear in the second argument). -/
def groupInner (f g : G → ℂ) : ℂ :=
  ∑ i : G, f i * star (g i)

theorem groupInner_def (f g : G → ℂ) :
    groupInner f g = ∑ i : G, f i * star (g i) := by rfl

/-- Conjugate symmetry $\langle \boldsymbol{f}, \boldsymbol{g} \rangle =
\overline{\langle \boldsymbol{g}, \boldsymbol{f} \rangle}$. -/
theorem groupInner_conj_symm (f g : G → ℂ) :
    groupInner f g = star (groupInner g f) := by
  simp [groupInner_def, mul_comm]

/-- Relation between the unconjugated dot product $\langle\!\langle \boldsymbol{f}, \boldsymbol{g}
\rangle\!\rangle$ (`dotProduct`) and `groupInner`:
$\langle\!\langle \boldsymbol{f}, \boldsymbol{g} \rangle\!\rangle =
\langle \boldsymbol{f}, \overline{\boldsymbol{g}} \rangle$. -/
theorem dotProduct_eq_groupInner_star (f g : G → ℂ) :
    f ⬝ᵥ g = groupInner f (star g) := by
  simp [dotProduct, groupInner_def]

/-- Euclidean norm $\|\boldsymbol{f}\| = \left(\sum_{i \in G} |f_i|^2\right)^{1/2}$ induced by
`groupInner`. -/
noncomputable def groupNorm (f : G → ℂ) : ℝ :=
  Real.sqrt (∑ i : G, ‖f i‖ ^ 2)

theorem groupNorm_def (f : G → ℂ) :
    groupNorm f = Real.sqrt (∑ i : G, ‖f i‖ ^ 2) := by rfl

theorem groupNorm_nonneg (f : G → ℂ) : 0 ≤ groupNorm f :=
  Real.sqrt_nonneg _

@[simp]
theorem groupNorm_sq (f : G → ℂ) : groupNorm f ^ 2 = ∑ i : G, ‖f i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem ofReal_groupNorm_sq (f : G → ℂ) :
    ((groupNorm f : ℂ) ^ 2) = groupInner f f := by
  rw [← Complex.ofReal_pow, groupNorm_sq, groupInner_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem mean_eq_dotProduct_allOnes (f : G → ℂ) :
    mean f = (Fintype.card G : ℂ)⁻¹ * (allOnes ⬝ᵥ f) := by
  simp [mean_def, dotProduct]

end InnerAndNorm

section GroupShifts

variable {G : Type*} [AddCommGroup G]

/-- The $n$-dimensional circulant shift operator $(\mathcal{S}_j \boldsymbol{f})_i = f_{i - j}$. -/
def circulantShift (j : G) (f : G → ℂ) : G → ℂ :=
  fun i ↦ f (i - j)

theorem circulantShift_def (j : G) (f : G → ℂ) :
    circulantShift j f = fun i ↦ f (i - j) := by rfl

@[simp, grind =]
theorem circulantShift_apply (j : G) (f : G → ℂ) (i : G) :
    circulantShift j f i = f (i - j) := by rfl

@[simp]
theorem circulantShift_zero (f : G → ℂ) : circulantShift (0 : G) f = f := by
  ext i; simp

/-- The index-negated (reversed) vector $(\boldsymbol{f}_\ominus)_j = f_{-j}$. -/
def negOrder (f : G → ℂ) : G → ℂ :=
  fun j ↦ f (-j)

theorem negOrder_def (f : G → ℂ) : negOrder f = fun j ↦ f (-j) := by rfl

@[simp, grind =]
theorem negOrder_apply (f : G → ℂ) (j : G) : negOrder f j = f (-j) := by rfl

@[simp]
theorem negOrder_negOrder (f : G → ℂ) : negOrder (negOrder f) = f := by
  ext j; simp

@[simp]
theorem negOrder_stdBasis_zero : negOrder (stdBasis (0 : G)) = stdBasis 0 := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp
  · have hnj : -j ≠ 0 := neg_ne_zero.mpr hj
    rw [negOrder_apply, stdBasis_of_ne hnj, stdBasis_of_ne hj]

end GroupShifts

section Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Circular convolution $(\boldsymbol{f} \ast \boldsymbol{g})_i =
\sum_{j \in G} f_{i - j} g_j$ on a finite abelian group $G$. -/
def circularConv (f g : G → ℂ) : G → ℂ :=
  fun i ↦ ∑ j : G, f (i - j) * g j

theorem circularConv_def (f g : G → ℂ) :
    circularConv f g = fun i ↦ ∑ j : G, f (i - j) * g j := by rfl

@[simp, grind =]
theorem circularConv_apply (f g : G → ℂ) (i : G) :
    circularConv f g i = ∑ j : G, f (i - j) * g j := by rfl

/-- `circularConv` agrees identically with `AddChar.discreteConv`. -/
theorem circularConv_eq_discreteConv (f g : G → ℂ) :
    circularConv f g = AddChar.discreteConv f g := by
  ext i
  rw [circularConv_apply, AddChar.discreteConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Commutativity of circular convolution: $\boldsymbol{f} \ast \boldsymbol{g} =
\boldsymbol{g} \ast \boldsymbol{f}$. -/
theorem circularConv_comm (f g : G → ℂ) :
    circularConv f g = circularConv g f := by
  rw [circularConv_eq_discreteConv, circularConv_eq_discreteConv, AddChar.discreteConv_comm]

/-- Associativity of circular convolution:
$(\boldsymbol{f} \ast \boldsymbol{g}) \ast \boldsymbol{h} =
\boldsymbol{f} \ast (\boldsymbol{g} \ast \boldsymbol{h})$. -/
theorem circularConv_assoc (f g h : G → ℂ) :
    circularConv (circularConv f g) h = circularConv f (circularConv g h) := by
  ext i
  simp only [circularConv_apply, Finset.sum_mul, Finset.mul_sum]
  have hstep : ∀ j : G,
      (∑ k : G, f (i - j - k) * g k * h j) = ∑ k : G, f (i - k) * (g (k - j) * h j) := by
    intro j
    refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun k ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_assoc]
    have hidx : i - j - k = i - (k + j) := by abel
    rw [hidx]
  simp_rw [hstep]
  exact Finset.sum_comm

@[simp]
theorem circularConv_stdBasis_zero_left (f : G → ℂ) :
    circularConv (stdBasis 0) f = f := by
  classical
  ext i
  rw [circularConv_apply, stdBasis_eq_piSingle]
  simp [Pi.single_apply, sub_eq_zero]

@[simp]
theorem circularConv_stdBasis_zero_right (f : G → ℂ) :
    circularConv f (stdBasis 0) = f := by
  rw [circularConv_comm, circularConv_stdBasis_zero_left]

theorem negOrder_circularConv (f g : G → ℂ) :
    negOrder (circularConv f g) = circularConv (negOrder f) (negOrder g) := by
  ext i
  simp only [negOrder_apply, circularConv_apply]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun j ↦ ?_
  simp only [Equiv.neg_apply, neg_neg]
  have hidx : -i - j = -(i - -j) := by abel
  rw [hidx]

/-- Iterated autoconvolution $\ast^m \boldsymbol{f}$ of $m$ copies of $\boldsymbol{f}$, with base
cases $\ast^0 \boldsymbol{f} = \boldsymbol{e}_0$ and $\ast^1 \boldsymbol{f} = \boldsymbol{f}$. -/
noncomputable def iterConv : ℕ → (G → ℂ) → (G → ℂ)
  | 0, _ => stdBasis 0
  | m + 1, f => circularConv (iterConv m f) f

@[simp, grind =]
theorem iterConv_zero (f : G → ℂ) : iterConv 0 f = stdBasis (0 : G) := by rfl

theorem iterConv_succ (m : ℕ) (f : G → ℂ) :
    iterConv (m + 1) f = circularConv (iterConv m f) f := by rfl

@[simp, grind =]
theorem iterConv_one (f : G → ℂ) : iterConv 1 f = f :=
  circularConv_stdBasis_zero_left f

theorem iterConv_add (m p : ℕ) (f : G → ℂ) :
    iterConv (m + p) f = circularConv (iterConv m f) (iterConv p f) := by
  induction p with
  | zero => simp [iterConv_zero]
  | succ p ih =>
    rw [Nat.add_succ, iterConv_succ, ih, iterConv_succ, circularConv_assoc]

/-- Negation commutes with $m$-fold autoconvolution:
$(\ast^m \boldsymbol{f})_\ominus = \ast^m (\boldsymbol{f}_\ominus)$. -/
theorem negOrder_iterConv (m : ℕ) (f : G → ℂ) :
    negOrder (iterConv m f) = iterConv m (negOrder f) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterConv_succ, iterConv_succ, negOrder_circularConv, ih]

end Convolution

/-- Combinatorial mixing property of the Kronecker product: for an $m \times n$ matrix $A$ and
$p \times q$ matrix $B$, every entry product $A_{i,j} B_{k,l}$ occurs at the unique flattened
coordinate $(i p + k, j q + l)$ under `finProdFinEquiv`. -/
theorem kronecker_finProdFinEquiv_apply {R : Type*} [Mul R] {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i : Fin m) (j : Fin n) (k : Fin p) (l : Fin q) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B))
      (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = A i j * B k l ∧
      ((finProdFinEquiv (i, k) : Fin (m * p)) : ℕ) = (i : ℕ) * p + (k : ℕ) ∧
      ((finProdFinEquiv (j, l) : Fin (n * q)) : ℕ) = (j : ℕ) * q + (l : ℕ) := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [Nat.add_comm, Nat.mul_comm]
  · simp [Nat.add_comm, Nat.mul_comm]

end Papers.arxiv_2605_02248

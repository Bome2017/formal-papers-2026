module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "On number of cyclic $n$-roots
   and disjointness of Fourier supports", arXiv:2608.06335, https://arxiv.org/abs/2608.06335.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Matrix.Diagonal

/-!
# Cyclic Fourier Transform, Subgroup Duality, and Support-Disjointness Witnesses on `ZMod n`

This module formalizes the Fourier-analytic framework on finite cyclic groups
$\mathbb{Z}/n\mathbb{Z}$ (`ZMod n`) and the explicit composite-order support-disjointness examples
from Weiqi Zhou, *On number of cyclic $n$-roots and disjointness of Fourier supports*
(`arXiv:2608.06335`), under standard Lean axioms:

1. **Normalized cyclic Fourier matrix and forward/inverse transforms**: `cyclicChar`,
   `fourierMatrix` ($F = n^{-1/2}[\zeta_n^{jk}]_{j,k \in \mathbb{Z}_n}$), `fourierTransform`
   ($\hat x = F x$, $+st$ phase) and `invFourierTransform` ($\check x = F^{-1} x = n^{-1/2}
   \mathcal{F} x$, $-st$ phase), unitarity ($F F^* = F^* F = I$, $F^{-1} = F^*$), inversion,
   Parseval identities, and bridges to Mathlib's `ZMod.dft` (`𝓕`).
2. **Bi-disjoint time-frequency support and characteristic vectors**: `HasBiDisjointSupport`
   ($u_i v_i = \hat u_i \check v_i = 0$ for all $i$), `hasBiDisjointSupport_iff_disjoint_support`,
   symmetry, and `setIndicator` ($\mathbf{1}_A$) with its Fourier transform on finite subsets.
3. **Circulant shift $T$, discrete modulation $M$, and Fourier intertwining**: `circulantShift`,
   `modulationOp`, `modulationPow`, `modulationMatrix`, periodicity $T^n = M^n = I$, and
   $F T x = M \hat x$ together with iterated shift and modulation companions.
4. **Divisor subgroups $H_d$, orthogonal subgroups $H_d^\perp$, and Poisson summation**:
   `divisorSubgroup` ($H_d = (n/d)\mathbb{Z}_n$ of cardinality $d$), `orthogonalSubgroup`, duality
   $H_d^\perp = H_{n/d}$, and $\widehat{\mathbf{1}}_{H_d} = \frac{d}{\sqrt{n}}
   \mathbf{1}_{H_d^\perp}$.
5. **Explicit composite-order examples at $n = 30$ and $n = 6$**: support computations and
   bi-disjointness proofs for `example30U`, `example30V` and `example6U`, `example6V`.

## Main declarations

* `Papers.arxiv_2608_06335.cyclicChar`, `Papers.arxiv_2608_06335.fourierMatrix`,
  `Papers.arxiv_2608_06335.fourierTransform`, `Papers.arxiv_2608_06335.invFourierTransform`,
  `Papers.arxiv_2608_06335.fourierMatrix_inv`,
  `Papers.arxiv_2608_06335.invFourierTransform_eq_inv_mulVec`,
  `Papers.arxiv_2608_06335.sum_norm_fourierTransform_sq`.
* `Papers.arxiv_2608_06335.HasBiDisjointSupport`,
  `Papers.arxiv_2608_06335.hasBiDisjointSupport_iff_disjoint_support`,
  `Papers.arxiv_2608_06335.setIndicator`.
* `Papers.arxiv_2608_06335.circulantShift`, `Papers.arxiv_2608_06335.modulationOp`,
  `Papers.arxiv_2608_06335.modulationPow`, `Papers.arxiv_2608_06335.modulationMatrix`,
  `Papers.arxiv_2608_06335.fourierTransform_circulantShift`.
* `Papers.arxiv_2608_06335.divisorSubgroup`, `Papers.arxiv_2608_06335.orthogonalSubgroup`,
  `Papers.arxiv_2608_06335.orthogonalSubgroup_divisorSubgroup`,
  `Papers.arxiv_2608_06335.fourierTransform_setIndicator_divisorSubgroup`.
* `Papers.arxiv_2608_06335.example30U`, `Papers.arxiv_2608_06335.example30V`,
  `Papers.arxiv_2608_06335.hasBiDisjointSupport_example30`,
  `Papers.arxiv_2608_06335.example6U`, `Papers.arxiv_2608_06335.example6V`,
  `Papers.arxiv_2608_06335.hasBiDisjointSupport_example6`.

## Source correspondence

* Section 1 (`bspqr.tex`, lines 60–102):
  - `\label{EqCRR}`: `HasBiDisjointSupport`, `hasBiDisjointSupport_def`, `hasBiDisjointSupport_iff`.
  - `\label{EqCRR2}`: `hasBiDisjointSupport_iff_disjoint_support`.
  - `\label{ExCR}`: `example30SetA`, `example30SetB`, `example30SetC`, `example30U`, `example30V`,
    `example30U_ne_zero`, `example30V_ne_zero`, `support_example30U`, `support_example30V`,
    `support_fourierTransform_example30U`, `support_invFourierTransform_example30V`,
    `hasBiDisjointSupport_example30`.
  - `\label{ExCR2}`: `example6U`, `example6V`, `example6U_ne_zero`, `example6V_ne_zero`,
    `support_example6U`, `support_example6V`, `fourierTransform_example6U_eq_zero_of_even`,
    `invFourierTransform_example6V_eq_fourierTransform`,
    `invFourierTransform_example6V_eq_zero_of_odd`, `hasBiDisjointSupport_example6`.
* Section 2.1 (`bspqr.tex`, lines 107–136):
  - Character table & Fourier transforms: `cyclicChar`, `fourierMatrix`, `fourierTransform`,
    `invFourierTransform`, `invFourierTransform_eq_inv_mulVec`, `fourierTransform_setIndicator`.
  - `\label{EqTM}`: `circulantShift`, `modulationOp`, `modulationMatrix`,
    `fourierTransform_circulantShift`, `fourierTransform_circulantShift_iterate`,
    `invFourierTransform_circulantShift_iterate`.
  - `\label{EqPerp}`: `divisorSubgroup`, `orthogonalSubgroup`, `card_divisorSubgroup`,
    `orthogonalSubgroup_divisorSubgroup`.
  - `\label{EqPoisson}`: `fourierTransform_setIndicator_divisorSubgroup`,
    `invFourierTransform_setIndicator_divisorSubgroup`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

namespace Papers.arxiv_2608_06335

/-! ### Section 1: Cyclic Characters, Fourier Matrix, and Forward/Inverse Transforms -/

section FourierTransforms

private lemma sqrt_natCast_ne_zero (n : ℕ) [NeZero n] : (Real.sqrt n : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'

private lemma inv_sqrt_mul_inv_sqrt (n : ℕ) :
    (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)

private lemma stdAddChar_ne_zero {n : ℕ} [NeZero n] (x : ZMod n) : ZMod.stdAddChar x ≠ 0 := by
  intro h0
  have hnorm := (ZMod.stdAddChar (N := n)).norm_apply x
  rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm

private lemma stdAddChar_eq_one_iff {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar x = 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ZMod.injective_stdAddChar ?_, fun h ↦ by rw [h, AddChar.map_zero_eq_one]⟩
  rw [h, AddChar.map_zero_eq_one]

private lemma star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

private lemma sum_stdAddChar_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    ∑ s : ZMod n, ZMod.stdAddChar (t * s) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ht)

/-- The cyclic character pairing $\chi_s(t) = e^{2\pi i s t / n}$ on `ZMod n`. -/
noncomputable def cyclicChar (n : ℕ) [NeZero n] (s t : ZMod n) : ℂ := ZMod.stdAddChar (s * t)

theorem cyclicChar_def (n : ℕ) [NeZero n] :
    cyclicChar n = fun s t : ZMod n ↦ ZMod.stdAddChar (s * t) := by rfl

@[simp, grind =] theorem cyclicChar_apply (n : ℕ) [NeZero n] (s t : ZMod n) :
    cyclicChar n s t = ZMod.stdAddChar (s * t) := by rfl

/-- Evaluating `cyclicChar` at `0` on the left gives `1`. -/
theorem cyclicChar_zero_left {n : ℕ} [NeZero n] (t : ZMod n) : cyclicChar n 0 t = 1 := by
  simp

/-- Evaluating `cyclicChar` at `0` on the right gives `1`. -/
theorem cyclicChar_zero_right {n : ℕ} [NeZero n] (s : ZMod n) : cyclicChar n s 0 = 1 := by
  simp

/-- Symmetry $\chi_s(t) = \chi_t(s)$ of `cyclicChar`. -/
theorem cyclicChar_comm {n : ℕ} [NeZero n] (s t : ZMod n) :
    cyclicChar n s t = cyclicChar n t s := by simp [mul_comm]

/-- Multiplicativity of `cyclicChar` in its first argument. -/
theorem cyclicChar_add_left {n : ℕ} [NeZero n] (s₁ s₂ t : ZMod n) :
    cyclicChar n (s₁ + s₂) t = cyclicChar n s₁ t * cyclicChar n s₂ t := by
  rw [cyclicChar_apply, cyclicChar_apply, cyclicChar_apply, add_mul, AddChar.map_add_eq_mul]

/-- Multiplicativity of `cyclicChar` in its second argument. -/
theorem cyclicChar_add_right {n : ℕ} [NeZero n] (s t₁ t₂ : ZMod n) :
    cyclicChar n s (t₁ + t₂) = cyclicChar n s t₁ * cyclicChar n s t₂ := by
  rw [cyclicChar_apply, cyclicChar_apply, cyclicChar_apply, mul_add, AddChar.map_add_eq_mul]

/-- Negating the first argument of `cyclicChar` conjugates the character value. -/
theorem cyclicChar_neg_left {n : ℕ} [NeZero n] (s t : ZMod n) :
    cyclicChar n (-s) t = star (cyclicChar n s t) := by
  rw [cyclicChar_apply, cyclicChar_apply, neg_mul, star_stdAddChar]

/-- Negating the second argument of `cyclicChar` conjugates the character value. -/
theorem cyclicChar_neg_right {n : ℕ} [NeZero n] (s t : ZMod n) :
    cyclicChar n s (-t) = star (cyclicChar n s t) := by
  rw [cyclicChar_apply, cyclicChar_apply, mul_neg, star_stdAddChar]

/-- Every value of `cyclicChar` has unit complex norm. -/
theorem norm_cyclicChar {n : ℕ} [NeZero n] (s t : ZMod n) : ‖cyclicChar n s t‖ = 1 := by
  rw [cyclicChar_apply]; exact (ZMod.stdAddChar (N := n)).norm_apply (s * t)

/-- The normalized $n \times n$ cyclic Fourier matrix
$F = n^{-1/2} [\zeta_n^{jk}]_{j,k \in \mathbb{Z}_n}$. -/
noncomputable def fourierMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun j k ↦ (Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar (j * k)

theorem fourierMatrix_def (n : ℕ) [NeZero n] :
    fourierMatrix n = Matrix.of fun j k ↦ (Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar (j * k) := by rfl

@[simp, grind =] theorem fourierMatrix_apply (n : ℕ) [NeZero n] (j k : ZMod n) :
    fourierMatrix n j k = (Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar (j * k) := by rfl

@[simp] theorem fourierMatrix_transpose (n : ℕ) [NeZero n] :
    (fourierMatrix n)ᵀ = fourierMatrix n := by ext j k; simp [mul_comm]

/-- The forward cyclic Fourier transform $\hat x = F x$ on `ZMod n`, with positive phase
$(\hat x)(t) = n^{-1/2} \sum_{s \in \mathbb{Z}_n} x(s)\,\zeta_n^{st}$. -/
noncomputable def fourierTransform {n : ℕ} [NeZero n] (x : ZMod n → ℂ) : ZMod n → ℂ :=
  (fourierMatrix n).mulVec x

theorem fourierTransform_def {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    fourierTransform x = (fourierMatrix n).mulVec x := by rfl

@[simp, grind =] theorem fourierTransform_apply {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (t : ZMod n) :
    fourierTransform x t =
      (Real.sqrt n : ℂ)⁻¹ * ∑ s : ZMod n, x s * ZMod.stdAddChar (s * t) := by
  rw [fourierTransform_def, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [fourierMatrix_apply, mul_comm t s]; ring

@[simp] theorem fourierTransform_zero {n : ℕ} [NeZero n] :
    fourierTransform (0 : ZMod n → ℂ) = 0 := by rw [fourierTransform_def, Matrix.mulVec_zero]

/-- Additivity of `fourierTransform`. -/
theorem fourierTransform_add {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    fourierTransform (x + y) = fourierTransform x + fourierTransform y := by
  rw [fourierTransform_def, fourierTransform_def, fourierTransform_def, Matrix.mulVec_add]

@[simp] theorem fourierTransform_neg {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    fourierTransform (-x) = -fourierTransform x := by
  rw [fourierTransform_def, fourierTransform_def, Matrix.mulVec_neg]

/-- Subtractivity of `fourierTransform`. -/
theorem fourierTransform_sub {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    fourierTransform (x - y) = fourierTransform x - fourierTransform y := by
  rw [sub_eq_add_neg, fourierTransform_add, fourierTransform_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `fourierTransform`. -/
theorem fourierTransform_smul {n : ℕ} [NeZero n] (c : ℂ) (x : ZMod n → ℂ) :
    fourierTransform (c • x) = c • fourierTransform x := by
  rw [fourierTransform_def, fourierTransform_def, Matrix.mulVec_smul]

/-- The inverse cyclic Fourier transform $\check x$ on `ZMod n`, defined by
$(\check x)(t) = n^{-1/2} \sum_{s \in \mathbb{Z}_n} x(s)\,\zeta_n^{-st}$. -/
noncomputable def invFourierTransform {n : ℕ} [NeZero n] (x : ZMod n → ℂ) : ZMod n → ℂ :=
  fun t ↦ (Real.sqrt n : ℂ)⁻¹ * ∑ s : ZMod n, x s * ZMod.stdAddChar (-(s * t))

theorem invFourierTransform_def {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    invFourierTransform x =
      fun t ↦ (Real.sqrt n : ℂ)⁻¹ * ∑ s : ZMod n, x s * ZMod.stdAddChar (-(s * t)) := by rfl

@[simp, grind =] theorem invFourierTransform_apply {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) (t : ZMod n) :
    invFourierTransform x t =
      (Real.sqrt n : ℂ)⁻¹ * ∑ s : ZMod n, x s * ZMod.stdAddChar (-(s * t)) := by rfl

@[simp] theorem invFourierTransform_zero {n : ℕ} [NeZero n] :
    invFourierTransform (0 : ZMod n → ℂ) = 0 := by ext t; simp

/-- Additivity of `invFourierTransform`. -/
theorem invFourierTransform_add {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    invFourierTransform (x + y) = invFourierTransform x + invFourierTransform y := by
  ext t; simp [add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem invFourierTransform_neg {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    invFourierTransform (-x) = -invFourierTransform x := by
  ext t; simp [Finset.sum_neg_distrib]

/-- Subtractivity of `invFourierTransform`. -/
theorem invFourierTransform_sub {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    invFourierTransform (x - y) = invFourierTransform x - invFourierTransform y := by
  rw [sub_eq_add_neg, invFourierTransform_add, invFourierTransform_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `invFourierTransform`. -/
theorem invFourierTransform_smul {n : ℕ} [NeZero n] (c : ℂ) (x : ZMod n → ℂ) :
    invFourierTransform (c • x) = c • invFourierTransform x := by
  ext t; simp only [invFourierTransform_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ s : ZMod n, c * x s * ZMod.stdAddChar (-(s * t)) =
      c * ∑ s : ZMod n, x s * ZMod.stdAddChar (-(s * t)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum]; ring

/-- Right unitarity $F F^* = I$ of `fourierMatrix`. -/
theorem fourierMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    fourierMatrix n * (fourierMatrix n)ᴴ = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext j k; rw [Matrix.mul_apply]
  have hterm (s : ZMod n) : fourierMatrix n j s * (fourierMatrix n)ᴴ s k =
      (n : ℂ)⁻¹ * ZMod.stdAddChar ((j - k) * s) := by
    rw [Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply, star_mul, star_inv₀,
      RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, star_stdAddChar, sub_mul,
      sub_eq_add_neg, AddChar.map_add_eq_mul, ← inv_sqrt_mul_inv_sqrt n]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases hjk : j = k
  · subst hjk; simp [hn]
  · simp [hjk, sub_ne_zero.mpr hjk]

/-- Left unitarity $F^* F = I$ of `fourierMatrix`. -/
theorem conjTranspose_mul_fourierMatrix (n : ℕ) [NeZero n] :
    (fourierMatrix n)ᴴ * fourierMatrix n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext j k; rw [Matrix.mul_apply]
  have hterm (s : ZMod n) : (fourierMatrix n)ᴴ j s * fourierMatrix n s k =
      (n : ℂ)⁻¹ * ZMod.stdAddChar ((k - j) * s) := by
    rw [Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply, star_mul, star_inv₀,
      RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, star_stdAddChar, mul_comm s j,
      mul_comm s k, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, ← inv_sqrt_mul_inv_sqrt n]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul]
  by_cases hjk : j = k
  · subst hjk; simp [hn]
  · simp [hjk, sub_ne_zero.mpr (Ne.symm hjk)]

/-- The matrix inverse of `fourierMatrix n` is its conjugate transpose `(fourierMatrix n)ᴴ`. -/
theorem fourierMatrix_inv (n : ℕ) [NeZero n] : (fourierMatrix n)⁻¹ = (fourierMatrix n)ᴴ :=
  Matrix.inv_eq_right_inv (fourierMatrix_mul_conjTranspose n)

/-- Matrix-inverse realization $\check x = F^{-1} x$ of `invFourierTransform`. -/
theorem invFourierTransform_eq_inv_mulVec {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    invFourierTransform x = (fourierMatrix n)⁻¹.mulVec x := by
  ext t; rw [fourierMatrix_inv, invFourierTransform_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.conjTranspose_apply, fourierMatrix_apply, star_mul, star_inv₀, RCLike.star_def,
    Complex.conj_ofReal, ← RCLike.star_def, star_stdAddChar]; ring

@[simp] theorem invFourierTransform_fourierTransform {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    invFourierTransform (fourierTransform x) = x := by
  rw [invFourierTransform_eq_inv_mulVec, fourierTransform_def, Matrix.mulVec_mulVec,
    fourierMatrix_inv, conjTranspose_mul_fourierMatrix, Matrix.one_mulVec]

@[simp] theorem fourierTransform_invFourierTransform {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    fourierTransform (invFourierTransform x) = x := by
  rw [fourierTransform_def, invFourierTransform_eq_inv_mulVec, Matrix.mulVec_mulVec,
    fourierMatrix_inv, fourierMatrix_mul_conjTranspose, Matrix.one_mulVec]

/-- Pointwise identification of `invFourierTransform` with `ZMod.dft` (`𝓕`) scaled by
$n^{-1/2}$. -/
theorem invFourierTransform_eq_dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (t : ZMod n) :
    invFourierTransform x t = (Real.sqrt n : ℂ)⁻¹ * 𝓕 x t := by
  rw [invFourierTransform_apply, ZMod.dft_apply]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Pointwise identification of `fourierTransform` with frequency-reversed `ZMod.dft` (`𝓕`) scaled
by $n^{-1/2}$. -/
theorem fourierTransform_eq_dft_neg {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (t : ZMod n) :
    fourierTransform x t = (Real.sqrt n : ℂ)⁻¹ * 𝓕 x (-t) := by
  rw [fourierTransform_apply, ZMod.dft_apply]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_neg, neg_neg, smul_eq_mul, mul_comm]

/-- Pointwise reflection relation $\check x(t) = \hat x(-t)$ between inverse and forward cyclic
Fourier transforms. -/
theorem invFourierTransform_apply_eq_fourierTransform_neg {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) (t : ZMod n) :
    invFourierTransform x t = fourierTransform x (-t) := by
  rw [invFourierTransform_eq_dft, fourierTransform_eq_dft_neg, neg_neg]

/-- Double forward Fourier transform reflects coordinates: $(\mathcal{F}_+^2 x)(t) = x(-t)$. -/
theorem fourierTransform_fourierTransform {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (t : ZMod n) :
    fourierTransform (fourierTransform x) t = x (-t) := by
  have h := invFourierTransform_apply_eq_fourierTransform_neg (fourierTransform x) (-t)
  rw [neg_neg, invFourierTransform_fourierTransform] at h; exact h.symm

/-- For an even function $x(-s) = x(s)$ on `ZMod n`, the inverse and forward cyclic Fourier
transforms coincide. -/
theorem fourierTransform_eq_invFourierTransform_of_even {n : ℕ} [NeZero n] {x : ZMod n → ℂ}
    (hx : ∀ s : ZMod n, x (-s) = x s) :
    invFourierTransform x = fourierTransform x := by
  have heven : (𝓕 x).Even := ZMod.dft_even_iff.mpr hx
  ext t; rw [invFourierTransform_eq_dft, fourierTransform_eq_dft_neg, heven t]

@[simp] theorem fourierTransform_eq_zero_iff {n : ℕ} [NeZero n] {x : ZMod n → ℂ} :
    fourierTransform x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by rw [← invFourierTransform_fourierTransform x, h, invFourierTransform_zero],
    fun h ↦ by rw [h, fourierTransform_zero]⟩

@[simp] theorem invFourierTransform_eq_zero_iff {n : ℕ} [NeZero n] {x : ZMod n → ℂ} :
    invFourierTransform x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by rw [← fourierTransform_invFourierTransform x, h, fourierTransform_zero],
    fun h ↦ by rw [h, invFourierTransform_zero]⟩

/-- The support of `invFourierTransform x` coincides with the support of `𝓕 x`. -/
theorem support_invFourierTransform_eq_dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    Function.support (invFourierTransform x) = Function.support (𝓕 x) := by
  ext t; rw [Function.mem_support, Function.mem_support, invFourierTransform_eq_dft,
    mul_ne_zero_iff_left (inv_ne_zero (sqrt_natCast_ne_zero n))]

/-- The support of `fourierTransform x` is the negation preimage of the support of `𝓕 x`. -/
theorem support_fourierTransform_eq_neg_preimage_dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    Function.support (fourierTransform x) = Neg.neg ⁻¹' Function.support (𝓕 x) := by
  ext t; rw [Function.mem_support, Set.mem_preimage, Function.mem_support,
    fourierTransform_eq_dft_neg, mul_ne_zero_iff_left (inv_ne_zero (sqrt_natCast_ne_zero n))]

/-- Equality of support cardinalities for `invFourierTransform` and `ZMod.dft`. -/
theorem ncard_support_invFourierTransform_eq_dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (Function.support (invFourierTransform x)).ncard = (Function.support (𝓕 x)).ncard := by
  rw [support_invFourierTransform_eq_dft]

/-- Equality of support cardinalities for `fourierTransform` and `ZMod.dft`. -/
theorem ncard_support_fourierTransform_eq_dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (Function.support (fourierTransform x)).ncard = (Function.support (𝓕 x)).ncard := by
  rw [support_fourierTransform_eq_neg_preimage_dft]
  have himg : (Neg.neg : ZMod n → ZMod n) '' Function.support (𝓕 x) =
      Neg.neg ⁻¹' Function.support (𝓕 x) := by
    ext t; exact ⟨fun ⟨s, hs, hst⟩ ↦ by subst hst; simpa using hs, fun ht ↦ ⟨-t, ht, neg_neg t⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ neg_injective]

/-- Equality of support cardinalities for `invFourierTransform` and `fourierTransform`. -/
theorem ncard_support_invFourierTransform_eq_fourierTransform {n : ℕ} [NeZero n]
    (x : ZMod n → ℂ) :
    (Function.support (invFourierTransform x)).ncard =
      (Function.support (fourierTransform x)).ncard := by
  rw [ncard_support_invFourierTransform_eq_dft, ncard_support_fourierTransform_eq_dft]

/-- Sesquilinear Parseval identity for `fourierTransform` on `ZMod n`:
$\sum_{t \in \mathbb{Z}_n} \overline{\hat x(t)}\,\hat y(t) =
\sum_{s \in \mathbb{Z}_n} \overline{x(s)}\,y(s)$. -/
theorem sum_star_mul_fourierTransform {n : ℕ} [NeZero n] (x y : ZMod n → ℂ) :
    ∑ t : ZMod n, star (fourierTransform x t) * fourierTransform y t =
      ∑ s : ZMod n, star (x s) * y s := by
  have hterm (t : ZMod n) : star (fourierTransform x t) * fourierTransform y t =
      ∑ r : ZMod n, ∑ s : ZMod n,
        star (x r) * ((fourierMatrix n)ᴴ r t * fourierMatrix n t s) * y s := by
    rw [fourierTransform_def, fourierTransform_def, Matrix.mulVec, Matrix.mulVec, dotProduct,
      dotProduct, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.conjTranspose_apply, star_mul]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∑ s : ZMod n, ∑ t : ZMod n,
        star (x r) * ((fourierMatrix n)ᴴ r t * fourierMatrix n t s) * y s =
      ∑ s : ZMod n, star (x r) * (((fourierMatrix n)ᴴ * fourierMatrix n) r s) * y s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [hrow, conjTranspose_mul_fourierMatrix, Finset.sum_eq_single r]
  · simp
  · intro s _ hsr; simp [Ne.symm hsr]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Plancherel norm-square identity for `fourierTransform` on `ZMod n`:
$\sum_{t \in \mathbb{Z}_n} \|\hat x(t)\|^2 = \sum_{s \in \mathbb{Z}_n} \|x(s)\|^2$. -/
theorem sum_norm_fourierTransform_sq {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    ∑ t : ZMod n, ‖fourierTransform x t‖ ^ 2 = ∑ s : ZMod n, ‖x s‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hreidx :
      ∑ t : ZMod n, ‖fourierTransform x t‖ ^ 2 = (n : ℝ)⁻¹ * ∑ k : ZMod n, ‖𝓕 x k‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun t ↦ ?_
    rw [Equiv.neg_apply, fourierTransform_eq_dft_neg, norm_mul, mul_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hreidx, ZMod.sum_norm_dft_sq_eq, inv_mul_cancel_left₀ hn]

/-- Plancherel norm-square identity for `invFourierTransform` on `ZMod n`:
$\sum_{t \in \mathbb{Z}_n} \|\check x(t)\|^2 = \sum_{s \in \mathbb{Z}_n} \|x(s)\|^2$. -/
theorem sum_norm_invFourierTransform_sq {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    ∑ t : ZMod n, ‖invFourierTransform x t‖ ^ 2 = ∑ s : ZMod n, ‖x s‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm :
      ∑ t : ZMod n, ‖invFourierTransform x t‖ ^ 2 = (n : ℝ)⁻¹ * ∑ t : ZMod n, ‖𝓕 x t‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [invFourierTransform_eq_dft, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hterm, ZMod.sum_norm_dft_sq_eq, inv_mul_cancel_left₀ hn]

end FourierTransforms

/-! ### Section 2: Bi-Disjoint Time-Frequency Support and Characteristic Vectors -/

section BiDisjointAndIndicators

/-- Time- and frequency-domain orthogonality condition $u_i v_i = \hat u_i \check v_i = 0$ for all
$i \in \mathbb{Z}_n$, arising in Haagerup's cyclic $n$-root reduction. -/
def HasBiDisjointSupport {n : ℕ} [NeZero n] (u v : ZMod n → ℂ) : Prop :=
  ∀ i : ZMod n, u i * v i = 0 ∧ fourierTransform u i * invFourierTransform v i = 0

/-- Definitional formula for `HasBiDisjointSupport`. -/
theorem hasBiDisjointSupport_def {n : ℕ} [NeZero n] (u v : ZMod n → ℂ) :
    HasBiDisjointSupport u v =
      (∀ i : ZMod n, u i * v i = 0 ∧ fourierTransform u i * invFourierTransform v i = 0) := by rfl

/-- Pointwise equivalence for `HasBiDisjointSupport`. -/
@[simp, grind =] theorem hasBiDisjointSupport_iff {n : ℕ} [NeZero n] {u v : ZMod n → ℂ} :
    HasBiDisjointSupport u v ↔
      ∀ i : ZMod n, u i * v i = 0 ∧ fourierTransform u i * invFourierTransform v i = 0 := by rfl

/-- Equivalence between pointwise vanishing $u_i v_i = \hat u_i \check v_i = 0$ and disjointness of
both time supports $\mathrm{supp}(u), \mathrm{supp}(v)$ and frequency supports
$\mathrm{supp}(\hat u), \mathrm{supp}(\check v)$. -/
theorem hasBiDisjointSupport_iff_disjoint_support {n : ℕ} [NeZero n] {u v : ZMod n → ℂ} :
    HasBiDisjointSupport u v ↔
      Disjoint (Function.support u) (Function.support v) ∧
        Disjoint (Function.support (fourierTransform u))
          (Function.support (invFourierTransform v)) := by
  rw [hasBiDisjointSupport_iff, forall_and, Set.disjoint_left, Set.disjoint_left]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_) <;>
    simp only [Function.mem_support, mul_eq_zero, not_not]
  · exact ⟨fun h hu ↦ h.resolve_left hu, fun h ↦ Classical.em (u i = 0) |>.imp_right h⟩
  · exact ⟨fun h hu ↦ h.resolve_left hu,
      fun h ↦ Classical.em (fourierTransform u i = 0) |>.imp_right h⟩

/-- Symmetry of `HasBiDisjointSupport`: if $(u, v)$ has bi-disjoint support, so does $(v, u)$. -/
theorem HasBiDisjointSupport.symm {n : ℕ} [NeZero n] {u v : ZMod n → ℂ}
    (h : HasBiDisjointSupport u v) : HasBiDisjointSupport v u := by
  intro i; refine ⟨by rw [mul_comm]; exact (h i).1, ?_⟩
  have hfreq := (h (-i)).2
  rwa [← invFourierTransform_apply_eq_fourierTransform_neg u i,
    invFourierTransform_apply_eq_fourierTransform_neg v (-i), neg_neg, mul_comm] at hfreq

/-- Commutativity of `HasBiDisjointSupport`. -/
theorem hasBiDisjointSupport_comm {n : ℕ} [NeZero n] {u v : ZMod n → ℂ} :
    HasBiDisjointSupport u v ↔ HasBiDisjointSupport v u :=
  ⟨HasBiDisjointSupport.symm, HasBiDisjointSupport.symm⟩

/-- Complex-valued characteristic vector $\mathbf{1}_A \colon \alpha \to \mathbb{C}$ of a set
$A \subseteq \alpha$, equal to $1$ on $A$ and $0$ outside $A$. -/
noncomputable def setIndicator {α : Type*} (A : Set α) : α → ℂ := A.indicator 1

theorem setIndicator_def {α : Type*} (A : Set α) : setIndicator A = A.indicator 1 := by rfl

/-- Pointwise evaluation of `setIndicator A` on $a \in A$. -/
theorem setIndicator_of_mem {α : Type*} {A : Set α} {a : α} (ha : a ∈ A) :
    setIndicator A a = 1 := by rw [setIndicator_def, Set.indicator_of_mem ha, Pi.one_apply]

/-- Pointwise evaluation of `setIndicator A` outside $A$. -/
theorem setIndicator_of_notMem {α : Type*} {A : Set α} {a : α} (ha : a ∉ A) :
    setIndicator A a = 0 := by rw [setIndicator_def, Set.indicator_of_notMem ha]

@[simp] theorem support_setIndicator {α : Type*} (A : Set α) :
    Function.support (setIndicator A) = A := by
  ext a; by_cases ha : a ∈ A <;> simp [ha, setIndicator_of_mem, setIndicator_of_notMem]

/-- `setIndicator A` is non-zero as a function if and only if $A$ is nonempty. -/
theorem setIndicator_ne_zero_iff {α : Type*} {A : Set α} :
    setIndicator A ≠ 0 ↔ A.Nonempty := by
  rw [← Function.support_nonempty_iff, support_setIndicator]

@[simp] theorem setIndicator_apply_ne_zero_iff {α : Type*} {A : Set α} {a : α} :
    setIndicator A a ≠ 0 ↔ a ∈ A := by rw [← Function.mem_support, support_setIndicator]

/-- Forward cyclic Fourier transform of the characteristic vector $\mathbf{1}_A$ of a finite subset
$A \subseteq \mathbb{Z}_n$: $\widehat{\mathbf{1}}_A(t) = n^{-1/2} \sum_{a \in A} \zeta_n^{at}$. -/
theorem fourierTransform_setIndicator {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (t : ZMod n) :
    fourierTransform (setIndicator (A : Set (ZMod n))) t =
      (Real.sqrt n : ℂ)⁻¹ * ∑ a ∈ A, ZMod.stdAddChar (a * t) := by
  rw [fourierTransform_apply]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · exact Finset.sum_congr rfl fun a ha ↦ by
      rw [setIndicator_of_mem (Finset.mem_coe.mpr ha), one_mul]
  · intro s _ hs; rw [setIndicator_of_notMem (by simpa using hs), zero_mul]

end BiDisjointAndIndicators

/-! ### Section 3: Circulant Shift $T$, Discrete Modulation $M$, and Fourier Intertwining -/

section ShiftAndModulation

/-- The circulant right-shift operator $T \colon (\mathbb{Z}_n \to \mathbb{C}) \to
(\mathbb{Z}_n \to \mathbb{C})$ sending $x \mapsto (k \mapsto x(k - 1))$. -/
def circulantShift {n : ℕ} (x : ZMod n → ℂ) : ZMod n → ℂ := fun k ↦ x (k - 1)

theorem circulantShift_def {n : ℕ} (x : ZMod n → ℂ) :
    circulantShift x = fun k ↦ x (k - 1) := by rfl

@[simp, grind =] theorem circulantShift_apply {n : ℕ} (x : ZMod n → ℂ) (k : ZMod n) :
    circulantShift x k = x (k - 1) := by rfl

/-- Iterating `circulantShift` $k$ times shifts the index by $k \bmod n$:
$(T^k x)(j) = x(j - k)$. -/
theorem circulantShift_iterate_apply {n : ℕ} (k : ℕ) (x : ZMod n → ℂ) (j : ZMod n) :
    (circulantShift^[k] x) j = x (j - k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', circulantShift_apply, ih]; congr 1; push_cast; ring

@[simp] theorem circulantShift_iterate_self {n : ℕ} :
    circulantShift^[n] = (id : (ZMod n → ℂ) → (ZMod n → ℂ)) := by
  ext x j; rw [circulantShift_iterate_apply, ZMod.natCast_self, sub_zero, id_eq]

/-- The support of `circulantShift x` is the unit-shifted support $1 + \mathrm{supp}(x)$. -/
theorem support_circulantShift {n : ℕ} (x : ZMod n → ℂ) :
    Function.support (circulantShift x) = (fun a : ZMod n ↦ 1 + a) '' Function.support x := by
  ext k
  exact ⟨fun hk ↦ ⟨k - 1, hk, add_sub_cancel 1 k⟩,
    fun ⟨a, ha, hka⟩ ↦ by subst hka; simpa [Function.mem_support] using ha⟩

/-- The support of the $k$-fold circulant shift $T^k x$ is $k + \mathrm{supp}(x)$. -/
theorem support_circulantShift_iterate {n : ℕ} (k : ℕ) (x : ZMod n → ℂ) :
    Function.support (circulantShift^[k] x) =
      (fun a : ZMod n ↦ (k : ZMod n) + a) '' Function.support x := by
  ext j
  exact ⟨fun hj ↦ ⟨j - k, by rwa [Function.mem_support, circulantShift_iterate_apply] at hj,
      add_sub_cancel (k : ZMod n) j⟩,
    fun ⟨a, ha, hja⟩ ↦ by
      subst hja; rwa [Function.mem_support, circulantShift_iterate_apply, add_sub_cancel_left]⟩

/-- Applying `circulantShift` to `setIndicator A` yields the indicator of $1 + A$. -/
theorem circulantShift_setIndicator {n : ℕ} (A : Set (ZMod n)) :
    circulantShift (setIndicator A) = setIndicator ((fun a : ZMod n ↦ 1 + a) '' A) := by
  have himg (k : ZMod n) : k ∈ (fun a : ZMod n ↦ 1 + a) '' A ↔ k - 1 ∈ A :=
    ⟨fun ⟨a, ha, hka⟩ ↦ by subst hka; simpa using ha, fun hk ↦ ⟨k - 1, hk, add_sub_cancel 1 k⟩⟩
  ext k; rw [circulantShift_apply]
  by_cases hk : k - 1 ∈ A
  · rw [setIndicator_of_mem hk, setIndicator_of_mem ((himg k).mpr hk)]
  · rw [setIndicator_of_notMem hk, setIndicator_of_notMem (mt (himg k).mp hk)]

/-- The discrete modulation operator $M \colon (\mathbb{Z}_n \to \mathbb{C}) \to
(\mathbb{Z}_n \to \mathbb{C})$ sending $x \mapsto (k \mapsto \zeta_n^k x(k))$. -/
noncomputable def modulationOp {n : ℕ} [NeZero n] (x : ZMod n → ℂ) : ZMod n → ℂ :=
  fun k ↦ ZMod.stdAddChar k * x k

theorem modulationOp_def {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    modulationOp x = fun k ↦ ZMod.stdAddChar k * x k := by rfl

@[simp, grind =] theorem modulationOp_apply {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (k : ZMod n) :
    modulationOp x k = ZMod.stdAddChar k * x k := by rfl

/-- Integer-power discrete modulation $M^m$ on `ZMod n`, sending
$x \mapsto (k \mapsto \zeta_n^{mk} x(k))$ for $m \in \mathbb{Z}$. -/
noncomputable def modulationPow {n : ℕ} [NeZero n] (m : ℤ) (x : ZMod n → ℂ) : ZMod n → ℂ :=
  fun k ↦ ZMod.stdAddChar ((m : ZMod n) * k) * x k

theorem modulationPow_def {n : ℕ} [NeZero n] (m : ℤ) (x : ZMod n → ℂ) :
    modulationPow m x = fun k ↦ ZMod.stdAddChar ((m : ZMod n) * k) * x k := by rfl

@[simp, grind =] theorem modulationPow_apply {n : ℕ} [NeZero n]
    (m : ℤ) (x : ZMod n → ℂ) (k : ZMod n) :
    modulationPow m x k = ZMod.stdAddChar ((m : ZMod n) * k) * x k := by rfl

/-- Iterating `modulationOp` $k$ times agrees with `modulationPow k`. -/
theorem modulationOp_iterate_eq_modulationPow {n : ℕ} [NeZero n] (k : ℕ) (x : ZMod n → ℂ) :
    modulationOp^[k] x = modulationPow (k : ℤ) x := by
  induction k with
  | zero => ext j; simp
  | succ k ih =>
    ext j; rw [Function.iterate_succ_apply', ih, modulationOp_apply, modulationPow_apply,
      modulationPow_apply, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; push_cast; ring

@[simp] theorem modulationOp_iterate_self {n : ℕ} [NeZero n] :
    (modulationOp (n := n))^[n] = id := by
  ext x j; rw [modulationOp_iterate_eq_modulationPow, modulationPow_apply, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, one_mul, id_eq]

@[simp] theorem support_modulationOp {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    Function.support (modulationOp x) = Function.support x := by
  ext k; rw [Function.mem_support, Function.mem_support, modulationOp_apply,
    mul_ne_zero_iff_left (stdAddChar_ne_zero k)]

@[simp] theorem support_modulationPow {n : ℕ} [NeZero n] (m : ℤ) (x : ZMod n → ℂ) :
    Function.support (modulationPow m x) = Function.support x := by
  ext k; rw [Function.mem_support, Function.mem_support, modulationPow_apply,
    mul_ne_zero_iff_left (stdAddChar_ne_zero ((m : ZMod n) * k))]

/-- The diagonal modulation matrix $M = \mathrm{diag}(1, \zeta_n, \dots, \zeta_n^{n-1})$ on
`ZMod n`. -/
noncomputable def modulationMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal fun k ↦ ZMod.stdAddChar k

theorem modulationMatrix_def (n : ℕ) [NeZero n] :
    modulationMatrix n = Matrix.diagonal fun k ↦ ZMod.stdAddChar k := by rfl

@[simp] theorem modulationMatrix_mulVec {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (modulationMatrix n).mulVec x = modulationOp x := by
  ext k; rw [modulationMatrix_def, Matrix.mulVec_diagonal, modulationOp_apply]

@[simp] theorem modulationMatrix_pow_self (n : ℕ) [NeZero n] : (modulationMatrix n) ^ n = 1 := by
  rw [modulationMatrix_def, Matrix.diagonal_pow]
  have hpow : ((fun k : ZMod n ↦ ZMod.stdAddChar k) ^ n) = fun _ ↦ 1 := by
    ext k; rw [Pi.pow_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one]
  rw [hpow, Matrix.diagonal_one]

/-- Intertwining identity $F T x = M \hat x$ between `circulantShift` and `modulationOp` under
`fourierTransform`. -/
theorem fourierTransform_circulantShift {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    fourierTransform (circulantShift x) = modulationOp (fourierTransform x) := by
  ext t; rw [fourierTransform_apply, modulationOp_apply, fourierTransform_apply]
  have hsum : ∑ s : ZMod n, circulantShift x s * ZMod.stdAddChar (s * t) =
      ZMod.stdAddChar t * ∑ u : ZMod n, x u * ZMod.stdAddChar (u * t) := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun s ↦ ?_
    rw [circulantShift_apply, Equiv.subRight_apply]
    have hexp : s * t = (s - 1) * t + t := by ring
    rw [hexp, AddChar.map_add_eq_mul]; ring
  rw [hsum]; ring

/-- Iterated shift intertwining $F T^k x = M^k \hat x$ under `fourierTransform`. -/
theorem fourierTransform_circulantShift_iterate {n : ℕ} [NeZero n] (k : ℕ) (x : ZMod n → ℂ) :
    fourierTransform (circulantShift^[k] x) = modulationPow (k : ℤ) (fourierTransform x) := by
  rw [← modulationOp_iterate_eq_modulationPow]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fourierTransform_circulantShift,
      ih]

/-- Iterated shift intertwining $F^{-1} T^k x = M^{-k} \check x$ under `invFourierTransform`. -/
theorem invFourierTransform_circulantShift_iterate {n : ℕ} [NeZero n] (k : ℕ) (x : ZMod n → ℂ) :
    invFourierTransform (circulantShift^[k] x) =
      modulationPow (-(k : ℤ)) (invFourierTransform x) := by
  ext t
  rw [invFourierTransform_apply_eq_fourierTransform_neg, fourierTransform_circulantShift_iterate,
    modulationPow_apply, modulationPow_apply, invFourierTransform_apply_eq_fourierTransform_neg]
  congr 2; push_cast; ring

/-- Modulating $x$ by $M^m$ shifts its forward Fourier transform:
$\widehat{M^m x}(t) = \hat x(t + m)$. -/
theorem fourierTransform_modulationPow {n : ℕ} [NeZero n] (m : ℤ) (x : ZMod n → ℂ) (t : ZMod n) :
    fourierTransform (modulationPow m x) t = fourierTransform x (t + m) := by
  rw [fourierTransform_apply, fourierTransform_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [modulationPow_apply, mul_comm (ZMod.stdAddChar _) (x s), mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2; ring

/-- Modulating $x$ by $M^m$ translates its inverse Fourier transform:
$\widecheck{M^m x}(t) = \check x(t - m)$. -/
theorem invFourierTransform_modulationPow {n : ℕ} [NeZero n] (m : ℤ) (x : ZMod n → ℂ)
    (t : ZMod n) :
    invFourierTransform (modulationPow m x) t = invFourierTransform x (t - m) := by
  rw [invFourierTransform_apply_eq_fourierTransform_neg, fourierTransform_modulationPow,
    invFourierTransform_apply_eq_fourierTransform_neg]; congr 1; ring

end ShiftAndModulation

/-! ### Section 4: Divisor Subgroups $H_d$, Orthogonal Subgroups $H_d^\perp$, and Poisson Formula -/

section SubgroupsAndPoisson

/-- The additive subgroup $H_d = (n/d)\mathbb{Z}_n \le \mathbb{Z}_n$ generated by $n / d$ in
`ZMod n`, having order $d$ whenever $d \mid n$. -/
def divisorSubgroup (n d : ℕ) : AddSubgroup (ZMod n) :=
  AddSubgroup.zmultiples ((n / d : ℕ) : ZMod n)

theorem divisorSubgroup_def (n d : ℕ) :
    divisorSubgroup n d = AddSubgroup.zmultiples ((n / d : ℕ) : ZMod n) := by rfl

/-- The orthogonal subgroup $H^\perp = \{a \in \mathbb{Z}_n : \forall b \in H,\; a b = 0\}$ of an
additive subgroup $H \le \mathbb{Z}_n$. -/
def orthogonalSubgroup {n : ℕ} (H : AddSubgroup (ZMod n)) : AddSubgroup (ZMod n) where
  carrier := {a : ZMod n | ∀ b ∈ H, a * b = 0}
  zero_mem' b _ := zero_mul b
  add_mem' {a₁ a₂} ha₁ ha₂ b hb := by rw [add_mul, ha₁ b hb, ha₂ b hb, add_zero]
  neg_mem' {a} ha b hb := by rw [neg_mul, ha b hb, neg_zero]

theorem orthogonalSubgroup_def {n : ℕ} (H : AddSubgroup (ZMod n)) :
    (orthogonalSubgroup H : Set (ZMod n)) = {a : ZMod n | ∀ b ∈ H, a * b = 0} := by rfl

@[simp, grind =] theorem mem_orthogonalSubgroup_iff {n : ℕ}
    {H : AddSubgroup (ZMod n)} {a : ZMod n} :
    a ∈ orthogonalSubgroup H ↔ ∀ b ∈ H, a * b = 0 := by rfl

/-- Character-orthogonality characterization of `orthogonalSubgroup`: $a \in H^\perp$ if and only
if $\zeta_n^{ab} = 1$ for every $b \in H$. -/
theorem mem_orthogonalSubgroup_iff_stdAddChar {n : ℕ} [NeZero n] {H : AddSubgroup (ZMod n)}
    {a : ZMod n} :
    a ∈ orthogonalSubgroup H ↔ ∀ b ∈ H, ZMod.stdAddChar (a * b) = 1 := by
  simp only [mem_orthogonalSubgroup_iff, stdAddChar_eq_one_iff]

/-- Divisibility characterization of `divisorSubgroup n d` when $d \mid n$: an element
$x \in \mathbb{Z}_n$ belongs to $H_d$ if and only if $n / d$ divides `x.val`. -/
theorem mem_divisorSubgroup_iff_dvd_val {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    x ∈ divisorSubgroup n d ↔ (n / d) ∣ x.val := by
  rw [divisorSubgroup_def, AddSubgroup.mem_zmultiples_iff]
  set m := n / d
  have hm_dvd : (m : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd hd)
  constructor
  · rintro ⟨k, hk⟩
    have hcast : ((k * (m : ℤ) : ℤ) : ZMod n) = ((x.val : ℤ) : ZMod n) := by
      simpa [zsmul_eq_mul, ZMod.natCast_zmod_val] using hk
    have hsub := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
    exact Int.ofNat_dvd.mp ((dvd_sub_right (dvd_mul_left (m : ℤ) k)).mp (dvd_trans hm_dvd hsub))
  · rintro ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hx : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
    rw [hq, Nat.cast_mul, mul_comm] at hx; simpa [zsmul_eq_mul] using hx

/-- When $d \mid n$, the subgroup $H_d = \mathrm{divisorSubgroup}\;n\;d$ has cardinality $d$. -/
theorem card_divisorSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card (divisorSubgroup n d) = d := by
  have hn_pos : 0 < n := NeZero.pos n
  have hmd : (n / d) * d = n := Nat.div_mul_cancel hd
  have hm_pos : 0 < n / d := by
    rcases Nat.eq_zero_or_pos (n / d) with hm0 | hmp
    · rw [hm0, zero_mul] at hmd; omega
    · exact hmp
  let toSub : Fin d → divisorSubgroup n d := fun k ↦
    ⟨(((n / d) * k.val : ℕ) : ZMod n), by
      have hlt := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left k.isLt hm_pos) hmd
      rw [mem_divisorSubgroup_iff_dvd_val hd, ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right (n / d) k.val⟩
  have hbij : Function.Bijective toSub := by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hlt₁ := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left k₁.isLt hm_pos) hmd
      have hlt₂ := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left k₂.isLt hm_pos) hmd
      have hval := congrArg (fun z : divisorSubgroup n d ↦ z.1.val) h
      dsimp [toSub] at hval; rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos hval)
    · rcases (mem_divisorSubgroup_iff_dvd_val hd x).mp hx with ⟨q, hq⟩
      have hqd : q < d := (Nat.mul_lt_mul_left hm_pos).mp (by rw [← hq, hmd]; exact ZMod.val_lt x)
      refine ⟨⟨q, hqd⟩, Subtype.ext ?_⟩; dsimp [toSub]; rw [← hq, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective toSub hbij), Nat.card_fin]

/-- Subgroup orthogonality duality $H_d^\perp = H_{n/d}$ on `ZMod n` for $d \mid n$. -/
theorem orthogonalSubgroup_divisorSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    orthogonalSubgroup (divisorSubgroup n d) = divisorSubgroup n (n / d) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hdm : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hm_pos : 0 < n / d := by
    rcases Nat.eq_zero_or_pos (n / d) with hm0 | hmp
    · rw [hm0, mul_zero] at hdm; omega
    · exact hmp
  have hn_div_m : n / (n / d) = d :=
    (congrArg (· / (n / d)) hdm).symm.trans (Nat.mul_div_left d hm_pos)
  ext a
  rw [mem_orthogonalSubgroup_iff, mem_divisorSubgroup_iff_dvd_val (Nat.div_dvd_of_dvd hd), hn_div_m]
  constructor
  · intro ha
    have hmul : (((a.val * (n / d) : ℕ) : ZMod n)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact ha _ (AddSubgroup.mem_zmultiples ((n / d : ℕ) : ZMod n))
    exact Nat.dvd_of_mul_dvd_mul_right hm_pos
      (dvd_trans (dvd_of_eq hdm) ((ZMod.natCast_eq_zero_iff _ _).mp hmul))
  · rintro ⟨q, hq⟩ b hb
    rcases (mem_divisorSubgroup_iff_dvd_val hd b).mp hb with ⟨r, hr⟩
    have hab : a * b = (((a.val * b.val : ℕ) : ZMod n)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hmult : d * q * (n / d * r) = n * (q * r) := by
      calc d * q * (n / d * r) = (d * (n / d)) * (q * r) := by ring
        _ = n * (q * r) := by rw [hdm]
    rw [hab, hq, hr, hmult, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma invFourierTransform_setIndicator_subgroup {n : ℕ} [NeZero n]
    (H : AddSubgroup (ZMod n)) :
    invFourierTransform (setIndicator (H : Set (ZMod n))) =
      ((Nat.card H : ℂ) / (Real.sqrt n : ℂ)) •
        setIndicator (orthogonalSubgroup H : Set (ZMod n)) := by
  ext t
  rw [invFourierTransform_eq_dft, setIndicator_def, ZMod.dft_eq_addCharDft,
    AddChar.dft_indicator_subgroup_apply, Pi.smul_apply, smul_eq_mul]
  have hmem_iff :
      ZMod.stdAddCharEquiv n t ∈ H.orthogonalAnnihilator ↔ t ∈ orthogonalSubgroup H := by
    rw [AddSubgroup.mem_orthogonalAnnihilator_iff, mem_orthogonalSubgroup_iff_stdAddChar]
    exact forall_congr' fun b ↦ forall_congr' fun _ ↦ by
      rw [ZMod.stdAddCharEquiv_apply, ZMod.stdAddCharHom_apply, mul_comm]
  by_cases ht : t ∈ orthogonalSubgroup H
  · rw [Set.indicator_of_mem (hmem_iff.mpr ht), Pi.one_apply, setIndicator_of_mem ht,
      div_eq_mul_inv]; ring
  · rw [Set.indicator_of_notMem (mt hmem_iff.mp ht), setIndicator_of_notMem ht,
      mul_zero, mul_zero, mul_zero]

/-- Inverse cyclic Fourier transform of the subgroup indicator $\mathbf{1}_{H_d}$ for $d \mid n$
(Poisson summation on `ZMod n`):
$\widecheck{\mathbf{1}}_{H_d} = \frac{d}{\sqrt{n}} \mathbf{1}_{H_d^\perp}$. -/
theorem invFourierTransform_setIndicator_divisorSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    invFourierTransform (setIndicator (divisorSubgroup n d : Set (ZMod n))) =
      ((d : ℂ) / (Real.sqrt n : ℂ)) •
        setIndicator (orthogonalSubgroup (divisorSubgroup n d) : Set (ZMod n)) := by
  rw [invFourierTransform_setIndicator_subgroup, card_divisorSubgroup hd]

/-- Forward cyclic Fourier transform of the subgroup indicator $\mathbf{1}_{H_d}$ for $d \mid n$
(Poisson summation on `ZMod n`):
$\widehat{\mathbf{1}}_{H_d} = \frac{d}{\sqrt{n}} \mathbf{1}_{H_d^\perp}$. -/
theorem fourierTransform_setIndicator_divisorSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    fourierTransform (setIndicator (divisorSubgroup n d : Set (ZMod n))) =
      ((d : ℂ) / (Real.sqrt n : ℂ)) •
        setIndicator (orthogonalSubgroup (divisorSubgroup n d) : Set (ZMod n)) := by
  have heven (s : ZMod n) :
      setIndicator (divisorSubgroup n d : Set (ZMod n)) (-s) =
        setIndicator (divisorSubgroup n d : Set (ZMod n)) s := by
    by_cases hs : s ∈ divisorSubgroup n d
    · rw [setIndicator_of_mem ((divisorSubgroup n d).neg_mem hs), setIndicator_of_mem hs]
    · rw [setIndicator_of_notMem (fun h ↦ hs (by simpa using (divisorSubgroup n d).neg_mem h)),
        setIndicator_of_notMem hs]
  rw [← fourierTransform_eq_invFourierTransform_of_even heven,
    invFourierTransform_setIndicator_divisorSubgroup hd]

end SubgroupsAndPoisson

/-! ### Section 5: Explicit Composite-Order Witnesses at $n = 30$ and $n = 6$ -/

section Examples

/-- The coset $A = 1 + 15\mathbb{Z}_2 = \{1, 16\} \subseteq \mathbb{Z}_{30}$. -/
def example30SetA : Set (ZMod 30) := ({1, 16} : Set (ZMod 30))

theorem example30SetA_def : example30SetA = ({1, 16} : Set (ZMod 30)) := by rfl

/-- The coset $B = 1 + 10\mathbb{Z}_3 = \{1, 11, 21\} \subseteq \mathbb{Z}_{30}$. -/
def example30SetB : Set (ZMod 30) := ({1, 11, 21} : Set (ZMod 30))

theorem example30SetB_def : example30SetB = ({1, 11, 21} : Set (ZMod 30)) := by rfl

/-- The subgroup $C = 5\mathbb{Z}_6 = \{0, 5, 10, 15, 20, 25\} \subseteq \mathbb{Z}_{30}$. -/
def example30SetC : Set (ZMod 30) := ({0, 5, 10, 15, 20, 25} : Set (ZMod 30))

theorem example30SetC_def : example30SetC = ({0, 5, 10, 15, 20, 25} : Set (ZMod 30)) := by rfl

/-- The vector $u = 3 \cdot \mathbf{1}_A - 2 \cdot \mathbf{1}_B$ on `ZMod 30`. -/
noncomputable def example30U : ZMod 30 → ℂ :=
  (3 : ℂ) • setIndicator example30SetA - (2 : ℂ) • setIndicator example30SetB

theorem example30U_def :
    example30U = (3 : ℂ) • setIndicator example30SetA - (2 : ℂ) • setIndicator example30SetB := by
  rfl

/-- The vector $v = \mathbf{1}_C$ on `ZMod 30`. -/
noncomputable def example30V : ZMod 30 → ℂ := setIndicator example30SetC

theorem example30V_def : example30V = setIndicator example30SetC := by rfl

private lemma example30SetA_eq_shift :
    example30SetA = (fun a : ZMod 30 ↦ 1 + a) '' (divisorSubgroup 30 2 : Set (ZMod 30)) := by
  have hdvd : (2 : ℕ) ∣ 30 := by decide
  ext x; simp only [example30SetA_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun ⟨a, ha, hxa⟩ ↦ ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨0, (divisorSubgroup 30 2).zero_mem, by decide⟩
    · exact ⟨15, (mem_divisorSubgroup_iff_dvd_val hdvd 15).mpr (by decide), by decide⟩
  · subst hxa; have hval := (mem_divisorSubgroup_iff_dvd_val hdvd a).mp ha
    have hlt : a.val < 30 := ZMod.val_lt a
    have hcases : a.val = 0 ∨ a.val = 15 := by omega
    rcases hcases with h | h <;> (rw [← ZMod.natCast_zmod_val a, h]; decide)

private lemma example30SetB_eq_shift :
    example30SetB = (fun a : ZMod 30 ↦ 1 + a) '' (divisorSubgroup 30 3 : Set (ZMod 30)) := by
  have hdvd : (3 : ℕ) ∣ 30 := by decide
  ext x; simp only [example30SetB_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun ⟨a, ha, hxa⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, (divisorSubgroup 30 3).zero_mem, by decide⟩
    · exact ⟨10, (mem_divisorSubgroup_iff_dvd_val hdvd 10).mpr (by decide), by decide⟩
    · exact ⟨20, (mem_divisorSubgroup_iff_dvd_val hdvd 20).mpr (by decide), by decide⟩
  · subst hxa; have hval := (mem_divisorSubgroup_iff_dvd_val hdvd a).mp ha
    have hlt : a.val < 30 := ZMod.val_lt a
    have hcases : a.val = 0 ∨ a.val = 10 ∨ a.val = 20 := by omega
    rcases hcases with h | h | h <;> (rw [← ZMod.natCast_zmod_val a, h]; decide)

private lemma example30SetC_eq_divisorSubgroup :
    example30SetC = (divisorSubgroup 30 6 : Set (ZMod 30)) := by
  have hdvd : (6 : ℕ) ∣ 30 := by decide
  ext x; rw [SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hdvd]
  simp only [example30SetC_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hlt : x.val < 30 := ZMod.val_lt x
    have hcases :
        x.val = 0 ∨ x.val = 5 ∨ x.val = 10 ∨ x.val = 15 ∨ x.val = 20 ∨ x.val = 25 := by omega
    rcases hcases with h | h | h | h | h | h <;> (rw [← ZMod.natCast_zmod_val x, h]; decide)

/-- `example30U` is non-zero ($u(1) = 1 \neq 0$). -/
theorem example30U_ne_zero : example30U ≠ 0 := by
  intro h0; have h1 := congrFun h0 1
  rw [example30U_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.zero_apply,
    setIndicator_of_mem (by simp [example30SetA]), setIndicator_of_mem (by simp [example30SetB]),
    smul_eq_mul, smul_eq_mul] at h1
  norm_num at h1

/-- `example30V` is non-zero. -/
theorem example30V_ne_zero : example30V ≠ 0 := by
  rw [example30V_def, setIndicator_ne_zero_iff]; exact ⟨0, by simp [example30SetC]⟩

/-- The time support of `example30U` is $A \cup B$. -/
theorem support_example30U : Function.support example30U = example30SetA ∪ example30SetB := by
  ext x; rw [Function.mem_support, example30U_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hA : x ∈ example30SetA <;> by_cases hB : x ∈ example30SetB
  · rw [setIndicator_of_mem hA, setIndicator_of_mem hB]; norm_num [hA]
  · rw [setIndicator_of_mem hA, setIndicator_of_notMem hB]; norm_num [hA]
  · rw [setIndicator_of_notMem hA, setIndicator_of_mem hB]; norm_num [hB]
  · rw [setIndicator_of_notMem hA, setIndicator_of_notMem hB]; simp [hA, hB]

/-- The time support of `example30V` is $C$. -/
theorem support_example30V : Function.support example30V = example30SetC := by
  rw [example30V_def, support_setIndicator]

/-- The frequency support of `fourierTransform example30U` is
$(H_{15} \cup H_{10}) \setminus H_5 = (2\mathbb{Z}_{15} \cup 3\mathbb{Z}_{10}) \setminus
6\mathbb{Z}_5$. -/
theorem support_fourierTransform_example30U :
    Function.support (fourierTransform example30U) =
      ((divisorSubgroup 30 15 : Set (ZMod 30)) ∪ (divisorSubgroup 30 10 : Set (ZMod 30))) \
        (divisorSubgroup 30 5 : Set (ZMod 30)) := by
  have hd2 : (2 : ℕ) ∣ 30 := by decide
  have hd3 : (3 : ℕ) ∣ 30 := by decide
  have hd5 : (5 : ℕ) ∣ 30 := by decide
  have hd10 : (10 : ℕ) ∣ 30 := by decide
  have hd15 : (15 : ℕ) ∣ 30 := by decide
  have hA : setIndicator example30SetA =
      circulantShift (setIndicator (divisorSubgroup 30 2 : Set (ZMod 30))) := by
    rw [example30SetA_eq_shift, circulantShift_setIndicator]
  have hB : setIndicator example30SetB =
      circulantShift (setIndicator (divisorSubgroup 30 3 : Set (ZMod 30))) := by
    rw [example30SetB_eq_shift, circulantShift_setIndicator]
  have hfu : fourierTransform example30U =
      modulationOp (((6 : ℂ) / (Real.sqrt (30 : ℕ) : ℂ)) •
        (setIndicator (divisorSubgroup 30 15 : Set (ZMod 30)) -
          setIndicator (divisorSubgroup 30 10 : Set (ZMod 30)))) := by
    rw [example30U_def, hA, hB, fourierTransform_sub, fourierTransform_smul, fourierTransform_smul,
      fourierTransform_circulantShift, fourierTransform_circulantShift,
      fourierTransform_setIndicator_divisorSubgroup hd2,
      fourierTransform_setIndicator_divisorSubgroup hd3,
      orthogonalSubgroup_divisorSubgroup hd2, orthogonalSubgroup_divisorSubgroup hd3]
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, modulationOp_apply, smul_eq_mul]; push_cast; ring
  have hscale : (6 : ℂ) / (Real.sqrt (30 : ℕ) : ℂ) ≠ 0 :=
    div_ne_zero (by norm_num) (sqrt_natCast_ne_zero 30)
  rw [hfu, support_modulationOp]; ext k
  rw [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff_left hscale,
    Pi.sub_apply, Set.mem_sdiff, Set.mem_union]
  have hinter : (k ∈ (divisorSubgroup 30 15 : Set (ZMod 30)) ∧
        k ∈ (divisorSubgroup 30 10 : Set (ZMod 30))) ↔
      k ∈ (divisorSubgroup 30 5 : Set (ZMod 30)) := by
    rw [SetLike.mem_coe, SetLike.mem_coe, SetLike.mem_coe, mem_divisorSubgroup_iff_dvd_val hd15,
      mem_divisorSubgroup_iff_dvd_val hd10, mem_divisorSubgroup_iff_dvd_val hd5]
    change 2 ∣ k.val ∧ 3 ∣ k.val ↔ 6 ∣ k.val; omega
  by_cases h15 : k ∈ (divisorSubgroup 30 15 : Set (ZMod 30)) <;>
    by_cases h10 : k ∈ (divisorSubgroup 30 10 : Set (ZMod 30))
  · have h5 : k ∈ (divisorSubgroup 30 5 : Set (ZMod 30)) := hinter.mp ⟨h15, h10⟩
    rw [setIndicator_of_mem h15, setIndicator_of_mem h10]; simp [h5]
  · have h5 : k ∉ (divisorSubgroup 30 5 : Set (ZMod 30)) := fun h ↦ h10 (hinter.mpr h).2
    rw [setIndicator_of_mem h15, setIndicator_of_notMem h10]; simp [h15, h5]
  · have h5 : k ∉ (divisorSubgroup 30 5 : Set (ZMod 30)) := fun h ↦ h15 (hinter.mpr h).1
    rw [setIndicator_of_notMem h15, setIndicator_of_mem h10]; simp [h10, h5]
  · rw [setIndicator_of_notMem h15, setIndicator_of_notMem h10]; simp [h15, h10]

/-- The inverse Fourier support of `example30V` is $H_5 = 6\mathbb{Z}_5$. -/
theorem support_invFourierTransform_example30V :
    Function.support (invFourierTransform example30V) =
      (divisorSubgroup 30 5 : Set (ZMod 30)) := by
  have hd6 : (6 : ℕ) ∣ 30 := by decide
  have hscale : ((6 : ℕ) : ℂ) / (Real.sqrt (30 : ℕ) : ℂ) ≠ 0 :=
    div_ne_zero (by norm_num) (sqrt_natCast_ne_zero 30)
  have hdiv : 30 / 6 = 5 := rfl
  rw [example30V_def, example30SetC_eq_divisorSubgroup,
    invFourierTransform_setIndicator_divisorSubgroup hd6,
    orthogonalSubgroup_divisorSubgroup hd6, hdiv]; ext k
  rw [Function.mem_support, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff_left hscale,
    setIndicator_apply_ne_zero_iff]

/-- The explicit $n = 30$ pair `(example30U, example30V)` has bi-disjoint time and frequency
supports. -/
theorem hasBiDisjointSupport_example30 : HasBiDisjointSupport example30U example30V := by
  rw [hasBiDisjointSupport_iff_disjoint_support, support_example30U, support_example30V,
    support_fourierTransform_example30U, support_invFourierTransform_example30V]
  refine ⟨Set.disjoint_left.mpr fun x hxAB hxC ↦ ?_, Set.disjoint_sdiff_left⟩
  have hC : 5 ∣ x.val := by
    rwa [example30SetC_eq_divisorSubgroup, SetLike.mem_coe,
      mem_divisorSubgroup_iff_dvd_val (by decide)] at hxC
  rcases hxAB with (rfl | rfl) | (rfl | rfl | rfl) <;> revert hC <;> decide

/-- The vector $u = (0, 1, 0, 0, -1, 0)^T$ on `ZMod 6`. -/
def example6U (k : ZMod 6) : ℂ := if k = 1 then 1 else if k = 4 then -1 else 0

theorem example6U_def :
    example6U = fun k : ZMod 6 ↦ if k = 1 then (1 : ℂ) else if k = 4 then -1 else 0 := by rfl

@[simp, grind =] theorem example6U_apply (k : ZMod 6) :
    example6U k = if k = 1 then 1 else if k = 4 then -1 else 0 := by rfl

/-- The vector $v = (1, 0, 0, 1, 0, 0)^T$ on `ZMod 6`. -/
def example6V (k : ZMod 6) : ℂ := if k = 0 ∨ k = 3 then 1 else 0

theorem example6V_def :
    example6V = fun k : ZMod 6 ↦ if k = 0 ∨ k = 3 then (1 : ℂ) else 0 := by rfl

@[simp, grind =] theorem example6V_apply (k : ZMod 6) :
    example6V k = if k = 0 ∨ k = 3 then 1 else 0 := by rfl

/-- `example6U` is non-zero. -/
theorem example6U_ne_zero : example6U ≠ 0 := by intro h0; have h1 := congrFun h0 1; simp at h1

/-- `example6V` is non-zero. -/
theorem example6V_ne_zero : example6V ≠ 0 := by intro h0; have h1 := congrFun h0 0; simp at h1

private lemma zmod6_cases (x : ZMod 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have hlt : x.val < 6 := ZMod.val_lt x
  have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 := by omega
  rw [← ZMod.natCast_zmod_val x]
  rcases hcases with h | h | h | h | h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma example6U_eq_zero_of_ne {k : ZMod 6} (h1 : k ≠ 1) (h4 : k ≠ 4) :
    example6U k = 0 := by simp [h1, h4]

private lemma example6V_eq_zero_of_ne {k : ZMod 6} (h0 : k ≠ 0) (h3 : k ≠ 3) :
    example6V k = 0 := by simp [h0, h3]

private lemma fourierTransform_example6U_formula (t : ZMod 6) :
    fourierTransform example6U t =
      (Real.sqrt (6 : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (1 * t) - ZMod.stdAddChar (4 * t)) := by
  have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [fourierTransform_apply, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton,
    example6U_eq_zero_of_ne (k := 0) (by decide) (by decide),
    example6U_eq_zero_of_ne (k := 2) (by decide) (by decide),
    example6U_eq_zero_of_ne (k := 3) (by decide) (by decide),
    example6U_eq_zero_of_ne (k := 5) (by decide) (by decide)]
  have h41 : (4 : ZMod 6) ≠ 1 := by decide
  simp only [example6U_apply, h41, ↓reduceIte]; ring

private lemma fourierTransform_example6V_formula (t : ZMod 6) :
    fourierTransform example6V t =
      (Real.sqrt (6 : ℕ) : ℂ)⁻¹ * (1 + ZMod.stdAddChar (3 * t)) := by
  have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [fourierTransform_apply, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton,
    example6V_eq_zero_of_ne (k := 1) (by decide) (by decide),
    example6V_eq_zero_of_ne (k := 2) (by decide) (by decide),
    example6V_eq_zero_of_ne (k := 4) (by decide) (by decide),
    example6V_eq_zero_of_ne (k := 5) (by decide) (by decide)]
  simp only [example6V_apply, true_or, or_true, ↓reduceIte, zero_mul, AddChar.map_zero_eq_one]
  ring

/-- `fourierTransform example6U` vanishes on all even indices $\{0, 2, 4\} \subseteq \mathbb{Z}_6$.
-/
theorem fourierTransform_example6U_eq_zero_of_even {t : ZMod 6}
    (ht : t ∈ ({0, 2, 4} : Set (ZMod 6))) :
    fourierTransform example6U t = 0 := by
  rw [fourierTransform_example6U_formula]
  have heq : (1 * t : ZMod 6) = 4 * t := by rcases ht with rfl | rfl | rfl <;> decide
  rw [heq, sub_self, mul_zero]

/-- Since `example6V` is even, its inverse and forward cyclic Fourier transforms coincide. -/
theorem invFourierTransform_example6V_eq_fourierTransform :
    invFourierTransform example6V = fourierTransform example6V := by
  refine fourierTransform_eq_invFourierTransform_of_even fun s ↦ ?_
  rcases zmod6_cases s with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [example6V_eq_zero_of_ne (by decide) (by decide),
      example6V_eq_zero_of_ne (by decide) (by decide)]
  · rw [example6V_eq_zero_of_ne (by decide) (by decide),
      example6V_eq_zero_of_ne (by decide) (by decide)]
  · have h3 : (-3 : ZMod 6) = 3 := by decide
    rw [h3]
  · rw [example6V_eq_zero_of_ne (by decide) (by decide),
      example6V_eq_zero_of_ne (by decide) (by decide)]
  · rw [example6V_eq_zero_of_ne (by decide) (by decide),
      example6V_eq_zero_of_ne (by decide) (by decide)]

/-- `invFourierTransform example6V` vanishes on all odd indices
$\{1, 3, 5\} \subseteq \mathbb{Z}_6$. -/
theorem invFourierTransform_example6V_eq_zero_of_odd {t : ZMod 6}
    (ht : t ∈ ({1, 3, 5} : Set (ZMod 6))) :
    invFourierTransform example6V t = 0 := by
  have hhalf : ZMod.stdAddChar (3 : ZMod 6) = -1 := ZMod.stdAddChar_half_period (h := 3) rfl
  rw [invFourierTransform_example6V_eq_fourierTransform, fourierTransform_example6V_formula]
  have h3t : (3 * t : ZMod 6) = 3 := by rcases ht with rfl | rfl | rfl <;> decide
  rw [h3t, hhalf]; ring

/-- The time support of `example6U` is $\{1, 4\} \subseteq \mathbb{Z}_6$. -/
theorem support_example6U : Function.support example6U = ({1, 4} : Set (ZMod 6)) := by
  ext k
  by_cases h1 : k = 1
  · subst h1; simp
  · by_cases h4 : k = 4
    · subst h4; simp [h1]
    · simp [h1, h4]

/-- The time support of `example6V` is $\{0, 3\} \subseteq \mathbb{Z}_6$. -/
theorem support_example6V : Function.support example6V = ({0, 3} : Set (ZMod 6)) := by
  ext k
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h3 : k = 3
    · subst h3; simp
    · simp [h0, h3]

/-- The explicit $n = 6$ pair `(example6U, example6V)` has bi-disjoint time and frequency
supports. -/
theorem hasBiDisjointSupport_example6 : HasBiDisjointSupport example6U example6V := by
  intro i
  rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by rw [example6U_eq_zero_of_ne (by decide) (by decide), zero_mul],
      by rw [fourierTransform_example6U_eq_zero_of_even (by simp), zero_mul]⟩
  · exact ⟨by rw [example6V_eq_zero_of_ne (by decide) (by decide), mul_zero],
      by rw [invFourierTransform_example6V_eq_zero_of_odd (by simp), mul_zero]⟩
  · exact ⟨by rw [example6U_eq_zero_of_ne (by decide) (by decide), zero_mul],
      by rw [fourierTransform_example6U_eq_zero_of_even (by simp), zero_mul]⟩
  · exact ⟨by rw [example6U_eq_zero_of_ne (by decide) (by decide), zero_mul],
      by rw [invFourierTransform_example6V_eq_zero_of_odd (by simp), mul_zero]⟩
  · exact ⟨by rw [example6V_eq_zero_of_ne (by decide) (by decide), mul_zero],
      by rw [fourierTransform_example6U_eq_zero_of_even (by simp), zero_mul]⟩
  · exact ⟨by rw [example6U_eq_zero_of_ne (by decide) (by decide), zero_mul],
      by rw [invFourierTransform_example6V_eq_zero_of_odd (by simp), mul_zero]⟩

end Examples

end Papers.arxiv_2608_06335

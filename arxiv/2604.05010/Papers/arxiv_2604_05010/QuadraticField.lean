module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.QuadraticSubfield
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2604_05010.MomentFormula
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

/-!
# Imaginary Quadratic Contractions and Quadratic Subfield Membership of IFS Aspect Ratios

When the contraction factor $a = 1/\lambda$ of an equal-contraction complex iterated function system
is the reciprocal of an algebraic integer $\lambda \in \mathcal{O}_K$ with
$\|\varphi(\lambda)\| > 1$ in an imaginary quadratic field $K$, the squared modulus
$\|\varphi(\lambda)\|^2$ and the squared gap $\|\varphi(\lambda)^2 - 1\|^2$ coincide with the
rational integer norms $\mathbf{N}(\lambda), \mathbf{N}(\lambda^2 - 1) \in \mathbb{Z}$.
Consequently, the squared covariance aspect ratio $\mathrm{AR}(\mu)^2$ of the invariant
self-similar measure becomes an explicit element of a real quadratic field
$\mathbb{Q}(\sqrt{d}) \subseteq \mathbb{R}$:
1. **Imaginary quadratic norm-modulus bridge**: for both the concrete model
   `QuadraticAlgebra ℚ (-(D : ℚ)) 0` (embedded via `QuadraticAlgebra.complexEmbedding`) and any
   abstract imaginary quadratic number field (`[NumberField K]`, `[NumberField.IsTotallyComplex K]`,
   `Module.finrank ℚ K = 2`) with any embedding `φ : K →ₐ[ℚ] ℂ`,
   `(Algebra.norm ℚ x : ℝ) = ‖φ x‖ ^ 2` for $x \in K$ and
   `((Algebra.norm ℤ α : ℤ) : ℝ) = ‖φ (α : K)‖ ^ 2` (with `0 ≤ Algebra.norm ℤ α`) for
   $\alpha \in \mathcal{O}_K$.
2. **Collinear / unit-anisotropy quadratic field law ($\kappa = 1$)**: for trivial rotations
   ($s_k = 1$, orientation-preserving) and $\kappa = 1$,
   $$\mathrm{AR}(\mu)^2 =
     \frac{\sqrt{\mathbf{N}(\lambda^2 - 1)} - (\mathbf{N}(\lambda) - 1)}
          {\sqrt{\mathbf{N}(\lambda^2 - 1)} + (\mathbf{N}(\lambda) - 1)} \in \mathbb{Q}(\sqrt{d}),$$
   where $d = \mathrm{sqfreeCore}(\mathbf{N}(\lambda^2 - 1))$ coincides with
   `Rat.squarefreePart`, specialized to `QuadraticAlgebra ℚ (-(D : ℚ)) 0` and `GaussianInt`
   ($\mathbb{Z}[i]$).
3. **General algebraic digits in $\mathcal{O}_K$**: for arbitrary digits $d_k \in \mathcal{O}_K$
   with centered shifts $t_k = \varphi(d_k) - \bar{d}$, the squared anisotropy satisfies
   $\kappa^2 = r \in \mathbb{Q}_{\ge 0}$ (`Papers.arxiv_2604_05010.fieldDigitAnisotropySq`); when
   $\kappa > 0$,
   $\mathrm{AR}(\mu)^2 \in \mathbb{Q}(\sqrt{\mathbf{N}(\lambda^2 - 1)/r}) = \mathbb{Q}(\sqrt{d_r})$
   with $d_r$ the square-free part of $\mathbf{N}(\lambda^2 - 1)/r$, and when $\kappa = 0$,
   $\mathrm{AR}(\mu) = 1$.

## Main declarations

- `Papers.arxiv_2604_05010.ratCast_norm_quadraticAlgebra_algHom`,
  `Papers.arxiv_2604_05010.ratCast_algebraNorm_eq_norm_sq`,
  `Papers.arxiv_2604_05010.algebraNorm_rat_nonneg`,
  `Papers.arxiv_2604_05010.intCast_algebraNorm_eq_norm_sq`,
  `Papers.arxiv_2604_05010.algebraNorm_int_nonneg`,
  `Papers.arxiv_2604_05010.natCast_toNat_algebraNorm_eq_norm_sq`,
  `Papers.arxiv_2604_05010.intCast_algebraNorm_sq_sub_one`,
  `Papers.arxiv_2604_05010.natCast_toNat_algebraNorm_sq_sub_one`:
  norm-modulus bridge for imaginary quadratic fields and their rings of integers.
- `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_ringOfIntegers_anisotropy`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.rat_squarefreePart_algebraNorm_sq_sub_one`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.measureAspectRatio_pos_of_ringOfIntegers`: exact formula,
  non-degeneracy, and
  $\mathbb{Q}(\sqrt{d})$ membership for $\kappa = 1$.
- `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_quadraticAlgebra`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_quadraticAlgebra`,
  `Papers.arxiv_2604_05010.gaussianIntQuadraticAlgebraEquiv`,
  `Papers.arxiv_2604_05010.gaussianIntRingOfIntegersEquiv`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_gaussianInt`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_gaussianInt`: specializations to
  $\mathbb{Q}(\sqrt{-D})$ and $\mathbb{Z}[i]$.
- `Papers.arxiv_2604_05010.fieldDigitAnisotropySq`,
  `Papers.arxiv_2604_05010.sq_digitAnisotropy_centerDigits_eq_ratCast`,
  `Papers.arxiv_2604_05010.exists_rat_sq_digitAnisotropy_centerDigits`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_algebraicDigits_pos`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_div_of_algebraicDigits_pos`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_of_algebraicDigits_pos`,
- `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_squarefreePart_of_algebraicDigits_pos`
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_one_of_algebraicDigits_zero`,
  `Papers.arxiv_2604_05010.measureAspectRatio_uncentered_eq_centerDigits`: rationality of
  $\kappa^2$ and
  quadratic field membership for general algebraic digits in $\mathcal{O}_K$.

## Source correspondence

- `cor:field`, `eq:field`: `Papers.arxiv_2604_05010.intCast_algebraNorm_eq_norm_sq`,
  `Papers.arxiv_2604_05010.algebraNorm_int_nonneg`,
  `Papers.arxiv_2604_05010.natCast_toNat_algebraNorm_eq_norm_sq`,
  `Papers.arxiv_2604_05010.natCast_toNat_algebraNorm_sq_sub_one`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.rat_squarefreePart_algebraNorm_sq_sub_one`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.measureAspectRatio_pos_of_ringOfIntegers`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_quadraticAlgebra`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_of_quadraticAlgebra`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_quadraticAlgebra`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_gaussianInt`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_of_gaussianInt`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_gaussianInt`
- `cor:field-gen`: `Papers.arxiv_2604_05010.fieldDigitAnisotropySq`,
  `Papers.arxiv_2604_05010.fieldDigitAnisotropySq_nonneg`,
  `Papers.arxiv_2604_05010.sq_digitAnisotropy_centerDigits_eq_ratCast`,
  `Papers.arxiv_2604_05010.exists_rat_sq_digitAnisotropy_centerDigits`,
  `Papers.arxiv_2604_05010.squarefree_toNat_squarefreePart_div`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_algebraicDigits_pos`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_div_of_algebraicDigits_pos`,
  `Papers.arxiv_2604_05010.isRatSqrt_sq_measureAspectRatio_of_algebraicDigits_pos`,
- `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_squarefreePart_of_algebraicDigits_pos`
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_of_fieldDigitAnisotropySq_pos`,
  `Papers.arxiv_2604_05010.measureAspectRatio_eq_one_of_algebraicDigits_zero`,
  `Papers.arxiv_2604_05010.measureAspectRatio_uncentered_eq_centerDigits`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_uncentered_mem_adjoin_of_anisotropy_pos`,
  `Papers.arxiv_2604_05010.measureAspectRatio_uncentered_eq_one_of_algebraicDigits_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

/-- Every positive natural number $D > 0$ yields `Fact (¬ IsSquare (-(D : ℚ)))`. -/
theorem fact_not_isSquare_neg_ratCast {D : ℕ} (hD : 0 < D) :
    Fact (¬ IsSquare (-(D : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_neg_of_pos (Nat.cast_pos.mpr hD))⟩

/-- Typeclass instance synthesizing `Fact (¬ IsSquare (-(D : ℚ)))` from `[NeZero D]`. -/
scoped instance instFactNotIsSquareNegNatCastRat (D : ℕ) [NeZero D] :
    Fact (¬ IsSquare (-(D : ℚ))) :=
  fact_not_isSquare_neg_ratCast (NeZero.pos D)

/-- Typeclass instance synthesizing `Fact (¬ IsSquare (-1 : ℤ))`. -/
scoped instance instFactNotIsSquareNegOneInt : Fact (¬ IsSquare (-1 : ℤ)) :=
  ⟨not_isSquare_of_neg (by decide)⟩

private lemma neg_natCast_rat_lt_zero {D : ℕ} [Fact (¬ IsSquare (-(D : ℚ)))] :
    -(D : ℚ) < 0 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exfalso
    exact Fact.out (p := ¬ IsSquare (-((0 : ℕ) : ℚ))) ⟨0, by simp⟩
  · exact neg_neg_of_pos (Nat.cast_pos.mpr hD)

/-- For $D : \mathbb{N}$ with `Fact (¬ IsSquare (-(D : ℚ)))`, the model
`QuadraticAlgebra ℚ (-(D : ℚ)) 0` is totally complex. -/
scoped instance instIsTotallyComplexQuadraticAlgebraNegNatCast (D : ℕ)
    [Fact (¬ IsSquare (-(D : ℚ)))] :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr neg_natCast_rat_lt_zero

section ImaginaryQuadraticNormBridge

open NumberField
open scoped NumberField Real

/-- Under `QuadraticAlgebra.complexEmbedding ha` ($a \le 0$), the rational algebra norm of
$z \in \mathbb{Q}(\sqrt{a})$ equals the squared complex modulus $\|\varphi(z)\|^2$. -/
theorem ratCast_norm_quadraticAlgebra_complexEmbedding {a : ℚ} (ha : a ≤ 0)
    (z : QuadraticAlgebra ℚ a 0) :
    (Algebra.norm ℚ z : ℝ) = ‖QuadraticAlgebra.complexEmbedding ha z‖ ^ 2 := by
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    QuadraticAlgebra.re_complexEmbedding, QuadraticAlgebra.im_complexEmbedding]
  have hsq : √(-(a : ℝ)) * √(-(a : ℝ)) = -(a : ℝ) :=
    Real.mul_self_sqrt (neg_nonneg.mpr (Rat.cast_nonpos.mpr ha))
  push_cast
  linear_combination -(z.im : ℝ) ^ 2 * hsq

/-- For $a \le 0$ and any $\mathbb{Q}$-algebra homomorphism
$\varphi : \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,a\,0 \to_{\mathbb{Q}} \mathbb{C}$,
$(N_{\mathbb{Q}}(z) : \mathbb{R}) = \|\varphi(z)\|^2$. -/
theorem ratCast_norm_quadraticAlgebra_algHom {a : ℚ} (ha : a ≤ 0)
    (φ : QuadraticAlgebra ℚ a 0 →ₐ[ℚ] ℂ) (z : QuadraticAlgebra ℚ a 0) :
    (Algebra.norm ℚ z : ℝ) = ‖φ z‖ ^ 2 := by
  rcases QuadraticAlgebra.algHom_eq_or_eq_comp_starAlgEquiv ha φ with rfl | rfl
  · exact ratCast_norm_quadraticAlgebra_complexEmbedding ha z
  · have hstar :
        ((QuadraticAlgebra.complexEmbedding ha).comp
          (QuadraticAlgebra.starAlgEquiv : _ ≃ₐ[ℚ] _).toAlgHom) z =
          starRingEnd ℂ (QuadraticAlgebra.complexEmbedding ha z) :=
      QuadraticAlgebra.complexEmbedding_star ha z
    rw [hstar, Complex.norm_conj]
    exact ratCast_norm_quadraticAlgebra_complexEmbedding ha z

section AbstractImaginaryQuadraticField

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

/-- For an imaginary quadratic number field $K$ (`Module.finrank ℚ K = 2`) and any embedding
$\varphi : K \to_{\mathbb{Q}} \mathbb{C}$, the field norm satisfies
$(N_{K/\mathbb{Q}}(x) : \mathbb{R}) = \|\varphi(x)\|^2$. -/
theorem ratCast_algebraNorm_eq_norm_sq (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ) (x : K) :
    (Algebra.norm ℚ x : ℝ) = ‖φ x‖ ^ 2 := by
  obtain ⟨d, ⟨hd_neg, _, ⟨ψ⟩⟩, _⟩ := NumberField.existsUnique_neg_squarefree_algEquiv hK
  have hd_le : (d : ℚ) ≤ 0 := Int.cast_nonpos.mpr hd_neg.le
  let φ' : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℂ := φ.comp ψ.symm.toAlgHom
  have hnorm : Algebra.norm ℚ x = Algebra.norm ℚ (ψ x) := (Algebra.norm_eq_of_algEquiv ψ x).symm
  have hφ' : φ' (ψ x) = φ x := by simp [φ']
  rw [hnorm, ratCast_norm_quadraticAlgebra_algHom hd_le φ' (ψ x), hφ']

/-- In an imaginary quadratic number field $K$, the rational field norm is nonnegative on all
$x \in K$. -/
theorem algebraNorm_rat_nonneg (hK : Module.finrank ℚ K = 2) (x : K) :
    0 ≤ Algebra.norm ℚ x := by
  obtain ⟨d, ⟨hd_neg, _, ⟨ψ⟩⟩, _⟩ := NumberField.existsUnique_neg_squarefree_algEquiv hK
  have hd_le : (d : ℚ) ≤ 0 := Int.cast_nonpos.mpr hd_neg.le
  let φ : K →ₐ[ℚ] ℂ := (QuadraticAlgebra.complexEmbedding hd_le).comp ψ.toAlgHom
  rw [← Rat.cast_nonneg (K := ℝ), ratCast_algebraNorm_eq_norm_sq hK φ x]
  exact sq_nonneg _

/-- For $\alpha \in \mathcal{O}_K$ in an imaginary quadratic number field $K$ and any embedding
$\varphi : K \to_{\mathbb{Q}} \mathbb{C}$, the integer norm satisfies
$(\mathbf{N}(\alpha) : \mathbb{R}) = \|\varphi(\alpha)\|^2$. -/
theorem intCast_algebraNorm_eq_norm_sq (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ)
    (α : 𝓞 K) :
    ((Algebra.norm ℤ α : ℤ) : ℝ) = ‖φ (α : K)‖ ^ 2 := by
  calc ((Algebra.norm ℤ α : ℤ) : ℝ)
      = (((Algebra.norm ℤ α : ℤ) : ℚ) : ℝ) := (Rat.cast_intCast (α := ℝ) _).symm
    _ = (Algebra.norm ℚ (α : K) : ℝ) := by rw [Algebra.coe_norm_int]
    _ = ‖φ (α : K)‖ ^ 2 := ratCast_algebraNorm_eq_norm_sq hK φ (α : K)

/-- In an imaginary quadratic number field $K$, every algebraic integer $\alpha \in \mathcal{O}_K$
has nonnegative integer norm $0 \le \mathbf{N}(\alpha)$. -/
theorem algebraNorm_int_nonneg (hK : Module.finrank ℚ K = 2) (α : 𝓞 K) :
    0 ≤ Algebra.norm ℤ α := by
  have h : (0 : ℚ) ≤ (Algebra.norm ℤ α : ℚ) := by
    rw [Algebra.coe_norm_int]
    exact algebraNorm_rat_nonneg hK (α : K)
  exact_mod_cast h

/-- Natural-number norm bridge: for $\alpha \in \mathcal{O}_K$, `N₀ := (Algebra.norm ℤ α).toNat`
satisfies `(N₀ : ℝ) = ‖φ (α : K)‖ ^ 2`. -/
theorem natCast_toNat_algebraNorm_eq_norm_sq (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ)
    (α : 𝓞 K) :
    (((Algebra.norm ℤ α).toNat : ℕ) : ℝ) = ‖φ (α : K)‖ ^ 2 := by
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (algebraNorm_int_nonneg hK α),
    intCast_algebraNorm_eq_norm_sq hK φ α]

/-- Integer norm of $\xi^2 - 1 \in \mathcal{O}_K$ as a squared complex modulus:
$(\mathbf{N}(\xi^2 - 1) : \mathbb{R}) = \|\varphi(\xi)^2 - 1\|^2$. -/
theorem intCast_algebraNorm_sq_sub_one (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ)
    (ξ : 𝓞 K) :
    ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) = ‖(φ (ξ : K)) ^ 2 - 1‖ ^ 2 := by
  rw [intCast_algebraNorm_eq_norm_sq hK φ (ξ ^ 2 - 1)]
  congr 2
  simp [RingOfIntegers.coe_eq_algebraMap]

/-- Natural-number norm of $\xi^2 - 1 \in \mathcal{O}_K$: `M := (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat`
satisfies `(M : ℝ) = ‖(φ (ξ : K)) ^ 2 - 1‖ ^ 2`. -/
theorem natCast_toNat_algebraNorm_sq_sub_one (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ)
    (ξ : 𝓞 K) :
    (((Algebra.norm ℤ (ξ ^ 2 - 1)).toNat : ℕ) : ℝ) = ‖(φ (ξ : K)) ^ 2 - 1‖ ^ 2 := by
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (algebraNorm_int_nonneg hK (ξ ^ 2 - 1)),
    intCast_algebraNorm_sq_sub_one hK φ ξ]

/-- When $1 < \|\varphi(\xi)\|$, the integer norm satisfies $1 < \mathbf{N}(\xi)$. -/
theorem one_lt_algebraNorm_int (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K}
    (hξ : 1 < ‖φ (ξ : K)‖) :
    1 < Algebra.norm ℤ ξ := by
  rw [← Int.cast_lt (R := ℝ), Int.cast_one, intCast_algebraNorm_eq_norm_sq hK φ ξ]
  nlinarith

/-- When $1 < \|\varphi(\xi)\|$, the integer norm $\mathbf{N}(\xi^2 - 1)$ is strictly positive. -/
theorem algebraNorm_sq_sub_one_pos (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K}
    (hξ : 1 < ‖φ (ξ : K)‖) :
    0 < Algebra.norm ℤ (ξ ^ 2 - 1) := by
  rw [← Int.cast_pos (R := ℝ), intCast_algebraNorm_sq_sub_one hK φ ξ]
  have hsq : 1 < ‖(φ (ξ : K)) ^ 2‖ := by rw [norm_pow]; nlinarith
  have hgap : 0 < ‖(φ (ξ : K)) ^ 2 - 1‖ := by
    have htri := norm_sub_norm_le ((φ (ξ : K)) ^ 2) 1
    simp only [norm_one] at htri
    linarith
  exact sq_pos_of_pos hgap

end AbstractImaginaryQuadraticField

section ConcreteQuadraticModel

/-- Concrete norm-modulus bridge on $\mathcal{O}_{\mathbb{Q}(\sqrt{-D})}$ under
`QuadraticAlgebra.complexEmbedding`. -/
theorem intCast_algebraNorm_quadraticAlgebra_eq_norm_sq {D : ℕ}
    [Fact (¬ IsSquare (-(D : ℚ)))] (α : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    ((Algebra.norm ℤ α : ℤ) : ℝ) =
      ‖QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
        (α : QuadraticAlgebra ℚ (-(D : ℚ)) 0)‖ ^ 2 :=
  intCast_algebraNorm_eq_norm_sq (QuadraticAlgebra.finrank_eq_two (-(D : ℚ)) 0)
    (QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))) α

end ConcreteQuadraticModel

end ImaginaryQuadraticNormBridge

section CollinearAlgebraicContraction

open PaperLib
open scoped NumberField Real

private lemma norm_inv_pos_of_one_lt {z : ℂ} (hz : 1 < ‖z‖) : 0 < ‖z⁻¹‖ := by
  rw [norm_inv]
  exact inv_pos.mpr (zero_lt_one.trans hz)

/-- Reciprocal contraction bound: $1 < \|z\|$ implies $\|z^{-1}\| < 1$. -/
theorem norm_inv_lt_one_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : ‖z⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

private lemma norm_one_sub_inv_sq_eq {z : ℂ} (hz : z ≠ 0) :
    ‖1 - (z⁻¹) ^ 2‖ = ‖z ^ 2 - 1‖ / ‖z‖ ^ 2 := by
  have hsub : 1 - (z⁻¹) ^ 2 = (z ^ 2 - 1) / z ^ 2 := by
    field_simp
  rw [hsub, norm_div, norm_pow]

private lemma mem_adjoin_ratSqrt_iff {d : ℕ} {x : ℝ} :
    x ∈ IntermediateField.adjoin ℚ {(√(d : ℝ) : ℝ)} ↔ Real.IsRatSqrt d x := by
  change x ∈ (IntermediateField.adjoin ℚ {(√(d : ℝ) : ℝ)}).toSubfield ↔ Real.IsRatSqrt d x
  rw [← Real.ratSqrtSubfield_eq_adjoin d, Real.mem_ratSqrtSubfield]

section AbstractField

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Squared aspect ratio for an algebraic-integer reciprocal contraction $a = \varphi(\xi)^{-1}$
($\|\varphi(\xi)\| > 1$) and arbitrary digit anisotropy $\kappa$:
$$\mathrm{AR}(\mu)^2 =
  \frac{\sqrt{\mathbf{N}(\xi^2 - 1)} - (\mathbf{N}(\xi) - 1)\,\kappa}
       {\sqrt{\mathbf{N}(\xi^2 - 1)} + (\mathbf{N}(\xi) - 1)\,\kappa}.$$ -/
theorem sq_measureAspectRatio_of_ringOfIntegers_anisotropy (hK : Module.finrank ℚ K = 2)
    {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (√((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) -
          (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) * digitAnisotropy t) /
        (√((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) +
          (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) * digitAnisotropy t) := by
  set z : ℂ := φ (ξ : K)
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hξ)
  have ha₀ : 0 < ‖z⁻¹‖ := norm_inv_pos_of_one_lt hξ
  rw [sq_measureAspectRatio_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres]
  have hN₀ : ((Algebra.norm ℤ ξ : ℤ) : ℝ) = ‖z‖ ^ 2 := intCast_algebraNorm_eq_norm_sq hK φ ξ
  have hN₀_pos : 0 < ((Algebra.norm ℤ ξ : ℤ) : ℝ) := by rw [hN₀]; positivity
  have hsqrtM : √((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) = ‖z ^ 2 - 1‖ := by
    rw [intCast_algebraNorm_sq_sub_one hK φ ξ, Real.sqrt_sq (norm_nonneg _)]
  have h1a2 : ‖1 - (z⁻¹) ^ 2‖ = √((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) /
      ((Algebra.norm ℤ ξ : ℤ) : ℝ) := by
    rw [norm_one_sub_inv_sq_eq hz_ne, hsqrtM, hN₀]
  have hnorm_sq : 1 - ‖z⁻¹‖ ^ 2 = (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) /
      ((Algebra.norm ℤ ξ : ℤ) : ℝ) := by
    rw [norm_inv, inv_pow, ← hN₀]
    have hne := hN₀_pos.ne'
    field_simp
  rw [h1a2, hnorm_sq]
  have hne := hN₀_pos.ne'
  field_simp

/-- **Imaginary quadratic aspect ratio formula ($\kappa = 1$)**: for $\xi \in \mathcal{O}_K$ with
$\|\varphi(\xi)\| > 1$, $a = \varphi(\xi)^{-1}$, trivial rotations, and $\kappa = 1$,
$$\mathrm{AR}(\mu)^2 =
  \frac{\sqrt{\mathbf{N}(\xi^2 - 1)} - (\mathbf{N}(\xi) - 1)}
       {\sqrt{\mathbf{N}(\xi^2 - 1)} + (\mathbf{N}(\xi) - 1)}.$$ -/
theorem sq_measureAspectRatio_of_ringOfIntegers (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ}
    {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0)
    (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (√((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) - (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) /
        (√((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) + (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) := by
  rw [sq_measureAspectRatio_of_ringOfIntegers_anisotropy hK hξ ha hs hs₁ ht₀ ht_ne hpres, hκ,
    mul_one]

/-- Compatibility between `Rat.squarefreePart` and `Nat.sqfreeCore` on $\mathbf{N}(\xi^2 - 1)$
when $\|\varphi(\xi)\| > 1$. -/
theorem rat_squarefreePart_algebraNorm_sq_sub_one (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ}
    {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) :
    ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℚ).squarefreePart =
      (Nat.sqfreeCore (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat : ℤ) := by
  have hM_pos : 0 < Algebra.norm ℤ (ξ ^ 2 - 1) := algebraNorm_sq_sub_one_pos hK hξ
  have htoNat_pos : 0 < (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat := Int.pos_iff_toNat_pos.mp hM_pos
  have hcast : ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℚ) =
      (((Algebra.norm ℤ (ξ ^ 2 - 1)).toNat : ℕ) : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hM_pos.le]
  rw [hcast, Nat.rat_squarefreePart_natCast htoNat_pos.ne']

/-- When $\|\varphi(\xi)\| > 1$ and $\kappa = 1$, $\mathrm{AR}(\mu)^2$ satisfies
`Real.IsRatSqrt d` for $d = \mathrm{sqfreeCore}(\mathbf{N}(\xi^2 - 1))$. -/
theorem isRatSqrt_sq_measureAspectRatio_of_ringOfIntegers (hK : Module.finrank ℚ K = 2)
    {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    Real.IsRatSqrt (Nat.sqfreeCore (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat)
      ((measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2) := by
  rw [sq_measureAspectRatio_of_ringOfIntegers hK hξ ha hs hs₁ ht₀ ht_ne hpres hκ]
  set M_nat : ℕ := (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat
  set d : ℕ := Nat.sqfreeCore M_nat
  have hM_eq : ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) = (M_nat : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg (algebraNorm_int_nonneg hK (ξ ^ 2 - 1))]
  have hsqrt : Real.IsRatSqrt d √((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) := by
    rw [hM_eq, Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore M_nat]
    exact (Real.isRatSqrt_natCast d (Nat.sqfreeRoot M_nat)).mul (Real.isRatSqrt_sqrt d)
  have hN : Real.IsRatSqrt d (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) :=
    (Real.isRatSqrt_intCast d (Algebra.norm ℤ ξ)).sub (Real.isRatSqrt_one d)
  exact (hsqrt.sub hN).div (hsqrt.add hN)

/-- **Quadratic subfield membership ($\kappa = 1$)**: $\mathrm{AR}(\mu)^2 \in \mathbb{Q}(\sqrt{d})$
(`IntermediateField.adjoin ℚ {√d}`) where $d = \mathrm{sqfreeCore}(\mathbf{N}(\xi^2 - 1))$. -/
theorem sq_measureAspectRatio_mem_adjoin_of_ringOfIntegers (hK : Module.finrank ℚ K = 2)
    {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ
        {√((Nat.sqfreeCore (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat : ℕ) : ℝ)} :=
  mem_adjoin_ratSqrt_iff.mpr
    (isRatSqrt_sq_measureAspectRatio_of_ringOfIntegers hK hξ ha hs hs₁ ht₀ ht_ne hpres hκ)

end AbstractField

/-- Non-degeneracy: when $\varphi(\xi) \notin \mathbb{R}$ (`(φ (ξ : K)).im ≠ 0`) and
$\|\varphi(\xi)\| > 1$, the self-similar measure has strictly positive aspect ratio
$0 < \mathrm{AR}(\mu)$. -/
theorem measureAspectRatio_pos_of_ringOfIntegers {K : Type*} [Field K] [CharZero K] {ι : Type*}
    [Fintype ι] [Nonempty ι] {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖)
    (him : (φ (ξ : K)).im ≠ 0) (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (hs₁ : ∀ k, s k = 1) {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    0 < measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) := by
  have ha₀ : 0 < ‖(φ (ξ : K))⁻¹‖ := norm_inv_pos_of_one_lt hξ
  refine lt_of_le_of_ne (measureAspectRatio_nonneg _) ?_
  intro hzero
  have him_inv : ((φ (ξ : K))⁻¹).im = 0 :=
    ((measureAspectRatio_eq_zero_iff_of_rot_one ha₀ ha hs hs₁ ht₀ ht_ne hpres).mp hzero.symm).1
  rw [Complex.inv_im, neg_div, neg_eq_zero, div_eq_zero_iff, Complex.normSq_eq_zero] at him_inv
  rcases him_inv with h0 | hz0
  · exact him h0
  · rw [hz0, norm_zero] at hξ
    linarith

section ConcreteQuadraticModel

variable {D : ℕ} [Fact (¬ IsSquare (-(D : ℚ)))]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Concrete specialization of `Papers.arxiv_2604_05010.sq_measureAspectRatio_of_ringOfIntegers`
to
$K = \mathbb{Q}(\sqrt{-D})$ (`QuadraticAlgebra ℚ (-(D : ℚ)) 0`) under
`QuadraticAlgebra.complexEmbedding`. -/
theorem sq_measureAspectRatio_of_quadraticAlgebra
    {ξ : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hξ : 1 < ‖QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
      (ξ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)‖)
    (ha : ‖(QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
      (ξ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (√((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) - (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) /
        (√((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) + (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) :=
  sq_measureAspectRatio_of_ringOfIntegers (QuadraticAlgebra.finrank_eq_two (-(D : ℚ)) 0) hξ ha hs
    hs₁ ht₀ ht_ne hpres hκ

/-- Concrete `Real.IsRatSqrt` membership on $K = \mathbb{Q}(\sqrt{-D})$ for $\kappa = 1$. -/
theorem isRatSqrt_sq_measureAspectRatio_of_quadraticAlgebra
    {ξ : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hξ : 1 < ‖QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
      (ξ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)‖)
    (ha : ‖(QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
      (ξ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    Real.IsRatSqrt (Nat.sqfreeCore (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat)
      ((measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2) :=
  isRatSqrt_sq_measureAspectRatio_of_ringOfIntegers
    (QuadraticAlgebra.finrank_eq_two (-(D : ℚ)) 0) hξ ha hs hs₁ ht₀ ht_ne hpres hκ

/-- Concrete $\mathbb{Q}(\sqrt{d})$ membership (`IntermediateField.adjoin`) on
$K = \mathbb{Q}(\sqrt{-D})$ for $\kappa = 1$. -/
theorem sq_measureAspectRatio_mem_adjoin_of_quadraticAlgebra
    {ξ : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (hξ : 1 < ‖QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
      (ξ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)‖)
    (ha : ‖(QuadraticAlgebra.complexEmbedding (neg_nonpos.mpr (Nat.cast_nonneg D))
      (ξ : QuadraticAlgebra ℚ (-(D : ℚ)) 0))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {t : ι → ℂ}
    (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ
        {√((Nat.sqfreeCore (Algebra.norm ℤ (ξ ^ 2 - 1)).toNat : ℕ) : ℝ)} :=
  sq_measureAspectRatio_mem_adjoin_of_ringOfIntegers
    (QuadraticAlgebra.finrank_eq_two (-(D : ℚ)) 0) hξ ha hs hs₁ ht₀ ht_ne hpres hκ

end ConcreteQuadraticModel

section GaussianIntegers

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical ring isomorphism between `GaussianInt` ($\mathbb{Z}[i]$) and the integral quadratic
algebra `QuadraticAlgebra ℤ (-1) 0`. -/
@[expose]
def gaussianIntQuadraticAlgebraEquiv : GaussianInt ≃+* QuadraticAlgebra ℤ (-1) 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv z := by ext <;> rfl
  right_inv w := by ext <;> rfl
  map_mul' z w := by ext <;> simp
  map_add' z w := by ext <;> simp

/-- Definitional coordinate formula for
`Papers.arxiv_2604_05010.gaussianIntQuadraticAlgebraEquiv`. -/
lemma gaussianIntQuadraticAlgebraEquiv_def (z : GaussianInt) :
    gaussianIntQuadraticAlgebraEquiv z = ⟨z.re, z.im⟩ := rfl

@[simp, grind =]
lemma re_gaussianIntQuadraticAlgebraEquiv (z : GaussianInt) :
    (gaussianIntQuadraticAlgebraEquiv z).re = z.re := rfl

@[simp, grind =]
lemma im_gaussianIntQuadraticAlgebraEquiv (z : GaussianInt) :
    (gaussianIntQuadraticAlgebraEquiv z).im = z.im := rfl

/-- Canonical ring isomorphism identifying `GaussianInt` ($\mathbb{Z}[i]$) with the ring of
integers $\mathcal{O}_{\mathbb{Q}(i)}$ (`𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)`). -/
@[expose]
noncomputable def gaussianIntRingOfIntegersEquiv :
    GaussianInt ≃+* 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
  gaussianIntQuadraticAlgebraEquiv.trans
    (QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree (by decide)).symm.toRingEquiv

/-- Definitional unfolding of `Papers.arxiv_2604_05010.gaussianIntRingOfIntegersEquiv`. -/
lemma gaussianIntRingOfIntegersEquiv_def :
    gaussianIntRingOfIntegersEquiv =
      gaussianIntQuadraticAlgebraEquiv.trans
        (QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree
          (by decide)).symm.toRingEquiv := rfl

/-- `Papers.arxiv_2604_05010.gaussianIntRingOfIntegersEquiv` intertwines `Zsqrtd.norm` on
$\mathbb{Z}[i]$ with
`Algebra.norm ℤ` on $\mathcal{O}_{\mathbb{Q}(i)}$. -/
@[grind =]
theorem algebraNorm_gaussianIntRingOfIntegersEquiv (z : GaussianInt) :
    Algebra.norm ℤ (gaussianIntRingOfIntegersEquiv z) = z.norm := by
  change Algebra.norm ℤ ((QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree
    (by decide)).symm (gaussianIntQuadraticAlgebraEquiv z)) = z.norm
  rw [QuadraticAlgebra.norm_ringOfIntegersEquiv_symm, Zsqrtd.norm_def]
  change z.re ^ 2 - (-1 : ℤ) * z.im ^ 2 = z.re * z.re - (-1 : ℤ) * z.im * z.im
  ring

/-- `Papers.arxiv_2604_05010.gaussianIntRingOfIntegersEquiv` intertwines `(↑ : GaussianInt → ℂ)`
with
`QuadraticAlgebra.complexEmbedding`. -/
@[grind =]
theorem complexEmbedding_gaussianIntRingOfIntegersEquiv (z : GaussianInt) :
    QuadraticAlgebra.complexEmbedding (by norm_num : ((-1 : ℤ) : ℚ) ≤ 0)
      (gaussianIntRingOfIntegersEquiv z : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = (z : ℂ) := by
  change QuadraticAlgebra.complexEmbedding (by norm_num)
    (((QuadraticAlgebra.ringOfIntegersEquiv isUnit_one.neg.squarefree (by decide)).symm
      (gaussianIntQuadraticAlgebraEquiv z) : 𝓞 _) : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = (z : ℂ)
  rw [QuadraticAlgebra.complexEmbedding_ringOfIntegersEquiv_symm]
  simp [GaussianInt.toComplex_def]

/-- Gaussian-integer specialization ($\mathbb{Z}[i]$) of the integer-norm squared aspect ratio
formula for $\kappa = 1$. -/
theorem sq_measureAspectRatio_of_gaussianInt {ξ : GaussianInt} (hξ : 1 < ‖(ξ : ℂ)‖)
    (ha : ‖((ξ : ℂ))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (√(((ξ ^ 2 - 1).norm : ℤ) : ℝ) - ((ξ.norm : ℝ) - 1)) /
        (√(((ξ ^ 2 - 1).norm : ℤ) : ℝ) + ((ξ.norm : ℝ) - 1)) := by
  have _ : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  let φ : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0 →ₐ[ℚ] ℂ :=
    QuadraticAlgebra.complexEmbedding (by norm_num)
  let ξK : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) := gaussianIntRingOfIntegersEquiv ξ
  have hφ : φ (ξK : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = (ξ : ℂ) :=
    complexEmbedding_gaussianIntRingOfIntegersEquiv ξ
  have hξK : 1 < ‖φ (ξK : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)‖ := by rwa [hφ]
  have haK : ‖(φ (ξK : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))⁻¹‖ < 1 := by rwa [hφ]
  have hmeas : ifsSelfSimilarMeasure ha hs t pres = ifsSelfSimilarMeasure haK hs t pres := by
    simp only [ifsSelfSimilarMeasure_def, ifsCodingMap_def, hφ]
  have hsq_sub : ξK ^ 2 - 1 = gaussianIntRingOfIntegersEquiv (ξ ^ 2 - 1) := by
    rw [map_sub, map_pow, map_one]
  rw [hmeas, sq_measureAspectRatio_of_ringOfIntegers
    (QuadraticAlgebra.finrank_eq_two ((-1 : ℤ) : ℚ) 0) hξK haK hs hs₁ ht₀ ht_ne hpres hκ,
    hsq_sub, algebraNorm_gaussianIntRingOfIntegersEquiv,
    algebraNorm_gaussianIntRingOfIntegersEquiv]

/-- Gaussian-integer `Real.IsRatSqrt` membership for $\kappa = 1$. -/
theorem isRatSqrt_sq_measureAspectRatio_of_gaussianInt {ξ : GaussianInt} (hξ : 1 < ‖(ξ : ℂ)‖)
    (ha : ‖((ξ : ℂ))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    Real.IsRatSqrt (Nat.sqfreeCore (ξ ^ 2 - 1).norm.toNat)
      ((measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2) := by
  have _ : NumberField.IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  let φ : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0 →ₐ[ℚ] ℂ :=
    QuadraticAlgebra.complexEmbedding (by norm_num)
  let ξK : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) := gaussianIntRingOfIntegersEquiv ξ
  have hφ : φ (ξK : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = (ξ : ℂ) :=
    complexEmbedding_gaussianIntRingOfIntegersEquiv ξ
  have hξK : 1 < ‖φ (ξK : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)‖ := by rwa [hφ]
  have haK : ‖(φ (ξK : QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))⁻¹‖ < 1 := by rwa [hφ]
  have hmeas : ifsSelfSimilarMeasure ha hs t pres = ifsSelfSimilarMeasure haK hs t pres := by
    simp only [ifsSelfSimilarMeasure_def, ifsCodingMap_def, hφ]
  have hsq_sub : ξK ^ 2 - 1 = gaussianIntRingOfIntegersEquiv (ξ ^ 2 - 1) := by
    rw [map_sub, map_pow, map_one]
  have hcore : Nat.sqfreeCore (ξ ^ 2 - 1).norm.toNat =
      Nat.sqfreeCore (Algebra.norm ℤ (ξK ^ 2 - 1)).toNat := by
    rw [hsq_sub, algebraNorm_gaussianIntRingOfIntegersEquiv]
  rw [hmeas, hcore]
  exact isRatSqrt_sq_measureAspectRatio_of_ringOfIntegers
    (QuadraticAlgebra.finrank_eq_two ((-1 : ℤ) : ℚ) 0) hξK haK hs hs₁ ht₀ ht_ne hpres hκ

/-- Gaussian-integer $\mathbb{Q}(\sqrt{d})$ membership (`IntermediateField.adjoin`) for
$\kappa = 1$. -/
theorem sq_measureAspectRatio_mem_adjoin_of_gaussianInt {ξ : GaussianInt} (hξ : 1 < ‖(ξ : ℂ)‖)
    (ha : ‖((ξ : ℂ))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {t : ι → ℂ} (ht₀ : ∑ k : ι, t k = 0) (ht_ne : ∃ k : ι, t k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true) (hκ : digitAnisotropy t = 1) :
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ {√((Nat.sqfreeCore (ξ ^ 2 - 1).norm.toNat : ℕ) : ℝ)} :=
  mem_adjoin_ratSqrt_iff.mpr
    (isRatSqrt_sq_measureAspectRatio_of_gaussianInt hξ ha hs hs₁ ht₀ ht_ne hpres hκ)

end GaussianIntegers

end CollinearAlgebraicContraction

section AlgebraicDigitsAnisotropy

open scoped NumberField Real

/-- Canonical rational squared anisotropy $r = \mathbf{N}_{K/\mathbb{Q}}(\tau_K) / \sigma_K^4 \in
\mathbb{Q}$ attached to a finite family of algebraic-integer digits $d : \iota \to \mathcal{O}_K$
in a number field $K$. -/
@[expose]
noncomputable def fieldDigitAnisotropySq {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (digits : ι → 𝓞 K) : ℚ :=
  let y : ι → K := fun k ↦ (digits k : K) - (∑ j : ι, (digits j : K)) / (Fintype.card ι : K)
  Algebra.norm ℚ ((∑ k : ι, (y k) ^ 2) / (Fintype.card ι : K)) /
    ((∑ k : ι, Algebra.norm ℚ (y k)) / (Fintype.card ι : ℚ)) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2604_05010.fieldDigitAnisotropySq`. -/
lemma fieldDigitAnisotropySq_def {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (digits : ι → 𝓞 K) :
    fieldDigitAnisotropySq digits =
      let y : ι → K := fun k ↦ (digits k : K) - (∑ j : ι, (digits j : K)) / (Fintype.card ι : K)
      Algebra.norm ℚ ((∑ k : ι, (y k) ^ 2) / (Fintype.card ι : K)) /
        ((∑ k : ι, Algebra.norm ℚ (y k)) / (Fintype.card ι : ℚ)) ^ 2 :=
  rfl

section ImaginaryQuadraticDigits

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
variable {ι : Type*} [Fintype ι]

/-- Nonnegativity $0 \le r$ of `Papers.arxiv_2604_05010.fieldDigitAnisotropySq` in an imaginary
quadratic field. -/
theorem fieldDigitAnisotropySq_nonneg (hK : Module.finrank ℚ K = 2) (digits : ι → 𝓞 K) :
    0 ≤ fieldDigitAnisotropySq digits := by
  rw [fieldDigitAnisotropySq_def]
  exact div_nonneg (algebraNorm_rat_nonneg hK _) (sq_nonneg _)

/-- For any digits $d : \iota \to \mathcal{O}_K$ in an imaginary quadratic field $K$ and any
embedding $\varphi : K \to_{\mathbb{Q}} \mathbb{C}$, the centered complex translations
$t = \mathrm{centerDigits}(k \mapsto \varphi(d_k))$ satisfy $\kappa(t)^2 = (r : \mathbb{R})$ for
$r = \mathrm{fieldDigitAnisotropySq}(d)$. -/
theorem sq_digitAnisotropy_centerDigits_eq_ratCast (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ)
    (digits : ι → 𝓞 K) :
    (digitAnisotropy (centerDigits (fun k : ι ↦ φ (digits k : K)))) ^ 2 =
      (fieldDigitAnisotropySq digits : ℝ) := by
  let y : ι → K := fun k ↦ (digits k : K) - (∑ j : ι, (digits j : K)) / (Fintype.card ι : K)
  have ht_eq : centerDigits (fun k : ι ↦ φ (digits k : K)) = fun k ↦ φ (y k) := by
    ext k
    simp [y, centerDigits_apply, digitMean_def, map_sub, map_div₀, map_sum, map_natCast]
  have hτ : algebraicVariance (fun k : ι ↦ φ (y k)) =
      φ ((∑ k : ι, (y k) ^ 2) / (Fintype.card ι : K)) := by
    simp [algebraicVariance_def, map_div₀, map_sum, map_pow, map_natCast]
  have hσ : digitVariance (fun k : ι ↦ φ (y k)) =
      (((∑ k : ι, Algebra.norm ℚ (y k)) / (Fintype.card ι : ℚ) : ℚ) : ℝ) := by
    rw [digitVariance_def]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (ratCast_algebraNorm_eq_norm_sq hK φ (y k)).symm
  rw [ht_eq, digitAnisotropy_def, div_pow, hτ, ← ratCast_algebraNorm_eq_norm_sq hK φ, hσ,
    fieldDigitAnisotropySq_def]
  push_cast
  rfl

/-- **Rationality of squared anisotropy**: for algebraic-integer digits $d : \iota \to
\mathcal{O}_K$ in an imaginary quadratic field $K$, the centered translations
$t = \mathrm{centerDigits}(k \mapsto \varphi(d_k))$ satisfy
$\exists r \in \mathbb{Q},\; 0 \le r \land \kappa(t)^2 = r$. -/
theorem exists_rat_sq_digitAnisotropy_centerDigits (hK : Module.finrank ℚ K = 2) (φ : K →ₐ[ℚ] ℂ)
    (digits : ι → 𝓞 K) :
    ∃ r : ℚ, 0 ≤ r ∧
      (digitAnisotropy (centerDigits (fun k : ι ↦ φ (digits k : K)))) ^ 2 = (r : ℝ) :=
  ⟨fieldDigitAnisotropySq digits, fieldDigitAnisotropySq_nonneg hK digits,
    sq_digitAnisotropy_centerDigits_eq_ratCast hK φ digits⟩

/-- When $\|\varphi(\xi)\| > 1$ and $r > 0$, the positive square-free part
`((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r).squarefreePart.toNat` is square-free. -/
theorem squarefree_toNat_squarefreePart_div (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ}
    {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) {r : ℚ} (hr_pos : 0 < r) :
    Squarefree (((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r).squarefreePart.toNat) := by
  have hM_pos : (0 : ℚ) < (Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) :=
    Int.cast_pos.mpr (algebraNorm_sq_sub_one_pos hK hξ)
  have hq_pos : 0 < (Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r := div_pos hM_pos hr_pos
  have hsf_int : Squarefree (((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r).squarefreePart) :=
    Rat.squarefree_squarefreePart hq_pos.ne'
  have hsf_pos : 0 < ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r).squarefreePart :=
    Rat.squarefreePart_pos_iff.mpr hq_pos
  rw [← Int.squarefree_natCast, Int.toNat_of_nonneg hsf_pos.le]
  exact hsf_int

private lemma isRatSqrt_sqrt_ratCast_of_pos {q : ℚ} (hq : 0 < q) :
    Real.IsRatSqrt q.squarefreePart.toNat √(q : ℝ) := by
  obtain ⟨c, _, hc_eq⟩ := Rat.exists_eq_squarefreePart_mul_sq hq.ne'
  have hsf_pos : 0 < q.squarefreePart := Rat.squarefreePart_pos_iff.mpr hq
  have htoNat : (q.squarefreePart.toNat : ℤ) = q.squarefreePart :=
    Int.toNat_of_nonneg hsf_pos.le
  have hreal : (q : ℝ) = (c : ℝ) ^ 2 * (q.squarefreePart.toNat : ℝ) := by
    have hqR := congrArg (fun u : ℚ ↦ (u : ℝ)) hc_eq
    push_cast at hqR
    rw [← htoNat] at hqR
    push_cast at hqR
    linarith
  rw [hreal, Real.sqrt_mul (sq_nonneg (c : ℝ)), Real.sqrt_sq_eq_abs, Real.isRatSqrt_iff]
  refine ⟨0, |c|, ?_⟩
  push_cast
  simp

section NonemptyAlphabet

variable [Nonempty ι]

/-- Closed-form squared aspect ratio for algebraic-integer digits $d : \iota \to \mathcal{O}_K$
with positive anisotropy $\kappa > 0$ and $\kappa^2 = (r : \mathbb{R})$:
$$\mathrm{AR}(\mu)^2 =
  \frac{\sqrt{\mathbf{N}(\xi^2 - 1)/r} - (\mathbf{N}(\xi) - 1)}
       {\sqrt{\mathbf{N}(\xi^2 - 1)/r} + (\mathbf{N}(\xi) - 1)}.$$ -/
theorem sq_measureAspectRatio_of_algebraicDigits_pos (hK : Module.finrank ℚ K = 2)
    {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {digits : ι → 𝓞 K}
    (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true)
    (hκ : 0 < digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) {r : ℚ}
    (hr : (digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) ^ 2 = (r : ℝ)) :
    let t := centerDigits (fun j ↦ φ (digits j : K))
    let M_rat : ℚ := (Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 =
      (√(M_rat : ℝ) - (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) /
        (√(M_rat : ℝ) + (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) := by
  intro t M_rat
  have ht₀ : ∑ k : ι, t k = 0 := sum_centerDigits_eq_zero _
  rw [sq_measureAspectRatio_of_ringOfIntegers_anisotropy hK hξ ha hs hs₁ ht₀ ht_ne hpres]
  have hκ_pos : 0 < digitAnisotropy t := hκ
  have hκ_eq : digitAnisotropy t = √(r : ℝ) := by
    rw [← hr, Real.sqrt_sq hκ_pos.le]
  have hM_nn : (0 : ℝ) ≤ ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) :=
    Int.cast_nonneg (algebraNorm_int_nonneg hK (ξ ^ 2 - 1))
  have hsqrt_div : √((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) = √(M_rat : ℝ) * digitAnisotropy t := by
    have hM_rat_cast : (M_rat : ℝ) = ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℤ) : ℝ) / (r : ℝ) := by
      simp [M_rat]
    rw [hM_rat_cast, Real.sqrt_div hM_nn, ← hκ_eq, div_mul_cancel₀ _ hκ_pos.ne']
  rw [hsqrt_div,
    show √(M_rat : ℝ) * digitAnisotropy t - (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) * digitAnisotropy t =
      digitAnisotropy t * (√(M_rat : ℝ) - (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) by ring,
    show √(M_rat : ℝ) * digitAnisotropy t + (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) * digitAnisotropy t =
      digitAnisotropy t * (√(M_rat : ℝ) + (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1)) by ring]
  exact mul_div_mul_left _ _ hκ_pos.ne'

/-- When $\kappa > 0$ and $\kappa^2 = (r : \mathbb{R})$,
$\mathrm{AR}(\mu)^2 \in \mathbb{Q}(\sqrt{\mathbf{N}(\xi^2 - 1)/r})$
(`IntermediateField.adjoin ℚ {√(M_rat : ℝ)}`). -/
theorem sq_measureAspectRatio_mem_adjoin_div_of_algebraicDigits_pos (hK : Module.finrank ℚ K = 2)
    {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {digits : ι → 𝓞 K}
    (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true)
    (hκ : 0 < digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) {r : ℚ}
    (hr : (digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) ^ 2 = (r : ℝ)) :
    let t := centerDigits (fun j ↦ φ (digits j : K))
    let M_rat : ℚ := (Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ {√(M_rat : ℝ)} := by
  intro t M_rat
  rw [sq_measureAspectRatio_of_algebraicDigits_pos hK hξ ha hs hs₁ ht_ne hpres hκ hr]
  let F := IntermediateField.adjoin ℚ {(√(M_rat : ℝ) : ℝ)}
  have hsqrt_mem : √(M_rat : ℝ) ∈ F := IntermediateField.mem_adjoin_simple_self ℚ √(M_rat : ℝ)
  have hN_mem : (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) ∈ F := by
    have hrat : (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) =
        (((Algebra.norm ℤ ξ - 1 : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [hrat]
    exact F.algebraMap_mem _
  exact F.div_mem (F.sub_mem hsqrt_mem hN_mem) (F.add_mem hsqrt_mem hN_mem)

/-- When $\kappa > 0$ and $\kappa^2 = (r : \mathbb{R})$, $\mathrm{AR}(\mu)^2$ satisfies
`Real.IsRatSqrt d_r` for $d_r = ((\mathbf{N}(\xi^2 - 1) : \mathbb{Q}) / r)$'s square-free part. -/
theorem isRatSqrt_sq_measureAspectRatio_of_algebraicDigits_pos (hK : Module.finrank ℚ K = 2)
    {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {digits : ι → 𝓞 K}
    (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true)
    (hκ : 0 < digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) {r : ℚ}
    (hr : (digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) ^ 2 = (r : ℝ)) :
    let t := centerDigits (fun j ↦ φ (digits j : K))
    let M_rat : ℚ := (Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r
    Real.IsRatSqrt M_rat.squarefreePart.toNat
      ((measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2) := by
  intro t M_rat
  rw [sq_measureAspectRatio_of_algebraicDigits_pos hK hξ ha hs hs₁ ht_ne hpres hκ hr]
  have hr_pos : 0 < r := by
    rw [← Rat.cast_pos (K := ℝ), ← hr]
    exact sq_pos_of_pos hκ
  have hM_pos : (0 : ℚ) < (Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) :=
    Int.cast_pos.mpr (algebraNorm_sq_sub_one_pos hK hξ)
  have hsqrt : Real.IsRatSqrt M_rat.squarefreePart.toNat √(M_rat : ℝ) :=
    isRatSqrt_sqrt_ratCast_of_pos (div_pos hM_pos hr_pos)
  have hN : Real.IsRatSqrt M_rat.squarefreePart.toNat (((Algebra.norm ℤ ξ : ℤ) : ℝ) - 1) :=
    (Real.isRatSqrt_intCast _ (Algebra.norm ℤ ξ)).sub (Real.isRatSqrt_one _)
  exact (hsqrt.sub hN).div (hsqrt.add hN)

/-- **Square-free quadratic subfield membership for algebraic digits ($\kappa > 0$)**:
$\mathrm{AR}(\mu)^2 \in \mathbb{Q}(\sqrt{d_r})$ (`IntermediateField.adjoin ℚ {√d_r}`) where
$d_r$ is the square-free part of $\mathbf{N}(\xi^2 - 1)/r$. -/
theorem sq_measureAspectRatio_mem_adjoin_squarefreePart_of_algebraicDigits_pos
    (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖)
    (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {digits : ι → 𝓞 K} (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hκ : 0 < digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) {r : ℚ}
    (hr : (digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) ^ 2 = (r : ℝ)) :
    let t := centerDigits (fun j ↦ φ (digits j : K))
    let d_r : ℕ := ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / r).squarefreePart.toNat
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ {√(d_r : ℝ)} :=
  mem_adjoin_ratSqrt_iff.mpr
    (isRatSqrt_sq_measureAspectRatio_of_algebraicDigits_pos hK hξ ha hs hs₁ ht_ne hpres hκ hr)

/-- Direct specialization of
`Papers.arxiv_2604_05010.sq_measureAspectRatio_mem_adjoin_squarefreePart_of_algebraicDigits_pos`
using the
canonical rational invariant $r = \mathrm{fieldDigitAnisotropySq}(d)$. -/
theorem sq_measureAspectRatio_mem_adjoin_of_fieldDigitAnisotropySq_pos
    (hK : Module.finrank ℚ K = 2) {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖)
    (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {digits : ι → 𝓞 K} (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hκ : 0 < digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) :
    let t := centerDigits (fun j ↦ φ (digits j : K))
    let d_r : ℕ :=
      ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / fieldDigitAnisotropySq digits).squarefreePart.toNat
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ {√(d_r : ℝ)} :=
  sq_measureAspectRatio_mem_adjoin_squarefreePart_of_algebraicDigits_pos hK hξ ha hs hs₁ ht_ne
    hpres hκ (sq_digitAnisotropy_centerDigits_eq_ratCast hK φ digits)

end NonemptyAlphabet

end ImaginaryQuadraticDigits

/-- Isotropic algebraic-digit specialization ($\kappa = 0$): when the centered translations
$t = \mathrm{centerDigits}(k \mapsto \varphi(d_k))$ satisfy $\mathrm{digitAnisotropy}(t) = 0$,
$\mathrm{AR}(\mu) = 1$. -/
theorem measureAspectRatio_eq_one_of_algebraicDigits_zero {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [Nonempty ι] {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖)
    (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    {digits : ι → 𝓞 K} (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0)
    {pres : ι → Bool} (hpres : ∀ k, pres k = true)
    (hκ : digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K))) = 0) :
    measureAspectRatio
        (ifsSelfSimilarMeasure ha hs (centerDigits (fun j ↦ φ (digits j : K))) pres) = 1 :=
  measureAspectRatio_eq_one_of_digitAnisotropy_eq_zero (norm_inv_pos_of_one_lt hξ) ha hs hs₁
    (sum_centerDigits_eq_zero _) ht_ne hpres hκ

/-- Centering invariance for algebraic-integer digits: the uncentered IFS
$\{f_k(z) = \varphi(\xi)^{-1}(z + \varphi(d_k))\}$ and its centered counterpart share the exact
same `Papers.arxiv_2604_05010.measureAspectRatio`. -/
theorem measureAspectRatio_uncentered_eq_centerDigits {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [Nonempty ι] {φ : K →ₐ[ℚ] ℂ} {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖)
    (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1)
    (digits : ι → 𝓞 K) {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs (fun k ↦ φ (digits k : K)) pres) =
      measureAspectRatio
        (ifsSelfSimilarMeasure ha hs (centerDigits (fun k ↦ φ (digits k : K))) pres) := by
  have ha₀ : 0 < ‖(φ (ξ : K))⁻¹‖ := norm_inv_pos_of_one_lt hξ
  rw [← shiftDigits_ifsCenteringShift_eq_centerDigits ha₀ ha hs hs₁ _ hpres,
    measureAspectRatio_ifsSelfSimilarMeasure_shiftDigits ha₀ ha hs _ pres]

/-- Uncentered $\mathbb{Q}(\sqrt{d_r})$ membership (`cor:field-gen`, $\kappa > 0$) directly for
the uncentered algebraic-digit IFS $\{f_k(z) = \varphi(\xi)^{-1}(z + \varphi(d_k))\}$. -/
theorem sq_measureAspectRatio_uncentered_mem_adjoin_of_anisotropy_pos
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {ι : Type*} [Fintype ι] [Nonempty ι] {φ : K →ₐ[ℚ] ℂ}
    {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {digits : ι → 𝓞 K}
    (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true)
    (hκ : 0 < digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K)))) :
    let d_r : ℕ :=
      ((Algebra.norm ℤ (ξ ^ 2 - 1) : ℚ) / fieldDigitAnisotropySq digits).squarefreePart.toNat
    (measureAspectRatio (ifsSelfSimilarMeasure ha hs (fun k ↦ φ (digits k : K)) pres)) ^ 2 ∈
      IntermediateField.adjoin ℚ {√(d_r : ℝ)} := by
  dsimp only
  rw [measureAspectRatio_uncentered_eq_centerDigits hξ ha hs hs₁ digits hpres]
  exact sq_measureAspectRatio_mem_adjoin_of_fieldDigitAnisotropySq_pos hK hξ ha hs hs₁ ht_ne
    hpres hκ

/-- Uncentered isotropic specialization (`cor:field-gen`, $\kappa = 0$): when the centered
translations have `digitAnisotropy = 0`, the uncentered algebraic-digit IFS already has aspect
ratio $1$. -/
theorem measureAspectRatio_uncentered_eq_one_of_algebraicDigits_zero
    {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [Nonempty ι] {φ : K →ₐ[ℚ] ℂ}
    {ξ : 𝓞 K} (hξ : 1 < ‖φ (ξ : K)‖) (ha : ‖(φ (ξ : K))⁻¹‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (hs₁ : ∀ k, s k = 1) {digits : ι → 𝓞 K}
    (ht_ne : ∃ k : ι, centerDigits (fun j ↦ φ (digits j : K)) k ≠ 0) {pres : ι → Bool}
    (hpres : ∀ k, pres k = true)
    (hκ : digitAnisotropy (centerDigits (fun j ↦ φ (digits j : K))) = 0) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs (fun k ↦ φ (digits k : K)) pres) = 1 := by
  rw [measureAspectRatio_uncentered_eq_centerDigits hξ ha hs hs₁ digits hpres]
  exact measureAspectRatio_eq_one_of_algebraicDigits_zero hξ ha hs hs₁ ht_ne hpres hκ

end AlgebraicDigitsAnisotropy

end Papers.arxiv_2604_05010

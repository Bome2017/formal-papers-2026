module

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Apolar Inner Product, Apolar Norm, and Bargmann's Integral Representation

This module formalizes the differential, algebraic, sesquilinear, and Gaussian integral properties
of the apolar inner product and apolar norm on multivariate and univariate complex polynomials:

1. **Multivariate apolar inner product and norm (`MvPolynomial`)**: defines
   `MvPolynomial.apolarInner P Q = (Q*(D) P)(0)` following the convention linear in the first slot
   and conjugate-linear in the second slot, relates it to `MvPolynomial.fischerInner Q P`, proves
   finite and infinite multi-index factorial series expansions, sesquilinearity, monomial
   orthogonality and sesquilinear uniqueness (`MvPolynomial.eq_apolarInner_of_monomial_one`),
   properties of `MvPolynomial.apolarNorm`, and isometric invariance under injective variable
   renaming.
2. **Bargmann's Lebesgue integral representation on `ℝ^{2d}` (`MvPolynomial`)**: proves Lebesgue
   integrability (`MvPolynomial.integrable_bargmannIntegrand`) and Bargmann's iterated and product
   integral formulas (`MvPolynomial.apolarInner_eq_bargmann_iteratedIntegral`,
   `MvPolynomial.apolarInner_eq_bargmann_prod_integral`,
   `MvPolynomial.apolarNorm_sq_eq_bargmann_iteratedIntegral`) on
   `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.
3. **Univariate apolar inner product, norm, Bargmann integral, and coordinate embedding
   (`Polynomial`)**: defines `Polynomial.apolarInner` and `Polynomial.apolarNorm` via differential
   operators, identifies them with the `Fin 1` multivariate theory, derives coefficient range sums,
   planar and iterated Bargmann Gaussian integrals on `ℂ` and `ℝ × ℝ`, and proves that coordinate
   evaluation `Polynomial.aeval (MvPolynomial.X i)` embeds `Polynomial ℂ` isometrically into
   `MvPolynomial σ ℂ`.

## Main declarations

- `MvPolynomial.apolarInner`, `MvPolynomial.apolarInner_eq_constantCoeff_diffOp`,
  `MvPolynomial.apolarInner_eq_fischerInner`, `MvPolynomial.apolarInner_eq_sum_support_left`,
  `MvPolynomial.apolarInner_eq_sum_union`, `MvPolynomial.hasSum_apolarInner`,
  `MvPolynomial.apolarInner_eq_tsum`, `MvPolynomial.apolarInnerSesq`
- `MvPolynomial.apolarInner_monomial`, `MvPolynomial.apolarInner_monomial_one_of_ne`,
  `MvPolynomial.apolarInner_monomial_one_self`, `MvPolynomial.eq_apolarInner_of_monomial_one`
- `MvPolynomial.apolarNorm`, `MvPolynomial.apolarNorm_eq_fischerNorm`,
  `MvPolynomial.apolarInner_self_eq_ofReal_apolarNorm_sq`, `MvPolynomial.apolarNorm_sq`,
  `MvPolynomial.apolarNorm_sq_eq_sum`, `MvPolynomial.apolarInner_rename_of_injective`,
  `MvPolynomial.apolarNorm_rename_of_injective`
- `MvPolynomial.integrable_bargmannIntegrand`,
  `MvPolynomial.apolarInner_eq_bargmann_iteratedIntegral`,
  `MvPolynomial.apolarInner_eq_bargmann_prod_integral`,
  `MvPolynomial.apolarNorm_sq_eq_bargmann_iteratedIntegral`
- `Polynomial.apolarInner`, `Polynomial.apolarInner_eq_mvPolynomial`,
  `Polynomial.apolarInner_eq_sum_range`, `Polynomial.apolarNorm`,
  `Polynomial.apolarNorm_sq_eq_sum_range`, `Polynomial.integrable_bargmannIntegrand_complex`,
  `Polynomial.apolarInner_eq_bargmann_iteratedIntegral`,
  `Polynomial.apolarInner_eq_bargmann_complex_integral`,
  `Polynomial.apolarNorm_sq_eq_bargmann_complex_integral`,
  `Polynomial.apolarInner_aeval_X`, `Polynomial.apolarNorm_aeval_X`

## Source correspondence

- `Non_BombieriForPolys_ArXiv.tex`:
  - `\label{apolar}` (lines 93–123): `MvPolynomial.apolarInner`,
    `MvPolynomial.apolarInner_eq_sum_support_left`, `MvPolynomial.apolarInner_eq_tsum`,
    `MvPolynomial.apolarInnerSesq`, `MvPolynomial.apolarInner_monomial`,
    `MvPolynomial.eq_apolarInner_of_monomial_one`, `MvPolynomial.apolarNorm`,
    `Polynomial.apolarInner`, `Polynomial.apolarNorm`, `Polynomial.apolarInner_aeval_X`,
    `Polynomial.apolarNorm_aeval_X`.
  - `\label{barg}` (lines 141–151): `MvPoly.integrable_bargmannIntegrand`,
    `MvPoly.apolarInner_eq_bargmann_iteratedIntegral`,
    `MvPoly.apolarInner_eq_bargmann_prod_integral`,
    `MvPoly.apolarNorm_sq_eq_bargmann_iteratedIntegral`,
    `Poly.integrable_bargmannIntegrand_complex`,
    `Poly.apolarInner_eq_bargmann_iteratedIntegral`,
    `Poly.apolarInner_eq_bargmann_complex_integral`,
    `Poly.apolarNorm_sq_eq_bargmann_complex_integral`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace Papers.arxiv_2607_07482

namespace MvPoly

open MvPolynomial

/-! ### 1. Multivariate Apolar Inner Product, Norm, and Sesquilinear Characterization -/

section Apolar
variable {σ : Type*}

/-- The apolar inner product `⟨P, Q⟩_a = (Q*(D) P)(0)` on `MvPolynomial σ ℂ`, linear in `P` and
conjugate-linear in `Q`. -/
noncomputable def apolarInner (P Q : MvPolynomial σ ℂ) : ℂ :=
  eval 0 ((diffOp (MvPolynomial.map (starRingEnd ℂ) Q)) P)

/-- Definitional expansion of `MvPolynomial.apolarInner` via differential operator evaluation at
`0`. -/
theorem apolarInner_def (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q = eval 0 ((diffOp (MvPolynomial.map (starRingEnd ℂ) Q)) P) := rfl

/-- Constant-coefficient differential operator formula `⟨P, Q⟩_a = constantCoeff (Q*(D) P)`. -/
theorem apolarInner_eq_constantCoeff_diffOp (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q = constantCoeff ((diffOp (MvPolynomial.map (starRingEnd ℂ) Q)) P) := by
  rw [apolarInner_def, eval_zero]

/-- Identification with `MvPolynomial.fischerInner` with swapped arguments (`⟨P, Q⟩_a = ⟨Q, P⟩_F`),
accounting for linearity in the first slot vs. the second slot. -/
theorem apolarInner_eq_fischerInner (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q = fischerInner Q P := by
  rw [apolarInner_eq_constantCoeff_diffOp, constantCoeff_diffOp_eq_fischerBilin,
    ← fischerInner_eq_fischerBilin_map_conj]

/-- Finite sum representation of `MvPolynomial.apolarInner` over the support of the first
argument: `⟨P, Q⟩_a = ∑_{α ∈ supp(P)} α! c_α(P) conj(c_α(Q))`. -/
theorem apolarInner_eq_sum_support_left (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q = ∑ α ∈ P.support, (multiFactorial α : ℂ) * P.coeff α * star (Q.coeff α) := by
  rw [apolarInner_eq_fischerInner, ← fischerInner_conj_symm, fischerInner_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul', star_star, star_natCast]

/-- Finite sum representation of `MvPolynomial.apolarInner` over `P.support ∪ Q.support`. -/
theorem apolarInner_eq_sum_union [DecidableEq σ] (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q =
      ∑ α ∈ P.support ∪ Q.support, (multiFactorial α : ℂ) * P.coeff α * star (Q.coeff α) := by
  rw [apolarInner_eq_sum_support_left]
  exact Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
    rw [notMem_support_iff.mp hα, mul_zero, zero_mul]

/-- Unconditional multi-index `HasSum` expansion `∑_{α : σ →₀ ℕ} α! c_α(P) conj(c_α(Q))` for
`MvPolynomial.apolarInner P Q`. -/
theorem hasSum_apolarInner (P Q : MvPolynomial σ ℂ) :
    HasSum (fun α : σ →₀ ℕ ↦ (multiFactorial α : ℂ) * P.coeff α * star (Q.coeff α))
      (apolarInner P Q) := by
  rw [apolarInner_eq_sum_support_left]
  exact hasSum_sum_of_ne_finset_zero fun α hα ↦ by
    rw [notMem_support_iff.mp hα, mul_zero, zero_mul]

/-- Multi-index `tsum` formula `⟨P, Q⟩_a = ∑' α, α! c_α(P) conj(c_α(Q))`. -/
theorem apolarInner_eq_tsum (P Q : MvPolynomial σ ℂ) :
    apolarInner P Q = ∑' α : σ →₀ ℕ, (multiFactorial α : ℂ) * P.coeff α * star (Q.coeff α) :=
  (hasSum_apolarInner P Q).tsum_eq.symm

/-- `MvPolynomial.apolarInner` vanishes when its first argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_left (Q : MvPolynomial σ ℂ) :
    apolarInner 0 Q = 0 := by
  rw [apolarInner_eq_fischerInner, fischerInner_zero_right]

/-- `MvPolynomial.apolarInner` vanishes when its second argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_right (P : MvPolynomial σ ℂ) :
    apolarInner P 0 = 0 := by
  rw [apolarInner_eq_fischerInner, fischerInner_zero_left]

/-- Additivity of `MvPolynomial.apolarInner` in its first argument. -/
theorem apolarInner_add_left (P₁ P₂ Q : MvPolynomial σ ℂ) :
    apolarInner (P₁ + P₂) Q = apolarInner P₁ Q + apolarInner P₂ Q := by
  rw [apolarInner_eq_fischerInner, fischerInner_add_right, ← apolarInner_eq_fischerInner,
    ← apolarInner_eq_fischerInner]

/-- Additivity of `MvPolynomial.apolarInner` in its second argument. -/
theorem apolarInner_add_right (P Q₁ Q₂ : MvPolynomial σ ℂ) :
    apolarInner P (Q₁ + Q₂) = apolarInner P Q₁ + apolarInner P Q₂ := by
  rw [apolarInner_eq_fischerInner, fischerInner_add_left, ← apolarInner_eq_fischerInner,
    ← apolarInner_eq_fischerInner]

/-- Homogeneity of `MvPolynomial.apolarInner` in its first argument:
`⟨c • P, Q⟩_a = c * ⟨P, Q⟩_a`. -/
theorem apolarInner_smul_left (c : ℂ) (P Q : MvPolynomial σ ℂ) :
    apolarInner (c • P) Q = c * apolarInner P Q := by
  rw [apolarInner_eq_fischerInner, fischerInner_smul_right, ← apolarInner_eq_fischerInner]

/-- Conjugate-homogeneity of `MvPolynomial.apolarInner` in its second argument:
`⟨P, c • Q⟩_a = star c * ⟨P, Q⟩_a`. -/
theorem apolarInner_smul_right (c : ℂ) (P Q : MvPolynomial σ ℂ) :
    apolarInner P (c • Q) = star c * apolarInner P Q := by
  rw [apolarInner_eq_fischerInner, fischerInner_smul_left, ← apolarInner_eq_fischerInner]

/-- Hermitian conjugate symmetry: `star ⟨Q, P⟩_a = ⟨P, Q⟩_a`. -/
theorem apolarInner_conj_symm (P Q : MvPolynomial σ ℂ) :
    star (apolarInner Q P) = apolarInner P Q := by
  rw [apolarInner_eq_fischerInner, apolarInner_eq_fischerInner, fischerInner_conj_symm]

variable (σ) in
/-- Bundled sesquilinear map `MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ →ₗ⋆[ℂ] ℂ` for the apolar
inner product, linear in the first slot and conjugate-linear in the second slot. -/
noncomputable def apolarInnerSesq : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ →ₗ⋆[ℂ] ℂ where
  toFun P :=
    { toFun := fun Q ↦ apolarInner P Q
      map_add' := fun Q₁ Q₂ ↦ apolarInner_add_right P Q₁ Q₂
      map_smul' := fun c Q ↦ by
        rw [apolarInner_smul_right, starRingEnd_apply, smul_eq_mul] }
  map_add' P₁ P₂ := LinearMap.ext fun Q ↦ apolarInner_add_left P₁ P₂ Q
  map_smul' c P := LinearMap.ext fun Q ↦ by
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    exact apolarInner_smul_left c P Q

/-- Evaluating `MvPolynomial.apolarInnerSesq` yields `MvPolynomial.apolarInner`. -/
@[simp, grind =] theorem apolarInnerSesq_apply (P Q : MvPolynomial σ ℂ) :
    apolarInnerSesq σ P Q = apolarInner P Q := rfl

/-- Monomial orthogonality and factorial evaluation:
`⟨a z^α, b z^β⟩_a = α! a conj(b)` when `α = β`, and `0` otherwise. -/
@[simp, grind =] theorem apolarInner_monomial [DecidableEq σ] (α β : σ →₀ ℕ) (a b : ℂ) :
    apolarInner (monomial α a) (monomial β b) =
      if α = β then (multiFactorial α : ℂ) * a * star b else 0 := by
  rw [apolarInner_eq_fischerInner, fischerInner_monomial]
  by_cases h : β = α
  · subst h; simp only [↓reduceIte]; ring
  · have h' : α ≠ β := Ne.symm h
    simp [h, h']

/-- Distinct monic monomials `z^α` and `z^β` (`α ≠ β`) are orthogonal under `apolarInner`. -/
theorem apolarInner_monomial_one_of_ne {α β : σ →₀ ℕ} (h : α ≠ β) :
    apolarInner (monomial α 1) (monomial β 1) = 0 := by
  classical rw [apolarInner_monomial, ite_eq_right h]

/-- Self-pairing of a monic monomial `z^α` equals `α!`. -/
@[simp, grind =] theorem apolarInner_monomial_one_self (α : σ →₀ ℕ) :
    apolarInner (monomial α 1) (monomial α 1) = (multiFactorial α : ℂ) := by
  classical simp [apolarInner_monomial]

/-- Sesquilinear uniqueness of `MvPolynomial.apolarInner`: any map linear in the first slot and
conjugate-linear in the second slot satisfying `B(z^α, z^α) = α!` and `B(z^α, z^β) = 0` for
`α ≠ β` agrees with `apolarInner` on all polynomials. -/
theorem eq_apolarInner_of_monomial_one
    (B : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ →ₗ⋆[ℂ] ℂ)
    (hdiag : ∀ α : σ →₀ ℕ, B (monomial α 1) (monomial α 1) = (multiFactorial α : ℂ))
    (hoff : ∀ {α β : σ →₀ ℕ}, α ≠ β → B (monomial α 1) (monomial β 1) = 0)
    (P Q : MvPolynomial σ ℂ) :
    B P Q = apolarInner P Q := by
  classical
  refine MvPolynomial.induction_on' P (fun α a ↦ ?_) (fun P₁ P₂ ih₁ ih₂ ↦ by
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, apolarInner_add_left])
  refine MvPolynomial.induction_on' Q (fun β b ↦ ?_) (fun Q₁ Q₂ ih₁ ih₂ ↦ by
    rw [map_add, ih₁, ih₂, apolarInner_add_right])
  have hm_a : monomial α a = a • monomial α (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  have hm_b : monomial β b = b • monomial β (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm_a, hm_b, B.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
    smul_eq_mul, smul_eq_mul, apolarInner_smul_left, apolarInner_smul_right]
  by_cases h : α = β
  · subst h; rw [hdiag, apolarInner_monomial_one_self]
  · rw [hoff h, apolarInner_monomial_one_of_ne h]

/-- The apolar norm `‖f‖_a = √(Re ⟨f, f⟩_a)` on `MvPolynomial σ ℂ`. -/
noncomputable def apolarNorm (f : MvPolynomial σ ℂ) : ℝ :=
  Real.sqrt (apolarInner f f).re

/-- Definitional expansion of `MvPolynomial.apolarNorm` as `√(Re ⟨f, f⟩_a)`. -/
theorem apolarNorm_def (f : MvPolynomial σ ℂ) :
    apolarNorm f = Real.sqrt (apolarInner f f).re := rfl

/-- Identification of `MvPolynomial.apolarNorm` with `MvPolynomial.fischerNorm`. -/
theorem apolarNorm_eq_fischerNorm (f : MvPolynomial σ ℂ) :
    apolarNorm f = fischerNorm f := by
  have hre : (apolarInner f f).re = fischerNorm f ^ 2 := by
    rw [apolarInner_eq_fischerInner, fischerNorm_sq_eq_re_fischerInner]; rfl
  rw [apolarNorm_def, hre, Real.sqrt_sq (fischerNorm_nonneg f)]

/-- The imaginary part of `apolarInner f f` vanishes. -/
@[simp, grind =] theorem apolarInner_self_im_eq_zero (f : MvPolynomial σ ℂ) :
    (apolarInner f f).im = 0 := by
  rw [apolarInner_eq_fischerInner, fischerInner_self_eq_fischerNorm_sq,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_im]

/-- The real part of `apolarInner f f` is nonnegative. -/
theorem apolarInner_self_re_nonneg (f : MvPolynomial σ ℂ) :
    0 ≤ (apolarInner f f).re := by
  have hre : (apolarInner f f).re = fischerNorm f ^ 2 := by
    rw [apolarInner_eq_fischerInner, fischerNorm_sq_eq_re_fischerInner]; rfl
  rw [hre]; exact sq_nonneg _

/-- Self-pairing identity `⟨f, f⟩_a = (‖f‖_a : ℂ) ^ 2`. -/
theorem apolarInner_self_eq_ofReal_apolarNorm_sq (f : MvPolynomial σ ℂ) :
    apolarInner f f = (apolarNorm f : ℂ) ^ 2 := by
  rw [apolarInner_eq_fischerInner, apolarNorm_eq_fischerNorm,
    fischerInner_self_eq_fischerNorm_sq, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

/-- Squared apolar norm identity `‖f‖_a ^ 2 = Re ⟨f, f⟩_a`. -/
theorem apolarNorm_sq (f : MvPolynomial σ ℂ) :
    apolarNorm f ^ 2 = (apolarInner f f).re := by
  rw [apolarNorm_def, Real.sq_sqrt (apolarInner_self_re_nonneg f)]

/-- Coefficient sum formula `‖f‖_a ^ 2 = ∑_{α ∈ supp(f)} α! ‖c_α(f)‖ ^ 2`. -/
theorem apolarNorm_sq_eq_sum (f : MvPolynomial σ ℂ) :
    apolarNorm f ^ 2 = ∑ α ∈ f.support, (multiFactorial α : ℝ) * ‖f.coeff α‖ ^ 2 := by
  rw [apolarNorm_eq_fischerNorm, fischerNorm_def,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Nonnegativity of the apolar norm: `0 ≤ ‖f‖_a`. -/
theorem apolarNorm_nonneg (f : MvPolynomial σ ℂ) : 0 ≤ apolarNorm f :=
  Real.sqrt_nonneg _

/-- Positive definiteness of the apolar norm: `‖f‖_a = 0 ↔ f = 0`. -/
@[simp, grind =] theorem apolarNorm_eq_zero {f : MvPolynomial σ ℂ} :
    apolarNorm f = 0 ↔ f = 0 := by
  rw [apolarNorm_eq_fischerNorm, fischerNorm_eq_zero_iff]

/-- The apolar norm of `0` is `0`. -/
@[simp, grind =] theorem apolarNorm_zero : apolarNorm (0 : MvPolynomial σ ℂ) = 0 := by
  rw [apolarNorm_eq_fischerNorm, fischerNorm_zero]

/-- The apolar norm of `1` is `1`. -/
@[simp, grind =] theorem apolarNorm_one : apolarNorm (1 : MvPolynomial σ ℂ) = 1 := by
  rw [apolarNorm_def, show (1 : MvPolynomial σ ℂ) = monomial 0 1 from rfl,
    apolarInner_monomial_one_self, multiFactorial_zero, Nat.cast_one, Complex.one_re,
    Real.sqrt_one]

/-- Positive homogeneity of the apolar norm: `‖c • f‖_a = ‖c‖ * ‖f‖_a`. -/
@[simp, grind =] theorem apolarNorm_smul (c : ℂ) (f : MvPolynomial σ ℂ) :
    apolarNorm (c • f) = ‖c‖ * apolarNorm f := by
  rw [apolarNorm_eq_fischerNorm, apolarNorm_eq_fischerNorm, fischerNorm_smul]

/-- Injective variable renaming preserves `MvPolynomial.apolarInner`. -/
theorem apolarInner_rename_of_injective {τ : Type*} {ι : σ → τ} (hι : Function.Injective ι)
    (P Q : MvPolynomial σ ℂ) :
    apolarInner (rename ι P) (rename ι Q) = apolarInner P Q := by
  let R : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ := (rename ι).toLinearMap
  let B : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ →ₗ⋆[ℂ] ℂ :=
    { toFun := fun p ↦ (apolarInnerSesq τ (rename ι p)).comp R
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, apolarInnerSesq_apply]
      map_smul' := fun c p ↦ LinearMap.ext fun q ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.map_smul_of_tower,
          apolarInnerSesq_apply, apolarInner_smul_left, RingHom.id_apply, smul_eq_mul] }
  change B P Q = apolarInner P Q
  refine eq_apolarInner_of_monomial_one B (fun α ↦ ?_) (fun {α β} hne ↦ ?_) P Q
  · simp only [B, R, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, rename_monomial, apolarInnerSesq_apply,
      apolarInner_monomial_one_self]
    rw [multiFactorial_def, multiFactorial_def, Finsupp.prod_mapDomain_index_inj hι]
  · simp only [B, R, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, rename_monomial, apolarInnerSesq_apply]
    exact apolarInner_monomial_one_of_ne ((Finsupp.mapDomain_injective hι).ne hne)

/-- Injective variable renaming is an isometry for `MvPolynomial.apolarNorm`. -/
theorem apolarNorm_rename_of_injective {τ : Type*} {ι : σ → τ} (hι : Function.Injective ι)
    (f : MvPolynomial σ ℂ) :
    apolarNorm (rename ι f) = apolarNorm f := by
  rw [apolarNorm_def, apolarNorm_def, apolarInner_rename_of_injective hι]

end Apolar

/-! ### 2. Bargmann's Lebesgue Integral Representation on `ℝ^{2d}` -/

section Bargmann

private lemma integrable_pow_mul_star_pow_exp_volume (m n : ℕ) :
    Integrable (fun w : ℂ ↦ w ^ m * star w ^ n * (Real.exp (-‖w‖ ^ 2) : ℂ)) volume := by
  have hint := (Complex.integrable_gaussianPlanarMeasure_iff (α := 1) zero_le_one
    (f := fun w : ℂ ↦ conj w ^ n * w ^ m)).mp <|
    (Complex.integrable_norm_pow_gaussianPlanarMeasure zero_lt_one (n + m)).mono'
      (by fun_prop) (ae_of_all _ fun w ↦ by simp [norm_pow, pow_add])
  have heq : (fun w : ℂ ↦ w ^ m * star w ^ n * (Real.exp (-‖w‖ ^ 2) : ℂ)) =
      fun w : ℂ ↦ (Real.pi : ℂ) *
        (((1 / Real.pi) * Real.exp (-1 * ‖w‖ ^ 2)) • (conj w ^ n * w ^ m)) := by
    ext w
    rw [Complex.real_smul, Complex.star_def, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, neg_one_mul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [heq]
  exact hint.const_mul (Real.pi : ℂ)

private lemma integral_pow_mul_star_pow_exp_volume (m n : ℕ) :
    (∫ w : ℂ, w ^ m * star w ^ n * (Real.exp (-‖w‖ ^ 2) : ℂ)) =
      if m = n then (Real.pi : ℂ) * (m.factorial : ℂ) else 0 := by
  have hmom := Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure zero_lt_one n m
  rw [Complex.integral_gaussianPlanarMeasure zero_le_one] at hmom
  have heq : (fun w : ℂ ↦ w ^ m * star w ^ n * (Real.exp (-‖w‖ ^ 2) : ℂ)) =
      fun w : ℂ ↦ (Real.pi : ℂ) *
        (((1 / Real.pi) * Real.exp (-1 * ‖w‖ ^ 2)) • (conj w ^ n * w ^ m)) := by
    ext w
    rw [Complex.real_smul, Complex.star_def, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, neg_one_mul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [heq, integral_const_mul, hmom]
  by_cases h : m = n
  · subst h; simp
  · have h' : n ≠ m := Ne.symm h
    simp [h, h']

private lemma integrable_bargmannPi {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    Integrable
      (fun z : Fin d → ℂ ↦
        eval z P * star (eval z Q) * (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ))
      volume := by
  refine MvPolynomial.induction_on' P (fun α a ↦ ?_) (fun P₁ P₂ h₁ h₂ ↦ ?_)
  · refine MvPolynomial.induction_on' Q (fun β b ↦ ?_) (fun Q₁ Q₂ h₁ h₂ ↦ ?_)
    · have hprod : (fun z : Fin d → ℂ ↦
          eval z (monomial α a) * star (eval z (monomial β b)) *
            (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ)) =
          fun z : Fin d → ℂ ↦ (a * star b) *
            ∏ j : Fin d, ((z j) ^ (α j) * star (z j) ^ (β j) *
              (Real.exp (-‖z j‖ ^ 2) : ℂ)) := by
        ext z
        rw [eval_monomial, eval_monomial, α.prod_fintype _ (fun _ ↦ pow_zero _),
          β.prod_fintype _ (fun _ ↦ pow_zero _), star_mul', star_prod, ← Finset.sum_neg_distrib,
          Real.exp_sum, Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        simp only [star_pow]; ring
      rw [hprod, volume_pi]
      exact (Integrable.fintype_prod (f := fun j (w : ℂ) ↦
        w ^ (α j) * star w ^ (β j) * (Real.exp (-‖w‖ ^ 2) : ℂ))
        fun j ↦ integrable_pow_mul_star_pow_exp_volume (α j) (β j)).const_mul _
    · convert h₁.add h₂ using 1
      ext z; simp only [Pi.add_apply, map_add, star_add]; ring
  · convert h₁.add h₂ using 1
    ext z; simp only [Pi.add_apply, map_add]; ring

private lemma apolarInner_eq_bargmannPi {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    apolarInner P Q =
      (1 / (Real.pi : ℂ) ^ d) *
        ∫ z : Fin d → ℂ,
          eval z P * star (eval z Q) * (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ) := by
  refine MvPolynomial.induction_on' P (fun α a ↦ ?_) (fun P₁ P₂ h₁ h₂ ↦ ?_)
  · refine MvPolynomial.induction_on' Q (fun β b ↦ ?_) (fun Q₁ Q₂ h₁ h₂ ↦ ?_)
    · have hprod : (fun z : Fin d → ℂ ↦
          eval z (monomial α a) * star (eval z (monomial β b)) *
            (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ)) =
          fun z : Fin d → ℂ ↦ (a * star b) *
            ∏ j : Fin d, ((z j) ^ (α j) * star (z j) ^ (β j) *
              (Real.exp (-‖z j‖ ^ 2) : ℂ)) := by
        ext z
        rw [eval_monomial, eval_monomial, α.prod_fintype _ (fun _ ↦ pow_zero _),
          β.prod_fintype _ (fun _ ↦ pow_zero _), star_mul', star_prod, ← Finset.sum_neg_distrib,
          Real.exp_sum, Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        simp only [star_pow]; ring
      rw [hprod, integral_const_mul, volume_pi,
        integral_fintype_prod_eq_prod (f := fun j (w : ℂ) ↦
          w ^ (α j) * star w ^ (β j) * (Real.exp (-‖w‖ ^ 2) : ℂ))]
      simp_rw [integral_pow_mul_star_pow_exp_volume]
      rw [apolarInner_monomial]
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      by_cases hαβ : α = β
      · subst hαβ
        simp only [↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [multiFactorial_def, α.prod_fintype _ (fun _ ↦ Nat.factorial_zero), Nat.cast_prod]
        field_simp [pow_ne_zero d hpi0]
      · simp only [hαβ, ↓reduceIte]
        obtain ⟨j, hj⟩ : ∃ j : Fin d, α j ≠ β j := by
          by_contra! h; exact hαβ (Finsupp.ext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero, mul_zero]
    · have hadd : (fun z : Fin d → ℂ ↦
          eval z (monomial α a) * star (eval z (Q₁ + Q₂)) *
            (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ)) =
          fun z : Fin d → ℂ ↦
            eval z (monomial α a) * star (eval z Q₁) *
              (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ) +
            eval z (monomial α a) * star (eval z Q₂) *
              (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ) := by
        ext z; rw [map_add, star_add]; ring
      rw [apolarInner_add_right, h₁, h₂, hadd,
        integral_add (integrable_bargmannPi _ Q₁) (integrable_bargmannPi _ Q₂), mul_add]
  · have hadd : (fun z : Fin d → ℂ ↦
        eval z (P₁ + P₂) * star (eval z Q) *
          (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ)) =
        fun z : Fin d → ℂ ↦
          eval z P₁ * star (eval z Q) * (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ) +
          eval z P₂ * star (eval z Q) * (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ) := by
      ext z; rw [map_add]; ring
    rw [apolarInner_add_left, h₁, h₂, hadd,
      integral_add (integrable_bargmannPi P₁ Q) (integrable_bargmannPi P₂ Q), mul_add]

private noncomputable def bargmannCoordEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℂ) :=
  ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).trans <|
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm.trans <|
      MeasurableEquiv.piCongrRight fun _ : Fin d ↦ Complex.measurableEquivRealProd.symm

private lemma measurePreserving_bargmannCoordEquiv (d : ℕ) :
    MeasurePreserving (bargmannCoordEquiv d) volume volume := by
  unfold bargmannCoordEquiv
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have h2 : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin d ↦ Complex.measurableEquivRealProd.symm)
      volume volume :=
    volume_preserving_pi fun _ : Fin d ↦ Complex.volume_preserving_equiv_real_prod.symm
  exact (h3.comp h2).comp h1

private lemma bargmannCoordEquiv_apply {d : ℕ}
    (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    bargmannCoordEquiv d xy j = (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ) := by
  apply Complex.ext
  · change xy.1.ofLp j = _; simp
  · change xy.2.ofLp j = _; simp

private lemma sum_norm_sq_bargmannCoordEquiv {d : ℕ}
    (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    -∑ j : Fin d, ‖bargmannCoordEquiv d xy j‖ ^ 2 = -‖xy.1‖ ^ 2 - ‖xy.2‖ ^ 2 := by
  have hj : ∀ j : Fin d, ‖bargmannCoordEquiv d xy j‖ ^ 2 = ‖xy.1 j‖ ^ 2 + ‖xy.2 j‖ ^ 2 := by
    intro j
    rw [bargmannCoordEquiv_apply, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  simp_rw [hj, Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq]
  ring

/-- Lebesgue integrability of the Bargmann Gaussian integrand
`(x, y) ↦ P(x + i y) * conj(Q(x + i y)) * exp(-‖x‖² - ‖y‖²)` on `ℝ^d × ℝ^d`. -/
theorem integrable_bargmannIntegrand {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    Integrable
      (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) P *
          star (eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) Q) *
          (Real.exp (-‖xy.1‖ ^ 2 - ‖xy.2‖ ^ 2) : ℂ))
      volume := by
  let F : (Fin d → ℂ) → ℂ := fun z ↦
    eval z P * star (eval z Q) * (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ)
  have hcomp : (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) P *
        star (eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) Q) *
        (Real.exp (-‖xy.1‖ ^ 2 - ‖xy.2‖ ^ 2) : ℂ)) = F ∘ bargmannCoordEquiv d := by
    ext xy
    simp only [F, Function.comp_apply, ← sum_norm_sq_bargmannCoordEquiv]
    have hfun : (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) = bargmannCoordEquiv d xy :=
      funext fun j ↦ (bargmannCoordEquiv_apply xy j).symm
    rw [hfun]
  rw [hcomp]
  exact ((measurePreserving_bargmannCoordEquiv d).integrable_comp_emb
    (bargmannCoordEquiv d).measurableEmbedding).mpr (integrable_bargmannPi P Q)

/-- Product-space Lebesgue integral representation of `MvPolynomial.apolarInner` on `ℝ^d × ℝ^d`. -/
theorem apolarInner_eq_bargmann_prod_integral {d : ℕ} (P Q : MvPolynomial (Fin d) ℂ) :
    apolarInner P Q =
      (1 / (Real.pi : ℂ) ^ d) *
        ∫ xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) P *
            star (eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) Q) *
            (Real.exp (-‖xy.1‖ ^ 2 - ‖xy.2‖ ^ 2) : ℂ) := by
  let F : (Fin d → ℂ) → ℂ := fun z ↦
    eval z P * star (eval z Q) * (Real.exp (-∑ j : Fin d, ‖z j‖ ^ 2) : ℂ)
  rw [apolarInner_eq_bargmannPi P Q,
    ← (measurePreserving_bargmannCoordEquiv d).integral_comp' F]
  congr 2; ext xy
  simp only [F, ← sum_norm_sq_bargmannCoordEquiv]
  have hfun : (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) = bargmannCoordEquiv d xy :=
    funext fun j ↦ (bargmannCoordEquiv_apply xy j).symm
  rw [hfun]

/-- Bargmann's iterated Lebesgue integral representation of `MvPolynomial.apolarInner` on
`ℝ^d × ℝ^d`. -/
theorem apolarInner_eq_bargmann_iteratedIntegral {d : ℕ}
    (P Q : MvPolynomial (Fin d) ℂ) :
    apolarInner P Q =
      (1 / (Real.pi : ℂ) ^ d) *
        ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d),
          eval (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) P *
            star (eval (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) Q) *
            (Real.exp (-‖x‖ ^ 2 - ‖y‖ ^ 2) : ℂ) := by
  have hint : Integrable
      (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) P *
          star (eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) Q) *
          (Real.exp (-‖xy.1‖ ^ 2 - ‖xy.2‖ ^ 2) : ℂ))
      (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]; exact integrable_bargmannIntegrand P Q
  rw [apolarInner_eq_bargmann_prod_integral P Q, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ hint]

/-- Bargmann's iterated Lebesgue integral formula for the squared apolar norm `‖P‖_a ^ 2`. -/
theorem apolarNorm_sq_eq_bargmann_iteratedIntegral {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) :
    apolarNorm P ^ 2 =
      (1 / Real.pi ^ d) *
        ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d),
          ‖eval (fun j ↦ (x j : ℂ) + Complex.I * (y j : ℂ)) P‖ ^ 2 *
            Real.exp (-‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← apolarInner_self_eq_ofReal_apolarNorm_sq,
    apolarInner_eq_bargmann_iteratedIntegral P P, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_pow, ← integral_complex_ofReal]
  congr 2; ext x
  rw [← integral_complex_ofReal]
  congr 2; ext y
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, ← Complex.mul_conj']

end Bargmann

end MvPoly

namespace Poly

open Polynomial

/-! ### 3. Univariate Apolar Inner Product, Norm, Bargmann Integral, and Coordinate Embedding -/

section Univariate

/-- Univariate apolar inner product `⟨P, Q⟩_a = ((Q*(d/dz)) P)(0)` on `Polynomial ℂ`, linear in `P`
and conjugate-linear in `Q`. -/
noncomputable def apolarInner (P Q : Polynomial ℂ) : ℂ :=
  ((Polynomial.aeval (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))
    (Q.map (starRingEnd ℂ))) P).eval 0

/-- Definitional expansion of `Poly.apolarInner` via `Polynomial.derivative` and evaluation
at `0`. -/
theorem apolarInner_def (P Q : Polynomial ℂ) :
    apolarInner P Q =
      ((Polynomial.aeval (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))
        (Q.map (starRingEnd ℂ))) P).eval 0 := rfl

private lemma uniqueAlgEquiv_pderiv_zero_symm (R : Polynomial ℂ) :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))
      (MvPolynomial.pderiv (0 : Fin 1) ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm R)) =
      Polynomial.derivative R := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  induction R using Polynomial.induction_on with
  | C a =>
    change e (MvPolynomial.pderiv 0 (e.symm (Polynomial.C a))) = Polynomial.derivative _
    have hsymm : e.symm (Polynomial.C a) = MvPolynomial.C a := e.symm.commutes a
    rw [hsymm, MvPolynomial.pderiv_C, map_zero, Polynomial.derivative_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, Polynomial.derivative_add, hp, hq]
  | monomial n a _ =>
    have hX : e.symm Polynomial.X = MvPolynomial.X (0 : Fin 1) := by
      simp [e, MvPolynomial.uniqueAlgEquiv]
    have hC : e.symm (Polynomial.C a) = MvPolynomial.C a := e.symm.commutes a
    have hmon : e.symm (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        MvPolynomial.C a * MvPolynomial.X (0 : Fin 1) ^ (n + 1) := by
      rw [map_mul, map_pow, hC, hX]
    rw [hmon, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
    simp [smul_eq_mul, MvPolynomial.uniqueAlgEquiv]

private lemma uniqueAlgEquiv_symm_map_star (Q : Polynomial ℂ) :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (Q.map (starRingEnd ℂ)) =
      MvPolynomial.map (starRingEnd ℂ) ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm Q) := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    have h1 : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp only [map_mul, map_pow]
    rw [show (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm Polynomial.X = MvPolynomial.X 0 by
        simp [MvPolynomial.uniqueAlgEquiv],
      MvPolynomial.map_X,
      show (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (Polynomial.C ((starRingEnd ℂ) a)) =
        MvPolynomial.C ((starRingEnd ℂ) a) from e.symm.commutes _,
      show (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (Polynomial.C a) = MvPolynomial.C a from
        e.symm.commutes _,
      MvPolynomial.map_C]

/-- Identification of `Poly.apolarInner` with `MvPoly.apolarInner` on `Fin 1` via
`MvPolynomial.uniqueAlgEquiv`. -/
theorem apolarInner_eq_mvPolynomial (P Q : Polynomial ℂ) :
    apolarInner P Q =
      MvPoly.apolarInner ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P)
        ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm Q) := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let Φ : Module.End ℂ (MvPolynomial (Fin 1) ℂ) →ₐ[ℂ] Module.End ℂ (Polynomial ℂ) :=
    AlgHom.ofLinearMap
      { toFun := fun T ↦ e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
        map_add' := fun T₁ T₂ ↦ LinearMap.ext fun R ↦ by simp
        map_smul' := fun c T ↦ LinearMap.ext fun R ↦ by simp }
      (LinearMap.ext fun R ↦ by simp)
      (fun T₁ T₂ ↦ LinearMap.ext fun R ↦ by simp)
  have hAlg : Polynomial.aeval (Polynomial.derivative : Module.End ℂ (Polynomial ℂ)) =
      (Φ.comp MvPolynomial.diffOp).comp e.symm.toAlgHom := by
    refine Polynomial.algHom_ext ?_
    rw [Polynomial.aeval_X]
    refine LinearMap.ext fun R ↦ ?_
    simp only [AlgHom.comp_apply]
    change Polynomial.derivative R = (Φ (MvPolynomial.diffOp (e.symm Polynomial.X))) R
    have hX : e.symm Polynomial.X = MvPolynomial.X (0 : Fin 1) := by
      simp [e, MvPolynomial.uniqueAlgEquiv]
    rw [hX, MvPolynomial.diffOp_X]
    exact (uniqueAlgEquiv_pderiv_zero_symm R).symm
  rw [apolarInner_def, hAlg]
  simp only [AlgHom.comp_apply, Φ, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  change Polynomial.eval 0
      (e ((MvPolynomial.diffOp ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
        (Q.map (starRingEnd ℂ)))) (e.symm P))) = _
  rw [uniqueAlgEquiv_symm_map_star, ← Polynomial.coeff_zero_eq_eval_zero,
    MvPolynomial.coeff_uniqueAlgEquiv]
  change ((MvPolynomial.diffOp (MvPolynomial.map (starRingEnd ℂ) (e.symm Q))) (e.symm P)).coeff
      (Finsupp.single default 0) = _
  rw [Finsupp.single_zero, ← MvPolynomial.constantCoeff_eq,
    ← MvPoly.apolarInner_eq_constantCoeff_diffOp]

/-- Finite sum formula `⟨P, Q⟩_a = ∑_{k=0}^N k! c_k(P) conj(c_k(Q))` for any bound
`P.natDegree ≤ N`. -/
theorem apolarInner_eq_sum_range_of_natDegree_le (P Q : Polynomial ℂ) {N : ℕ}
    (hN : P.natDegree ≤ N) :
    apolarInner P Q =
      ∑ k ∈ Finset.range (N + 1), (k.factorial : ℂ) * P.coeff k * star (Q.coeff k) := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  rw [apolarInner_eq_mvPolynomial, MvPoly.apolarInner_eq_sum_support_left]
  let emb : ℕ ↪ (Fin 1 →₀ ℕ) :=
    ⟨fun k ↦ Finsupp.single 0 k, Finsupp.single_injective 0⟩
  have hsub : (e.symm P).support ⊆ (Finset.range (N + 1)).map emb := by
    intro α hα
    have hne : P.coeff (α 0) ≠ 0 := by
      have h1 := MvPolynomial.mem_support_iff.mp hα
      rwa [MvPolynomial.coeff_uniqueAlgEquiv_symm] at h1
    refine Finset.mem_map.mpr ⟨α 0, Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero hne).trans hN)), ?_⟩
    simpa [emb] using (Finsupp.unique_single α).symm
  rw [Finset.sum_subset hsub (fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, zero_mul]), Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [emb, Function.Embedding.coeFn_mk, MvPolynomial.multiFactorial_single,
    MvPolynomial.coeff_uniqueAlgEquiv_symm, Unique.eq_default (0 : Fin 1), Finsupp.single_eq_same]

/-- Finite sum formula `⟨P, Q⟩_a = ∑_{k=0}^{deg P} k! c_k(P) conj(c_k(Q))`. -/
theorem apolarInner_eq_sum_range (P Q : Polynomial ℂ) :
    apolarInner P Q =
      ∑ k ∈ Finset.range (P.natDegree + 1), (k.factorial : ℂ) * P.coeff k * star (Q.coeff k) :=
  apolarInner_eq_sum_range_of_natDegree_le P Q le_rfl

/-- Unconditional `HasSum` expansion `∑_{k=0}^∞ k! c_k(P) conj(c_k(Q))` for `apolarInner P Q`. -/
theorem hasSum_apolarInner (P Q : Polynomial ℂ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℂ) * P.coeff k * star (Q.coeff k)) (apolarInner P Q) := by
  rw [apolarInner_eq_sum_range P Q]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hlt : P.natDegree < k := by
    rw [Finset.mem_range, not_lt] at hk; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, zero_mul]

/-- Series representation `⟨P, Q⟩_a = ∑' k : ℕ, k! c_k(P) conj(c_k(Q))`. -/
theorem apolarInner_eq_tsum (P Q : Polynomial ℂ) :
    apolarInner P Q = ∑' k : ℕ, (k.factorial : ℂ) * P.coeff k * star (Q.coeff k) :=
  (hasSum_apolarInner P Q).tsum_eq.symm

/-- `Poly.apolarInner` vanishes when its first argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_left (Q : Polynomial ℂ) :
    apolarInner 0 Q = 0 := by
  rw [apolarInner_eq_mvPolynomial, map_zero, MvPoly.apolarInner_zero_left]

/-- `Poly.apolarInner` vanishes when its second argument is `0`. -/
@[simp, grind =] theorem apolarInner_zero_right (P : Polynomial ℂ) :
    apolarInner P 0 = 0 := by
  rw [apolarInner_eq_mvPolynomial, map_zero, MvPoly.apolarInner_zero_right]

/-- Additivity of `Poly.apolarInner` in its first argument. -/
theorem apolarInner_add_left (P₁ P₂ Q : Polynomial ℂ) :
    apolarInner (P₁ + P₂) Q = apolarInner P₁ Q + apolarInner P₂ Q := by
  rw [apolarInner_eq_mvPolynomial, map_add, MvPoly.apolarInner_add_left,
    ← apolarInner_eq_mvPolynomial, ← apolarInner_eq_mvPolynomial]

/-- Additivity of `Poly.apolarInner` in its second argument. -/
theorem apolarInner_add_right (P Q₁ Q₂ : Polynomial ℂ) :
    apolarInner P (Q₁ + Q₂) = apolarInner P Q₁ + apolarInner P Q₂ := by
  rw [apolarInner_eq_mvPolynomial, map_add, MvPoly.apolarInner_add_right,
    ← apolarInner_eq_mvPolynomial, ← apolarInner_eq_mvPolynomial]

/-- Homogeneity of `Poly.apolarInner` in its first argument. -/
theorem apolarInner_smul_left (c : ℂ) (P Q : Polynomial ℂ) :
    apolarInner (c • P) Q = c * apolarInner P Q := by
  rw [apolarInner_eq_mvPolynomial, map_smul, MvPoly.apolarInner_smul_left,
    ← apolarInner_eq_mvPolynomial]

/-- Conjugate-homogeneity of `Poly.apolarInner` in its second argument. -/
theorem apolarInner_smul_right (c : ℂ) (P Q : Polynomial ℂ) :
    apolarInner P (c • Q) = star c * apolarInner P Q := by
  rw [apolarInner_eq_mvPolynomial, map_smul, MvPoly.apolarInner_smul_right,
    ← apolarInner_eq_mvPolynomial]

/-- Hermitian conjugate symmetry of `Poly.apolarInner`: `star (apolarInner Q P) =
apolarInner P Q`. -/
theorem apolarInner_conj_symm (P Q : Polynomial ℂ) :
    star (apolarInner Q P) = apolarInner P Q := by
  rw [apolarInner_eq_mvPolynomial, apolarInner_eq_mvPolynomial, MvPoly.apolarInner_conj_symm]

/-- Univariate apolar norm `‖f‖_a = √(Re ⟨f, f⟩_a)` on `Polynomial ℂ`. -/
noncomputable def apolarNorm (f : Polynomial ℂ) : ℝ :=
  Real.sqrt (apolarInner f f).re

/-- Definitional expansion of `Poly.apolarNorm` as `√(Re (apolarInner f f))`. -/
theorem apolarNorm_def (f : Polynomial ℂ) :
    apolarNorm f = Real.sqrt (apolarInner f f).re := rfl

/-- Identification of `Poly.apolarNorm` with `MvPoly.apolarNorm` on `Fin 1` via
`MvPolynomial.uniqueAlgEquiv`. -/
theorem apolarNorm_eq_mvPolynomial (f : Polynomial ℂ) :
    apolarNorm f = MvPoly.apolarNorm ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm f) := by
  rw [apolarNorm_def, MvPoly.apolarNorm_def, apolarInner_eq_mvPolynomial]

/-- Nonnegativity of `Poly.apolarNorm`: `0 ≤ apolarNorm f`. -/
theorem apolarNorm_nonneg (f : Polynomial ℂ) : 0 ≤ apolarNorm f := Real.sqrt_nonneg _

/-- Squared univariate apolar norm identity `apolarNorm f ^ 2 = (apolarInner f f).re`. -/
theorem apolarNorm_sq (f : Polynomial ℂ) : apolarNorm f ^ 2 = (apolarInner f f).re := by
  rw [apolarNorm_eq_mvPolynomial, MvPoly.apolarNorm_sq, apolarInner_eq_mvPolynomial]

/-- Self-pairing identity `apolarInner f f = (apolarNorm f : ℂ) ^ 2`. -/
theorem apolarInner_self_eq_ofReal_apolarNorm_sq (f : Polynomial ℂ) :
    apolarInner f f = (apolarNorm f : ℂ) ^ 2 := by
  rw [apolarInner_eq_mvPolynomial, apolarNorm_eq_mvPolynomial,
    MvPoly.apolarInner_self_eq_ofReal_apolarNorm_sq]

/-- Squared univariate apolar norm sum formula `apolarNorm f ^ 2 = ∑_{k=0}^N k! ‖c_k(f)‖ ^ 2` for
any `f.natDegree ≤ N`. -/
theorem apolarNorm_sq_eq_sum_range_of_natDegree_le (f : Polynomial ℂ) {N : ℕ}
    (hN : f.natDegree ≤ N) :
    apolarNorm f ^ 2 = ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ) * ‖f.coeff k‖ ^ 2 := by
  rw [apolarNorm_sq, apolarInner_eq_sum_range_of_natDegree_le f f hN, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Coefficient range sum formula `apolarNorm f ^ 2 = ∑_{k=0}^{deg f} k! ‖c_k(f)‖ ^ 2`. -/
theorem apolarNorm_sq_eq_sum_range (f : Polynomial ℂ) :
    apolarNorm f ^ 2 =
      ∑ k ∈ Finset.range (f.natDegree + 1), (k.factorial : ℝ) * ‖f.coeff k‖ ^ 2 :=
  apolarNorm_sq_eq_sum_range_of_natDegree_le f le_rfl

/-- The univariate apolar norm of `0` is `0`. -/
@[simp, grind =] theorem apolarNorm_zero : apolarNorm (0 : Polynomial ℂ) = 0 := by
  rw [apolarNorm_eq_mvPolynomial, map_zero, MvPoly.apolarNorm_zero]

/-- The univariate apolar norm of `1` is `1`. -/
@[simp, grind =] theorem apolarNorm_one : apolarNorm (1 : Polynomial ℂ) = 1 := by
  rw [apolarNorm_eq_mvPolynomial, map_one, MvPoly.apolarNorm_one]

/-- Positive definiteness of `Poly.apolarNorm`: `apolarNorm f = 0 ↔ f = 0`. -/
@[simp, grind =] theorem apolarNorm_eq_zero {f : Polynomial ℂ} :
    apolarNorm f = 0 ↔ f = 0 := by
  rw [apolarNorm_eq_mvPolynomial, MvPoly.apolarNorm_eq_zero,
    map_eq_zero_iff _ (AlgEquiv.injective _)]

/-- Positive homogeneity of `Poly.apolarNorm`: `apolarNorm (c • f) = ‖c‖ * apolarNorm f`. -/
@[simp, grind =] theorem apolarNorm_smul (c : ℂ) (f : Polynomial ℂ) :
    apolarNorm (c • f) = ‖c‖ * apolarNorm f := by
  rw [apolarNorm_eq_mvPolynomial, map_smul, MvPoly.apolarNorm_smul,
    ← apolarNorm_eq_mvPolynomial]

/-! #### Univariate Bargmann Integral Specializations -/

private noncomputable def euclFin1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclFin1EquivReal :
    MeasurePreserving euclFin1EquivReal volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma eval_uniqueAlgEquiv_symm_fin1 (P : Polynomial ℂ) (w : ℂ) :
    MvPolynomial.eval (fun _ : Fin 1 ↦ w)
      ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P) = P.eval w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]
  | monomial n a =>
    have h1 : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1, map_mul, map_pow]
    have hC : (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (Polynomial.C a) =
        MvPolynomial.C a := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm.commutes a
    have hX : (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm Polynomial.X =
        MvPolynomial.X (0 : Fin 1) := by simp [MvPolynomial.uniqueAlgEquiv]
    rw [hC, hX, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma norm_sq_euclFin1EquivReal_symm (r : ℝ) :
    ‖euclFin1EquivReal.symm r‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [euclFin1EquivReal, sq]

/-- Planar Lebesgue integrability of `z ↦ P(z) * conj(Q(z)) * exp(-‖z‖²)` on `ℂ`. -/
theorem integrable_bargmannIntegrand_complex (P Q : Polynomial ℂ) :
    Integrable (fun z : ℂ ↦ P.eval z * star (Q.eval z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) volume := by
  let P' := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P
  let Q' := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm Q
  let eC : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    Complex.measurableEquivRealProd.trans
      (euclFin1EquivReal.symm.prodCongr euclFin1EquivReal.symm)
  have heC : MeasurePreserving eC volume volume :=
    (measurePreserving_euclFin1EquivReal.symm.prod
      measurePreserving_euclFin1EquivReal.symm).comp Complex.volume_preserving_equiv_real_prod
  let G : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℂ := fun xy ↦
    MvPolynomial.eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) P' *
      star (MvPolynomial.eval (fun j ↦ (xy.1 j : ℂ) + Complex.I * (xy.2 j : ℂ)) Q') *
      (Real.exp (-‖xy.1‖ ^ 2 - ‖xy.2‖ ^ 2) : ℂ)
  have hcomp : (fun z : ℂ ↦ P.eval z * star (Q.eval z) * (Real.exp (-‖z‖ ^ 2) : ℂ)) =
      G ∘ eC := by
    ext z
    have hz : (fun j : Fin 1 ↦ ((eC z).1 j : ℂ) + Complex.I * ((eC z).2 j : ℂ)) =
        fun _ : Fin 1 ↦ z := by
      ext j
      have hre : (eC z).1 j = z.re := rfl
      have him : (eC z).2 j = z.im := rfl
      rw [hre, him, mul_comm Complex.I, Complex.re_add_im]
    have hnorm : -‖(eC z).1‖ ^ 2 - ‖(eC z).2‖ ^ 2 = -‖z‖ ^ 2 := by
      change -‖euclFin1EquivReal.symm z.re‖ ^ 2 - ‖euclFin1EquivReal.symm z.im‖ ^ 2 = -‖z‖ ^ 2
      rw [norm_sq_euclFin1EquivReal_symm, norm_sq_euclFin1EquivReal_symm, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    simp only [G, Function.comp_apply, hz, hnorm, P', Q', eval_uniqueAlgEquiv_symm_fin1]
  rw [hcomp]
  exact (heC.integrable_comp_emb eC.measurableEmbedding).mpr
    (MvPoly.integrable_bargmannIntegrand P' Q')

/-- Iterated real Bargmann Gaussian integral representation of `Poly.apolarInner` on
`ℝ × ℝ`. -/
theorem apolarInner_eq_bargmann_iteratedIntegral (P Q : Polynomial ℂ) :
    apolarInner P Q =
      (1 / (Real.pi : ℂ)) *
        ∫ x : ℝ, ∫ y : ℝ,
          P.eval ((x : ℂ) + Complex.I * (y : ℂ)) *
            star (Q.eval ((x : ℂ) + Complex.I * (y : ℂ))) *
            (Real.exp (-x ^ 2 - y ^ 2) : ℂ) := by
  let P' := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P
  let Q' := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm Q
  rw [apolarInner_eq_mvPolynomial, MvPoly.apolarInner_eq_bargmann_iteratedIntegral P' Q',
    pow_one]
  congr 1
  rw [← measurePreserving_euclFin1EquivReal.symm.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← measurePreserving_euclFin1EquivReal.symm.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hxy : (fun j : Fin 1 ↦
      ((euclFin1EquivReal.symm x) j : ℂ) + Complex.I * ((euclFin1EquivReal.symm y) j : ℂ)) =
      fun _ : Fin 1 ↦ (x : ℂ) + Complex.I * (y : ℂ) := by
    ext j; rfl
  rw [hxy, norm_sq_euclFin1EquivReal_symm, norm_sq_euclFin1EquivReal_symm,
    eval_uniqueAlgEquiv_symm_fin1, eval_uniqueAlgEquiv_symm_fin1]

/-- Planar Bargmann Gaussian integral representation of `Poly.apolarInner` on `ℂ`. -/
theorem apolarInner_eq_bargmann_complex_integral (P Q : Polynomial ℂ) :
    apolarInner P Q =
      (1 / (Real.pi : ℂ)) *
        ∫ z : ℂ, P.eval z * star (Q.eval z) * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
  let H : ℂ → ℂ := fun z ↦ P.eval z * star (Q.eval z) * (Real.exp (-‖z‖ ^ 2) : ℂ)
  have hint_prod : Integrable (fun xy : ℝ × ℝ ↦ H (Complex.measurableEquivRealProd.symm xy))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
      (integrable_bargmannIntegrand_complex P Q)
  rw [apolarInner_eq_bargmann_iteratedIntegral P Q]
  congr 1
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp' H,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod (fun xy : ℝ × ℝ ↦ H (Complex.measurableEquivRealProd.symm xy))
      hint_prod]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only
  have hz : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + Complex.I * (y : ℂ) := by
    apply Complex.ext <;> simp
  have hnorm : -‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 = -x ^ 2 - y ^ 2 := by
    rw [hz, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]; ring
  simp only [H, ← hnorm, ← hz]

/-- Planar Bargmann Gaussian integral formula for the squared univariate apolar norm
`apolarNorm P ^ 2` on `ℂ`. -/
theorem apolarNorm_sq_eq_bargmann_complex_integral (P : Polynomial ℂ) :
    apolarNorm P ^ 2 =
      (1 / Real.pi) * ∫ z : ℂ, ‖P.eval z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← apolarInner_self_eq_ofReal_apolarNorm_sq,
    apolarInner_eq_bargmann_complex_integral P P, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, ← integral_complex_ofReal]
  congr 2; ext z
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, ← Complex.mul_conj']

/-! #### Isometric Coordinate Embedding into `MvPolynomial σ ℂ` -/

private lemma aeval_X_eq_rename_uniqueAlgEquiv_symm {σ : Type*} (i : σ) (P : Polynomial ℂ) :
    Polynomial.aeval (MvPolynomial.X i) P =
      MvPolynomial.rename (fun _ : Fin 1 ↦ i)
        ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm P) := by
  let A : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    (MvPolynomial.rename (fun _ : Fin 1 ↦ i)).comp
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm.toAlgHom
  have hA : Polynomial.aeval (MvPolynomial.X i) = A := by
    refine Polynomial.algHom_ext ?_
    simp [A, MvPolynomial.uniqueAlgEquiv]
  exact AlgHom.congr_fun hA P

/-- Coordinate embedding `P ↦ P(X_i)` preserves the apolar inner product for every variable
`i : σ`. -/
theorem apolarInner_aeval_X {σ : Type*} (i : σ) (P Q : Polynomial ℂ) :
    MvPoly.apolarInner (Polynomial.aeval (MvPolynomial.X i) P)
      (Polynomial.aeval (MvPolynomial.X i) Q) = apolarInner P Q := by
  rw [aeval_X_eq_rename_uniqueAlgEquiv_symm i P, aeval_X_eq_rename_uniqueAlgEquiv_symm i Q,
    MvPoly.apolarInner_rename_of_injective (Function.injective_of_subsingleton _),
    ← apolarInner_eq_mvPolynomial]

/-- Coordinate embedding `P ↦ P(X_i)` is an isometry for the apolar norm for every variable
`i : σ`. -/
theorem apolarNorm_aeval_X {σ : Type*} (i : σ) (P : Polynomial ℂ) :
    MvPoly.apolarNorm (Polynomial.aeval (MvPolynomial.X i) P) = apolarNorm P := by
  rw [MvPoly.apolarNorm_def, apolarNorm_def, apolarInner_aeval_X]

end Univariate

end Poly

end Papers.arxiv_2607_07482

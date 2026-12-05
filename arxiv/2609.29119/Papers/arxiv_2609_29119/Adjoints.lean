module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2609_29119.PackedDFT

/-!
# Real Adjoints of Packed CQT Analysis and Synthesis, Reconstruction SNR, and Backpropagation

This module formalizes the real inner product on complex vectors, the real adjoints of sample
packing, real-linear router operators of the form `R z = A z + B z̄`, and the exact factored real
adjoints `T_λ^†` and `S_λ^†` of the constant-Q transform (CQT) analysis and synthesis operators
from Section 3.2 of Franchino, Moliner, and Välimäki (arXiv:2609.29119v1), together with the
reconstruction signal-to-noise ratio (SNR) and differentiable round-trip backpropagation gradient
from Section 5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.complexRealInner`, `Papers.arxiv_2609_29119.realVecInner`,
  `Papers.arxiv_2609_29119.bandFamilyRealInner`: the real inner product
  `⟨u, v⟩_ℝ = Re(uᴴ v)` on complex vectors, standard Euclidean inner product on real vectors, and
  direct-sum real inner product on multi-band CQT coefficient families.
* `Papers.arxiv_2609_29119.complexRealInner_packSignal`,
  `Papers.arxiv_2609_29119.packSignal_realAdjoint`,
  `Papers.arxiv_2609_29119.unpackSignal_realAdjoint`: preservation of the real inner product by
  sample packing `P` and the adjoint identity `P^† = P⁻¹`.
* `Papers.arxiv_2609_29119.conjLinearOp`, `Papers.arxiv_2609_29119.conjLinearAdjoint`,
  `Papers.arxiv_2609_29119.complexRealInner_conjLinearOp`: the real-linear operator
  `R z = A z + B z̄`, its real adjoint `R^† y = Aᴴ y + Bᵀ ȳ`, and the fundamental adjoint identity
  `⟨R z, y⟩_ℝ = ⟨z, R^† y⟩_ℝ`.
* `Papers.arxiv_2609_29119.bandRouter_not_complexLinear_example`,
  `Papers.arxiv_2609_29119.bandRouterAdjoint`, `Papers.arxiv_2609_29119.dualRouterAdjoint`,
  `Papers.arxiv_2609_29119.bandRouterAdjoint_eq_retangleBin`,
  `Papers.arxiv_2609_29119.dualRouterAdjointFormula`,
  `Papers.arxiv_2609_29119.dualRouterAdjoint_eq_untangleBin`: non-complex-linearity of `R_λ`,
  explicit matrix representations and real adjoints of `R_λ` and `R̃_λ`, and the structural
  identities showing `R_λ^†` retangles with `g_{λ, k}` (doubled at DC/Nyquist) while `R̃_λ^†`
  untangles with `h_{λ, k}` (halved at DC/Nyquist).
* `Papers.arxiv_2609_29119.bandAnalysisAdjoint`,
  `Papers.arxiv_2609_29119.bandAnalysis_realAdjoint`,
  `Papers.arxiv_2609_29119.bandSynthesisAdjoint`,
  `Papers.arxiv_2609_29119.bandPackedSynthesis_realAdjoint`: the factored analysis adjoint
  `T_λ^† = (L / M_λ) P⁻¹ F_L⁻¹ R_λ^† F_{M_λ}` and synthesis adjoint
  `S_λ^† = (M_λ / L) F_{M_λ}⁻¹ R̃_λ^† F_L P`, and proofs that they are the exact real adjoints of
  `T_λ` and `S_λ`.
* `Papers.arxiv_2609_29119.reconstructionSNR`,
  `Papers.arxiv_2609_29119.reconstructionSNR_eq_logb`,
  `Papers.arxiv_2609_29119.roundTripSquaredLoss`,
  `Papers.arxiv_2609_29119.roundTripBackpropGrad`,
  `Papers.arxiv_2609_29119.roundTripBackpropGradCLM`,
  `Papers.arxiv_2609_29119.roundTripSquaredLoss_expansion`,
  `Papers.arxiv_2609_29119.hasFDerivAt_roundTripSquaredLoss`: reconstruction SNR in decibels,
  differentiable round-trip squared-error loss, backpropagation gradient via `T^† ∘ S^†`, its
  exact quadratic Taylor expansion, and its Mathlib Fréchet derivative.

## Source correspondence

* `\label{sec:factored-cqt}` (Section 3, line 313) ↔ `bandRouter_not_complexLinear_example`.
* `\label{sec:adjoints}` (Section 3.2, lines 421–427) ↔ `complexRealInner`,
  `complexRealInner_eq_re_dotProduct`, `complexRealInner_packSignal`, `packSignal_realAdjoint`,
  `conjLinearOp`, `conjLinearAdjoint`, `complexRealInner_conjLinearOp`,
  `complexRealInner_dftMatrix_mulVec`, `complexRealInner_invDftMatrix_mulVec`.
* `\label{eq:analysis-adjoint}` (Section 3.2, Equation 13, lines 428–432) ↔
  `bandRouterMatrixA`, `bandRouterMatrixB`, `bandRouterAdjoint`, `complexRealInner_bandRouter`,
  `bandAnalysisAdjoint`, `bandAnalysis_realAdjoint`, `cqtAnalysisAdjoint`,
  `cqtAnalysis_realAdjoint`.
* `\label{eq:synthesis-adjoint}` (Section 3.2, Equation 14, lines 433–439) ↔
  `dualRouterMatrixA`, `dualRouterMatrixB`, `dualRouterAdjoint`, `complexRealInner_dualRouter`,
  `dualRouterAdjointFormula`, `dualRouterAdjoint_eq_untangleBin`, `bandSynthesisAdjoint`,
  `bandPackedSynthesis_realAdjoint`, `packedSynthesisAdjoint`, `packedSynthesis_realAdjoint`,
  `bandAdjointHalfSpectrumContrib`, `bandRouterAdjoint_eq_retangleBin`.
* `\label{sec:measurements}`, `\label{tab:snr-mem}` (Section 5.1, line 550 & Section 5.2, lines
  582–587) ↔ `signalSqNorm`, `reconstructionSNR`, `reconstructionSNR_eq_logb`,
  `roundTripSquaredLoss`, `roundTripBackpropGrad`, `roundTripBackpropGradCLM`,
  `roundTripSquaredLoss_expansion`, `hasFDerivAt_roundTripSquaredLoss`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Real Inner Products on Complex Arrays, Real Vectors, and Band Coefficient Families -/

/-- The real inner product `⟨u, v⟩_ℝ = Re(uᴴ v) = ∑_j Re(conj(u_j) v_j)` on complex vectors
`u, v : ι → ℂ`. -/
def complexRealInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℝ :=
  ∑ j : ι, (star (u j) * v j).re

/-- The standard Euclidean inner product `⟨x, y⟩ = ∑_j x_j y_j` on real vectors `x, y : ι → ℝ`. -/
def realVecInner {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ j : ι, x j * y j

/-- The direct-sum real inner product `∑_λ ⟨c_λ, d_λ⟩_ℝ` on multi-band complex CQT coefficient
families `c, d : (l : Λ) → Fin (fb.bandLen l) → ℂ`. -/
def bandFamilyRealInner {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (c d : (l : Λ) → Fin (fb.bandLen l) → ℂ) : ℝ :=
  ∑ l : Λ, complexRealInner (c l) (d l)

theorem complexRealInner_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    complexRealInner u v = ∑ j : ι, (star (u j) * v j).re := by
  rfl

theorem realVecInner_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    realVecInner x y = ∑ j : ι, x j * y j := by
  rfl

theorem bandFamilyRealInner_def {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (c d : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    bandFamilyRealInner fb c d = ∑ l : Λ, complexRealInner (c l) (d l) := by
  rfl

/-- Expression of `⟨u, v⟩_ℝ` as the real part of the Hermitian dot product `(star u ⬝ᵥ v).re`. -/
theorem complexRealInner_eq_re_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    complexRealInner u v = (star u ⬝ᵥ v).re := by
  simp [complexRealInner, dotProduct, Complex.re_sum]

/-- Expression of `realVecInner x y` as the dot product `x ⬝ᵥ y`. -/
theorem realVecInner_eq_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    realVecInner x y = x ⬝ᵥ y := by
  rfl

private lemma re_star_mul (z w : ℂ) :
    (star z * w).re = z.re * w.re + z.im * w.im := by
  simp [Complex.mul_re]

/-- Componentwise expansion of `complexRealInner` into real and imaginary parts:
`⟨u, v⟩_ℝ = ∑_j (Re(u_j) Re(v_j) + Im(u_j) Im(v_j))`. -/
theorem complexRealInner_apply_re_im {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    complexRealInner u v = ∑ j : ι, ((u j).re * (v j).re + (u j).im * (v j).im) := by
  simp_rw [complexRealInner, re_star_mul]

/-- Symmetry of the real inner product on complex vectors: `⟨u, v⟩_ℝ = ⟨v, u⟩_ℝ`. -/
theorem complexRealInner_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    complexRealInner u v = complexRealInner v u := by
  rw [complexRealInner_apply_re_im, complexRealInner_apply_re_im]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
theorem complexRealInner_zero_left {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    complexRealInner 0 v = 0 := by
  simp [complexRealInner]

@[simp]
theorem complexRealInner_zero_right {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    complexRealInner u 0 = 0 := by
  simp [complexRealInner]

theorem complexRealInner_add_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℂ) :
    complexRealInner (u₁ + u₂) v = complexRealInner u₁ v + complexRealInner u₂ v := by
  simp only [complexRealInner_apply_re_im, Pi.add_apply, Complex.add_re, Complex.add_im,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem complexRealInner_add_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℂ) :
    complexRealInner u (v₁ + v₂) = complexRealInner u v₁ + complexRealInner u v₂ := by
  rw [complexRealInner_comm, complexRealInner_add_left, complexRealInner_comm v₁,
    complexRealInner_comm v₂]

theorem complexRealInner_sub_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℂ) :
    complexRealInner (u₁ - u₂) v = complexRealInner u₁ v - complexRealInner u₂ v := by
  simp only [complexRealInner_apply_re_im, Pi.sub_apply, Complex.sub_re, Complex.sub_im,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem complexRealInner_sub_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℂ) :
    complexRealInner u (v₁ - v₂) = complexRealInner u v₁ - complexRealInner u v₂ := by
  rw [complexRealInner_comm, complexRealInner_sub_left, complexRealInner_comm v₁,
    complexRealInner_comm v₂]

theorem complexRealInner_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℂ) :
    complexRealInner (c • u) v = c * complexRealInner u v := by
  simp only [complexRealInner_apply_re_im, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem complexRealInner_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℂ) :
    complexRealInner u (c • v) = c * complexRealInner u v := by
  rw [complexRealInner_comm, complexRealInner_smul_left, complexRealInner_comm]

theorem complexRealInner_ofReal_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℂ) :
    complexRealInner ((c : ℂ) • u) v = c * complexRealInner u v :=
  complexRealInner_smul_left c u v

theorem complexRealInner_ofReal_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℂ) :
    complexRealInner u ((c : ℂ) • v) = c * complexRealInner u v :=
  complexRealInner_smul_right c u v

theorem complexRealInner_sum_left {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (u : κ → ι → ℂ) (v : ι → ℂ) :
    complexRealInner (∑ k ∈ s, u k) v = ∑ k ∈ s, complexRealInner (u k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, complexRealInner_add_left, ih, Finset.sum_insert hk]

theorem complexRealInner_sum_right {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (u : ι → ℂ) (v : κ → ι → ℂ) :
    complexRealInner u (∑ k ∈ s, v k) = ∑ k ∈ s, complexRealInner u (v k) := by
  rw [complexRealInner_comm, complexRealInner_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ complexRealInner_comm _ _

/-- Nonnegativity of the real inner product of a complex vector with itself. -/
theorem complexRealInner_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    0 ≤ complexRealInner u u := by
  rw [complexRealInner_apply_re_im]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact add_nonneg (mul_self_nonneg (u j).re) (mul_self_nonneg (u j).im)

/-- Positive-definiteness of `complexRealInner`: `⟨u, u⟩_ℝ = 0 ↔ u = 0`. -/
@[simp]
theorem complexRealInner_self_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    complexRealInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [complexRealInner_apply_re_im] at h
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        (u j).re * (u j).re + (u j).im * (u j).im = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        add_nonneg (mul_self_nonneg (u j).re) (mul_self_nonneg (u j).im)).mp h
    ext j
    have hj := hterm j (Finset.mem_univ j)
    have hre : (u j).re = 0 := by nlinarith [mul_self_nonneg (u j).re, mul_self_nonneg (u j).im]
    have him : (u j).im = 0 := by nlinarith [mul_self_nonneg (u j).re, mul_self_nonneg (u j).im]
    exact Complex.ext hre him
  · rintro rfl
    exact complexRealInner_zero_left 0

/-- Nondegeneracy / adjoint uniqueness for `complexRealInner`: if `⟨u, v₁⟩_ℝ = ⟨u, v₂⟩_ℝ` for all
`u`, then `v₁ = v₂`. -/
theorem complexRealInner_ext_right {ι : Type*} [Fintype ι] {v₁ v₂ : ι → ℂ}
    (h : ∀ u : ι → ℂ, complexRealInner u v₁ = complexRealInner u v₂) :
    v₁ = v₂ := by
  have hsub : complexRealInner (v₁ - v₂) (v₁ - v₂) = 0 := by
    rw [complexRealInner_sub_right, h (v₁ - v₂), sub_self]
  exact sub_eq_zero.mp (complexRealInner_self_eq_zero_iff (v₁ - v₂) |>.mp hsub)

/-- Symmetry of the Euclidean inner product on real vectors. -/
theorem realVecInner_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    realVecInner x y = realVecInner y x := by
  simp only [realVecInner, mul_comm]

@[simp]
theorem realVecInner_zero_left {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    realVecInner 0 y = 0 := by
  simp [realVecInner]

@[simp]
theorem realVecInner_zero_right {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    realVecInner x 0 = 0 := by
  simp [realVecInner]

theorem realVecInner_add_left {ι : Type*} [Fintype ι] (x₁ x₂ y : ι → ℝ) :
    realVecInner (x₁ + x₂) y = realVecInner x₁ y + realVecInner x₂ y := by
  simp only [realVecInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem realVecInner_add_right {ι : Type*} [Fintype ι] (x y₁ y₂ : ι → ℝ) :
    realVecInner x (y₁ + y₂) = realVecInner x y₁ + realVecInner x y₂ := by
  simp only [realVecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem realVecInner_sub_left {ι : Type*} [Fintype ι] (x₁ x₂ y : ι → ℝ) :
    realVecInner (x₁ - x₂) y = realVecInner x₁ y - realVecInner x₂ y := by
  simp only [realVecInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem realVecInner_sub_right {ι : Type*} [Fintype ι] (x y₁ y₂ : ι → ℝ) :
    realVecInner x (y₁ - y₂) = realVecInner x y₁ - realVecInner x y₂ := by
  simp only [realVecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem realVecInner_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    realVecInner (c • x) y = c * realVecInner x y := by
  simp only [realVecInner, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem realVecInner_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    realVecInner x (c • y) = c * realVecInner x y := by
  rw [realVecInner_comm, realVecInner_smul_left, realVecInner_comm]

theorem realVecInner_sum_left {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (x : κ → ι → ℝ) (y : ι → ℝ) :
    realVecInner (∑ k ∈ s, x k) y = ∑ k ∈ s, realVecInner (x k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, realVecInner_add_left, ih, Finset.sum_insert hk]

theorem realVecInner_sum_right {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (x : ι → ℝ) (y : κ → ι → ℝ) :
    realVecInner x (∑ k ∈ s, y k) = ∑ k ∈ s, realVecInner x (y k) := by
  rw [realVecInner_comm, realVecInner_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ realVecInner_comm _ _

/-- Nonnegativity of `realVecInner x x`. -/
theorem realVecInner_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ realVecInner x x :=
  Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)

/-- Positive-definiteness of `realVecInner`: `⟨x, x⟩ = 0 ↔ x = 0`. -/
@[simp]
theorem realVecInner_self_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    realVecInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hterm : ∀ j ∈ (Finset.univ : Finset ι), x j * x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp h
    ext j
    exact mul_self_eq_zero.mp (hterm j (Finset.mem_univ j))
  · rintro rfl
    exact realVecInner_zero_left 0

/-- Nondegeneracy / adjoint uniqueness for `realVecInner`: if `⟨x, y₁⟩ = ⟨x, y₂⟩` for all `x`,
then `y₁ = y₂`. -/
theorem realVecInner_ext_right {ι : Type*} [Fintype ι] {y₁ y₂ : ι → ℝ}
    (h : ∀ x : ι → ℝ, realVecInner x y₁ = realVecInner x y₂) :
    y₁ = y₂ := by
  have hsub : realVecInner (y₁ - y₂) (y₁ - y₂) = 0 := by
    rw [realVecInner_sub_right, h (y₁ - y₂), sub_self]
  exact sub_eq_zero.mp (realVecInner_self_eq_zero_iff (y₁ - y₂) |>.mp hsub)

/-- Symmetry of the multi-band real inner product `bandFamilyRealInner`. -/
theorem bandFamilyRealInner_comm {L : ℕ} {Λ : Type*} [Fintype Λ] (fb : CQTFilterbank L Λ)
    (c d : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    bandFamilyRealInner fb c d = bandFamilyRealInner fb d c := by
  simp only [bandFamilyRealInner, complexRealInner_comm]

/-! ### 2. Adjoint of Sample Packing: `P^† = P⁻¹` -/

private def finSumEquivFinTwoMulAdjoint (L : ℕ) : Fin L ⊕ Fin L ≃ Fin (2 * L) where
  toFun s :=
    match s with
    | Sum.inl j => ⟨2 * j.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun m :=
    if m.val % 2 = 0 then Sum.inl ⟨m.val / 2, by omega⟩ else Sum.inr ⟨m.val / 2, by omega⟩
  left_inv s := by
    rcases s with j | j
    · have hmod : (2 * j.val) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq]
      ext
      dsimp
      omega
    · have hmod : (2 * j.val + 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte, Sum.inr.injEq]
      ext
      dsimp
      omega
  right_inv m := by
    dsimp
    split_ifs with h <;>
    · ext
      dsimp
      omega

private lemma sum_fin_two_mul_real {L : ℕ} (f : Fin (2 * L) → ℝ) :
    (∑ m : Fin (2 * L), f m) =
      ∑ j : Fin L, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (finSumEquivFinTwoMulAdjoint L) f, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

/-- Sample packing `P : ℝ^{2L} → ℂ^L` preserves the real inner product:
`⟨P x, P y⟩_ℝ = ⟨x, y⟩`. -/
@[simp]
theorem complexRealInner_packSignal {L : ℕ} (x y : Fin (2 * L) → ℝ) :
    complexRealInner (packSignal x) (packSignal y) = realVecInner x y := by
  rw [complexRealInner_apply_re_im, realVecInner, sum_fin_two_mul_real]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [packSignal_re, packSignal_im, packSignal_re, packSignal_im]

/-- Sample unpacking `P⁻¹ : ℂ^L → ℝ^{2L}` preserves the real inner product:
`⟨P⁻¹ z, P⁻¹ w⟩ = ⟨z, w⟩_ℝ`. -/
@[simp]
theorem realVecInner_unpackSignal {L : ℕ} (z w : Fin L → ℂ) :
    realVecInner (unpackSignal z) (unpackSignal w) = complexRealInner z w := by
  rw [← complexRealInner_packSignal, packSignal_unpackSignal, packSignal_unpackSignal]

/-- The real adjoint of sample packing `P` is sample unpacking `P⁻¹` (`P^† = P⁻¹`):
`⟨P x, z⟩_ℝ = ⟨x, P⁻¹ z⟩`. -/
theorem packSignal_realAdjoint {L : ℕ} (x : Fin (2 * L) → ℝ) (z : Fin L → ℂ) :
    complexRealInner (packSignal x) z = realVecInner x (unpackSignal z) := by
  conv_lhs => rw [← packSignal_unpackSignal z]
  exact complexRealInner_packSignal x (unpackSignal z)

/-- The real adjoint of sample unpacking `P⁻¹` is sample packing `P` (`(P⁻¹)^† = P`):
`⟨P⁻¹ z, x⟩ = ⟨z, P x⟩_ℝ`. -/
theorem unpackSignal_realAdjoint {L : ℕ} (z : Fin L → ℂ) (x : Fin (2 * L) → ℝ) :
    realVecInner (unpackSignal z) x = complexRealInner z (packSignal x) := by
  conv_lhs => rw [← unpackSignal_packSignal x]
  exact realVecInner_unpackSignal z (packSignal x)

@[simp]
theorem unpackSignal_zero (L : ℕ) :
    unpackSignal (0 : Fin L → ℂ) = 0 := by
  simpa using (packLinearEquiv L).symm.map_zero

@[simp]
theorem unpackSignal_add {L : ℕ} (z w : Fin L → ℂ) :
    unpackSignal (z + w) = unpackSignal z + unpackSignal w := by
  simpa using (packLinearEquiv L).symm.map_add z w

@[simp]
theorem unpackSignal_sub {L : ℕ} (z w : Fin L → ℂ) :
    unpackSignal (z - w) = unpackSignal z - unpackSignal w := by
  simpa using (packLinearEquiv L).symm.map_sub z w

@[simp]
theorem unpackSignal_smul {L : ℕ} (c : ℝ) (z : Fin L → ℂ) :
    unpackSignal (c • z) = c • unpackSignal z := by
  have h := (packLinearEquiv L).symm.map_smul c z
  simpa only [packLinearEquiv_symm_apply] using h

@[simp]
theorem packSignal_zero (L : ℕ) :
    packSignal (0 : Fin (2 * L) → ℝ) = 0 := by
  simpa using (packLinearEquiv L).map_zero

@[simp]
theorem packSignal_add {L : ℕ} (x y : Fin (2 * L) → ℝ) :
    packSignal (x + y) = packSignal x + packSignal y := by
  simpa using (packLinearEquiv L).map_add x y

@[simp]
theorem packSignal_sub {L : ℕ} (x y : Fin (2 * L) → ℝ) :
    packSignal (x - y) = packSignal x - packSignal y := by
  simpa using (packLinearEquiv L).map_sub x y

@[simp]
theorem packSignal_smul {L : ℕ} (c : ℝ) (x : Fin (2 * L) → ℝ) :
    packSignal (c • x) = c • packSignal x := by
  have h := (packLinearEquiv L).map_smul c x
  simpa only [packLinearEquiv_apply] using h

/-! ### 3. Real Adjoint of `R z = A z + B z̄` and Adjoints of the DFT Matrices -/

/-- A real-linear operator `R : ℂ^ν → ℂ^μ` of the form `R z = A z + B z̄` for complex matrices
`A, B ∈ ℂ^{μ × ν}`. -/
def conjLinearOp {μ ν : Type*} [Fintype ν] (A B : Matrix μ ν ℂ) (z : ν → ℂ) : μ → ℂ :=
  A.mulVec z + B.mulVec (star z)

/-- The real adjoint `R^† : ℂ^μ → ℂ^ν` of `R z = A z + B z̄`, given by
`R^† y = Aᴴ y + Bᵀ ȳ`. -/
def conjLinearAdjoint {μ ν : Type*} [Fintype μ] (A B : Matrix μ ν ℂ) (y : μ → ℂ) : ν → ℂ :=
  Aᴴ.mulVec y + Bᵀ.mulVec (star y)

theorem conjLinearOp_def {μ ν : Type*} [Fintype ν] (A B : Matrix μ ν ℂ) (z : ν → ℂ) :
    conjLinearOp A B z = A.mulVec z + B.mulVec (star z) := by
  rfl

theorem conjLinearAdjoint_def {μ ν : Type*} [Fintype μ] (A B : Matrix μ ν ℂ) (y : μ → ℂ) :
    conjLinearAdjoint A B y = Aᴴ.mulVec y + Bᵀ.mulVec (star y) := by
  rfl

private lemma conjLinearOp_apply {μ ν : Type*} [Fintype ν]
    (A B : Matrix μ ν ℂ) (z : ν → ℂ) (q : μ) :
    conjLinearOp A B z q =
      ∑ m : ν, (A q m * z m + B q m * star (z m)) := by
  simp [conjLinearOp, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]

private lemma conjLinearAdjoint_apply {μ ν : Type*} [Fintype μ]
    (A B : Matrix μ ν ℂ) (y : μ → ℂ) (q : ν) :
    conjLinearAdjoint A B y q =
      ∑ m : μ, (star (A m q) * y m + B m q * star (y m)) := by
  simp [conjLinearAdjoint, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]

@[simp]
theorem conjLinearOp_zero {μ ν : Type*} [Fintype ν] (A B : Matrix μ ν ℂ) :
    conjLinearOp A B 0 = 0 := by
  simp [conjLinearOp]

theorem conjLinearOp_add {μ ν : Type*} [Fintype ν] (A B : Matrix μ ν ℂ) (z₁ z₂ : ν → ℂ) :
    conjLinearOp A B (z₁ + z₂) = conjLinearOp A B z₁ + conjLinearOp A B z₂ := by
  simp only [conjLinearOp, star_add, Matrix.mulVec_add]
  abel

theorem conjLinearOp_sub {μ ν : Type*} [Fintype ν] (A B : Matrix μ ν ℂ) (z₁ z₂ : ν → ℂ) :
    conjLinearOp A B (z₁ - z₂) = conjLinearOp A B z₁ - conjLinearOp A B z₂ := by
  simp only [conjLinearOp, star_sub, Matrix.mulVec_sub]
  abel

theorem conjLinearOp_smul {μ ν : Type*} [Fintype ν] (A B : Matrix μ ν ℂ) (c : ℝ) (z : ν → ℂ) :
    conjLinearOp A B (c • z) = c • conjLinearOp A B z := by
  have hstar : star (c • z) = (c : ℂ) • star z := by
    ext j
    simp [Complex.real_smul]
  have hmulA : A.mulVec (c • z) = (c : ℂ) • A.mulVec z := by
    change A.mulVec ((c : ℂ) • z) = (c : ℂ) • A.mulVec z
    exact Matrix.mulVec_smul A (c : ℂ) z
  rw [conjLinearOp, conjLinearOp, hmulA, hstar, Matrix.mulVec_smul]
  ext i
  simp [Complex.real_smul]

@[simp]
theorem conjLinearAdjoint_zero {μ ν : Type*} [Fintype μ] (A B : Matrix μ ν ℂ) :
    conjLinearAdjoint A B 0 = 0 := by
  simp [conjLinearAdjoint]

theorem conjLinearAdjoint_add {μ ν : Type*} [Fintype μ] (A B : Matrix μ ν ℂ) (y₁ y₂ : μ → ℂ) :
    conjLinearAdjoint A B (y₁ + y₂) = conjLinearAdjoint A B y₁ + conjLinearAdjoint A B y₂ :=
  conjLinearOp_add Aᴴ Bᵀ y₁ y₂

theorem conjLinearAdjoint_smul {μ ν : Type*} [Fintype μ] (A B : Matrix μ ν ℂ) (c : ℝ)
    (y : μ → ℂ) :
    conjLinearAdjoint A B (c • y) = c • conjLinearAdjoint A B y :=
  conjLinearOp_smul Aᴴ Bᵀ c y

/-- The real adjoint of complex matrix-vector multiplication `z ↦ A z` is `y ↦ Aᴴ y`:
`⟨A z, y⟩_ℝ = ⟨z, Aᴴ y⟩_ℝ`. -/
theorem complexRealInner_mulVec {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix μ ν ℂ) (z : ν → ℂ) (y : μ → ℂ) :
    complexRealInner (A.mulVec z) y = complexRealInner z (Aᴴ.mulVec y) := by
  rw [complexRealInner_eq_re_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    ← complexRealInner_eq_re_dotProduct]

private lemma complexRealInner_star_left {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    complexRealInner (star u) v = complexRealInner u (star v) := by
  simp only [complexRealInner_apply_re_im, Pi.star_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The real adjoint of the conjugate-linear matrix operator `z ↦ B z̄` is `y ↦ Bᵀ ȳ`:
`⟨B z̄, y⟩_ℝ = ⟨z, Bᵀ ȳ⟩_ℝ`. -/
theorem complexRealInner_mulVec_star {μ ν : Type*} [Fintype μ] [Fintype ν]
    (B : Matrix μ ν ℂ) (z : ν → ℂ) (y : μ → ℂ) :
    complexRealInner (B.mulVec (star z)) y = complexRealInner z (Bᵀ.mulVec (star y)) := by
  rw [complexRealInner_mulVec, complexRealInner_star_left]
  congr 1
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_transpose]

/-- Fundamental real-adjoint identity for `R z = A z + B z̄`:
`⟨A z + B z̄, y⟩_ℝ = ⟨z, Aᴴ y + Bᵀ ȳ⟩_ℝ`. -/
theorem complexRealInner_conjLinearOp {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A B : Matrix μ ν ℂ) (z : ν → ℂ) (y : μ → ℂ) :
    complexRealInner (conjLinearOp A B z) y =
      complexRealInner z (conjLinearAdjoint A B y) := by
  rw [conjLinearOp, conjLinearAdjoint, complexRealInner_add_left, complexRealInner_add_right,
    complexRealInner_mulVec, complexRealInner_mulVec_star]

/-- The conjugate transpose of the length-`n` DFT matrix satisfies `F_nᴴ = n F_n⁻¹`. -/
theorem dftMatrix_conjTranspose_eq_smul_invDftMatrix (n : ℕ) [NeZero n] :
    (dftMatrix n)ᴴ = (n : ℂ) • invDftMatrix n := by
  rw [invDftMatrix_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- The conjugate transpose of the length-`n` inverse DFT matrix satisfies
`(F_n⁻¹)ᴴ = n⁻¹ F_n`. -/
theorem invDftMatrix_conjTranspose_eq_smul_dftMatrix (n : ℕ) :
    (invDftMatrix n)ᴴ = (n : ℂ)⁻¹ • dftMatrix n := by
  rw [invDftMatrix_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_inv₀,
    star_natCast]

/-- The real adjoint of the unnormalised DFT matrix `F_n` is `n F_n⁻¹`:
`⟨F_n z, y⟩_ℝ = ⟨z, n F_n⁻¹ y⟩_ℝ`. -/
theorem complexRealInner_dftMatrix_mulVec {n : ℕ} [NeZero n] (z y : Fin n → ℂ) :
    complexRealInner ((dftMatrix n).mulVec z) y =
      complexRealInner z ((n : ℝ) • (invDftMatrix n).mulVec y) := by
  rw [complexRealInner_mulVec, dftMatrix_conjTranspose_eq_smul_invDftMatrix, Matrix.smul_mulVec]
  rfl

/-- The real adjoint of the inverse DFT matrix `F_n⁻¹` is `n⁻¹ F_n`:
`⟨F_n⁻¹ z, y⟩_ℝ = ⟨z, n⁻¹ F_n y⟩_ℝ`. -/
theorem complexRealInner_invDftMatrix_mulVec {n : ℕ} (z y : Fin n → ℂ) :
    complexRealInner ((invDftMatrix n).mulVec z) y =
      complexRealInner z ((n : ℝ)⁻¹ • (dftMatrix n).mulVec y) := by
  rw [complexRealInner_mulVec, invDftMatrix_conjTranspose_eq_smul_dftMatrix, Matrix.smul_mulVec]
  congr 1
  ext j
  simp [Complex.real_smul]

/-! ### 4. Matrix Representation and Real Adjoint of the Band Router `R_λ` -/

/-- The complex linear matrix component `A_λ ∈ ℂ^{M_λ × L}` of the packed band router
`R_λ Z = A_λ Z + B_λ Z̄`. -/
noncomputable def bandRouterMatrixA {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) : Matrix (Fin (fb.bandLen l)) (Fin L) ℂ :=
  Matrix.of fun m q ↦
    match fb.slotBin l m with
    | none => 0
    | some k =>
      if q = modPackedIdx L k.val then
        (2 : ℂ)⁻¹ * (fb.window l k : ℂ) * (1 - Complex.I * twiddleFactor L k.val)
      else 0

/-- The conjugate-linear matrix component `B_λ ∈ ℂ^{M_λ × L}` of the packed band router
`R_λ Z = A_λ Z + B_λ Z̄`. -/
noncomputable def bandRouterMatrixB {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) : Matrix (Fin (fb.bandLen l)) (Fin L) ℂ :=
  Matrix.of fun m q ↦
    match fb.slotBin l m with
    | none => 0
    | some k =>
      if q = negModPackedIdx L k.val then
        (2 : ℂ)⁻¹ * (fb.window l k : ℂ) * (1 + Complex.I * twiddleFactor L k.val)
      else 0

@[simp, grind =]
theorem bandRouterMatrixA_apply {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (m : Fin (fb.bandLen l)) (q : Fin L) :
    bandRouterMatrixA fb l m q =
      match fb.slotBin l m with
      | none => 0
      | some k =>
        if q = modPackedIdx L k.val then
          (2 : ℂ)⁻¹ * (fb.window l k : ℂ) * (1 - Complex.I * twiddleFactor L k.val)
        else 0 := by
  rfl

@[simp, grind =]
theorem bandRouterMatrixB_apply {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (m : Fin (fb.bandLen l)) (q : Fin L) :
    bandRouterMatrixB fb l m q =
      match fb.slotBin l m with
      | none => 0
      | some k =>
        if q = negModPackedIdx L k.val then
          (2 : ℂ)⁻¹ * (fb.window l k : ℂ) * (1 + Complex.I * twiddleFactor L k.val)
        else 0 := by
  rfl

/-- Exact decomposition of the packed band router `R_λ` into the form `R_λ Z = A_λ Z + B_λ Z̄`. -/
theorem bandRouter_eq_conjLinearOp {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) :
    bandRouter fb l Z =
      conjLinearOp (bandRouterMatrixA fb l) (bandRouterMatrixB fb l) Z := by
  ext m
  rw [bandRouter_def, conjLinearOp_apply]
  simp only [bandRouterMatrixA_apply, bandRouterMatrixB_apply]
  cases fb.slotBin l m with
  | none =>
    simp
  | some k =>
    simp only [ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring

/-- The real adjoint `R_λ^† : ℂ^{M_λ} → ℂ^L` of the packed band router `R_λ`, given by
`R_λ^† u = A_λᴴ u + B_λᵀ ū`. -/
noncomputable def bandRouterAdjoint {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) : Fin L → ℂ :=
  conjLinearAdjoint (bandRouterMatrixA fb l) (bandRouterMatrixB fb l) u

theorem bandRouterAdjoint_def {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) :
    bandRouterAdjoint fb l u =
      conjLinearAdjoint (bandRouterMatrixA fb l) (bandRouterMatrixB fb l) u := by
  rfl

/-- The operator `bandRouterAdjoint fb l` is the exact real adjoint of `bandRouter fb l`:
`⟨R_λ Z, u⟩_ℝ = ⟨Z, R_λ^† u⟩_ℝ`. -/
theorem complexRealInner_bandRouter {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) (u : Fin (fb.bandLen l) → ℂ) :
    complexRealInner (bandRouter fb l Z) u =
      complexRealInner Z (bandRouterAdjoint fb l u) := by
  rw [bandRouter_eq_conjLinearOp, complexRealInner_conjLinearOp, bandRouterAdjoint]

/-- Conjugation makes the packed band router `R_λ` real-linear rather than complex-linear:
there exist a one-band filterbank and packed spectrum `Z` with `R_0 (i • Z) ≠ i • R_0 Z`. -/
theorem bandRouter_not_complexLinear_example :
    ∃ (fb : CQTFilterbank 1 (Fin 1)) (Z : Fin 1 → ℂ),
      bandRouter fb 0 (Complex.I • Z) ≠ Complex.I • bandRouter fb 0 Z := by
  refine ⟨⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ some ⟨0, by decide⟩⟩, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp only [bandRouter_def, Pi.smul_apply, smul_eq_mul, twiddleFactor_zero,
    Complex.star_def, Complex.conj_I, map_one, Complex.ofReal_one, mul_one] at h0
  have hre := congrArg Complex.re h0
  norm_num at hre

/-! ### 5. Structural Equivalence Between `R_λ^†` and Spectral Retangling -/

/-- The analysis-window half-spectrum contribution of band `λ` with doubled weight at DC (`k = 0`)
and Nyquist (`k = L`), matching Section 3.2, line 438. -/
noncomputable def bandAdjointHalfSpectrumContrib {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) : ℂ :=
  let raw := (fb.window l k : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k
  if k.val = 0 ∨ k.val = L then ((2 * raw.re : ℝ) : ℂ) else raw

theorem bandAdjointHalfSpectrumContrib_def {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) :
    bandAdjointHalfSpectrumContrib fb l u k =
      let raw := (fb.window l k : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k
      if k.val = 0 ∨ k.val = L then ((2 * raw.re : ℝ) : ℂ) else raw := by
  rfl

private lemma two_mul_re_eq_add_star (z : ℂ) :
    ((2 * z.re : ℝ) : ℂ) = z + star z := by
  apply Complex.ext
  · simp
    ring
  · simp

private lemma bandAdjointHalfSpectrumContrib_eq_sum {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k' : Fin (2 * L)) :
    bandAdjointHalfSpectrumContrib fb l u k' =
      ∑ m : Fin (fb.bandLen l),
        match fb.slotBin l m with
        | none => 0
        | some k =>
          if k'.val = k.val then
            if k.val = 0 ∨ k.val = L then
              (fb.window l k : ℂ) * (u m + star (u m))
            else
              (fb.window l k : ℂ) * u m
          else 0 := by
  dsimp [bandAdjointHalfSpectrumContrib]
  have hraw :
      (fb.window l k' : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k' =
        ∑ m : Fin (fb.bandLen l),
          (if fb.slotBin l m = some k' then (fb.window l k' : ℂ) * u m else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      selectionMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  split_ifs with hkn
  · rw [two_mul_re_eq_add_star, hraw, Complex.star_def, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases hslot : fb.slotBin l m with
    | none => simp
    | some k =>
      by_cases hk : k' = k
      · subst hk
        simp only [↓reduceIte, hkn, map_mul, Complex.conj_ofReal]
        ring
      · have hne : (some k : Option (Fin (2 * L))) ≠ some k' := by
          simpa [eq_comm] using hk
        have hval : k'.val ≠ k.val := fun h ↦ hk (Fin.ext h)
        simp [hne, hval]
  · rw [hraw]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases hslot : fb.slotBin l m with
    | none => simp
    | some k =>
      by_cases hk : k' = k
      · subst hk
        simp [hkn]
      · have hne : (some k : Option (Fin (2 * L))) ≠ some k' := by
          simpa [eq_comm] using hk
        have hval : k'.val ≠ k.val := fun h ↦ hk (Fin.ext h)
        simp [hne, hval]

private lemma eq_modPackedIdx_iff {L : ℕ} [NeZero L] (q : Fin L) (n : ℕ) :
    q = modPackedIdx L n ↔ q.val = n % L :=
  ⟨fun h ↦ by simpa using congrArg Fin.val h, fun h ↦ Fin.ext (by simpa using h)⟩

private lemma eq_negModPackedIdx_iff {L : ℕ} [NeZero L] (q : Fin L) (n : ℕ) :
    q = negModPackedIdx L n ↔ q.val = (L - n % L) % L :=
  ⟨fun h ↦ by simpa using congrArg Fin.val h, fun h ↦ Fin.ext (by simpa using h)⟩

/-- Structural relation between `R_λ^†` and the dual router retangling operator (Section 3.2,
line 438): when band `λ`'s active frequency bins lie in the half-spectrum `0 ≤ k ≤ L`, `R_λ^†`
retangles the same bin pairs as the dual router, using the analysis window `g_{λ, k}` in place of
the dual window `h_{λ, k}` and twice the weight at DC (`k = 0`) and Nyquist (`k = L`). -/
theorem bandRouterAdjoint_eq_retangleBin {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ)
    (hHalf : ∀ m : Fin (fb.bandLen l), ∀ k : Fin (2 * L), fb.slotBin l m = some k → k.val ≤ L)
    (u : Fin (fb.bandLen l) → ℂ) (q : Fin L) :
    bandRouterAdjoint fb l u q =
      retangleBin L (bandAdjointHalfSpectrumContrib fb l u) q := by
  have hL : 0 < L := NeZero.pos L
  rw [bandRouterAdjoint_def, conjLinearAdjoint_apply, retangleBin_def,
    bandAdjointHalfSpectrumContrib_eq_sum fb l u ⟨q.val, by omega⟩,
    bandAdjointHalfSpectrumContrib_eq_sum fb l u ⟨L - q.val, by omega⟩,
    Complex.star_def, map_sum, ← Complex.star_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [bandRouterMatrixA_apply, bandRouterMatrixB_apply]
  cases hslot : fb.slotBin l m with
  | none =>
    simp
  | some k =>
    have hkL : k.val ≤ L := hHalf m k hslot
    dsimp only []
    simp only [eq_modPackedIdx_iff, eq_negModPackedIdx_iff]
    rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
    · -- Case 1: DC (`k.val = 0`)
      have hkval : k.val = 0 := hk0.symm
      have hneL : L - q.val ≠ 0 := by
        have := q.isLt
        omega
      rw [hkval]
      simp only [Nat.zero_mod, Nat.sub_zero, Nat.mod_self, true_or, ↓reduceIte, hneL,
        twiddleFactor_zero, mul_one, star_zero, mul_zero, add_zero]
      by_cases hq0 : q.val = 0
      · simp only [hq0, ↓reduceIte, twiddleFactor_zero, star_one, mul_one,
          Complex.star_def, map_mul, map_inv₀, map_ofNat, map_sub, map_one,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      · simp [hq0]
    · rcases eq_or_lt_of_le hkL with hkEqL | hkLtL
      · -- Case 2: Nyquist (`k.val = L`)
        have hneq : q.val ≠ L := ne_of_lt q.isLt
        rw [hkEqL]
        simp only [Nat.mod_self, Nat.sub_zero, or_true, ↓reduceIte, hneq,
          twiddleFactor_self, mul_neg, mul_one, sub_neg_eq_add]
        by_cases hq0 : q.val = 0
        · simp only [hq0, Nat.sub_zero, ↓reduceIte, twiddleFactor_zero, star_one, mul_one,
            Complex.star_def, map_mul, map_add, map_inv₀, map_ofNat, map_one,
            Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
          ring
        · have hneL : L - q.val ≠ L := by
            have := q.isLt
            omega
          simp [hq0, hneL]
      · -- Case 3: Strictly interior half-spectrum bin (`0 < k.val < L`)
        have hnotEnd : ¬(k.val = 0 ∨ k.val = L) := by omega
        have hmod1 : k.val % L = k.val := Nat.mod_eq_of_lt hkLtL
        have hmod2 : (L - k.val) % L = L - k.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod1, hmod2]
        simp only [hnotEnd, ↓reduceIte]
        have hterm1 :
            (star
              (if q.val = k.val then
                (2 : ℂ)⁻¹ * (fb.window l k : ℂ) * (1 - Complex.I * twiddleFactor L k.val)
              else 0) * u m) =
            (2 : ℂ)⁻¹ * ((1 + Complex.I * star (twiddleFactor L q.val)) *
              if q.val = k.val then (fb.window l k : ℂ) * u m else 0) := by
          by_cases hq1 : q.val = k.val
          · simp only [hq1, ↓reduceIte, Complex.star_def, map_mul, map_inv₀, map_ofNat,
              map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
            ring
          · simp [hq1]
        have hterm2 :
            ((if q.val = L - k.val then
              (2 : ℂ)⁻¹ * (fb.window l k : ℂ) * (1 + Complex.I * twiddleFactor L k.val)
            else 0) * star (u m)) =
            (2 : ℂ)⁻¹ * ((1 - Complex.I * star (twiddleFactor L q.val)) *
              star (if L - q.val = k.val then (fb.window l k : ℂ) * u m else 0)) := by
          by_cases hq2 : q.val = L - k.val
          · have hLk : L - q.val = k.val := by
              have := q.isLt
              omega
            have hksub : k.val = L - q.val := hLk.symm
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hq2 h,
              ite_eq_left_iff.mpr fun h ↦ absurd hLk h, hksub, twiddleFactor_sub]
            simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
            ring
          · have hLk : L - q.val ≠ k.val := by
              have := q.isLt
              omega
            simp [hq2, hLk]
        rw [hterm1, hterm2]
        ring

/-! ### 6. Matrix Representation and Real Adjoint of the Dual Router `R̃_λ` -/

/-- The linear coefficient of slot `m` in the half-spectrum contribution of band `λ` at bin `k`. -/
noncomputable def halfSpectrumLinearCoeff {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (k : Fin (2 * L)) (m : Fin (fb.bandLen l)) : ℂ :=
  let w := (dualWindow fb l k : ℂ) * (selectionMatrix fb l m k : ℂ)
  if k.val = 0 ∨ k.val = L then (2 : ℂ)⁻¹ * w else w

theorem halfSpectrumLinearCoeff_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (k : Fin (2 * L)) (m : Fin (fb.bandLen l)) :
    halfSpectrumLinearCoeff fb l k m =
      let w := (dualWindow fb l k : ℂ) * (selectionMatrix fb l m k : ℂ)
      if k.val = 0 ∨ k.val = L then (2 : ℂ)⁻¹ * w else w := by
  rfl

/-- The conjugate-linear coefficient of slot `m` in the half-spectrum contribution of band `λ` at
bin `k` (nonzero only at DC `k = 0` and Nyquist `k = L`). -/
noncomputable def halfSpectrumConjCoeff {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (k : Fin (2 * L)) (m : Fin (fb.bandLen l)) : ℂ :=
  let w := (dualWindow fb l k : ℂ) * (selectionMatrix fb l m k : ℂ)
  if k.val = 0 ∨ k.val = L then (2 : ℂ)⁻¹ * w else 0

theorem halfSpectrumConjCoeff_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (k : Fin (2 * L)) (m : Fin (fb.bandLen l)) :
    halfSpectrumConjCoeff fb l k m =
      let w := (dualWindow fb l k : ℂ) * (selectionMatrix fb l m k : ℂ)
      if k.val = 0 ∨ k.val = L then (2 : ℂ)⁻¹ * w else 0 := by
  rfl

private lemma star_halfSpectrumLinearCoeff {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (k : Fin (2 * L)) (m : Fin (fb.bandLen l)) :
    star (halfSpectrumLinearCoeff fb l k m) = halfSpectrumLinearCoeff fb l k m := by
  apply Complex.conj_eq_iff_im.mpr
  dsimp [halfSpectrumLinearCoeff]
  split_ifs <;> simp

private lemma star_halfSpectrumConjCoeff {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (k : Fin (2 * L)) (m : Fin (fb.bandLen l)) :
    star (halfSpectrumConjCoeff fb l k m) = halfSpectrumConjCoeff fb l k m := by
  apply Complex.conj_eq_iff_im.mpr
  dsimp [halfSpectrumConjCoeff]
  split_ifs <;> simp

private lemma re_eq_inv_two_mul_add_star (z : ℂ) :
    (z.re : ℂ) = (2 : ℂ)⁻¹ * (z + star z) := by
  apply Complex.ext
  · simp
    ring
  · simp

private lemma bandHalfSpectrumContrib_eq_linear_add_conj {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) :
    bandHalfSpectrumContrib fb l u k =
      ∑ m : Fin (fb.bandLen l),
        (halfSpectrumLinearCoeff fb l k m * u m +
          halfSpectrumConjCoeff fb l k m * star (u m)) := by
  rw [bandHalfSpectrumContrib_def]
  dsimp [halfSpectrumLinearCoeff, halfSpectrumConjCoeff]
  have hraw :
      (dualWindow fb l k : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k =
        ∑ m : Fin (fb.bandLen l),
          ((dualWindow fb l k : ℂ) * (selectionMatrix fb l m k : ℂ)) * u m := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Finset.mul_sum, mul_assoc]
  split_ifs with hkn
  · rw [re_eq_inv_two_mul_add_star, hraw, Complex.star_def, map_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · rw [hraw]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

private lemma star_bandHalfSpectrumContrib_eq_linear_add_conj {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) :
    star (bandHalfSpectrumContrib fb l u k) =
      ∑ m : Fin (fb.bandLen l),
        (halfSpectrumConjCoeff fb l k m * u m +
          halfSpectrumLinearCoeff fb l k m * star (u m)) := by
  rw [bandHalfSpectrumContrib_eq_linear_add_conj, Complex.star_def, map_sum, ← Complex.star_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_add, star_mul', star_mul', star_star, star_halfSpectrumLinearCoeff,
    star_halfSpectrumConjCoeff]
  ring

/-- The complex linear matrix component `Ã_λ ∈ ℂ^{L × M_λ}` of the dual router
`R̃_λ u = Ã_λ u + B̃_λ ū`. -/
noncomputable def dualRouterMatrixA {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) : Matrix (Fin L) (Fin (fb.bandLen l)) ℂ :=
  Matrix.of fun q m ↦
    (2 : ℂ)⁻¹ *
      ((1 + Complex.I * star (twiddleFactor L q.val)) *
        halfSpectrumLinearCoeff fb l ⟨q.val, by omega⟩ m +
      (1 - Complex.I * star (twiddleFactor L q.val)) *
        halfSpectrumConjCoeff fb l ⟨L - q.val, by omega⟩ m)

/-- The conjugate-linear matrix component `B̃_λ ∈ ℂ^{L × M_λ}` of the dual router
`R̃_λ u = Ã_λ u + B̃_λ ū`. -/
noncomputable def dualRouterMatrixB {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) : Matrix (Fin L) (Fin (fb.bandLen l)) ℂ :=
  Matrix.of fun q m ↦
    (2 : ℂ)⁻¹ *
      ((1 + Complex.I * star (twiddleFactor L q.val)) *
        halfSpectrumConjCoeff fb l ⟨q.val, by omega⟩ m +
      (1 - Complex.I * star (twiddleFactor L q.val)) *
        halfSpectrumLinearCoeff fb l ⟨L - q.val, by omega⟩ m)

@[simp, grind =]
theorem dualRouterMatrixA_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (q : Fin L) (m : Fin (fb.bandLen l)) :
    dualRouterMatrixA fb l q m =
      (2 : ℂ)⁻¹ *
        ((1 + Complex.I * star (twiddleFactor L q.val)) *
          halfSpectrumLinearCoeff fb l ⟨q.val, by omega⟩ m +
        (1 - Complex.I * star (twiddleFactor L q.val)) *
          halfSpectrumConjCoeff fb l ⟨L - q.val, by omega⟩ m) := by
  rfl

@[simp, grind =]
theorem dualRouterMatrixB_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (q : Fin L) (m : Fin (fb.bandLen l)) :
    dualRouterMatrixB fb l q m =
      (2 : ℂ)⁻¹ *
        ((1 + Complex.I * star (twiddleFactor L q.val)) *
          halfSpectrumConjCoeff fb l ⟨q.val, by omega⟩ m +
        (1 - Complex.I * star (twiddleFactor L q.val)) *
          halfSpectrumLinearCoeff fb l ⟨L - q.val, by omega⟩ m) := by
  rfl

/-- Exact decomposition of the dual router `R̃_λ` into the form `R̃_λ u = Ã_λ u + B̃_λ ū`. -/
theorem dualRouter_eq_conjLinearOp {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) :
    dualRouter fb l u =
      conjLinearOp (dualRouterMatrixA fb l) (dualRouterMatrixB fb l) u := by
  ext q
  rw [dualRouter_def, retangleBin_def, bandHalfSpectrumContrib_eq_linear_add_conj,
    star_bandHalfSpectrumContrib_eq_linear_add_conj, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum, conjLinearOp_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dualRouterMatrixA_apply, dualRouterMatrixB_apply]
  ring

/-- The real adjoint `R̃_λ^† : ℂ^L → ℂ^{M_λ}` of the dual router `R̃_λ`, given by
`R̃_λ^† Z = Ã_λᴴ Z + B̃_λᵀ Z̄`. -/
noncomputable def dualRouterAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) : Fin (fb.bandLen l) → ℂ :=
  conjLinearAdjoint (dualRouterMatrixA fb l) (dualRouterMatrixB fb l) Z

theorem dualRouterAdjoint_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) :
    dualRouterAdjoint fb l Z =
      conjLinearAdjoint (dualRouterMatrixA fb l) (dualRouterMatrixB fb l) Z := by
  rfl

/-- The operator `dualRouterAdjoint fb l` is the exact real adjoint of `dualRouter fb l`:
`⟨R̃_λ u, Z⟩_ℝ = ⟨u, R̃_λ^† Z⟩_ℝ`. -/
theorem complexRealInner_dualRouter {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (Z : Fin L → ℂ) :
    complexRealInner (dualRouter fb l u) Z =
      complexRealInner u (dualRouterAdjoint fb l Z) := by
  rw [dualRouter_eq_conjLinearOp, complexRealInner_conjLinearOp, dualRouterAdjoint]

/-- The untangled analysis-form formula for `R̃_λ^†`: untangle each active slot bin with the dual
window `h_{λ, k}`, halved at DC (`k = 0`) and Nyquist (`k = L`). -/
noncomputable def dualRouterAdjointFormula {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) : ℂ :=
  match fb.slotBin l m with
  | none => 0
  | some k =>
    if k.val = 0 ∨ k.val = L then
      (2 : ℂ)⁻¹ * (dualWindow fb l k : ℂ) * untangleBin L Z k.val
    else
      (dualWindow fb l k : ℂ) * untangleBin L Z k.val

theorem dualRouterAdjointFormula_def {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) :
    dualRouterAdjointFormula fb l Z m =
      match fb.slotBin l m with
      | none => 0
      | some k =>
        if k.val = 0 ∨ k.val = L then
          (2 : ℂ)⁻¹ * (dualWindow fb l k : ℂ) * untangleBin L Z k.val
        else
          (dualWindow fb l k : ℂ) * untangleBin L Z k.val := by
  rfl

/-- Structural identity for `R̃_λ^†`: when band `λ`'s active bins lie in the half-spectrum
`0 ≤ k ≤ L`, `dualRouterAdjoint fb l` has the analysis-router form `untangleBin` weighted by the
dual window `h_{λ, k}` (with factor `1 / 2` at DC and Nyquist). -/
theorem dualRouterAdjoint_eq_untangleBin {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ)
    (hHalf : ∀ m : Fin (fb.bandLen l), ∀ k : Fin (2 * L), fb.slotBin l m = some k → k.val ≤ L)
    (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) :
    dualRouterAdjoint fb l Z m = dualRouterAdjointFormula fb l Z m := by
  let fb' : CQTFilterbank L Λ :=
    ⟨fb.bandLen, fun l' k ↦
      if k.val = 0 ∨ k.val = L then (2 : ℝ)⁻¹ * dualWindow fb l' k else dualWindow fb l' k,
      fb.slotBin⟩
  have hSel : selectionMatrix fb' l = selectionMatrix fb l := by
    ext m k; simp [selectionMatrix_apply, fb']
  have hDualEq : ∀ u : Fin (fb.bandLen l) → ℂ, dualRouter fb l u = bandRouterAdjoint fb' l u := by
    intro u; ext q
    rw [dualRouter_def, bandRouterAdjoint_eq_retangleBin fb' l hHalf u q]
    have hContrib : bandHalfSpectrumContrib fb l u = bandAdjointHalfSpectrumContrib fb' l u := by
      ext k
      rw [bandHalfSpectrumContrib_def, bandAdjointHalfSpectrumContrib_def, hSel]
      dsimp only [fb']
      split_ifs with hkn
      · set s : ℂ := (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k
        have hre : ((((2 : ℝ)⁻¹ * dualWindow fb l k : ℝ) : ℂ) * s).re =
            (2 : ℝ)⁻¹ * ((dualWindow fb l k : ℂ) * s).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        rw [hre]; congr 1; ring
      · rfl
    rw [hContrib]
  have hAdj : dualRouterAdjoint fb l Z = bandRouter fb' l Z := by
    refine complexRealInner_ext_right fun u ↦ ?_
    rw [← complexRealInner_dualRouter, hDualEq u, complexRealInner_comm,
      ← complexRealInner_bandRouter, complexRealInner_comm]
  rw [congrFun hAdj m, bandRouter_eq_untangleBin, dualRouterAdjointFormula_def]
  cases fb.slotBin l m with
  | none => rfl
  | some k => dsimp only [fb']; split_ifs <;> push_cast <;> rfl

/-! ### 7. Factored Analysis and Synthesis Real Adjoints (`T_λ^†` and `S_λ^†`, Equations 13–14) -/

/-- The factored real adjoint `T_λ^† : ℂ^{M_λ} → ℝ^{2L}` of the band analysis operator `T_λ`:
`T_λ^† c_λ = (L / M_λ) P⁻¹ F_L⁻¹ R_λ^† F_{M_λ} c_λ`. -/
noncomputable def bandAnalysisAdjoint {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (c_l : Fin (fb.bandLen l) → ℂ) : Fin (2 * L) → ℝ :=
  ((L : ℝ) / (fb.bandLen l : ℝ)) •
    unpackSignal
      ((invDftMatrix L).mulVec (bandRouterAdjoint fb l ((dftMatrix (fb.bandLen l)).mulVec c_l)))

theorem bandAnalysisAdjoint_def {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (c_l : Fin (fb.bandLen l) → ℂ) :
    bandAnalysisAdjoint fb l c_l =
      ((L : ℝ) / (fb.bandLen l : ℝ)) •
        unpackSignal
          ((invDftMatrix L).mulVec
            (bandRouterAdjoint fb l ((dftMatrix (fb.bandLen l)).mulVec c_l))) := by
  rfl

/-- The factored operator `T_λ^† = (L / M_λ) P⁻¹ F_L⁻¹ R_λ^† F_{M_λ}` is the exact real adjoint of
the band analysis operator `T_λ`: `⟨T_λ x, c_λ⟩_ℝ = ⟨x, T_λ^† c_λ⟩`. -/
theorem bandAnalysis_realAdjoint {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (hM : 0 < fb.bandLen l)
    (x : Fin (2 * L) → ℝ) (c_l : Fin (fb.bandLen l) → ℂ) :
    complexRealInner (bandAnalysis fb l x) c_l =
      realVecInner x (bandAnalysisAdjoint fb l c_l) := by
  have : NeZero (fb.bandLen l) := ⟨Nat.ne_of_gt hM⟩
  have hMne : (fb.bandLen l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have h1 :
      complexRealInner (bandSpectrum fb l x) ((dftMatrix (fb.bandLen l)).mulVec c_l) =
        (fb.bandLen l : ℝ) * complexRealInner (bandAnalysis fb l x) c_l := by
    have hspec : bandSpectrum fb l x = (dftMatrix (fb.bandLen l)).mulVec (bandAnalysis fb l x) := by
      rw [bandAnalysis_def, dftMatrix_mulVec_invDftMatrix_mulVec]
    rw [hspec, complexRealInner_dftMatrix_mulVec, complexRealInner_smul_right,
      invDftMatrix_mulVec_dftMatrix_mulVec]
  have h2 :
      complexRealInner (bandSpectrum fb l x) ((dftMatrix (fb.bandLen l)).mulVec c_l) =
        (L : ℝ) *
          realVecInner x
            (unpackSignal
              ((invDftMatrix L).mulVec
                (bandRouterAdjoint fb l ((dftMatrix (fb.bandLen l)).mulVec c_l)))) := by
    rw [← bandRouter_packedSpectrum_eq_bandSpectrum, packedSpectrum_def,
      complexRealInner_bandRouter, complexRealInner_dftMatrix_mulVec,
      complexRealInner_smul_right, packSignal_realAdjoint]
  have hEq :
      complexRealInner (bandAnalysis fb l x) c_l =
        ((L : ℝ) / (fb.bandLen l : ℝ)) *
          realVecInner x
            (unpackSignal
              ((invDftMatrix L).mulVec
                (bandRouterAdjoint fb l ((dftMatrix (fb.bandLen l)).mulVec c_l)))) := by
    rw [div_mul_eq_mul_div, eq_div_iff hMne]
    linarith [h1.symm.trans h2]
  rw [hEq, bandAnalysisAdjoint, realVecInner_smul_right]

/-- The factored real adjoint `S_λ^† : ℝ^{2L} → ℂ^{M_λ}` of the single-band packed synthesis
operator `S_λ`: `S_λ^† y = (M_λ / L) F_{M_λ}⁻¹ R̃_λ^† F_L P y`. -/
noncomputable def bandSynthesisAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (y : Fin (2 * L) → ℝ) : Fin (fb.bandLen l) → ℂ :=
  (((fb.bandLen l : ℝ) / (L : ℝ)) : ℂ) •
    (invDftMatrix (fb.bandLen l)).mulVec
      (dualRouterAdjoint fb l ((dftMatrix L).mulVec (packSignal y)))

theorem bandSynthesisAdjoint_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (y : Fin (2 * L) → ℝ) :
    bandSynthesisAdjoint fb l y =
      (((fb.bandLen l : ℝ) / (L : ℝ)) : ℂ) •
        (invDftMatrix (fb.bandLen l)).mulVec
          (dualRouterAdjoint fb l ((dftMatrix L).mulVec (packSignal y))) := by
  rfl

/-- The factored operator `S_λ^† = (M_λ / L) F_{M_λ}⁻¹ R̃_λ^† F_L P` is the exact real adjoint of
the single-band packed synthesis operator `S_λ`: `⟨S_λ c_λ, y⟩ = ⟨c_λ, S_λ^† y⟩_ℝ`. -/
theorem bandPackedSynthesis_realAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (hM : 0 < fb.bandLen l)
    (c_l : Fin (fb.bandLen l) → ℂ) (y : Fin (2 * L) → ℝ) :
    realVecInner (bandPackedSynthesis fb l c_l) y =
      complexRealInner c_l (bandSynthesisAdjoint fb l y) := by
  have : NeZero (fb.bandLen l) := ⟨Nat.ne_of_gt hM⟩
  rw [bandPackedSynthesis_def, unpackSignal_realAdjoint, complexRealInner_invDftMatrix_mulVec,
    complexRealInner_smul_right, complexRealInner_dualRouter, complexRealInner_dftMatrix_mulVec,
    complexRealInner_smul_right, bandSynthesisAdjoint]
  have hsmul :
      (((fb.bandLen l : ℝ) / (L : ℝ)) : ℂ) •
        (invDftMatrix (fb.bandLen l)).mulVec
          (dualRouterAdjoint fb l ((dftMatrix L).mulVec (packSignal y))) =
      ((fb.bandLen l : ℝ) / (L : ℝ)) •
        (invDftMatrix (fb.bandLen l)).mulVec
          (dualRouterAdjoint fb l ((dftMatrix L).mulVec (packSignal y))) := by
    ext m
    simp [Complex.real_smul]
  rw [hsmul, complexRealInner_smul_right]
  ring

/-- The multi-band CQT analysis real adjoint `T^† : ((l : Λ) → ℂ^{M_λ}) → ℝ^{2L}`, given by
`T^† c = ∑_λ T_λ^† c_λ`. -/
noncomputable def cqtAnalysisAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) : Fin (2 * L) → ℝ :=
  ∑ l : Λ, bandAnalysisAdjoint fb l (c l)

theorem cqtAnalysisAdjoint_def {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    cqtAnalysisAdjoint fb c = ∑ l : Λ, bandAnalysisAdjoint fb l (c l) := by
  rfl

/-- The multi-band packed synthesis real adjoint `S^† : ℝ^{2L} → ((l : Λ) → ℂ^{M_λ})`, given by
`(S^† y)_λ = S_λ^† y`. -/
noncomputable def packedSynthesisAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y : Fin (2 * L) → ℝ) (l : Λ) : Fin (fb.bandLen l) → ℂ :=
  bandSynthesisAdjoint fb l y

theorem packedSynthesisAdjoint_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y : Fin (2 * L) → ℝ) (l : Λ) :
    packedSynthesisAdjoint fb y l = bandSynthesisAdjoint fb l y := by
  rfl

/-- Multi-band real adjoint identity for `cqtAnalysis`:
`⟨T x, c⟩_ℝ = ⟨x, T^† c⟩`. -/
theorem cqtAnalysis_realAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (x : Fin (2 * L) → ℝ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    bandFamilyRealInner fb (cqtAnalysis fb x) c =
      realVecInner x (cqtAnalysisAdjoint fb c) := by
  rw [bandFamilyRealInner, cqtAnalysisAdjoint, realVecInner_sum_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [cqtAnalysis_apply]
  exact bandAnalysis_realAdjoint fb l (hM l) x (c l)

private lemma mulVec_sum {μ ν κ : Type*} [Fintype ν]
    (M : Matrix μ ν ℂ) (s : Finset κ) (f : κ → ν → ℂ) :
    M.mulVec (∑ k ∈ s, f k) = ∑ k ∈ s, M.mulVec (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Matrix.mulVec_add, ih, Finset.sum_insert hk]

private theorem packedSynthesis_eq_sum_bandPackedSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packedSynthesis fb c = ∑ l : Λ, bandPackedSynthesis fb l (c l) := by
  rw [packedSynthesis_def, mulVec_sum, ← packLinearEquiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [packLinearEquiv_symm_apply, ← bandPackedSynthesis_def]

/-- Multi-band real adjoint identity for `packedSynthesis`:
`⟨S c, y⟩ = ⟨c, S^† y⟩_ℝ`. -/
theorem packedSynthesis_realAdjoint {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) (y : Fin (2 * L) → ℝ) :
    realVecInner (packedSynthesis fb c) y =
      bandFamilyRealInner fb c (packedSynthesisAdjoint fb y) := by
  rw [packedSynthesis_eq_sum_bandPackedSynthesis, realVecInner_sum_left, bandFamilyRealInner]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact bandPackedSynthesis_realAdjoint fb l (hM l) (c l) y

/-! ### 8. Linearity of Analysis and Packed Synthesis Operators -/

theorem bandSpectrum_add {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x₁ x₂ : Fin (2 * L) → ℝ) :
    bandSpectrum fb l (x₁ + x₂) = bandSpectrum fb l x₁ + bandSpectrum fb l x₂ := by
  rw [bandSpectrum_def, bandSpectrum_def, bandSpectrum_def, fullSpectrum_add,
    Matrix.mulVec_add, Matrix.mulVec_add]

theorem bandSpectrum_smul {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (a : ℝ) (x : Fin (2 * L) → ℝ) :
    bandSpectrum fb l (a • x) = a • bandSpectrum fb l x := by
  rw [bandSpectrum_def, bandSpectrum_def, fullSpectrum_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  rfl

theorem bandAnalysis_add {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (x₁ x₂ : Fin (2 * L) → ℝ) :
    bandAnalysis fb l (x₁ + x₂) = bandAnalysis fb l x₁ + bandAnalysis fb l x₂ := by
  rw [bandAnalysis_def, bandAnalysis_def, bandAnalysis_def, bandSpectrum_add, Matrix.mulVec_add]

theorem bandAnalysis_smul {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (a : ℝ) (x : Fin (2 * L) → ℝ) :
    bandAnalysis fb l (a • x) = a • bandAnalysis fb l x := by
  rw [bandAnalysis_def, bandAnalysis_def, bandSpectrum_smul]
  change (invDftMatrix (fb.bandLen l)).mulVec ((a : ℂ) • bandSpectrum fb l x) =
    (a : ℂ) • (invDftMatrix (fb.bandLen l)).mulVec (bandSpectrum fb l x)
  exact Matrix.mulVec_smul _ (a : ℂ) _

theorem cqtAnalysis_add {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (x₁ x₂ : Fin (2 * L) → ℝ) :
    cqtAnalysis fb (x₁ + x₂) = cqtAnalysis fb x₁ + cqtAnalysis fb x₂ := by
  ext l m
  simp only [cqtAnalysis_apply, Pi.add_apply]
  exact congrFun (bandAnalysis_add fb l x₁ x₂) m

theorem cqtAnalysis_smul {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (a : ℝ) (x : Fin (2 * L) → ℝ) :
    cqtAnalysis fb (a • x) = a • cqtAnalysis fb x := by
  ext l m
  simp only [cqtAnalysis_apply, Pi.smul_apply]
  exact congrFun (bandAnalysis_smul fb l a x) m

private theorem dualRouter_add {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u₁ u₂ : Fin (fb.bandLen l) → ℂ) :
    dualRouter fb l (u₁ + u₂) = dualRouter fb l u₁ + dualRouter fb l u₂ := by
  simp only [dualRouter_eq_conjLinearOp, conjLinearOp_add]

private theorem dualRouter_smul {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (a : ℝ) (u : Fin (fb.bandLen l) → ℂ) :
    dualRouter fb l (a • u) = a • dualRouter fb l u := by
  simp only [dualRouter_eq_conjLinearOp, conjLinearOp_smul]

theorem bandPackedSynthesis_add {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (c₁ c₂ : Fin (fb.bandLen l) → ℂ) :
    bandPackedSynthesis fb l (c₁ + c₂) =
      bandPackedSynthesis fb l c₁ + bandPackedSynthesis fb l c₂ := by
  rw [bandPackedSynthesis_def, bandPackedSynthesis_def, bandPackedSynthesis_def,
    Matrix.mulVec_add, dualRouter_add, Matrix.mulVec_add, unpackSignal_add]

theorem packedSynthesis_add {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c₁ c₂ : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packedSynthesis fb (c₁ + c₂) = packedSynthesis fb c₁ + packedSynthesis fb c₂ := by
  rw [packedSynthesis_eq_sum_bandPackedSynthesis, packedSynthesis_eq_sum_bandPackedSynthesis,
    packedSynthesis_eq_sum_bandPackedSynthesis, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact bandPackedSynthesis_add fb l (c₁ l) (c₂ l)

private theorem packedSynthesis_smul {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (a : ℝ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packedSynthesis fb (a • c) = a • packedSynthesis fb c := by
  have hmul : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ),
      M.mulVec (a • v) = a • M.mulVec v := fun M v ↦ Matrix.mulVec_smul M (a : ℂ) v
  rw [packedSynthesis_eq_sum_bandPackedSynthesis, packedSynthesis_eq_sum_bandPackedSynthesis,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [bandPackedSynthesis_def, bandPackedSynthesis_def, Pi.smul_apply, hmul, dualRouter_smul, hmul,
    unpackSignal_smul]

/-! ### 9. Reconstruction SNR and Differentiable Round-Trip Backpropagation -/

/-- The squared Euclidean norm `‖x‖_2^2 = ⟨x, x⟩ = ∑_j x_j^2` of a real signal `x ∈ ℝ^n`. -/
def signalSqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  realVecInner x x

theorem signalSqNorm_def {n : ℕ} (x : Fin n → ℝ) :
    signalSqNorm x = realVecInner x x := by
  rfl

@[simp, grind =]
theorem signalSqNorm_apply {n : ℕ} (x : Fin n → ℝ) :
    signalSqNorm x = ∑ j : Fin n, x j * x j := by
  rfl

theorem signalSqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ signalSqNorm x :=
  realVecInner_self_nonneg x

theorem signalSqNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) :
    signalSqNorm x = 0 ↔ x = 0 :=
  realVecInner_self_eq_zero_iff x

/-- Expansion of the squared Euclidean norm of a sum:
`‖x + y‖_2^2 = ‖x‖_2^2 + 2 ⟨x, y⟩ + ‖y‖_2^2`. -/
theorem signalSqNorm_add {n : ℕ} (x y : Fin n → ℝ) :
    signalSqNorm (x + y) = signalSqNorm x + 2 * realVecInner x y + signalSqNorm y := by
  simp only [signalSqNorm, realVecInner_add_left, realVecInner_add_right,
    realVecInner_comm y x]
  ring

/-- The reconstruction signal-to-noise ratio (SNR) in decibels (Section 5.1, line 550):
`10 log₁₀(‖x‖_2^2 / ‖x - x̂‖_2^2)`. -/
noncomputable def reconstructionSNR {n : ℕ} (x xHat : Fin n → ℝ) : ℝ :=
  10 * Real.log (signalSqNorm x / signalSqNorm (x - xHat)) / Real.log 10

theorem reconstructionSNR_def {n : ℕ} (x xHat : Fin n → ℝ) :
    reconstructionSNR x xHat =
      10 * Real.log (signalSqNorm x / signalSqNorm (x - xHat)) / Real.log 10 := by
  rfl

/-- Base-10 logarithm form of `reconstructionSNR`:
`reconstructionSNR x xHat = 10 * log₁₀(‖x‖_2^2 / ‖x - x̂‖_2^2)`. -/
theorem reconstructionSNR_eq_logb {n : ℕ} (x xHat : Fin n → ℝ) :
    reconstructionSNR x xHat =
      10 * Real.logb 10 (signalSqNorm x / signalSqNorm (x - xHat)) := by
  rw [reconstructionSNR_def, Real.logb, mul_div_assoc]

/-- The differentiable round-trip squared-error loss `L(x) = (1 / 2) ‖S(T x) - y‖_2^2` against a
target waveform `y ∈ ℝ^{2L}` (Section 5.2, line 583). -/
noncomputable def roundTripSquaredLoss {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : Fin (2 * L) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * signalSqNorm (packedSynthesis fb (cqtAnalysis fb x) - y)

theorem roundTripSquaredLoss_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : Fin (2 * L) → ℝ) :
    roundTripSquaredLoss fb y x =
      (2 : ℝ)⁻¹ * signalSqNorm (packedSynthesis fb (cqtAnalysis fb x) - y) := by
  rfl

theorem roundTripSquaredLoss_nonneg {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (y x : Fin (2 * L) → ℝ) :
    0 ≤ roundTripSquaredLoss fb y x := by
  rw [roundTripSquaredLoss]
  exact mul_nonneg (by norm_num) (signalSqNorm_nonneg _)

/-- The round-trip backpropagation gradient `∇_x L(x) = T^†(S^†(S(T x) - y)) ∈ ℝ^{2L}` computed by
chaining the explicit synthesis and analysis real adjoints (Section 5.2, lines 583–586). -/
noncomputable def roundTripBackpropGrad {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (y x : Fin (2 * L) → ℝ) : Fin (2 * L) → ℝ :=
  cqtAnalysisAdjoint fb (packedSynthesisAdjoint fb (packedSynthesis fb (cqtAnalysis fb x) - y))

theorem roundTripBackpropGrad_def {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (y x : Fin (2 * L) → ℝ) :
    roundTripBackpropGrad fb y x =
      cqtAnalysisAdjoint fb
        (packedSynthesisAdjoint fb (packedSynthesis fb (cqtAnalysis fb x) - y)) := by
  rfl

/-- Exact quadratic perturbation identity for the differentiable round-trip squared-error loss:
`L(x + δ) - L(x) = ⟨roundTripBackpropGrad fb y x, δ⟩ + (1 / 2) ‖S(T δ)‖_2^2`,
confirming that `roundTripBackpropGrad fb y x = T^†(S^†(S(T x) - y))` is the exact gradient of
`roundTripSquaredLoss fb y` at `x`. -/
theorem roundTripSquaredLoss_expansion {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (y x δ : Fin (2 * L) → ℝ) :
    roundTripSquaredLoss fb y (x + δ) - roundTripSquaredLoss fb y x =
      realVecInner (roundTripBackpropGrad fb y x) δ +
        (2 : ℝ)⁻¹ * signalSqNorm (packedSynthesis fb (cqtAnalysis fb δ)) := by
  set r := packedSynthesis fb (cqtAnalysis fb x) - y
  set d := packedSynthesis fb (cqtAnalysis fb δ)
  have hlin : packedSynthesis fb (cqtAnalysis fb (x + δ)) - y = r + d := by
    rw [cqtAnalysis_add, packedSynthesis_add]
    ext j
    simp [r, d, sub_add_eq_add_sub]
  have hgrad : realVecInner r d = realVecInner (roundTripBackpropGrad fb y x) δ := by
    rw [realVecInner_comm r d, packedSynthesis_realAdjoint fb hM,
      cqtAnalysis_realAdjoint fb hM, realVecInner_comm, roundTripBackpropGrad]
  rw [roundTripSquaredLoss, roundTripSquaredLoss, hlin, signalSqNorm_add, hgrad]
  ring

/-- The continuous linear functional `δ ↦ ⟨roundTripBackpropGrad fb y x, δ⟩` giving the Fréchet
derivative of `roundTripSquaredLoss fb y` at `x`. -/
noncomputable def roundTripBackpropGradCLM {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (y x : Fin (2 * L) → ℝ) : (Fin (2 * L) → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun δ ↦ realVecInner (roundTripBackpropGrad fb y x) δ
     map_add' := fun δ₁ δ₂ ↦ realVecInner_add_right _ δ₁ δ₂
     map_smul' := fun c δ ↦ by simp [realVecInner_smul_right] } :
    (Fin (2 * L) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp, grind =]
theorem roundTripBackpropGradCLM_apply {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (y x δ : Fin (2 * L) → ℝ) :
    roundTripBackpropGradCLM fb y x δ = realVecInner (roundTripBackpropGrad fb y x) δ := by
  rfl

/-- Fréchet differentiability of the round-trip squared-error loss `L(x) = (1 / 2) ‖S(T x) - y‖_2^2`
with derivative `roundTripBackpropGradCLM fb y x` induced by `T^† ∘ S^†`. -/
theorem hasFDerivAt_roundTripSquaredLoss {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hM : ∀ l : Λ, 0 < fb.bandLen l)
    (y x : Fin (2 * L) → ℝ) :
    HasFDerivAt (roundTripSquaredLoss fb y) (roundTripBackpropGradCLM fb y x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  let A : (Fin (2 * L) → ℝ) →L[ℝ] (Fin (2 * L) → ℝ) :=
    ({ toFun := fun δ ↦ packedSynthesis fb (cqtAnalysis fb δ)
       map_add' := fun δ₁ δ₂ ↦ by rw [cqtAnalysis_add, packedSynthesis_add]
       map_smul' := fun c δ ↦ by simp [cqtAnalysis_smul, packedSynthesis_smul] } :
      (Fin (2 * L) → ℝ) →ₗ[ℝ] (Fin (2 * L) → ℝ)).toContinuousLinearMap
  intro c hc
  set C : ℝ := (L : ℝ) * ‖A‖ ^ 2
  have hC1 : 0 < C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin (2 * L) → ℝ) (div_pos hc hC1)] with δ hδ
  rw [Metric.mem_ball, dist_zero_right] at hδ
  have hexp : roundTripSquaredLoss fb y (x + δ) - roundTripSquaredLoss fb y x -
      roundTripBackpropGradCLM fb y x δ = (2 : ℝ)⁻¹ * signalSqNorm (A δ) := by
    rw [roundTripSquaredLoss_expansion fb hM y x δ, roundTripBackpropGradCLM_apply]
    change _ = (2 : ℝ)⁻¹ * signalSqNorm (packedSynthesis fb (cqtAnalysis fb δ))
    ring
  rw [hexp, Real.norm_of_nonneg (mul_nonneg (by norm_num) (signalSqNorm_nonneg _))]
  have hsq : signalSqNorm (A δ) ≤ ((2 * L : ℕ) : ℝ) * ‖A δ‖ ^ 2 := by
    rw [signalSqNorm_apply]
    calc ∑ j : Fin (2 * L), A δ j * A δ j
        ≤ ∑ _j : Fin (2 * L), ‖A δ‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (A δ) j) 2
      _ = ((2 * L : ℕ) : ℝ) * ‖A δ‖ ^ 2 := by simp
  have hA : ‖A δ‖ ^ 2 ≤ (‖A‖ * ‖δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm δ) 2
  have h2L : (2 : ℝ)⁻¹ * ((2 * L : ℕ) : ℝ) = (L : ℝ) := by push_cast; ring
  have hCδ : C * ‖δ‖ ≤ c := by
    have h1 : (C + 1) * ‖δ‖ < c := (lt_div_iff₀' hC1).mp hδ
    nlinarith [norm_nonneg δ]
  calc (2 : ℝ)⁻¹ * signalSqNorm (A δ)
      ≤ (2 : ℝ)⁻¹ * (((2 * L : ℕ) : ℝ) * ‖A δ‖ ^ 2) := by gcongr
    _ = (L : ℝ) * ‖A δ‖ ^ 2 := by rw [← mul_assoc, h2L]
    _ ≤ (L : ℝ) * (‖A‖ * ‖δ‖) ^ 2 := by gcongr
    _ = (C * ‖δ‖) * ‖δ‖ := by simp only [C]; ring
    _ ≤ c * ‖δ‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg δ)

end Papers.arxiv_2609_29119

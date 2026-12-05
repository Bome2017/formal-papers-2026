module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Carenini, Leonardo Franchi, "A
   strengthening of Chang's lemma", arXiv:2605.07916, https://arxiv.org/abs/2605.07916. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-Field Fourier Analysis, Coset Fibers, and Conditional Expectation Setup

This module provides under standard Lean axioms the foundational finite-field harmonic
analysis, orthogonal complement and coset-fiber calculus, uniform subset conditional expectations,
and normalized coset-weight partition-of-unity infrastructure for Carenini and Franchi (*A
strengthening of Chang's lemma*, `arXiv:2605.07916`).

## Main declarations

* `Papers.arxiv_2605_07916.fpInner`, `Papers.arxiv_2605_07916.fpChar`,
  `Papers.arxiv_2605_07916.fpCharAddEquiv`, `Papers.arxiv_2605_07916.fpChar_orthonormal`:
  canonical dot-product pairing on $\mathbb{F}_p^n$, additive characters
  $\chi_\xi(x) = \omega^{\langle \xi, x \rangle}$, Pontryagin dual equivalence, and $L^2$
  character orthonormality.
* `Papers.arxiv_2605_07916.fpFourier`, `Papers.arxiv_2605_07916.sum_norm_fpFourier_sq`,
  `Papers.arxiv_2605_07916.fpFourier_mul`, `Papers.arxiv_2605_07916.fpIndicator`,
  `Papers.arxiv_2605_07916.fpLargeSpectrum`, `Papers.arxiv_2605_07916.card_fpLargeSpectrum_le`:
  expectation-normalized Fourier transform, Parseval identity, dual convolution formula, subset
  indicator, strict $\varepsilon$-large spectrum, and Parseval cardinality bound.
* `Papers.arxiv_2605_07916.orthogonalSubspace`, `Papers.arxiv_2605_07916.cosetFiber`,
  `Papers.arxiv_2605_07916.finrank_add_finrank_orthogonalSubspace`,
  `Papers.arxiv_2605_07916.finrank_quotient_eq_sub`,
  `Papers.arxiv_2605_07916.finrank_sup_span_singleton_of_notMem`,
  `Papers.arxiv_2605_07916.finrank_sup_span_singleton_sub_of_notMem`,
  `Papers.arxiv_2605_07916.expect_quotient_expect_cosetFiber`,
  `Papers.arxiv_2605_07916.expect_cosetFiber_star_fpChar_eq_zero`,
  `Papers.arxiv_2605_07916.forall_notMem_coset_bound_iff_subset`,
  `Papers.arxiv_2605_07916.expect_norm_expect_cosetFiber_mono`:
  dot-product orthogonal complement $V^\perp$, coset fibers $y + V^\perp$, complementary dimension
  and biduality identities, one-step span dimension lemmas, quotient-fiber tower law, character
  vanishing off $W^\perp$, coset-form spectrum equivalence, and fiberwise monotonicity under
  subspace enlargement.
* `Papers.arxiv_2605_07916.uniformMass`, `Papers.arxiv_2605_07916.subsetProb`,
  `Papers.arxiv_2605_07916.condExpectMu`, `Papers.arxiv_2605_07916.cosetWeight`:
  uniform probability mass $\mu_S$, event probability $\mu_S(E)$, fiber conditional expectation
  $\mathbb{E}_{x \sim \mu_A \mid F} f(x)$, and normalized coset indicator weights
  $|\mathbb{F}_p^n / V^\perp|\,\mathbf{1}_{y + V^\perp}(x)$ forming a Fourier-supported
  partition of unity.

## Source correspondence

* `main.tex`:
  - Section 1 (lines 243–279): `fpInner`, `fpChar`, `fpChar_orthonormal`, `fpFourier`,
    `fpIndicator`, `fpLargeSpectrum`, `card_fpLargeSpectrum_le`.
  - Section 1.1 (lines 283–312, 332): `orthogonalSubspace`, `cosetFiber`,
    `finrank_add_finrank_orthogonalSubspace`, `finrank_quotient_eq_sub`,
    `expect_quotient_expect_cosetFiber`, `expect_cosetFiber_star_fpChar_eq_zero`,
    `forall_notMem_coset_bound_iff_subset`, `expect_norm_expect_cosetFiber_mono`.
  - Section 2 (lines 429–445, 509, 610): `uniformMass`, `subsetProb`, `condExpectMu`,
    `subsetProb_mul_condExpectMu_star_fpChar`, `sum_subsetProb_norm_condExpectMu_eq`,
    `finrank_sup_span_singleton_of_notMem`, `finrank_sup_span_singleton_sub_of_notMem`.
  - Section 4 (lines 1025–1047): `cosetWeight`, `cosetWeight_nonneg`,
    `expect_cosetWeight_eq_one`, `support_fpFourier_cosetWeight_subset`,
    `expect_quotient_cosetWeight_eq_one`, `expect_norm_expect_subset_cosetWeight_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2605_07916

/-! ### Characters, Fourier Transform, Indicator, and Large Spectrum on `Fin n → ZMod p` -/

/-- Standard coordinate dot-product pairing $\langle \xi, x \rangle = \sum_{i=1}^n \xi_i x_i$ on
$\mathbb{F}_p^n$. -/
def fpInner {p n : ℕ} (ξ x : Fin n → ZMod p) : ZMod p :=
  dotProduct ξ x

/-- Function-level definitional unfolding of `fpInner`. -/
theorem fpInner_def {p n : ℕ} (ξ : Fin n → ZMod p) :
    fpInner ξ = fun x ↦ dotProduct ξ x := rfl

/-- Pointwise evaluation of `fpInner` as `dotProduct`. -/
@[simp, grind =]
theorem fpInner_apply {p n : ℕ} (ξ x : Fin n → ZMod p) :
    fpInner ξ x = dotProduct ξ x := rfl

/-- Additive character $\chi_\xi \colon \mathbb{F}_p^n \to \mathbb{C}$ associated to a frequency
vector $\xi \in \mathbb{F}_p^n$ via $\chi_\xi(x) = \omega^{\langle \xi, x \rangle}$. -/
noncomputable def fpChar {p n : ℕ} [NeZero p] (ξ : Fin n → ZMod p) :
    AddChar (Fin n → ZMod p) ℂ where
  toFun x := ZMod.stdAddChar (dotProduct ξ x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [dotProduct_add, AddChar.map_add_eq_mul]

/-- Coercion unfolding of `fpChar`. -/
theorem fpChar_def {p n : ℕ} [NeZero p] (ξ : Fin n → ZMod p) :
    (fpChar ξ : (Fin n → ZMod p) → ℂ) = fun x ↦ ZMod.stdAddChar (dotProduct ξ x) := rfl

/-- Pointwise evaluation of `fpChar`. -/
@[simp, grind =]
theorem fpChar_apply {p n : ℕ} [NeZero p] (ξ x : Fin n → ZMod p) :
    fpChar ξ x = ZMod.stdAddChar (dotProduct ξ x) := rfl

/-- The zero frequency maps to the trivial additive character. -/
@[simp]
theorem fpChar_zero {p n : ℕ} [NeZero p] :
    fpChar (0 : Fin n → ZMod p) = 0 := by
  ext x
  simp

/-- Frequency addition corresponds to character addition (pointwise multiplication). -/
theorem fpChar_add {p n : ℕ} [NeZero p] (ξ η : Fin n → ZMod p) :
    fpChar (ξ + η) = fpChar ξ + fpChar η := by
  ext x
  rw [fpChar_apply, add_dotProduct, AddChar.map_add_eq_mul, AddChar.add_apply,
    fpChar_apply, fpChar_apply]

/-- Frequency negation corresponds to character negation (pointwise conjugation). -/
theorem fpChar_neg {p n : ℕ} [NeZero p] (ξ : Fin n → ZMod p) :
    fpChar (-ξ) = -fpChar ξ := by
  ext x
  rw [fpChar_apply, neg_dotProduct, AddChar.neg_apply, fpChar_apply, dotProduct_neg]

/-- Explicit complex exponential formula $\chi_\xi(x) = \exp(2\pi i \langle \xi, x \rangle / p)$. -/
theorem fpChar_eq_exp {p n : ℕ} [NeZero p] (ξ x : Fin n → ZMod p) :
    fpChar ξ x =
      Complex.exp (2 * Real.pi * Complex.I * ((dotProduct ξ x).val : ℂ) / p) := by
  rw [fpChar_apply]
  have hcast : (((dotProduct ξ x).val : ℤ) : ZMod p) = dotProduct ξ x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hcast, ZMod.stdAddChar_coe, Int.cast_natCast]

/-- Distinct frequency vectors define distinct additive characters on `Fin n → ZMod p`. -/
theorem fpChar_injective {p n : ℕ} [NeZero p] :
    Function.Injective (fpChar (p := p) (n := n)) := by
  intro ξ η h
  ext i
  have hi : fpChar ξ (Pi.single i 1) = fpChar η (Pi.single i 1) :=
    congrArg (fun χ : AddChar (Fin n → ZMod p) ℂ ↦ χ (Pi.single i 1)) h
  simp only [fpChar_apply, dotProduct_single, mul_one] at hi
  exact ZMod.injective_stdAddChar hi

/-- The frequency-to-character map `fpChar` is bijective onto `AddChar (Fin n → ZMod p) ℂ`. -/
theorem fpChar_bijective {p n : ℕ} [NeZero p] :
    Function.Bijective (fpChar (p := p) (n := n)) :=
  (Fintype.bijective_iff_injective_and_card fpChar).mpr
    ⟨fpChar_injective, AddChar.card_eq.symm⟩

/-- Additive isomorphism identifying `Fin n → ZMod p` with its Pontryagin dual
`AddChar (Fin n → ZMod p) ℂ` via `fpChar`. -/
noncomputable def fpCharAddEquiv {p n : ℕ} [NeZero p] :
    (Fin n → ZMod p) ≃+ AddChar (Fin n → ZMod p) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := fpChar
       map_zero' := fpChar_zero
       map_add' := fpChar_add } : (Fin n → ZMod p) →+ AddChar (Fin n → ZMod p) ℂ)
    fpChar_bijective

/-- Forward evaluation of `fpCharAddEquiv` agrees with `fpChar`. -/
@[simp, grind =]
theorem fpCharAddEquiv_apply {p n : ℕ} [NeZero p] (ξ : Fin n → ZMod p) :
    fpCharAddEquiv ξ = fpChar ξ := rfl

/-- Left-inverse simplification for `fpCharAddEquiv.symm` on `fpChar ξ`. -/
@[simp, grind =]
theorem fpCharAddEquiv_symm_apply {p n : ℕ} [NeZero p] (ξ : Fin n → ZMod p) :
    fpCharAddEquiv.symm (fpChar ξ) = ξ :=
  fpCharAddEquiv.symm_apply_apply ξ

/-- Right-inverse simplification applying `fpChar` to `fpCharAddEquiv.symm χ`. -/
@[simp, grind =]
theorem fpChar_fpCharAddEquiv_symm {p n : ℕ} [NeZero p]
    (χ : AddChar (Fin n → ZMod p) ℂ) :
    fpChar (fpCharAddEquiv.symm χ) = χ :=
  fpCharAddEquiv.apply_symm_apply χ

/-- Orthonormality of the character basis $\{\chi_\xi : \xi \in \mathbb{F}_p^n\}$ with respect to
uniform expectation on `Fin n → ZMod p`. -/
theorem fpChar_orthonormal {p n : ℕ} [NeZero p] (ξ η : Fin n → ZMod p) :
    (𝔼 x : Fin n → ZMod p, fpChar ξ x * star (fpChar η x)) = if ξ = η then 1 else 0 := by
  have hterm : ∀ x : Fin n → ZMod p,
      fpChar ξ x * star (fpChar η x) = (fpChar ξ - fpChar η) x := fun x ↦ by
    rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, RCLike.star_def]
  simp_rw [hterm]
  rw [AddChar.expect_eq_ite]
  by_cases h : ξ = η
  · subst h; simp
  · have hne : fpChar ξ - fpChar η ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ h (fpChar_injective heq)
    simp [h, hne]

/-- Expectation-normalized Fourier transform
$\widehat{f}(\xi) = \mathbb{E}_x f(x)\,\overline{\chi_\xi(x)}$ on `Fin n → ZMod p`. -/
noncomputable def fpFourier {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (ξ : Fin n → ZMod p) : ℂ :=
  𝔼 x : Fin n → ZMod p, f x * star (fpChar ξ x)

/-- Function-level definitional unfolding of `fpFourier`. -/
theorem fpFourier_def {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    fpFourier f = fun ξ ↦ 𝔼 x : Fin n → ZMod p, f x * star (fpChar ξ x) := rfl

/-- Pointwise evaluation of `fpFourier`. -/
@[simp, grind =]
theorem fpFourier_apply {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (ξ : Fin n → ZMod p) :
    fpFourier f ξ = 𝔼 x : Fin n → ZMod p, f x * star (fpChar ξ x) := rfl

/-- Bridge identifying `fpFourier f ξ` with `AddChar.fourierTransform f (fpChar ξ)`. -/
theorem fpFourier_eq_fourierTransform {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (ξ : Fin n → ZMod p) :
    fpFourier f ξ = AddChar.fourierTransform f (fpChar ξ) := by
  rw [fpFourier_apply, AddChar.fourierTransform_apply]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [(fpChar ξ).map_neg_eq_conj, RCLike.star_def]

/-- Expectation-normalized Parseval identity on `Fin n → ZMod p`:
$\sum_{\xi} \|\widehat{f}(\xi)\|^2 = \mathbb{E}_x \|f(x)\|^2$. -/
theorem sum_norm_fpFourier_sq {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    (∑ ξ : Fin n → ZMod p, ‖fpFourier f ξ‖ ^ 2) = 𝔼 x : Fin n → ZMod p, ‖f x‖ ^ 2 := by
  rw [AddChar.expect_norm_sq_eq_sum_fourierTransform f]
  refine Fintype.sum_equiv fpCharAddEquiv.toEquiv _ _ fun ξ ↦ ?_
  change ‖fpFourier f ξ‖ ^ 2 = ‖AddChar.fourierTransform f (fpChar ξ)‖ ^ 2
  rw [fpFourier_eq_fourierTransform]

/-- Dual convolution formula on `Fin n → ZMod p`:
$\widehat{f \cdot g}(\xi) = \sum_\eta \widehat{f}(\eta)\,\widehat{g}(\xi - \eta)$. -/
theorem fpFourier_mul {p n : ℕ} [NeZero p] (f g : (Fin n → ZMod p) → ℂ)
    (ξ : Fin n → ZMod p) :
    fpFourier (f * g) ξ =
      ∑ η : Fin n → ZMod p, fpFourier f η * fpFourier g (ξ - η) := by
  rw [fpFourier_eq_fourierTransform, AddChar.fourierTransform_mul]
  refine (Fintype.sum_equiv fpCharAddEquiv.toEquiv _ _ fun η ↦ ?_).symm
  change fpFourier f η * fpFourier g (ξ - η) =
    AddChar.fourierTransform f (fpChar η) * AddChar.fourierTransform g (fpChar ξ - fpChar η)
  rw [fpFourier_eq_fourierTransform, fpFourier_eq_fourierTransform,
    sub_eq_add_neg, sub_eq_add_neg, fpChar_add, fpChar_neg]

/-- Complex-valued indicator function $\mathbf{1}_A \colon G \to \mathbb{C}$ of a finite subset
$A \subseteq G$. -/
noncomputable def fpIndicator {G : Type*} (A : Finset G) : G → ℂ :=
  (A : Set G).indicator 1

/-- Definitional unfolding of `fpIndicator` as `Set.indicator`. -/
theorem fpIndicator_def {G : Type*} (A : Finset G) :
    fpIndicator A = (A : Set G).indicator 1 := rfl

/-- Evaluation of `fpIndicator A` at a member of `A`. -/
@[simp]
theorem fpIndicator_of_mem {G : Type*} {A : Finset G} {x : G} (hx : x ∈ A) :
    fpIndicator A x = 1 :=
  Set.indicator_of_mem (Finset.mem_coe.mpr hx) 1

/-- Evaluation of `fpIndicator A` outside `A`. -/
@[simp]
theorem fpIndicator_of_notMem {G : Type*} {A : Finset G} {x : G} (hx : x ∉ A) :
    fpIndicator A x = 0 :=
  Set.indicator_of_notMem (by simpa using hx) 1

/-- Idempotence of `fpIndicator A` under pointwise multiplication. -/
theorem fpIndicator_mul_self {G : Type*} (A : Finset G) (x : G) :
    fpIndicator A x * fpIndicator A x = fpIndicator A x := by
  classical
  by_cases hx : x ∈ A <;> simp [hx]

/-- Complex conjugation leaves `fpIndicator A` invariant. -/
@[simp]
theorem star_fpIndicator {G : Type*} (A : Finset G) (x : G) :
    star (fpIndicator A x) = fpIndicator A x := by
  classical
  by_cases hx : x ∈ A <;> simp [hx]

/-- Pointwise unit norm bound $\|\mathbf{1}_A(x)\| \le 1$. -/
theorem norm_fpIndicator_le_one {G : Type*} (A : Finset G) (x : G) :
    ‖fpIndicator A x‖ ≤ 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [hx]

/-- Uniform expectation of `fpIndicator A` equals the subset density `A.dens`. -/
theorem expect_fpIndicator_eq_dens {G : Type*} [Fintype G] (A : Finset G) :
    (𝔼 x : G, fpIndicator A x) = (A.dens : ℂ) := by
  classical
  cases isEmpty_or_nonempty G
  · simp [Subsingleton.elim A ∅]
  · rw [Fintype.expect_eq_sum_div_card, Finset.nnratCast_dens]
    congr 1
    have hite : ∀ x : G, fpIndicator A x = if x ∈ A then 1 else 0 := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [hite]
    simp

/-- Uniform expectation of `‖fpIndicator A x‖ ^ 2` equals the real subset density `A.dens`. -/
theorem expect_norm_fpIndicator_sq_eq_dens {G : Type*} [Fintype G] (A : Finset G) :
    (𝔼 x : G, ‖fpIndicator A x‖ ^ 2) = (A.dens : ℝ) := by
  classical
  cases isEmpty_or_nonempty G
  · simp [Subsingleton.elim A ∅]
  · rw [Fintype.expect_eq_sum_div_card, Finset.nnratCast_dens]
    congr 1
    have hite : ∀ x : G, ‖fpIndicator A x‖ ^ 2 = if x ∈ A then 1 else 0 := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
    simp_rw [hite]
    simp

/-- Strict $\varepsilon$-large Fourier spectrum
$\mathrm{Spec}_\varepsilon(A) = \{\xi \in \mathbb{F}_p^n :
\|\widehat{\mathbf{1}_A}(\xi)\| > \varepsilon\,\mathrm{dens}(A)\}$. -/
noncomputable def fpLargeSpectrum {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (ε : ℝ) : Finset (Fin n → ZMod p) :=
  Finset.univ.filter fun ξ ↦ ε * (A.dens : ℝ) < ‖fpFourier (fpIndicator A) ξ‖

/-- Definitional unfolding of `fpLargeSpectrum`. -/
theorem fpLargeSpectrum_def {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (ε : ℝ) :
    fpLargeSpectrum A ε =
      Finset.univ.filter fun ξ ↦ ε * (A.dens : ℝ) < ‖fpFourier (fpIndicator A) ξ‖ := rfl

/-- Membership characterization for `fpLargeSpectrum`. -/
@[simp, grind =]
theorem mem_fpLargeSpectrum_iff {p n : ℕ} [NeZero p]
    {A : Finset (Fin n → ZMod p)} {ε : ℝ} {ξ : Fin n → ZMod p} :
    ξ ∈ fpLargeSpectrum A ε ↔ ε * (A.dens : ℝ) < ‖fpFourier (fpIndicator A) ξ‖ := by
  rw [fpLargeSpectrum_def, Finset.mem_filter]
  simp

/-- Parseval cardinality bound $|\mathrm{Spec}_\varepsilon(A)| \le \varepsilon^{-2}\alpha^{-1}$ for
any non-empty subset $A \subseteq \mathbb{F}_p^n$ and $\varepsilon > 0$. -/
theorem card_fpLargeSpectrum_le {p n : ℕ} [NeZero p]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (#(fpLargeSpectrum A ε) : ℝ) ≤ ε⁻¹ ^ 2 * (A.dens : ℝ)⁻¹ := by
  have hα : 0 < (A.dens : ℝ) := by exact_mod_cast hA.dens_pos
  have hεα : 0 < ε * (A.dens : ℝ) := mul_pos hε hα
  have hsum : (#(fpLargeSpectrum A ε) : ℝ) * (ε * (A.dens : ℝ)) ^ 2 ≤ (A.dens : ℝ) := by
    calc (#(fpLargeSpectrum A ε) : ℝ) * (ε * (A.dens : ℝ)) ^ 2
        = ∑ _ξ ∈ fpLargeSpectrum A ε, (ε * (A.dens : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ fpLargeSpectrum A ε, ‖fpFourier (fpIndicator A) ξ‖ ^ 2 := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          exact pow_le_pow_left₀ hεα.le (mem_fpLargeSpectrum_iff.mp hξ).le 2
      _ ≤ ∑ ξ : Fin n → ZMod p, ‖fpFourier (fpIndicator A) ξ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x : Fin n → ZMod p, ‖fpIndicator A x‖ ^ 2 :=
          sum_norm_fpFourier_sq (fpIndicator A)
      _ = (A.dens : ℝ) := expect_norm_fpIndicator_sq_eq_dens A
  have hsq_pos : 0 < (ε * (A.dens : ℝ)) ^ 2 := sq_pos_of_pos hεα
  rw [← le_div_iff₀ hsq_pos] at hsum
  refine hsum.trans_eq ?_
  field_simp [hε.ne', hα.ne']

/-! ### Orthogonal Complement `orthogonalSubspace` and Coset Fibers `cosetFiber` -/

/-- Dot-product orthogonal complement $V^\perp = \{x \in \mathbb{F}_p^n :
\forall \xi \in V,\; \langle x, \xi \rangle = 0\}$ of a linear subspace
$V \le \mathbb{F}_p^n$. -/
def orthogonalSubspace {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {x | ∀ ξ ∈ V, dotProduct x ξ = 0}
  zero_mem' ξ _ := zero_dotProduct ξ
  add_mem' {x y} hx hy ξ hξ := by rw [add_dotProduct, hx ξ hξ, hy ξ hξ, add_zero]
  smul_mem' c {x} hx ξ hξ := by rw [smul_dotProduct, hx ξ hξ, smul_eq_mul, mul_zero]

/-- Carrier unfolding of `orthogonalSubspace`. -/
theorem orthogonalSubspace_def {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    (orthogonalSubspace V : Set (Fin n → ZMod p)) = {x | ∀ ξ ∈ V, dotProduct x ξ = 0} := rfl

/-- Membership characterization for `orthogonalSubspace`. -/
@[simp, grind =]
theorem mem_orthogonalSubspace_iff {p n : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {x : Fin n → ZMod p} :
    x ∈ orthogonalSubspace V ↔ ∀ ξ ∈ V, dotProduct x ξ = 0 := Iff.rfl

/-- The orthogonal complement of the zero subspace is the full space. -/
@[simp]
theorem orthogonalSubspace_bot {p n : ℕ} [Fact p.Prime] :
    orthogonalSubspace (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) = ⊤ := by
  ext x
  simp

/-- The orthogonal complement of the full space is the zero subspace. -/
@[simp]
theorem orthogonalSubspace_top {p n : ℕ} [Fact p.Prime] :
    orthogonalSubspace (⊤ : Submodule (ZMod p) (Fin n → ZMod p)) = ⊥ := by
  ext x
  simp only [mem_orthogonalSubspace_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ξ ↦ by rw [hx, zero_dotProduct]⟩
  simpa using hx (Pi.single i 1)

/-- Inclusion-reversing monotonicity of `orthogonalSubspace`. -/
theorem orthogonalSubspace_antitone {p n : ℕ} [Fact p.Prime] :
    Antitone (orthogonalSubspace (p := p) (n := n)) :=
  fun _ _ hUV _ hx ξ hξ ↦ hx ξ (hUV hξ)

/-- The orthogonal complement of a sum of subspaces is the intersection of their orthogonal
complements: $(U + V)^\perp = U^\perp \cap V^\perp$. -/
theorem orthogonalSubspace_sup {p n : ℕ} [Fact p.Prime]
    (U V : Submodule (ZMod p) (Fin n → ZMod p)) :
    orthogonalSubspace (U ⊔ V) = orthogonalSubspace U ⊓ orthogonalSubspace V := by
  ext x
  simp only [mem_orthogonalSubspace_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun ξ hξ ↦ h ξ (Submodule.mem_sup_left hξ),
    fun ξ hξ ↦ h ξ (Submodule.mem_sup_right hξ)⟩, fun ⟨hU, hV⟩ ξ hξ ↦ ?_⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hξ
  rw [dotProduct_add, hU u hu, hV v hv, add_zero]

private def dotDualMap {p n : ℕ} [Fact p.Prime] :
    (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Fin n → ZMod p) where
  toFun x :=
    { toFun := fun y ↦ dotProduct x y
      map_add' := fun y z ↦ dotProduct_add x y z
      map_smul' := fun c y ↦ by simp [dotProduct_smul] }
  map_add' x y := by ext z; simp [add_dotProduct]
  map_smul' c x := by ext z; simp [smul_dotProduct]

private theorem dotDualMap_surjective {p n : ℕ} [Fact p.Prime] :
    Function.Surjective (dotDualMap (p := p) (n := n)) := by
  have hinj : Function.Injective (dotDualMap (p := p) (n := n)) := by
    rw [← LinearMap.ker_eq_bot]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_bot]
    refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx y ↦ by simp [dotDualMap, hx]⟩
    simpa [dotDualMap] using hx (Pi.single i 1)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm)).mp hinj

/-- Complementary dimension identity $\dim(V) + \dim(V^\perp) = n$ on $\mathbb{F}_p^n$. -/
theorem finrank_add_finrank_orthogonalSubspace {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) V + Module.finrank (ZMod p) (orthogonalSubspace V) = n := by
  let Φ : (Fin n → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) V :=
    (LinearMap.dualMap V.subtype).comp dotDualMap
  have hker : LinearMap.ker Φ = orthogonalSubspace V := by
    ext x
    simp [Φ, dotDualMap, LinearMap.ext_iff]
  have hsurj : Function.Surjective Φ := by
    intro f
    obtain ⟨g, hg⟩ := f.exists_extend
    obtain ⟨x, rfl⟩ := dotDualMap_surjective g
    exact ⟨x, hg⟩
  have hrange : Module.finrank (ZMod p) (LinearMap.range Φ) = Module.finrank (ZMod p) V := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker, Module.finrank_fin_fun] at hrn
  exact hrn

/-- Quotient dimension identity $\dim(\mathbb{F}_p^n / V^\perp) = \dim(V)$. -/
theorem finrank_quotient_orthogonalSubspace {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ orthogonalSubspace V) =
      Module.finrank (ZMod p) V := by
  have hq := Submodule.finrank_quotient_add_finrank (orthogonalSubspace V)
  rw [Module.finrank_fin_fun] at hq
  have ho := finrank_add_finrank_orthogonalSubspace V
  omega

/-- Quotient dimension identity $\dim(\mathbb{F}_p^n / W) = n - \dim(W)$. -/
theorem finrank_quotient_eq_sub {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ W) = n - Module.finrank (ZMod p) W := by
  have hq := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at hq
  omega

/-- Double orthogonal complement involutivity $(V^\perp)^\perp = V$. -/
@[simp]
theorem orthogonalSubspace_orthogonalSubspace {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) :
    orthogonalSubspace (orthogonalSubspace V) = V := by
  have hle : V ≤ orthogonalSubspace (orthogonalSubspace V) := fun v hv x hx ↦ by
    rw [dotProduct_comm, hx v hv]
  have h1 := finrank_add_finrank_orthogonalSubspace V
  have h2 := finrank_add_finrank_orthogonalSubspace (orthogonalSubspace V)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Adding a single vector $\xi \notin V$ increases `Module.finrank` over $\mathbb{F}_p$ by $1$. -/
theorem finrank_sup_span_singleton_of_notMem {p n : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p} (hξ : ξ ∉ V) :
    Module.finrank (ZMod p)
        (V ⊔ Submodule.span (ZMod p) {ξ} : Submodule (ZMod p) (Fin n → ZMod p)) =
      Module.finrank (ZMod p) V + 1 :=
  Submodule.finrank_sup_span_singleton hξ

/-- Adjoining a vector $\xi \notin V$ yields relative dimension
$\dim(V \sqcup \mathrm{span}\{\xi\}) - \dim(V) = 1$. -/
theorem finrank_sup_span_singleton_sub_of_notMem {p n : ℕ} [Fact p.Prime]
    {V : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p} (hξ : ξ ∉ V) :
    Module.finrank (ZMod p)
        (V ⊔ Submodule.span (ZMod p) {ξ} : Submodule (ZMod p) (Fin n → ZMod p)) -
      Module.finrank (ZMod p) V = 1 := by
  rw [finrank_sup_span_singleton_of_notMem hξ, Nat.add_sub_cancel_left]

/-- Every linear subspace of `Fin n → ZMod p` is a finite type when `p ≠ 0`. -/
noncomputable instance instFintypeSubmodule {p n : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) : Fintype W :=
  Fintype.ofFinite W

/-- Coset fiber $\{x \in \mathbb{F}_p^n : \pi_W(x) = y\}$ of a subspace $W \le \mathbb{F}_p^n$
over a quotient class $y \in \mathbb{F}_p^n / W$. -/
noncomputable def cosetFiber {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ W) : Finset (Fin n → ZMod p) :=
  @Finset.filter _ (fun x ↦ W.mkQ x = y) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `cosetFiber`. -/
theorem cosetFiber_def {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ W) :
    cosetFiber W y =
      @Finset.filter _ (fun x ↦ W.mkQ x = y) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `cosetFiber W y` holds iff `W.mkQ x = y`. -/
@[simp, grind =]
theorem mem_cosetFiber_iff {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin n → ZMod p)}
    {y : (Fin n → ZMod p) ⧸ W} {x : Fin n → ZMod p} :
    x ∈ cosetFiber W y ↔ W.mkQ x = y := by
  classical
  rw [cosetFiber_def, Finset.mem_filter]
  simp

/-- Membership in the fiber over `W.mkQ x₀` holds iff `x - x₀ ∈ W`. -/
theorem mem_cosetFiber_mkQ_iff {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (x₀ x : Fin n → ZMod p) :
    x ∈ cosetFiber W (W.mkQ x₀) ↔ x - x₀ ∈ W := by
  rw [mem_cosetFiber_iff, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← neg_mem_iff, neg_sub]

/-- Every coset fiber `cosetFiber W y` is non-empty. -/
theorem cosetFiber_nonempty {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (y : (Fin n → ZMod p) ⧸ W) :
    (cosetFiber W y).Nonempty := by
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W y
  exact ⟨x₀, by simp⟩

private theorem cosetFiber_mkQ_eq_map {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (x₀ : Fin n → ZMod p) :
    cosetFiber W (W.mkQ x₀) =
      (Finset.univ : Finset W).map
        ⟨fun w : W ↦ x₀ + w.1, fun _ _ h ↦ Subtype.ext (add_left_cancel h)⟩ := by
  ext x
  simp only [mem_cosetFiber_mkQ_iff, Finset.mem_map]
  refine ⟨fun hx ↦ ⟨⟨x - x₀, hx⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩, ?_⟩
  rintro ⟨⟨w, hw⟩, _, rfl⟩
  change x₀ + w - x₀ ∈ W
  simpa using hw

/-- Every coset fiber of `W` has cardinality equal to `Fintype.card W`. -/
theorem card_cosetFiber {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (y : (Fin n → ZMod p) ⧸ W) :
    #(cosetFiber W y) = Fintype.card W := by
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W y
  rw [← Submodule.mkQ_apply W x₀, cosetFiber_mkQ_eq_map, Finset.card_map, Finset.card_univ]

/-- Expectation over `cosetFiber W (W.mkQ x₀)` equals expectation over `w : W` of `f (x₀ + w)`. -/
theorem expect_cosetFiber_mkQ {p n : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (x₀ : Fin n → ZMod p)
    (f : (Fin n → ZMod p) → M) :
    (𝔼 x ∈ cosetFiber W (W.mkQ x₀), f x) = 𝔼 w : W, f (x₀ + w.1) := by
  rw [cosetFiber_mkQ_eq_map, Finset.expect, Finset.card_map, Finset.sum_map]
  rfl

private theorem univ_eq_biUnion_cosetFiber {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    (Finset.univ : Finset (Fin n → ZMod p)) =
      (Finset.univ : Finset ((Fin n → ZMod p) ⧸ W)).biUnion (cosetFiber W) := by
  ext x
  simp

private theorem pairwiseDisjoint_cosetFiber {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    ((Finset.univ : Finset ((Fin n → ZMod p) ⧸ W)) : Set ((Fin n → ZMod p) ⧸ W)).PairwiseDisjoint
      (cosetFiber W) := by
  intro y₁ _ y₂ _ hy
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hy ((mem_cosetFiber_iff.mp hx₁).symm.trans (mem_cosetFiber_iff.mp hx₂))

/-- Partition sum identity over coset fibers:
$\sum_{y \in \mathbb{F}_p^n / W} \sum_{x \in y + W} f(x) = \sum_{x \in \mathbb{F}_p^n} f(x)$. -/
theorem sum_quotient_sum_cosetFiber {p n : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (f : (Fin n → ZMod p) → M) :
    (∑ y : (Fin n → ZMod p) ⧸ W, ∑ x ∈ cosetFiber W y, f x) =
      ∑ x : Fin n → ZMod p, f x := by
  conv_rhs => rw [univ_eq_biUnion_cosetFiber W]
  rw [Finset.sum_biUnion (pairwiseDisjoint_cosetFiber W)]

/-- Lagrange index identity $|\mathbb{F}_p^n / W| \cdot |W| = |\mathbb{F}_p^n|$. -/
theorem card_quotient_mul_card_eq {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    Fintype.card ((Fin n → ZMod p) ⧸ W) * Fintype.card W =
      Fintype.card (Fin n → ZMod p) := by
  have h := sum_quotient_sum_cosetFiber W (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, card_cosetFiber, Finset.card_univ] at h
  exact h

/-- Quotient-fiber tower law: averaging over $y \in \mathbb{F}_p^n / W$ the fiber expectation over
$y + W$ recovers the uniform expectation over $\mathbb{F}_p^n$. -/
theorem expect_quotient_expect_cosetFiber {p n : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (f : (Fin n → ZMod p) → M) :
    (𝔼 y : (Fin n → ZMod p) ⧸ W, 𝔼 x ∈ cosetFiber W y, f x) =
      𝔼 x : Fin n → ZMod p, f x := by
  simp only [Finset.expect, Finset.card_univ, card_cosetFiber]
  rw [← Finset.smul_sum, smul_smul, sum_quotient_sum_cosetFiber]
  congr 1
  rw [← mul_inv_rev, mul_comm, ← Nat.cast_mul, card_quotient_mul_card_eq]

/-- If $\xi \notin W^\perp$, the character $\chi_\xi$ has zero uniform average on every coset fiber
of $W$. -/
theorem expect_cosetFiber_fpChar_eq_zero {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p}
    (hξ : ξ ∉ orthogonalSubspace W) (y : (Fin n → ZMod p) ⧸ W) :
    (𝔼 x ∈ cosetFiber W y, fpChar ξ x) = 0 := by
  obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective W y
  rw [← Submodule.mkQ_apply W x₀, expect_cosetFiber_mkQ]
  have hmul : ∀ w : W, fpChar ξ (x₀ + w.1) = fpChar ξ x₀ * ((fpChar ξ).compAddMonoidHom
      W.subtype.toAddMonoidHom) w := fun w ↦ by
    rw [AddChar.map_add_eq_mul, AddChar.compAddMonoidHom_apply]
    rfl
  simp_rw [hmul]
  rw [← Finset.mul_expect]
  have hne : (fpChar ξ).compAddMonoidHom W.subtype.toAddMonoidHom ≠ 0 := by
    intro hzero
    apply hξ
    rw [mem_orthogonalSubspace_iff]
    intro w hw
    have hw1 : fpChar ξ w = 1 :=
      congrArg (fun χ : AddChar W ℂ ↦ χ ⟨w, hw⟩) hzero
    rw [fpChar_apply, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at hw1
    exact ZMod.injective_stdAddChar hw1
  rw [AddChar.expect_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- If $\xi \notin W^\perp$, the conjugate character $\overline{\chi_\xi}$ has zero uniform average
on every coset fiber of $W$. -/
theorem expect_cosetFiber_star_fpChar_eq_zero {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p}
    (hξ : ξ ∉ orthogonalSubspace W) (y : (Fin n → ZMod p) ⧸ W) :
    (𝔼 x ∈ cosetFiber W y, star (fpChar ξ x)) = 0 := by
  have hneg : -ξ ∉ orthogonalSubspace W := fun h ↦
    hξ (by simpa using (orthogonalSubspace W).neg_mem h)
  have hterm : ∀ x : Fin n → ZMod p, star (fpChar ξ x) = fpChar (-ξ) x := fun x ↦ by
    rw [fpChar_neg, AddChar.neg_apply, (fpChar ξ).map_neg_eq_conj, RCLike.star_def]
  simp_rw [hterm]
  exact expect_cosetFiber_fpChar_eq_zero hneg y

/-- Characters $\chi_\xi$ with $\xi \in W^\perp$ are constant along every coset fiber of $W$. -/
theorem fpChar_eq_of_mem_orthogonalSubspace {p n : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin n → ZMod p)} {ξ : Fin n → ZMod p}
    (hξ : ξ ∈ orthogonalSubspace W) {x₁ x₂ : Fin n → ZMod p}
    (hmk : W.mkQ x₁ = W.mkQ x₂) :
    fpChar ξ x₁ = fpChar ξ x₂ := by
  have hdiff : x₁ - x₂ ∈ W := (mem_cosetFiber_mkQ_iff W x₂ x₁).mp
    (mem_cosetFiber_iff.mpr hmk)
  have hdot : dotProduct ξ x₁ = dotProduct ξ x₂ := by
    have h0 : dotProduct ξ (x₁ - x₂) = 0 := hξ (x₁ - x₂) hdiff
    rwa [dotProduct_sub, sub_eq_zero] at h0
  rw [fpChar_apply, fpChar_apply, hdot]

/-- Equivalence between the global coset-average bound over $\mathbb{F}_p^n / V^\perp$ for all
$\xi \notin V$ and containment $\mathrm{Spec}_\varepsilon(A) \subseteq V$. -/
theorem forall_notMem_coset_bound_iff_subset {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (V : Submodule (ZMod p) (Fin n → ZMod p)) (ε : ℝ) :
    (∀ ξ ∉ V,
      ‖𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
        𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
          fpIndicator A x * star (fpChar ξ x)‖ ≤ ε * (A.dens : ℝ)) ↔
      (fpLargeSpectrum A ε : Set (Fin n → ZMod p)) ⊆ (V : Set (Fin n → ZMod p)) := by
  simp_rw [expect_quotient_expect_cosetFiber, ← fpFourier_apply]
  refine ⟨fun h ξ hξ ↦ ?_, fun hsub ξ hξ ↦ ?_⟩
  · by_contra hnotV
    have hle := h ξ hnotV
    have hlt := mem_fpLargeSpectrum_iff.mp (Finset.mem_coe.mp hξ)
    linarith
  · by_contra hlt
    push Not at hlt
    exact hξ (hsub (Finset.mem_coe.mpr (mem_fpLargeSpectrum_iff.mpr hlt)))

private theorem expect_cosetFiber_mkQ_tower {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (φ : (Fin n → ZMod p) → ℝ) :
    (𝔼 x : Fin n → ZMod p, 𝔼 u ∈ cosetFiber W (W.mkQ x), φ u) =
      𝔼 x : Fin n → ZMod p, φ x := by
  rw [← expect_quotient_expect_cosetFiber W]
  refine Eq.trans ?_ (expect_quotient_expect_cosetFiber W φ)
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  have hconst : ∀ x ∈ cosetFiber W y,
      (𝔼 u ∈ cosetFiber W (W.mkQ x), φ u) = 𝔼 u ∈ cosetFiber W y, φ u := fun x hx ↦ by
    rw [mem_cosetFiber_iff.mp hx]
  rw [Finset.expect_congr rfl hconst, Finset.expect_const (cosetFiber_nonempty W y)]

private theorem expect_norm_cosetFiber_eq {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (g : (Fin n → ZMod p) → ℂ) :
    (𝔼 y : (Fin n → ZMod p) ⧸ W, ‖𝔼 u ∈ cosetFiber W y, g u‖) =
      𝔼 x : Fin n → ZMod p, ‖𝔼 u ∈ cosetFiber W (W.mkQ x), g u‖ := by
  rw [← expect_quotient_expect_cosetFiber W]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  have hconst : ∀ x ∈ cosetFiber W y,
      ‖𝔼 u ∈ cosetFiber W (W.mkQ x), g u‖ = ‖𝔼 u ∈ cosetFiber W y, g u‖ := fun x hx ↦ by
    rw [mem_cosetFiber_iff.mp hx]
  rw [Finset.expect_congr rfl hconst, Finset.expect_const (cosetFiber_nonempty W y)]

/-- Subspace enlargement monotonicity for fiberwise $L^1$ cancellation: if $V_1 \le V_2$, then
the average over $y \in \mathbb{F}_p^n / V_1^\perp$ of
$\|\mathbb{E}_{x \in y + V_1^\perp} f(x)\,\overline{\chi_\xi(x)}\|$ is at most the
corresponding average over $z \in \mathbb{F}_p^n / V_2^\perp$. -/
theorem expect_norm_expect_cosetFiber_mono {p n : ℕ} [Fact p.Prime]
    {V₁ V₂ : Submodule (ZMod p) (Fin n → ZMod p)} (hV : V₁ ≤ V₂)
    (f : (Fin n → ZMod p) → ℂ) (ξ : Fin n → ZMod p) :
    (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V₁,
      ‖𝔼 x ∈ cosetFiber (orthogonalSubspace V₁) y, f x * star (fpChar ξ x)‖) ≤
      𝔼 z : (Fin n → ZMod p) ⧸ orthogonalSubspace V₂,
        ‖𝔼 x ∈ cosetFiber (orthogonalSubspace V₂) z, f x * star (fpChar ξ x)‖ := by
  let W₁ := orthogonalSubspace V₁
  let W₂ := orthogonalSubspace V₂
  let g : (Fin n → ZMod p) → ℂ := fun x ↦ f x * star (fpChar ξ x)
  have hW₂W₁ : W₂ ≤ W₁ := orthogonalSubspace_antitone hV
  have hpt : ∀ x : Fin n → ZMod p,
      ‖𝔼 u ∈ cosetFiber W₁ (W₁.mkQ x), g u‖ ≤
        𝔼 u ∈ cosetFiber W₁ (W₁.mkQ x), ‖𝔼 z ∈ cosetFiber W₂ (W₂.mkQ u), g z‖ := fun x ↦ by
    rw [expect_cosetFiber_mkQ, expect_cosetFiber_mkQ]
    have havg : (𝔼 w : W₁, g (x + w.1)) =
        𝔼 w : W₁, 𝔼 z ∈ cosetFiber W₂ (W₂.mkQ (x + w.1)), g z := by
      simp_rw [expect_cosetFiber_mkQ]
      rw [Finset.expect_comm]
      have hshift : ∀ v : W₂, (𝔼 w : W₁, g (x + w.1 + v.1)) = 𝔼 w : W₁, g (x + w.1) :=
          fun v ↦ by
        let vW : W₁ := ⟨v.1, hW₂W₁ v.2⟩
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
        congr 1
        refine Fintype.sum_equiv (Equiv.addRight vW) _ _ fun w ↦ ?_
        simp [vW, add_assoc]
      simp_rw [hshift, Finset.expect_const Finset.univ_nonempty]
    rw [havg, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
  calc (𝔼 y : (Fin n → ZMod p) ⧸ W₁, ‖𝔼 u ∈ cosetFiber W₁ y, g u‖)
      = 𝔼 x : Fin n → ZMod p, ‖𝔼 u ∈ cosetFiber W₁ (W₁.mkQ x), g u‖ :=
        expect_norm_cosetFiber_eq W₁ g
    _ ≤ 𝔼 x : Fin n → ZMod p,
          𝔼 u ∈ cosetFiber W₁ (W₁.mkQ x), ‖𝔼 z ∈ cosetFiber W₂ (W₂.mkQ u), g z‖ :=
        Finset.expect_le_expect fun x _ ↦ hpt x
    _ = 𝔼 u : Fin n → ZMod p, ‖𝔼 z ∈ cosetFiber W₂ (W₂.mkQ u), g z‖ :=
        expect_cosetFiber_mkQ_tower W₁ _
    _ = 𝔼 z : (Fin n → ZMod p) ⧸ W₂, ‖𝔼 u ∈ cosetFiber W₂ z, g u‖ :=
        (expect_norm_cosetFiber_eq W₂ g).symm

/-! ### Uniform Subset Measures, Conditional Expectations, and Normalized Coset Weights -/

/-- Uniform probability mass function $\mu_S(x) = \mathbf{1}_S(x) / |S|$ of a finite subset
$S \subseteq G$ (equal to $0$ when $S$ is empty). -/
noncomputable def uniformMass {G : Type*} [DecidableEq G] (S : Finset G) (x : G) : ℝ :=
  if x ∈ S then (#S : ℝ)⁻¹ else 0

/-- Function-level definitional unfolding of `uniformMass`. -/
theorem uniformMass_def {G : Type*} [DecidableEq G] (S : Finset G) :
    uniformMass S = fun x ↦ if x ∈ S then (#S : ℝ)⁻¹ else 0 := rfl

/-- Pointwise evaluation of `uniformMass`. -/
@[simp, grind =]
theorem uniformMass_apply {G : Type*} [DecidableEq G] (S : Finset G) (x : G) :
    uniformMass S x = if x ∈ S then (#S : ℝ)⁻¹ else 0 := rfl

/-- Nonnegativity of `uniformMass`. -/
theorem uniformMass_nonneg {G : Type*} [DecidableEq G] (S : Finset G) (x : G) :
    0 ≤ uniformMass S x := by
  rw [uniformMass_apply]
  split_ifs <;> positivity

/-- For any non-empty subset $S \subseteq G$ of a finite ambient type $G$, $\mu_S$ sums to $1$. -/
theorem sum_uniformMass_eq_one {G : Type*} [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) :
    (∑ x : G, uniformMass S x) = 1 := by
  simp only [uniformMass_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne')

/-- Probability $\mu_S(E) = \sum_{x \in E} \mu_S(x)$ assigned to a finite subset $E$ by $\mu_S$. -/
noncomputable def subsetProb {G : Type*} [DecidableEq G] (S E : Finset G) : ℝ :=
  ∑ x ∈ E, uniformMass S x

/-- Definitional unfolding of `subsetProb`. -/
theorem subsetProb_def {G : Type*} [DecidableEq G] (S E : Finset G) :
    subsetProb S E = ∑ x ∈ E, uniformMass S x := rfl

/-- Nonnegativity of `subsetProb`. -/
theorem subsetProb_nonneg {G : Type*} [DecidableEq G] (S E : Finset G) :
    0 ≤ subsetProb S E :=
  Finset.sum_nonneg fun x _ ↦ uniformMass_nonneg S x

/-- Conditional expectation $\mathbb{E}_{x \sim \mu_A \mid F} f(x) =
\mu_A(F)^{-1} \sum_{x \in F} \mu_A(x)\,f(x)$, equal to $0$ when $\mu_A(F) = 0$. -/
noncomputable def condExpectMu {G E : Type*} [DecidableEq G]
    [AddCommMonoid E] [Module ℝ E]
    (A F : Finset G) (f : G → E) : E :=
  (subsetProb A F)⁻¹ • ∑ x ∈ F, uniformMass A x • f x

/-- Definitional unfolding of `condExpectMu`. -/
theorem condExpectMu_def {G E : Type*} [DecidableEq G]
    [AddCommMonoid E] [Module ℝ E]
    (A F : Finset G) (f : G → E) :
    condExpectMu A F f = (subsetProb A F)⁻¹ • ∑ x ∈ F, uniformMass A x • f x := rfl

/-- Exact unconditionalized fiber sum identity:
$\mu_A(F) \cdot \mathbb{E}_{x \sim \mu_A \mid F} f(x) = \sum_{x \in F} \mu_A(x)\,f(x)$, valid
both when $\mu_A(F) > 0$ and when $\mu_A(F) = 0$. -/
theorem subsetProb_smul_condExpectMu {G E : Type*} [DecidableEq G]
    [AddCommMonoid E] [Module ℝ E]
    (A F : Finset G) (f : G → E) :
    subsetProb A F • condExpectMu A F f = ∑ x ∈ F, uniformMass A x • f x := by
  by_cases h0 : subsetProb A F = 0
  · rw [h0, zero_smul]
    have hall : ∀ x ∈ F, uniformMass A x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ uniformMass_nonneg A x).mp h0
    symm
    exact Finset.sum_eq_zero fun x hx ↦ by rw [hall x hx, zero_smul]
  · rw [condExpectMu_def, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Fiber conditional-expectation identity for characters over $\mathbb{F}_p^n$:
$\mu_A(F_{V, y})\,\mathbb{E}_{x \sim \mu_A \mid F_{V, y}} \overline{\chi_\xi(x)} =
(\alpha p^n)^{-1} \sum_{x \in F_{V, y}} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}$. -/
theorem subsetProb_mul_condExpectMu_star_fpChar {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V) (ξ : Fin n → ZMod p) :
    (subsetProb A (cosetFiber (orthogonalSubspace V) y) : ℂ) *
        condExpectMu A (cosetFiber (orthogonalSubspace V) y)
          (fun x ↦ star (fpChar ξ x)) =
      ((A.dens : ℂ) * (p ^ n : ℂ))⁻¹ *
        ∑ x ∈ cosetFiber (orthogonalSubspace V) y, fpIndicator A x * star (fpChar ξ x) := by
  have hsmul : (subsetProb A (cosetFiber (orthogonalSubspace V) y) : ℂ) *
      condExpectMu A (cosetFiber (orthogonalSubspace V) y) (fun x ↦ star (fpChar ξ x)) =
      subsetProb A (cosetFiber (orthogonalSubspace V) y) •
        condExpectMu A (cosetFiber (orthogonalSubspace V) y) (fun x ↦ star (fpChar ξ x)) := by
    rw [Complex.real_smul]
  rw [hsmul, subsetProb_smul_condExpectMu]
  have hcardG : (Fintype.card (Fin n → ZMod p) : ℂ) = (p ^ n : ℂ) := by
    simp [ZMod.card]
  have hd : (A.dens : ℂ) * (p ^ n : ℂ) = (#A : ℂ) := by
    rw [← hcardG]
    exact_mod_cast A.dens_mul_card
  rw [hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.real_smul, uniformMass_apply]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Bridge expressing the weighted conditional-expectation sum over $y \in \mathbb{F}_p^n / V^\perp$
as $\alpha^{-1}$ times the quotient expectation of fiber indicator norms. -/
theorem sum_subsetProb_norm_condExpectMu_eq {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (ξ : Fin n → ZMod p) :
    (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
      subsetProb A (cosetFiber (orthogonalSubspace V) y) *
        ‖condExpectMu A (cosetFiber (orthogonalSubspace V) y)
          (fun x ↦ star (fpChar ξ x))‖) =
      (A.dens : ℝ)⁻¹ *
        (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          ‖𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
            fpIndicator A x * star (fpChar ξ x)‖) := by
  set W := orthogonalSubspace V
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQpos : (0 : ℝ) < (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hWne : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ y : (Fin n → ZMod p) ⧸ W,
      subsetProb A (cosetFiber W y) *
        ‖condExpectMu A (cosetFiber W y) (fun x ↦ star (fpChar ξ x))‖ =
      (#A : ℝ)⁻¹ * (Fintype.card W : ℝ) *
        ‖𝔼 x ∈ cosetFiber W y, fpIndicator A x * star (fpChar ξ x)‖ := fun y ↦ by
    have hnn : 0 ≤ subsetProb A (cosetFiber W y) := subsetProb_nonneg A _
    have hnorm : subsetProb A (cosetFiber W y) *
        ‖condExpectMu A (cosetFiber W y) (fun x ↦ star (fpChar ξ x))‖ =
        ‖subsetProb A (cosetFiber W y) •
          condExpectMu A (cosetFiber W y) (fun x ↦ star (fpChar ξ x))‖ := by
      rw [norm_smul, Real.norm_of_nonneg hnn]
    rw [hnorm, subsetProb_smul_condExpectMu]
    have hsum_eq : (∑ x ∈ cosetFiber W y, uniformMass A x • star (fpChar ξ x)) =
        ((#A : ℝ)⁻¹ * (Fintype.card W : ℝ)) •
          (𝔼 x ∈ cosetFiber W y, fpIndicator A x * star (fpChar ξ x)) := by
      rw [Finset.expect_eq_sum_div_card, card_cosetFiber, Complex.real_smul, mul_div_assoc',
        Finset.mul_sum, Finset.sum_div]
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.real_smul, uniformMass_apply]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, fpIndicator_of_mem, one_mul]
        field_simp [hWne]
        push_cast
        ring
      · simp [hx]
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fintype.expect_eq_sum_div_card, Finset.nnratCast_dens]
  have hmul_card : (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℝ) * (Fintype.card W : ℝ) =
      (Fintype.card (Fin n → ZMod p) : ℝ) := by
    exact_mod_cast card_quotient_mul_card_eq W
  rw [← hmul_card]
  field_simp [hApos.ne', hWpos.ne', hQpos.ne']

/-- Normalized coset indicator weight $|\mathbb{F}_p^n / V^\perp|\,\mathbf{1}_{y + V^\perp}(x)$
for a subspace $V \le \mathbb{F}_p^n$ and quotient class $y \in \mathbb{F}_p^n / V^\perp$. -/
noncomputable def cosetWeight {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V)
    (x : Fin n → ZMod p) : ℝ :=
  if x ∈ cosetFiber (orthogonalSubspace V) y then
    (Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace V) : ℝ)
  else 0

/-- Function-level definitional unfolding of `cosetWeight`. -/
theorem cosetWeight_def {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V) :
    cosetWeight V y = fun x ↦
      if x ∈ cosetFiber (orthogonalSubspace V) y then
        (Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace V) : ℝ)
      else 0 := rfl

/-- Pointwise evaluation of `cosetWeight`. -/
@[simp, grind =]
theorem cosetWeight_apply {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V)
    (x : Fin n → ZMod p) :
    cosetWeight V y x =
      if x ∈ cosetFiber (orthogonalSubspace V) y then
        (Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace V) : ℝ)
      else 0 := rfl

/-- Nonnegativity of `cosetWeight`. -/
theorem cosetWeight_nonneg {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V)
    (x : Fin n → ZMod p) :
    0 ≤ cosetWeight V y x := by
  rw [cosetWeight_apply]
  split_ifs <;> positivity

/-- Every normalized coset indicator weight `cosetWeight V y` has global expectation $1$. -/
theorem expect_cosetWeight_eq_one {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V) :
    (𝔼 x : Fin n → ZMod p, cosetWeight V y x) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [cosetWeight_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, card_cosetFiber]
  have hmul : (Fintype.card (orthogonalSubspace V) : ℝ) *
      (Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace V) : ℝ) =
      (Fintype.card (Fin n → ZMod p) : ℝ) := by
    rw [mul_comm]
    exact_mod_cast card_quotient_mul_card_eq (orthogonalSubspace V)
  rw [hmul, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The Fourier support of each normalized coset indicator weight `cosetWeight V y` is contained
in the subspace `V`. -/
theorem support_fpFourier_cosetWeight_subset {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p))
    (y : (Fin n → ZMod p) ⧸ orthogonalSubspace V) :
    Function.support (fpFourier (fun x ↦ (cosetWeight V y x : ℂ))) ⊆
      (V : Set (Fin n → ZMod p)) := by
  intro ξ hξ
  rw [Function.mem_support] at hξ
  rw [SetLike.mem_coe, ← orthogonalSubspace_orthogonalSubspace V]
  by_contra hnot
  apply hξ
  rw [fpFourier_apply, Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : Fin n → ZMod p, (cosetWeight V y x : ℂ) * star (fpChar ξ x)) = 0 := by
    have hpt : ∀ x : Fin n → ZMod p,
        (cosetWeight V y x : ℂ) * star (fpChar ξ x) =
          if x ∈ cosetFiber (orthogonalSubspace V) y then
            (Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace V) : ℂ) * star (fpChar ξ x)
          else 0 := fun x ↦ by
      rw [cosetWeight_apply]
      split_ifs <;> simp
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum,
      ← Finset.card_mul_expect, expect_cosetFiber_star_fpChar_eq_zero hnot y, mul_zero]
  rw [hsum, zero_div]

/-- The normalized coset indicator weights `cosetWeight V y` average to $1$ pointwise over
$y \in \mathbb{F}_p^n / V^\perp$. -/
theorem expect_quotient_cosetWeight_eq_one {p n : ℕ} [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (x : Fin n → ZMod p) :
    (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V, cosetWeight V y x) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ y : (Fin n → ZMod p) ⧸ orthogonalSubspace V, cosetWeight V y x) =
      (Fintype.card ((Fin n → ZMod p) ⧸ orthogonalSubspace V) : ℝ) := by
    rw [Finset.sum_eq_single (Submodule.Quotient.mk x)]
    · simp [cosetWeight_apply, Submodule.mkQ_apply]
    · intro y _ hy
      simp [cosetWeight_apply, Submodule.mkQ_apply, hy.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Rewriting of the fiberwise $L^1$ cancellation average via `cosetWeight`: for non-empty $A$,
$\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp}
\|\mathbb{E}_{x \in A} w_{V,y}(x)\,\overline{\chi_\xi(x)}\| =
\alpha^{-1}\,\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp}
\|\mathbb{E}_{x \in y + V^\perp} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\|$. -/
theorem expect_norm_expect_subset_cosetWeight_eq {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hA : A.Nonempty)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (ξ : Fin n → ZMod p) :
    (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
      ‖𝔼 x ∈ A, (cosetWeight V y x : ℂ) * star (fpChar ξ x)‖) =
      (A.dens : ℝ)⁻¹ *
        (𝔼 y : (Fin n → ZMod p) ⧸ orthogonalSubspace V,
          ‖𝔼 x ∈ cosetFiber (orthogonalSubspace V) y,
            fpIndicator A x * star (fpChar ξ x)‖) := by
  let W := orthogonalSubspace V
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hGpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod p) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hQcard : (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℝ) =
      (Fintype.card (Fin n → ZMod p) : ℝ) / (Fintype.card W : ℝ) := by
    have hmul : (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℝ) * (Fintype.card W : ℝ) =
        (Fintype.card (Fin n → ZMod p) : ℝ) := by
      exact_mod_cast card_quotient_mul_card_eq W
    exact eq_div_of_mul_eq hWpos.ne' hmul
  have hterm : ∀ y : (Fin n → ZMod p) ⧸ W,
      ‖𝔼 x ∈ A, (cosetWeight V y x : ℂ) * star (fpChar ξ x)‖ =
        (A.dens : ℝ)⁻¹ * ‖𝔼 x ∈ cosetFiber W y, fpIndicator A x * star (fpChar ξ x)‖ :=
      fun y ↦ by
    have hsum_eq : (∑ x ∈ A, (cosetWeight V y x : ℂ) * star (fpChar ξ x)) =
        (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℂ) *
          ∑ x ∈ cosetFiber W y, fpIndicator A x * star (fpChar ξ x) := by
      have hL : (∑ x ∈ A, (cosetWeight V y x : ℂ) * star (fpChar ξ x)) =
          (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℂ) *
            ∑ x ∈ A ∩ cosetFiber W y, star (fpChar ξ x) := by
        have hpt : ∀ x ∈ A, (cosetWeight V y x : ℂ) * star (fpChar ξ x) =
            if x ∈ cosetFiber W y then
              (Fintype.card ((Fin n → ZMod p) ⧸ W) : ℂ) * star (fpChar ξ x)
            else 0 := fun x _ ↦ by
          rw [cosetWeight_apply]
          dsimp only [W]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.mul_sum]
      have hR : (∑ x ∈ cosetFiber W y, fpIndicator A x * star (fpChar ξ x)) =
          ∑ x ∈ A ∩ cosetFiber W y, star (fpChar ξ x) := by
        have hpt : ∀ x ∈ cosetFiber W y, fpIndicator A x * star (fpChar ξ x) =
            if x ∈ A then star (fpChar ξ x) else 0 := fun x _ ↦ by
          by_cases hx : x ∈ A <;> simp [hx]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem, Finset.inter_comm]
      rw [hL, hR]
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum_eq, norm_div,
      norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_div, Complex.norm_natCast,
      card_cosetFiber, Finset.nnratCast_dens, hQcard]
    field_simp [hApos.ne', hWpos.ne', hGpos.ne']
  dsimp only [W] at hterm
  simp_rw [hterm, ← Finset.mul_expect]

end Papers.arxiv_2605_07916

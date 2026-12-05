module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Chun-Kit Lai,
   Kailing Lai, Jinjun Li, "Spectrality of factors of product spectral measures",
   arXiv:2607.01500v1, https://arxiv.org/abs/2607.01500v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Foundations for Product Spectral Measures

Foundational definitions, Jorgensen–Pedersen criteria, entire analytic extension, and product
measure harmonic analysis for `arXiv:2607.01500` (*"Spectrality of factors of product spectral
measures"* by Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li), formalized under
standard Lean axioms:

1. **Fourier zero sets and positive-frequency exponentials**: `fourierZeroSet`
   ($\mathcal{Z}(\widehat{\mu}) = \{\xi \in \mathbb{R}^d : \widehat{\mu}(\xi) = 0\}$), `expFunc`
   ($e_\lambda(x) = e^{2\pi i \langle \lambda, x \rangle}$), and $L^2(\mu)$ classes `expFuncLp`.
2. **Orthogonal exponential families and finite spectral measures**: `IsExpOrthogonalSet`,
   `IsSpectrumOf`, and `IsFiniteSpectralMeasure` for general nonzero finite positive Borel measures,
   with Parseval characterizations (`isSpectrumOf_iff_parseval`, `isSpectrumOf_iff_tsum_parseval`)
   and exact bridges (`isSpectrumOf_iff_isSpectralPair_normalized`,
   `isFiniteSpectralMeasure_iff_isSpectralMeasure_normalized`,
   `isSpectralSet_iff_isFiniteSpectralMeasure_restrict`) to `MeasureTheory.IsSpectralPair`,
   `MeasureTheory.IsSpectralMeasure`, and `MeasureTheory.IsSpectralSet`.
3. **Jorgensen–Pedersen criterion and entire analytic extension**: Bessel characterization
   (`isExpOrthogonalSet_iff_spectralSum_le`, `isExpOrthogonalSet_iff_ennreal_spectralSum_le`),
   entire holomorphic extension on $\mathbb{C}^d$ of $Q(\xi) = \sum_{\lambda \in \Lambda}
   |\widehat{\mu}(\xi + \lambda)|^2$ for compactly supported finite measures
   (`exists_entire_extension_spectralSum`), and the Parseval-sum spectrum criterion
   (`isSpectrumOf_iff_spectralSum_eq`).
4. **Product Euclidean spaces, product measures, and linear pushforwards**: coordinate concatenation
   (`pairVec`, `fstVec`, `sndVec`, `tauVec`, `pairContinuousLinearEquiv`), product sets (`prodSet`),
   product measures (`prodMeasure`) on $\mathbb{R}^{n+m}$, Fourier transform and zero-set
   factorization (`fourierMeasure_prodMeasure`, `fourierZeroSet_prodMeasure`), forward product
   spectrality (`isSpectrumOf_prodSet_of_isSpectrumOf`, `IsFiniteSpectralMeasure.prodMeasure`,
   `IsSpectralSet.prodSet`), and invertible continuous linear pushforwards
   (`IsSpectrumOf.map_continuousLinearEquiv`).

## Main declarations

* `Papers.«arxiv-2607.01500».fourierZeroSet`, `Papers.«arxiv-2607.01500».expFunc`,
  `Papers.«arxiv-2607.01500».expFuncLp`
* `Papers.«arxiv-2607.01500».IsExpOrthogonalSet`, `Papers.«arxiv-2607.01500».IsSpectrumOf`,
  `Papers.«arxiv-2607.01500».IsFiniteSpectralMeasure`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_iff_isSpectralPair_normalized`,
  `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_iff_isSpectralMeasure_normalized`,
  `Papers.«arxiv-2607.01500».isSpectralSet_iff_isFiniteSpectralMeasure_restrict`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_iff_parseval`
* `Papers.«arxiv-2607.01500».isExpOrthogonalSet_iff_spectralSum_le`,
  `Papers.«arxiv-2607.01500».isExpOrthogonalSet_iff_ennreal_spectralSum_le`,
  `Papers.«arxiv-2607.01500».exists_entire_extension_spectralSum`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_iff_spectralSum_eq`
* `Papers.«arxiv-2607.01500».pairVec`, `Papers.«arxiv-2607.01500».fstVec`,
  `Papers.«arxiv-2607.01500».sndVec`, `Papers.«arxiv-2607.01500».tauVec`,
  `Papers.«arxiv-2607.01500».pairContinuousLinearEquiv`, `Papers.«arxiv-2607.01500».prodSet`,
  `Papers.«arxiv-2607.01500».prodMeasure`, `Papers.«arxiv-2607.01500».fourierMeasure_prodMeasure`,
  `Papers.«arxiv-2607.01500».fourierZeroSet_prodMeasure`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_prodSet_of_isSpectrumOf`,
  `Papers.«arxiv-2607.01500».IsSpectrumOf.map_continuousLinearEquiv`

## Source correspondence

* `factor.tex`:
  * §1.1 (lines 282–289): `IsSpectrumOf`, `IsFiniteSpectralMeasure`,
    `isSpectralSet_iff_isFiniteSpectralMeasure_restrict`, `isSpectralSet_iff_of_isBounded`
  * §1.3 (lines 314–318): `fourierZeroSet`, `isSpectrumOf_prodSet_of_isSpectrumOf`
  * §1.4 (lines 368–386, Theorem 1.6 `\label{Q}`): `expFunc`, `expFuncLp`,
    `isSpectrumOf_iff_parseval`, `isExpOrthogonalSet_iff_spectralSum_le`,
    `exists_entire_extension_spectralSum`, `isSpectrumOf_iff_spectralSum_eq`
  * §2.1 (lines 394–397, 454–461, 483) and §4 (line 924): `pairVec`, `fstVec`, `sndVec`, `tauVec`,
    `prodSet`, `prodMeasure`, `fourierMeasure_prodMeasure`, `fourierZeroSet_prodMeasure`,
    `IsSpectrumOf.map_continuousLinearEquiv`
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Fourier zero sets and positive-frequency exponentials -/

section FourierZeroAndExpFunc

variable {d : ℕ}

/-- The zero set $\mathcal{Z}(\widehat{\mu}) = \{\xi \in \mathbb{R}^d : \widehat{\mu}(\xi) = 0\}$
of the Fourier transform of a Borel measure $\mu$ on $\mathbb{R}^d$. -/
@[expose] def fourierZeroSet (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | MeasureTheory.fourierMeasure μ ξ = 0}
lemma fourierZeroSet_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    fourierZeroSet μ = {ξ | MeasureTheory.fourierMeasure μ ξ = 0} := rfl
@[simp, grind =] lemma mem_fourierZeroSet_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ fourierZeroSet μ ↔ MeasureTheory.fourierMeasure μ ξ = 0 := Iff.rfl

/-- Negation symmetry of the Fourier zero set: $-\xi \in \mathcal{Z}(\widehat{\mu})$ if and only if
$\xi \in \mathcal{Z}(\widehat{\mu})$. -/
lemma neg_mem_fourierZeroSet_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    -ξ ∈ fourierZeroSet μ ↔ ξ ∈ fourierZeroSet μ := by simp

private lemma measureReal_univ_pos (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    [NeZero μ] : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.mpr (NeZero.ne μ)).ne' (measure_ne_top μ Set.univ)

/-- The origin never lies in the Fourier zero set of a nonzero finite Borel measure. -/
lemma zero_notMem_fourierZeroSet (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    [NeZero μ] : (0 : EuclideanSpace ℝ (Fin d)) ∉ fourierZeroSet μ := by
  rw [mem_fourierZeroSet_iff, MeasureTheory.fourierMeasure_zero, Complex.ofReal_eq_zero]
  exact (measureReal_univ_pos μ).ne'

/-- The positive-frequency exponential function
$e_\lambda(x) = e^{2\pi i \langle \lambda, x \rangle}$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def expFunc (l x : EuclideanSpace ℝ (Fin d)) : ℂ := MeasureTheory.expChar (-l) x
lemma expFunc_def (l x : EuclideanSpace ℝ (Fin d)) :
    expFunc l x = MeasureTheory.expChar (-l) x := rfl

/-- Explicit exponential formula $e_\lambda(x) = \exp(2\pi i \langle \lambda, x \rangle)$. -/
lemma expFunc_eq_exp (l x : EuclideanSpace ℝ (Fin d)) :
    expFunc l x = Complex.exp ((2 * Real.pi * Complex.I) * (⟪l, x⟫_ℝ : ℂ)) := by
  rw [expFunc_def, MeasureTheory.expChar_def, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul,
    neg_neg]
@[simp] lemma norm_expFunc (l x : EuclideanSpace ℝ (Fin d)) : ‖expFunc l x‖ = 1 :=
  MeasureTheory.norm_expChar (-l) x
@[simp] lemma expFunc_zero_left (x : EuclideanSpace ℝ (Fin d)) : expFunc 0 x = 1 := by
  simp [expFunc_def]
@[simp] lemma expFunc_zero_right (l : EuclideanSpace ℝ (Fin d)) : expFunc l 0 = 1 := by
  simp [expFunc_def]
@[simp] lemma star_expFunc (l x : EuclideanSpace ℝ (Fin d)) :
    star (expFunc l x) = MeasureTheory.expChar l x := by
  rw [expFunc_def, MeasureTheory.star_expChar, neg_neg]
@[simp] lemma expFunc_neg_left (l x : EuclideanSpace ℝ (Fin d)) :
    expFunc (-l) x = MeasureTheory.expChar l x := by rw [expFunc_def, neg_neg]
lemma expFunc_add_left (l₁ l₂ x : EuclideanSpace ℝ (Fin d)) :
    expFunc (l₁ + l₂) x = expFunc l₁ x * expFunc l₂ x := by
  rw [expFunc_def, neg_add_rev, add_comm, MeasureTheory.expChar_add_left]; rfl
lemma expFunc_add_right (l x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    expFunc l (x₁ + x₂) = expFunc l x₁ * expFunc l x₂ :=
  MeasureTheory.expChar_add_right (-l) x₁ x₂

/-- The $L^2(\mu)$ equivalence class of the positive-frequency exponential $e_\lambda$. -/
@[expose] def expFuncLp (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (l : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 μ := MeasureTheory.expCharLp μ (-l)
lemma expFuncLp_def (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (l : EuclideanSpace ℝ (Fin d)) : expFuncLp μ l = MeasureTheory.expCharLp μ (-l) := rfl
lemma expFuncLp_ae_eq (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (l : EuclideanSpace ℝ (Fin d)) :
    (expFuncLp μ l : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] expFunc l :=
  MeasureTheory.expCharLp_ae_eq μ (-l)

/-- In $L^2(\mu)$, the inner product $\langle e_{\lambda_1}, e_{\lambda_2} \rangle_{L^2(\mu)}$
equals $\widehat{\mu}(\lambda_1 - \lambda_2)$. -/
lemma inner_expFuncLp (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (l₁ l₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪expFuncLp μ l₁, expFuncLp μ l₂⟫_ℂ = MeasureTheory.fourierMeasure μ (l₁ - l₂) := by
  rw [expFuncLp_def, expFuncLp_def, MeasureTheory.inner_expCharLp,
    show -l₂ - -l₁ = l₁ - l₂ by abel]

/-- The squared $L^2(\mu)$ norm of $e_\lambda$ equals the total mass $\mu(\mathbb{R}^d)$. -/
lemma norm_expFuncLp_sq (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (l : EuclideanSpace ℝ (Fin d)) : ‖expFuncLp μ l‖ ^ 2 = μ.real Set.univ := by
  rw [expFuncLp_def, MeasureTheory.norm_expCharLp_sq]
lemma norm_expFuncLp (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (l : EuclideanSpace ℝ (Fin d)) : ‖expFuncLp μ l‖ = (μ.real Set.univ).sqrt := by
  rw [expFuncLp_def, MeasureTheory.norm_expCharLp]

end FourierZeroAndExpFunc

/-! ### 2. Orthogonal exponential sets, finite spectral measures, and Parseval bridges -/

section OrthogonalAndSpectrum

variable {d : ℕ}

/-- A subset $\Lambda \subseteq \mathbb{R}^d$ indexes a mutually orthogonal family of exponentials
in $L^2(\mu)$ when $\widehat{\mu}(\lambda_1 - \lambda_2) = 0$ for all distinct
$\lambda_1, \lambda_2 \in \Lambda$. -/
@[expose] def IsExpOrthogonalSet (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → MeasureTheory.fourierMeasure μ (l₁ - l₂) = 0

lemma isExpOrthogonalSet_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExpOrthogonalSet μ Λ =
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → MeasureTheory.fourierMeasure μ (l₁ - l₂) = 0) := rfl

@[simp, grind =] lemma isExpOrthogonalSet_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsExpOrthogonalSet μ Λ ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → MeasureTheory.fourierMeasure μ (l₁ - l₂) = 0 := Iff.rfl

/-- For a finite Borel measure $\mu$, `IsExpOrthogonalSet μ Λ` is equivalent to pairwise
orthogonality of $\{e_\lambda : \lambda \in \Lambda\}$ in $L^2(\mu)$. -/
theorem isExpOrthogonalSet_iff_pairwise_inner_eq_zero (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExpOrthogonalSet μ Λ ↔
      Pairwise fun (l₁ l₂ : Λ) ↦ ⟪expFuncLp μ l₁.1, expFuncLp μ l₂.1⟫_ℂ = 0 := by
  rw [isExpOrthogonalSet_iff]
  refine ⟨fun h l₁ l₂ hne ↦ ?_, fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  · change ⟪expFuncLp μ l₁.1, expFuncLp μ l₂.1⟫_ℂ = 0
    rw [inner_expFuncLp]
    exact h l₁.1 l₁.2 l₂.1 l₂.2 (fun hv ↦ hne (Subtype.ext hv))
  · have hsub : (⟨l₁, hl₁⟩ : Λ) ≠ ⟨l₂, hl₂⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
    simpa [inner_expFuncLp] using h hsub

/-- Subset monotonicity of exponential orthogonality. -/
theorem IsExpOrthogonalSet.subset {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExpOrthogonalSet μ Λ₂) (hsub : Λ₁ ⊆ Λ₂) :
    IsExpOrthogonalSet μ Λ₁ :=
  fun l₁ hl₁ l₂ hl₂ hne ↦ h l₁ (hsub hl₁) l₂ (hsub hl₂) hne

/-- Right translation of frequencies preserves exponential orthogonality. -/
theorem IsExpOrthogonalSet.image_add_right {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExpOrthogonalSet μ Λ)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsExpOrthogonalSet μ ((· + l₀) '' Λ) := by
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ hne
  rw [add_sub_add_right_eq_sub]
  exact h l₁ hl₁ l₂ hl₂ (fun heq ↦ hne (congrArg (· + l₀) heq))

/-- Left translation of frequencies preserves exponential orthogonality. -/
theorem IsExpOrthogonalSet.image_add_left {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExpOrthogonalSet μ Λ)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsExpOrthogonalSet μ ((l₀ + ·) '' Λ) := by
  have himg : (l₀ + ·) '' Λ = (· + l₀) '' Λ := by ext x; simp [add_comm]
  rw [himg]; exact h.image_add_right l₀

private lemma isProbabilityMeasure_normalized {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_univ_pos.mpr hμ).ne' (measure_ne_top μ Set.univ)]⟩

private lemma orthonormal_expCharLp_iff_isExpOrthogonalSet
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν₀]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ MeasureTheory.expCharLp ν₀ l.1) ↔ IsExpOrthogonalSet ν₀ Λ := by
  rw [MeasureTheory.orthonormal_expCharLp_iff, isExpOrthogonalSet_iff]
  exact ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ h l₂ hl₂ l₁ hl₁ hne.symm,
    fun h l₁ hl₁ l₂ hl₂ hne ↦ h l₂ hl₂ l₁ hl₁ hne.symm⟩

private lemma orthonormal_expFuncLp_of_isProbabilityMeasure
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν₀]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsExpOrthogonalSet ν₀ Λ) :
    Orthonormal ℂ (fun l : Λ ↦ expFuncLp ν₀ l.1) := by
  rw [orthonormal_iff_ite]
  intro l₁ l₂
  by_cases heq : l₁ = l₂
  · subst heq; simp [expFuncLp_def]
  · simp only [heq, ↓reduceIte, inner_expFuncLp]
    exact h l₁.1 l₁.2 l₂.1 l₂.2 (fun hv ↦ heq (Subtype.ext hv))

/-- Any orthogonal exponential family in $L^2(\mu)$ for a nonzero finite Borel measure $\mu$ is
countable. -/
theorem IsExpOrthogonalSet.countable {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [NeZero μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExpOrthogonalSet μ Λ) : Λ.Countable := by
  let ν₀ := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_normalized (NeZero.ne μ)
  have hν₀ : IsExpOrthogonalSet ν₀ Λ := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    rw [MeasureTheory.fourierMeasure_smul, h l₁ hl₁ l₂ hl₂ hne, mul_zero]
  exact MeasureTheory.countable_of_orthonormal_expCharLp ν₀
    ((orthonormal_expCharLp_iff_isExpOrthogonalSet Λ).mpr hν₀)

/-- A subset $\Lambda \subseteq \mathbb{R}^d$ is a **spectrum** of a Borel measure $\mu$ on
$\mathbb{R}^d$ if $\mu$ is a nonzero finite Borel measure, $\Lambda$ is countable, and
$\{e_\lambda : \lambda \in \Lambda\}$ is a mutually orthogonal family with dense linear span in
$L^2(\mu)$. -/
@[expose] def IsSpectrumOf (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (_ : IsFiniteMeasure μ), μ ≠ 0 ∧ Λ.Countable ∧ IsExpOrthogonalSet μ Λ ∧
    (Submodule.span ℂ (Set.range fun l : Λ ↦ expFuncLp μ l.1)).topologicalClosure = ⊤

lemma isSpectrumOf_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectrumOf μ Λ =
      (∃ (_ : IsFiniteMeasure μ), μ ≠ 0 ∧ Λ.Countable ∧ IsExpOrthogonalSet μ Λ ∧
        (Submodule.span ℂ (Set.range fun l : Λ ↦ expFuncLp μ l.1)).topologicalClosure = ⊤) := rfl

lemma isSpectrumOf_iff {μ : Measure (EuclideanSpace ℝ (Fin d))} [hμ : IsFiniteMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsSpectrumOf μ Λ ↔
      μ ≠ 0 ∧ Λ.Countable ∧ IsExpOrthogonalSet μ Λ ∧
        (Submodule.span ℂ (Set.range fun l : Λ ↦ expFuncLp μ l.1)).topologicalClosure = ⊤ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ, h⟩⟩

/-- A Borel measure $\mu$ on $\mathbb{R}^d$ is a **finite spectral measure** if it admits a
spectrum $\Lambda \subseteq \mathbb{R}^d$. -/
@[expose] def IsFiniteSpectralMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Λ, IsSpectrumOf μ Λ

lemma isFiniteSpectralMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFiniteSpectralMeasure μ = (∃ Λ, IsSpectrumOf μ Λ) := rfl

@[grind =] lemma isFiniteSpectralMeasure_iff {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsFiniteSpectralMeasure μ ↔ ∃ Λ, IsSpectrumOf μ Λ := Iff.rfl

section Projections

variable {μ : Measure (EuclideanSpace ℝ (Fin d))} {Λ : Set (EuclideanSpace ℝ (Fin d))}

lemma IsSpectrumOf.isFiniteMeasure (h : IsSpectrumOf μ Λ) : IsFiniteMeasure μ := h.1
lemma IsSpectrumOf.ne_zero (h : IsSpectrumOf μ Λ) : μ ≠ 0 := h.2.1
lemma IsSpectrumOf.countable (h : IsSpectrumOf μ Λ) : Λ.Countable := h.2.2.1
lemma IsSpectrumOf.isExpOrthogonalSet (h : IsSpectrumOf μ Λ) : IsExpOrthogonalSet μ Λ := h.2.2.2.1

lemma IsSpectrumOf.dense_span [IsFiniteMeasure μ] (h : IsSpectrumOf μ Λ) :
    (Submodule.span ℂ (Set.range fun l : Λ ↦ expFuncLp μ l.1)).topologicalClosure = ⊤ :=
  (isSpectrumOf_iff.mp h).2.2.2

lemma IsFiniteSpectralMeasure.isFiniteMeasure (h : IsFiniteSpectralMeasure μ) :
    IsFiniteMeasure μ :=
  let ⟨_, hΛ⟩ := h; hΛ.isFiniteMeasure

lemma IsFiniteSpectralMeasure.ne_zero (h : IsFiniteSpectralMeasure μ) : μ ≠ 0 :=
  let ⟨_, hΛ⟩ := h; hΛ.ne_zero

end Projections

/-- Exact bridge between `IsSpectrumOf μ Λ` (using positive-frequency exponentials on a general
finite Borel measure) and `MeasureTheory.IsSpectralPair` on the normalized probability measure
`(μ Set.univ)⁻¹ • μ` with the **same** spectrum `Λ`. -/
theorem isSpectrumOf_iff_isSpectralPair_normalized (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectrumOf μ Λ ↔
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ MeasureTheory.IsSpectralPair ((μ Set.univ)⁻¹ • μ) Λ := by
  by_cases hvalid : IsFiniteMeasure μ ∧ μ ≠ 0
  · obtain ⟨hfin, hne⟩ := hvalid
    have : NeZero μ := ⟨hne⟩
    let ν₀ := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_normalized hne
    have hμ_eq : μ = (μ Set.univ) • ν₀ := by
      dsimp only [ν₀]
      rw [smul_smul, ENNReal.mul_inv_cancel (Measure.measure_univ_pos.mpr hne).ne'
        (measure_ne_top μ Set.univ), one_smul]
    have hae_iff : ∀ {P : EuclideanSpace ℝ (Fin d) → Prop}, (∀ᵐ x ∂μ, P x) ↔ (∀ᵐ x ∂ν₀, P x) :=
      fun {P} ↦ by
        rw [ae_iff, ae_iff]
        dsimp only [ν₀]
        rw [smul_apply, smul_eq_mul, mul_eq_zero,
          or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ))]
    have horth_iff : IsExpOrthogonalSet μ Λ ↔
        Orthonormal ℂ (fun l : Λ ↦ MeasureTheory.expCharLp ν₀ l.1) := by
      rw [orthonormal_expCharLp_iff_isExpOrthogonalSet, isExpOrthogonalSet_iff,
        isExpOrthogonalSet_iff]
      have hc_ne : (((μ Set.univ)⁻¹).toReal : ℂ) ≠ 0 := by
        rw [ENNReal.toReal_inv, Complex.ofReal_inv]
        exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (measureReal_univ_pos μ).ne')
      refine forall₄_congr fun l₁ _ l₂ _ ↦ imp_congr_right fun _ ↦ ?_
      rw [MeasureTheory.fourierMeasure_smul, mul_eq_zero, or_iff_right hc_ne]
    have htop_iff : ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        [CompleteSpace E] (u : ι → E),
        (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤ ↔
          ∀ x : E, (∀ i : ι, ⟪u i, x⟫_ℂ = 0) → x = 0 := fun u ↦ by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      refine ⟨fun h x hx ↦ h x ((Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_),
        fun h x hx ↦ h x fun i ↦
          (Submodule.mem_orthogonal _ _).mp hx (u i) (Submodule.subset_span ⟨i, rfl⟩)⟩
      have hle : Submodule.span ℂ (Set.range u) ≤ (ℂ ∙ x)ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx i)
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy)
    rw [isSpectrumOf_iff, and_iff_right hfin, and_iff_right hne, and_iff_right hne,
      MeasureTheory.isSpectralPair_iff ν₀ Λ]
    refine and_congr_right fun _ ↦ and_congr horth_iff ?_
    rw [htop_iff (fun l : Λ ↦ expFuncLp μ l.1),
      htop_iff (fun l : Λ ↦ MeasureTheory.expCharLp ν₀ l.1)]
    constructor
    · intro hdense g hg
      have hmem : MemLp (star (g : EuclideanSpace ℝ (Fin d) → ℂ)) 2 μ := by
        rw [hμ_eq]
        exact (Lp.memLp g).star.smul_measure (measure_ne_top μ Set.univ)
      let f : Lp ℂ 2 μ := hmem.toLp _
      have hf0 : f = 0 := hdense f fun l ↦ by
        have hgl := hg l
        rw [L2.inner_def, integral_smul_measure, Complex.real_smul] at hgl
        have hc_ne : (((μ Set.univ)⁻¹).toReal : ℂ) ≠ 0 := by
          rw [ENNReal.toReal_inv, Complex.ofReal_inv]
          exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (measureReal_univ_pos μ).ne')
        have hint0 := (mul_eq_zero.mp hgl).resolve_left hc_ne
        rw [L2.inner_def]
        have hconj := congrArg (starRingEnd ℂ) hint0
        rw [map_zero, ← integral_conj] at hconj
        refine (integral_congr_ae ?_).trans hconj
        filter_upwards [hae_iff.mpr (MeasureTheory.expCharLp_ae_eq ν₀ l.1), expFuncLp_ae_eq μ l.1,
          hmem.coeFn_toLp] with x hx1 hx2 hx3
        change ⟪(expFuncLp μ l.1 : _ → ℂ) x, (hmem.toLp _ : _ → ℂ) x⟫_ℂ =
          (starRingEnd ℂ) ⟪(MeasureTheory.expCharLp ν₀ l.1 : _ → ℂ) x, (g : _ → ℂ) x⟫_ℂ
        rw [hx1, hx2, hx3, RCLike.inner_apply, RCLike.inner_apply, Pi.star_apply, map_mul,
          RCLike.conj_conj, ← Complex.star_def, star_expFunc]
      apply Lp.ext
      filter_upwards [hae_iff.mp hmem.coeFn_toLp,
        hae_iff.mp (hf0 ▸ Lp.coeFn_zero ℂ 2 μ : (f : _ → ℂ) =ᵐ[μ] 0),
        Lp.coeFn_zero ℂ 2 ν₀] with x hx1 hx2 hx0
      have hstar : star ((g : _ → ℂ) x) = 0 := by
        have : (f : _ → ℂ) x = 0 := hx2
        rwa [hx1] at this
      rw [hx0, Pi.zero_apply]; exact star_eq_zero.mp hstar
    · intro hdense f hf
      have hmem : MemLp (star (f : EuclideanSpace ℝ (Fin d) → ℂ)) 2 ν₀ :=
        (Lp.memLp f).star.smul_measure
          (ENNReal.inv_ne_top.mpr (Measure.measure_univ_pos.mpr hne).ne')
      let g : Lp ℂ 2 ν₀ := hmem.toLp _
      have hg0 : g = 0 := hdense g fun l ↦ by
        rw [L2.inner_def, integral_smul_measure, Complex.real_smul]
        have hfl := hf l
        rw [L2.inner_def] at hfl
        have hconj := congrArg (starRingEnd ℂ) hfl
        rw [map_zero, ← integral_conj] at hconj
        have hint : ∫ x, ⟪(MeasureTheory.expCharLp ν₀ l.1 : _ → ℂ) x, (g : _ → ℂ) x⟫_ℂ ∂μ = 0 :=
          (integral_congr_ae <| by
            filter_upwards [hae_iff.mpr (MeasureTheory.expCharLp_ae_eq ν₀ l.1),
              expFuncLp_ae_eq μ l.1, hae_iff.mpr hmem.coeFn_toLp] with x hx1 hx2 hx3
            change ⟪(MeasureTheory.expCharLp ν₀ l.1 : _ → ℂ) x, (hmem.toLp _ : _ → ℂ) x⟫_ℂ =
              (starRingEnd ℂ) ⟪(expFuncLp μ l.1 : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ
            rw [hx1, hx2, hx3, RCLike.inner_apply, RCLike.inner_apply, Pi.star_apply, map_mul,
              RCLike.conj_conj, ← Complex.star_def, MeasureTheory.star_expChar,
              expFunc_def]).trans hconj
        rw [hint, mul_zero]
      apply Lp.ext
      filter_upwards [hae_iff.mpr hmem.coeFn_toLp,
        hae_iff.mpr (hg0 ▸ Lp.coeFn_zero ℂ 2 ν₀ : (g : _ → ℂ) =ᵐ[ν₀] 0),
        Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2 hx0
      have hstar : star ((f : _ → ℂ) x) = 0 := by
        have : (g : _ → ℂ) x = 0 := hx2
        rwa [hx1] at this
      rw [hx0, Pi.zero_apply]; exact star_eq_zero.mp hstar
  · refine iff_of_false (fun h ↦ hvalid ⟨h.isFiniteMeasure, h.ne_zero⟩)
      (fun ⟨hfin, hne, _⟩ ↦ hvalid ⟨hfin, hne⟩)

/-- Every spectrum of a finite spectral measure is nonempty. -/
theorem IsSpectrumOf.nonempty {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectrumOf μ Λ) : Λ.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨_, _, hpair⟩ := (isSpectrumOf_iff_isSpectralPair_normalized μ ∅).mp h
  have := hpair.isProbabilityMeasure
  have h0 := (MeasureTheory.isSpectralPair_iff_spectralSum_eq_one _ ∅).mp hpair 0
  simp at h0

/-- Bridge between `IsFiniteSpectralMeasure` and `MeasureTheory.IsSpectralMeasure` on the
normalized probability measure. -/
theorem isFiniteSpectralMeasure_iff_isSpectralMeasure_normalized
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsFiniteSpectralMeasure μ ↔
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ MeasureTheory.IsSpectralMeasure ((μ Set.univ)⁻¹ • μ) := by
  simp only [isFiniteSpectralMeasure_iff, MeasureTheory.isSpectralMeasure_iff,
    isSpectrumOf_iff_isSpectralPair_normalized, exists_and_left]

/-- A subset $\Omega \subseteq \mathbb{R}^d$ is a `MeasureTheory.IsSpectralSet` if and only if
$\Omega$ is measurable and $\mathrm{vol}|_\Omega$ is a finite spectral measure. -/
theorem isSpectralSet_iff_isFiniteSpectralMeasure_restrict
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasureTheory.IsSpectralSet Ω ↔
      MeasurableSet Ω ∧ IsFiniteSpectralMeasure (volume.restrict Ω) := by
  rw [MeasureTheory.isSpectralSet_iff, isFiniteSpectralMeasure_iff_isSpectralMeasure_normalized,
    Measure.restrict_apply_univ]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hpos, hfin, hspec⟩ ↦ ?_, fun ⟨hfin, hne, hspec⟩ ↦ ?_⟩
  · refine ⟨⟨by rwa [Measure.restrict_apply_univ]⟩, ?_, hspec⟩
    intro h0
    exact hpos.ne' (by simpa using congrArg (fun m : Measure _ ↦ m Set.univ) h0)
  · have hlt : volume Ω < ⊤ := by simpa using hfin.measure_univ_lt_top
    have hpos : 0 < volume Ω := pos_iff_ne_zero.mpr fun h0 ↦ hne <|
      Measure.measure_univ_eq_zero.mp (by rwa [Measure.restrict_apply_univ])
    exact ⟨hpos, hlt, hspec⟩

/-- For a bounded measurable set $\Omega \subseteq \mathbb{R}^d$ of positive Lebesgue measure,
`MeasureTheory.IsSpectralSet Ω` is equivalent to `IsFiniteSpectralMeasure (volume.restrict Ω)`. -/
theorem isSpectralSet_iff_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (_hbd : Bornology.IsBounded Ω) (hmeas : MeasurableSet Ω) (_hpos : 0 < volume Ω) :
    MeasureTheory.IsSpectralSet Ω ↔ IsFiniteSpectralMeasure (volume.restrict Ω) := by
  rw [isSpectralSet_iff_isFiniteSpectralMeasure_restrict, and_iff_right hmeas]

/-- Scaling a finite spectral measure by any positive finite scalar $c \in (0, \infty)$ preserves
its spectra. -/
theorem IsSpectrumOf.smul {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectrumOf μ Λ) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    IsSpectrumOf (c • μ) Λ := by
  obtain ⟨hfin, hne, hpair⟩ := (isSpectrumOf_iff_isSpectralPair_normalized μ Λ).mp h
  rw [isSpectrumOf_iff_isSpectralPair_normalized]
  have hpos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hne
  have hlt : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
  have hcfin : IsFiniteMeasure (c • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hctop.lt_top hlt⟩
  have hcne : c • μ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun m : Measure _ ↦ m Set.univ) h0
    simp only [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at this
    exact this.elim hc0 hpos.ne'
  have hnorm : ((c • μ) Set.univ)⁻¹ • (c • μ) = (μ Set.univ)⁻¹ • μ := by
    rw [smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), smul_smul,
      mul_right_comm c⁻¹ (μ Set.univ)⁻¹ c, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  exact ⟨hcfin, hcne, hnorm ▸ hpair⟩

/-- Translating a finite Borel measure preserves its spectra. -/
theorem IsSpectrumOf.map_add_const {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectrumOf μ Λ)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsSpectrumOf (μ.map (· + a)) Λ := by
  obtain ⟨hfin, hne, hpair⟩ := (isSpectrumOf_iff_isSpectralPair_normalized μ Λ).mp h
  rw [isSpectrumOf_iff_isSpectralPair_normalized]
  have hmeas : Measurable (· + a) := measurable_add_const a
  have huniv : (μ.map (· + a)) Set.univ = μ Set.univ := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
  have hfin' : IsFiniteMeasure (μ.map (· + a)) := ⟨huniv ▸ measure_lt_top μ Set.univ⟩
  have hne' : μ.map (· + a) ≠ 0 := fun h0 ↦
    hne (Measure.measure_univ_eq_zero.mp (by rw [← huniv, h0]; simp))
  refine ⟨hfin', hne', ?_⟩
  rw [huniv, ← Measure.map_smul _ hmeas.aemeasurable]
  exact hpair.map_add_const a

/-- Right translation of a spectrum preserves `IsSpectrumOf`. -/
theorem IsSpectrumOf.image_add_right {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectrumOf μ Λ)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectrumOf μ ((· + l₀) '' Λ) := by
  obtain ⟨hfin, hne, hpair⟩ := (isSpectrumOf_iff_isSpectralPair_normalized μ Λ).mp h
  exact (isSpectrumOf_iff_isSpectralPair_normalized μ _).mpr ⟨hfin, hne, hpair.image_add_right l₀⟩

/-- Left translation of a spectrum preserves `IsSpectrumOf`. -/
theorem IsSpectrumOf.image_add_left {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectrumOf μ Λ)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectrumOf μ ((l₀ + ·) '' Λ) := by
  obtain ⟨hfin, hne, hpair⟩ := (isSpectrumOf_iff_isSpectralPair_normalized μ Λ).mp h
  exact (isSpectrumOf_iff_isSpectralPair_normalized μ _).mpr ⟨hfin, hne, hpair.image_add_left l₀⟩

/-- Subtracting a constant vector from a spectrum preserves `IsSpectrumOf`. -/
theorem IsSpectrumOf.image_sub_const {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (h : IsSpectrumOf μ Λ)
    (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectrumOf μ ((· - l₀) '' Λ) := by
  have himg : (· - l₀) '' Λ = (· + -l₀) '' Λ := by ext x; simp [sub_eq_add_neg]
  rw [himg]; exact h.image_add_right (-l₀)

private lemma orthonormal_inv_sqrt_smul_expFuncLp (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (horth : IsExpOrthogonalSet μ Λ) :
    Orthonormal ℂ (fun l : Λ ↦ (((μ.real Set.univ).sqrt : ℂ)⁻¹) • expFuncLp μ l.1) := by
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have hc_ne : ((μ.real Set.univ).sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  rw [orthonormal_iff_ite]
  intro l₁ l₂
  by_cases heq : l₁ = l₂
  · subst heq
    simp only [↓reduceIte, inner_smul_left, inner_smul_right, inner_expFuncLp, sub_self,
      MeasureTheory.fourierMeasure_zero, map_inv₀, Complex.conj_ofReal]
    rw [show (μ.real Set.univ : ℂ) = ((μ.real Set.univ).sqrt : ℂ) * ((μ.real Set.univ).sqrt : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le],
      inv_mul_cancel_left₀ hc_ne, inv_mul_cancel₀ hc_ne]
  · simp only [heq, ↓reduceIte, inner_smul_left, inner_smul_right, inner_expFuncLp]
    rw [horth l₁.1 l₁.2 l₂.1 l₂.2 (fun hv ↦ heq (Subtype.ext hv)), mul_zero, mul_zero]

/-- Parseval identity characterization of a spectrum for a nonzero finite Borel measure:
$\Lambda$ is a spectrum of $\mu$ if and only if $E(\Lambda)$ is mutually orthogonal in $L^2(\mu)$
and $\sum_{\lambda \in \Lambda} |\langle f, e_\lambda \rangle_{L^2(\mu)}|^2 =
\mu(\mathbb{R}^d) \|f\|_{L^2(\mu)}^2$ holds as a convergent `HasSum` for every $f \in L^2(\mu)$. -/
theorem isSpectrumOf_iff_parseval (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectrumOf μ Λ ↔
      IsExpOrthogonalSet μ Λ ∧
        ∀ f : Lp ℂ 2 μ, HasSum (fun l : Λ ↦ ‖⟪f, expFuncLp μ l.1⟫_ℂ‖ ^ 2)
          (μ.real Set.univ * ‖f‖ ^ 2) := by
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  let c : ℝ := (μ.real Set.univ).sqrt
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  let e : Λ → Lp ℂ 2 μ := fun l ↦ ((c : ℂ)⁻¹) • expFuncLp μ l.1
  have hterm : ∀ (f : Lp ℂ 2 μ) (l : Λ),
      ‖⟪f, expFuncLp μ l.1⟫_ℂ‖ ^ 2 = μ.real Set.univ * ‖⟪f, e l⟫_ℂ‖ ^ 2 := fun f l ↦ by
    dsimp only [e]
    rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      mul_pow, inv_pow, Real.sq_sqrt hpos.le, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  constructor
  · intro h
    refine ⟨h.isExpOrthogonalSet, fun f ↦ ?_⟩
    have horth : Orthonormal ℂ e := orthonormal_inv_sqrt_smul_expFuncLp μ h.isExpOrthogonalSet
    have hspan : Submodule.span ℂ (Set.range e) =
        Submodule.span ℂ (Set.range fun l : Λ ↦ expFuncLp μ l.1) := by
      apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨l, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · change expFuncLp μ l.1 ∈ Submodule.span ℂ (Set.range e)
        rw [show expFuncLp μ l.1 = (c : ℂ) • e l by
          dsimp only [e]
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hdense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ := hspan ▸ h.dense_span
    let b : HilbertBasis Λ ℂ (Lp ℂ 2 μ) := HilbertBasis.mk horth hdense.ge
    have hb : ∀ l : Λ, b l = e l := fun l ↦ congrFun (HilbertBasis.coe_mk horth hdense.ge) l
    have hre := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner f f)
    have h1 : ∀ l : Λ, (⟪f, b l⟫_ℂ * ⟪b l, f⟫_ℂ).re = ‖⟪f, e l⟫_ℂ‖ ^ 2 := fun l ↦ by
      rw [hb l, ← inner_conj_symm (e l) f, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have h2 : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by
      simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    simp only [Complex.reCLM_apply, h1, h2] at hre
    exact (hre.mul_left (μ.real Set.univ)).congr_fun fun l ↦ hterm f l
  · rintro ⟨horth, hparseval⟩
    rw [isSpectrumOf_iff]
    refine ⟨NeZero.ne μ, horth.countable, horth, ?_⟩
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    have h0 : HasSum (fun l : Λ ↦ ‖⟪f, expFuncLp μ l.1⟫_ℂ‖ ^ 2) 0 := by
      convert hasSum_zero (α := ℝ) (β := Λ) with l
      have hl : ⟪expFuncLp μ l.1, f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨l, rfl⟩)
      rw [← inner_conj_symm, hl, map_zero, norm_zero, zero_pow two_ne_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ((hparseval f).unique h0)).resolve_left hpos.ne'))

/-- `tsum` form of the Parseval characterization for a nonzero finite Borel measure. -/
theorem isSpectrumOf_iff_tsum_parseval (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectrumOf μ Λ ↔
      IsExpOrthogonalSet μ Λ ∧
        ∀ f : Lp ℂ 2 μ,
          (∑' l : Λ, ‖⟪f, expFuncLp μ l.1⟫_ℂ‖ ^ 2) = μ.real Set.univ * ‖f‖ ^ 2 := by
  rw [isSpectrumOf_iff_parseval]
  refine and_congr_right fun horth ↦ forall_congr' fun f ↦ ?_
  have horth_e := orthonormal_inv_sqrt_smul_expFuncLp μ horth
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have hsum : Summable fun l : Λ ↦ ‖⟪f, expFuncLp μ l.1⟫_ℂ‖ ^ 2 := by
    refine ((horth_e.inner_products_summable f).mul_left (μ.real Set.univ)).congr fun l ↦ ?_
    rw [norm_inner_symm _ f, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hpos.le,
      ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  exact hsum.hasSum_iff

end OrthogonalAndSpectrum

/-! ### 3. Jorgensen–Pedersen theorem and entire analytic extension -/

section JorgensenPedersen

variable {d : ℕ}

private lemma spectralSum_normalized (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.spectralSum μ Λ ξ =
      (μ.real Set.univ) ^ 2 * MeasureTheory.spectralSum ((μ Set.univ)⁻¹ • μ) Λ ξ := by
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  rw [MeasureTheory.spectralSum_def, MeasureTheory.spectralSum_def, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [MeasureTheory.fourierMeasure_smul, ENNReal.toReal_inv, ← Measure.real_def, norm_mul,
    Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul]

/-- Bessel characterization of exponential orthogonality for finite Borel measures:
$E(\Lambda)$ is mutually orthogonal in $L^2(\mu)$ if and only if for every $\xi \in \mathbb{R}^d$,
the series $\sum_{\lambda \in \Lambda} |\widehat{\mu}(\xi + \lambda)|^2$ is summable and bounded by
$\mu(\mathbb{R}^d)^2$. -/
theorem isExpOrthogonalSet_iff_spectralSum_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExpOrthogonalSet μ Λ ↔
      ∀ ξ, Summable (fun l : Λ ↦ ‖MeasureTheory.fourierMeasure μ (ξ + l.1)‖ ^ 2) ∧
        MeasureTheory.spectralSum μ Λ ξ ≤ (μ.real Set.univ) ^ 2 := by
  by_cases hμ : μ = 0
  · subst hμ; simp [IsExpOrthogonalSet, MeasureTheory.spectralSum_def]
  · have : NeZero μ := ⟨hμ⟩
    have hpos : 0 < μ.real Set.univ := measureReal_univ_pos μ
    let ν₀ := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_normalized hμ
    constructor
    · intro horth ξ
      have horth_ν₀ : Orthonormal ℂ (fun l : Λ ↦ MeasureTheory.expCharLp ν₀ l.1) := by
        rw [orthonormal_expCharLp_iff_isExpOrthogonalSet]
        intro l₁ hl₁ l₂ hl₂ hne
        rw [MeasureTheory.fourierMeasure_smul, horth l₁ hl₁ l₂ hl₂ hne, mul_zero]
      refine ⟨((MeasureTheory.summable_norm_fourierMeasure_sq_of_orthonormal horth_ν₀ ξ).mul_left
          ((μ.real Set.univ) ^ 2)).congr fun l ↦ ?_, ?_⟩
      · rw [MeasureTheory.fourierMeasure_smul, ENNReal.toReal_inv, ← Measure.real_def, norm_mul,
          Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul]
      · rw [spectralSum_normalized μ Λ ξ]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (MeasureTheory.spectralSum_le_one_of_orthonormal horth_ν₀ ξ)
    · intro h
      classical
      rw [isExpOrthogonalSet_iff]
      intro l₁ hl₁ l₂ hl₂ hne
      let a : Λ := ⟨l₂, hl₂⟩
      let b : Λ := ⟨l₁, hl₁⟩
      have hab : a ≠ b := fun heq ↦ hne.symm (congrArg Subtype.val heq)
      obtain ⟨hsum, hle⟩ := h (-l₂)
      have hpair_le : ∑ l ∈ ({a, b} : Finset Λ),
          ‖MeasureTheory.fourierMeasure μ (-l₂ + l.1)‖ ^ 2 ≤ (μ.real Set.univ) ^ 2 :=
        (hsum.sum_le_tsum {a, b} fun _ _ ↦ sq_nonneg _).trans hle
      rw [Finset.sum_pair hab] at hpair_le
      have ha : ‖MeasureTheory.fourierMeasure μ (-l₂ + a.1)‖ ^ 2 = (μ.real Set.univ) ^ 2 := by
        change ‖MeasureTheory.fourierMeasure μ (-l₂ + l₂)‖ ^ 2 = _
        rw [neg_add_cancel, MeasureTheory.fourierMeasure_zero, Complex.norm_of_nonneg hpos.le]
      have hb0 : ‖MeasureTheory.fourierMeasure μ (-l₂ + l₁)‖ ^ 2 = 0 :=
        le_antisymm (by change _ ≤ _ at hpair_le; linarith) (sq_nonneg _)
      rw [neg_add_eq_sub] at hb0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)

/-- Extended-nonnegative-real form of the Bessel characterization of `IsExpOrthogonalSet`,
encoding summability and the upper bound simultaneously without real `tsum` truncation. -/
theorem isExpOrthogonalSet_iff_ennreal_spectralSum_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExpOrthogonalSet μ Λ ↔
      ∀ ξ, (∑' l : Λ, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ (ξ + l.1)‖ ^ 2)) ≤
        ENNReal.ofReal ((μ.real Set.univ) ^ 2) := by
  rw [isExpOrthogonalSet_iff_spectralSum_le]
  refine forall_congr' fun ξ ↦ ⟨fun ⟨hsum, hle⟩ ↦ ?_, fun henn ↦ ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
    exact ENNReal.ofReal_le_ofReal hle
  · have hfin_sum : ∀ s : Finset Λ,
        ∑ l ∈ s, ‖MeasureTheory.fourierMeasure μ (ξ + l.1)‖ ^ 2 ≤ (μ.real Set.univ) ^ 2 :=
      fun s ↦ (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp <| by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        exact (sum_le_tsum s).trans henn
    have hsum : Summable (fun l : Λ ↦ ‖MeasureTheory.fourierMeasure μ (ξ + l.1)‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_sum
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_sum⟩

private lemma norm_lp_two_le_of_ae_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : Lp ℂ 2 ν} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂ν, ‖(f : α → ℂ) x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def]
  have he := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable f) hf
  simp only [measure_univ, ENNReal.one_rpow, one_mul] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)

private def besselCLM {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {w : ι → E} (hw : Orthonormal ℂ w) : E →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun i ↦ ⟪w i, g⟫_ℂ, memℓp_gen (by simpa using hw.inner_products_summable g)⟩
      map_add' := fun g₁ g₂ ↦ by ext i; exact inner_add_right _ _ _
      map_smul' := fun c g ↦ by ext i; exact inner_smul_right _ _ _ }
    1 fun g ↦ by
      rw [one_mul]
      have hsq : ‖(⟨fun i ↦ ⟪w i, g⟫_ℂ,
          memℓp_gen (by simpa using hw.inner_products_summable g)⟩ :
          lp (fun _ : ι ↦ ℂ) 2)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        have hrpow := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (⟨fun i ↦ ⟪w i, g⟫_ℂ, memℓp_gen (by simpa using hw.inner_products_summable g)⟩ :
            lp (fun _ : ι ↦ ℂ) 2)
        norm_cast at hrpow
        exact hrpow.trans_le (hw.tsum_inner_products_le g)
      exact le_of_sq_le_sq hsq (norm_nonneg g)

private lemma summable_lp_two_mul {ι : Type*} (a b : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i ↦ a i * b i := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]; norm_num
  exact .of_norm_bounded (lp.summable_mul hpq a b) fun i ↦ (norm_mul (a i) (b i)).le

private lemma isBoundedBilinearMap_lp_two_mul {ι : Type*} :
    IsBoundedBilinearMap ℂ
      (fun p : lp (fun _ : ι ↦ ℂ) 2 × lp (fun _ : ι ↦ ℂ) 2 ↦ ∑' i : ι, p.1 i * p.2 i) where
  add_left a₁ a₂ b := by
    simp only [lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summable_lp_two_mul a₁ b).tsum_add (summable_lp_two_mul a₂ b)
  smul_left c a b := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  add_right a b₁ b₂ := by
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (summable_lp_two_mul a b₁).tsum_add (summable_lp_two_mul a b₂)
  smul_right c a b := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (a _), tsum_mul_left]
  bound := ⟨1, zero_lt_one, fun a b ↦ by
    have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
      rw [Real.holderConjugate_iff]; norm_num
    rw [one_mul]
    exact (norm_tsum_le_tsum_norm (summable_lp_two_mul a b).norm).trans <| by
      simp_rw [norm_mul]; exact lp.tsum_mul_le_mul_norm' hpq a b⟩

/-- **Entire analytic extension of the spectral sum.** For any compactly supported finite Borel
measure $\mu$ on $\mathbb{R}^d$ and any orthogonal exponential set $\Lambda \subseteq \mathbb{R}^d$
for $\mu$, the sum $\xi \mapsto \sum_{\lambda \in \Lambda} |\widehat{\mu}(\xi + \lambda)|^2$
extends to an entire holomorphic function $F : \mathbb{C}^d \to \mathbb{C}$. -/
theorem exists_entire_extension_spectralSum (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (hsupp : IsCompact (Measure.support μ))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (horth : IsExpOrthogonalSet μ Λ) :
    ∃ F : (Fin d → ℂ) → ℂ, Differentiable ℂ F ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        F (fun i ↦ (ξ i : ℂ)) = (MeasureTheory.spectralSum μ Λ ξ : ℂ) := by
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨0, differentiable_const 0, fun _ ↦ by simp [MeasureTheory.spectralSum_def]⟩
  have : NeZero μ := ⟨hμ⟩
  let ν₀ := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_normalized hμ
  let K : Set (EuclideanSpace ℝ (Fin d)) := Measure.support μ
  have hK_meas : MeasurableSet K := Measure.isClosed_support.measurableSet
  have hK_ae : ∀ᵐ x ∂ν₀, x ∈ K := by
    rw [ae_iff, show {x | x ∉ K} = (Measure.support μ)ᶜ from rfl, smul_apply,
      Measure.measure_compl_support, smul_zero]
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0)
  let φ : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z x ↦ -(2 * Real.pi * Complex.I) * ∑ i : Fin d, z i * (x i : ℂ)
  let M : ℝ := 2 * Real.pi * d * R + 1
  have hM_pos : 0 < M := by dsimp only [M, R]; positivity
  have hφ_bound : ∀ (z : Fin d → ℂ) {x : EuclideanSpace ℝ (Fin d)}, x ∈ K →
      ‖φ z x‖ ≤ M * ‖z‖ := fun z {x} hx ↦ by
    dsimp only [φ]
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
    calc 2 * Real.pi * ‖∑ i : Fin d, z i * (x i : ℂ)‖
        ≤ 2 * Real.pi * ∑ i : Fin d, ‖z i * (x i : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 2 * Real.pi * ∑ _i : Fin d, ‖z‖ * R := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (norm_le_pi_norm z i)
            ((PiLp.norm_apply_le x i).trans (hK_norm x hx)) (norm_nonneg _) (norm_nonneg z)
      _ = (2 * Real.pi * d * R) * ‖z‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg z)
  have hφ_cont : ∀ z : Fin d → ℂ, Continuous (φ z) := fun z ↦ by
    dsimp only [φ]; fun_prop
  let ψ : (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ K.indicator fun x ↦ Complex.exp (φ z x)
  have hψ_mem : ∀ z : Fin d → ℂ, MemLp (ψ z) 2 ν₀ := fun z ↦
    MemLp.of_bound
      ((Complex.continuous_exp.comp (hφ_cont z)).measurable.indicator hK_meas).aestronglyMeasurable
      (Real.exp (M * ‖z‖)) (ae_of_all ν₀ fun x ↦ by
        dsimp only [ψ]
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
          exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hφ_bound z hx))
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le)
  let Ψ : (Fin d → ℂ) → Lp ℂ 2 ν₀ := fun z ↦ (hψ_mem z).toLp (ψ z)
  let δψ : (Fin d → ℂ) → (Fin d → ℂ) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z₀ h ↦ K.indicator fun x ↦ φ h x * Complex.exp (φ z₀ x)
  have hδψ_bound : ∀ (z₀ h : Fin d → ℂ) (x : EuclideanSpace ℝ (Fin d)),
      ‖δψ z₀ h x‖ ≤ M * Real.exp (M * ‖z₀‖) * ‖h‖ := fun z₀ h x ↦ by
    dsimp only [δψ]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, norm_mul]
      calc ‖φ h x‖ * ‖Complex.exp (φ z₀ x)‖
          ≤ (M * ‖h‖) * Real.exp (M * ‖z₀‖) :=
            mul_le_mul (hφ_bound h hx)
              ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hφ_bound z₀ hx)))
              (norm_nonneg _) (by positivity)
        _ = M * Real.exp (M * ‖z₀‖) * ‖h‖ := by ring
    · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  have hδψ_mem : ∀ z₀ h : Fin d → ℂ, MemLp (δψ z₀ h) 2 ν₀ := fun z₀ h ↦
    MemLp.of_bound
      (((hφ_cont h).mul (Complex.continuous_exp.comp
        (hφ_cont z₀))).measurable.indicator hK_meas).aestronglyMeasurable
      (M * Real.exp (M * ‖z₀‖) * ‖h‖) (ae_of_all ν₀ (hδψ_bound z₀ h))
  let Llin : (Fin d → ℂ) → (Fin d → ℂ) →ₗ[ℂ] Lp ℂ 2 ν₀ := fun z₀ ↦
    { toFun := fun h ↦ (hδψ_mem z₀ h).toLp (δψ z₀ h)
      map_add' := fun h₁ h₂ ↦ Lp.ext <| by
        filter_upwards [(hδψ_mem z₀ (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((hδψ_mem z₀ h₁).toLp _) ((hδψ_mem z₀ h₂).toLp _),
          (hδψ_mem z₀ h₁).coeFn_toLp, (hδψ_mem z₀ h₂).coeFn_toLp] with x h12 hadd ha hb
        rw [h12, hadd, Pi.add_apply, ha, hb]
        by_cases hx : x ∈ K
        · simp only [δψ, φ, Set.indicator_of_mem hx, Pi.add_apply, add_mul,
            Finset.sum_add_distrib, mul_add]
        · simp [δψ, hx]
      map_smul' := fun c h ↦ Lp.ext <| by
        filter_upwards [(hδψ_mem z₀ (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((hδψ_mem z₀ h).toLp _), (hδψ_mem z₀ h).coeFn_toLp]
          with x hc hsmul ha
        dsimp only [RingHom.id_apply]
        rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, ha]
        by_cases hx : x ∈ K
        · simp only [δψ, φ, Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
          rw [show (∑ i : Fin d, c * h i * (x i : ℂ)) =
            c * ∑ i : Fin d, h i * (x i : ℂ) by rw [Finset.mul_sum]; congr 1; ext i; ring]
          ring
        · simp [δψ, hx] }
  let L : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] Lp ℂ 2 ν₀ := fun z₀ ↦
    (Llin z₀).mkContinuous (M * Real.exp (M * ‖z₀‖)) fun h ↦
      norm_lp_two_le_of_ae_bound (by positivity) <| by
        filter_upwards [(hδψ_mem z₀ h).coeFn_toLp] with x hx
        change ‖((hδψ_mem z₀ h).toLp (δψ z₀ h) : _ → ℂ) x‖ ≤ _
        rw [hx]; exact hδψ_bound z₀ h x
  have hΨ_diff : Differentiable ℂ Ψ := fun z₀ ↦ by
    refine HasFDerivAt.differentiableAt (f' := L z₀) ?_
    rw [hasFDerivAt_iff_tendsto]
    let C : ℝ := Real.exp (M * ‖z₀‖) * M ^ 2
    have hlim : Tendsto (fun z : Fin d → ℂ ↦ C * ‖z - z₀‖) (𝓝 z₀) (𝓝 0) := by
      have hc : Continuous (fun z : Fin d → ℂ ↦ C * ‖z - z₀‖) := by fun_prop
      simpa using hc.tendsto z₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds z₀ (inv_pos.mpr hM_pos)] with z hz
    have hdist : ‖z - z₀‖ ≤ M⁻¹ := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le
    have hrem : ‖Ψ z - Ψ z₀ - L z₀ (z - z₀)‖ ≤ C * ‖z - z₀‖ ^ 2 := by
      refine norm_lp_two_le_of_ae_bound (by positivity) ?_
      have hLcoe : ∀ᵐ x ∂ν₀, (L z₀ (z - z₀) : _ → ℂ) x = δψ z₀ (z - z₀) x :=
        (hδψ_mem z₀ (z - z₀)).coeFn_toLp
      filter_upwards [Lp.coeFn_sub (Ψ z - Ψ z₀) (L z₀ (z - z₀)), Lp.coeFn_sub (Ψ z) (Ψ z₀),
        (hψ_mem z).coeFn_toLp, (hψ_mem z₀).coeFn_toLp, hLcoe] with x hsub1 hsub2 hz_coe hz0_coe hL
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hz_coe, hz0_coe, hL]
      by_cases hxK : x ∈ K
      · dsimp only [ψ, δψ]
        rw [Set.indicator_of_mem hxK, Set.indicator_of_mem hxK, Set.indicator_of_mem hxK]
        have hφ_add : φ z x = φ z₀ x + φ (z - z₀) x := by
          dsimp only [φ]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.sub_apply, ← add_mul, add_sub_cancel]
        have hφ_le1 : ‖φ (z - z₀) x‖ ≤ 1 :=
          (hφ_bound (z - z₀) hxK).trans ((mul_le_mul_of_nonneg_left hdist hM_pos.le).trans_eq
            (mul_inv_cancel₀ hM_pos.ne'))
        rw [hφ_add, Complex.exp_add, show Complex.exp (φ z₀ x) * Complex.exp (φ (z - z₀) x) -
            Complex.exp (φ z₀ x) - φ (z - z₀) x * Complex.exp (φ z₀ x) =
            Complex.exp (φ z₀ x) * (Complex.exp (φ (z - z₀) x) - 1 - φ (z - z₀) x) by ring,
          norm_mul]
        calc ‖Complex.exp (φ z₀ x)‖ * ‖Complex.exp (φ (z - z₀) x) - 1 - φ (z - z₀) x‖
            ≤ Real.exp (M * ‖z₀‖) * ‖φ (z - z₀) x‖ ^ 2 :=
              mul_le_mul
                ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hφ_bound z₀ hxK)))
                (Complex.norm_exp_sub_one_sub_id_le hφ_le1) (norm_nonneg _) (by positivity)
          _ ≤ Real.exp (M * ‖z₀‖) * (M * ‖z - z₀‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hφ_bound (z - z₀) hxK) 2) (by positivity)
          _ = C * ‖z - z₀‖ ^ 2 := by dsimp only [C]; ring
      · dsimp only [ψ, δψ]
        rw [Set.indicator_of_notMem hxK, Set.indicator_of_notMem hxK, Set.indicator_of_notMem hxK,
          sub_zero, sub_zero, norm_zero]; positivity
    calc ‖z - z₀‖⁻¹ * ‖Ψ z - Ψ z₀ - L z₀ (z - z₀)‖
        ≤ ‖z - z₀‖⁻¹ * (C * ‖z - z₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ C * ‖z - z₀‖ := by
          by_cases h0 : ‖z - z₀‖ = 0
          · simp [h0]
          · rw [show ‖z - z₀‖⁻¹ * (C * ‖z - z₀‖ ^ 2) = C * (‖z - z₀‖⁻¹ * ‖z - z₀‖) * ‖z - z₀‖ by
              ring, inv_mul_cancel₀ h0, mul_one]
  have horth_ν₀ : IsExpOrthogonalSet ν₀ Λ := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    rw [MeasureTheory.fourierMeasure_smul, horth l₁ hl₁ l₂ hl₂ hne, mul_zero]
  let B_u := besselCLM (orthonormal_expFuncLp_of_isProbabilityMeasure horth_ν₀)
  let B_v := besselCLM ((orthonormal_expCharLp_iff_isExpOrthogonalSet Λ).mpr horth_ν₀)
  let F : (Fin d → ℂ) → ℂ :=
    fun z ↦ ((μ.real Set.univ : ℂ) ^ 2) * ∑' l : Λ, (B_u (Ψ z)) l * (B_v (Ψ (-z))) l
  have hF_diff : Differentiable ℂ F :=
    (isBoundedBilinearMap_lp_two_mul.differentiable.comp
      ((B_u.differentiable.comp hΨ_diff).prodMk
        (B_v.differentiable.comp (hΨ_diff.comp differentiable_id.neg)))).const_mul _
  refine ⟨F, hF_diff, fun ξ ↦ ?_⟩
  have hΨ_real : ∀ η : EuclideanSpace ℝ (Fin d),
      Ψ (fun i ↦ (η i : ℂ)) = MeasureTheory.expCharLp ν₀ η := fun η ↦ Lp.ext <| by
    filter_upwards [(hψ_mem (fun i ↦ (η i : ℂ))).coeFn_toLp,
      MeasureTheory.expCharLp_ae_eq ν₀ η, hK_ae] with x h1 h2 hxK
    rw [h1, h2]
    dsimp only [ψ, φ]
    rw [Set.indicator_of_mem hxK, MeasureTheory.expChar_def]
    congr 2
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, mul_comm (η i : ℂ)]
  have hneg_real : (-(fun i : Fin d ↦ (ξ i : ℂ))) = fun i ↦ ((-ξ) i : ℂ) := by ext i; simp
  dsimp only [F]
  rw [hneg_real, hΨ_real ξ, hΨ_real (-ξ)]
  have hterm : ∀ l : Λ,
      (B_u (MeasureTheory.expCharLp ν₀ ξ)) l * (B_v (MeasureTheory.expCharLp ν₀ (-ξ))) l =
        ((‖MeasureTheory.fourierMeasure ν₀ (ξ + l.1)‖ ^ 2 : ℝ) : ℂ) := fun l ↦ by
    change ⟪expFuncLp ν₀ l.1, MeasureTheory.expCharLp ν₀ ξ⟫_ℂ *
      ⟪MeasureTheory.expCharLp ν₀ l.1, MeasureTheory.expCharLp ν₀ (-ξ)⟫_ℂ = _
    rw [expFuncLp_def, MeasureTheory.inner_expCharLp, MeasureTheory.inner_expCharLp,
      sub_neg_eq_add, show -ξ - l.1 = -(ξ + l.1) by abel, MeasureTheory.fourierMeasure_neg,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, ← MeasureTheory.spectralSum_def, spectralSum_normalized μ Λ ξ,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- **Jorgensen–Pedersen Theorem for finite Borel measures.** A subset $\Lambda \subseteq
\mathbb{R}^d$ is a spectrum of a nonzero finite Borel measure $\mu$ on $\mathbb{R}^d$ if and only
if $\sum_{\lambda \in \Lambda} |\widehat{\mu}(\xi + \lambda)|^2 = \mu(\mathbb{R}^d)^2$ for every
$\xi \in \mathbb{R}^d$. -/
theorem isSpectrumOf_iff_spectralSum_eq (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectrumOf μ Λ ↔ ∀ ξ, MeasureTheory.spectralSum μ Λ ξ = (μ.real Set.univ) ^ 2 := by
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  let ν₀ := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_normalized (NeZero.ne μ)
  rw [isSpectrumOf_iff_isSpectralPair_normalized,
    and_iff_right (inferInstance : IsFiniteMeasure μ), and_iff_right (NeZero.ne μ),
    MeasureTheory.isSpectralPair_iff_spectralSum_eq_one ν₀ Λ]
  refine forall_congr' fun ξ ↦ ?_
  rw [spectralSum_normalized μ Λ ξ]
  exact ⟨fun h ↦ by rw [h, mul_one], fun h ↦
    mul_left_cancel₀ (pow_ne_zero 2 hpos.ne') (by rw [h, mul_one])⟩

end JorgensenPedersen

/-! ### 4. Product Euclidean spaces, product measures, and linear pushforwards -/

section ProductMeasures

variable {n m : ℕ}

/-- Coordinate concatenation `(x, y) ↦ (x, y)` from
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` into `EuclideanSpace ℝ (Fin (n + m))`. -/
@[expose] def pairVec (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))

/-- Projection onto the first `n` coordinates of `EuclideanSpace ℝ (Fin (n + m))`. -/
@[expose] def fstVec (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.castAdd m i))

/-- Projection onto the last `m` coordinates of `EuclideanSpace ℝ (Fin (n + m))`. -/
@[expose] def sndVec (z : EuclideanSpace ℝ (Fin (n + m))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ z (Fin.natAdd n j))

/-- Embedding $\tau(t) = (t, 0) \in \mathbb{R}^{n+m}$ of a vector $t \in \mathbb{R}^n$ into the
first factor of $\mathbb{R}^{n+m}$. -/
@[expose] def tauVec (t : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + m)) :=
  pairVec t 0

@[simp] lemma pairVec_apply_castAdd (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    pairVec x y (Fin.castAdd m i) = x i := Fin.append_left (WithLp.ofLp x) (WithLp.ofLp y) i
@[simp] lemma pairVec_apply_natAdd (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    pairVec x y (Fin.natAdd n j) = y j := Fin.append_right (WithLp.ofLp x) (WithLp.ofLp y) j
@[simp] lemma fstVec_apply (z : EuclideanSpace ℝ (Fin (n + m))) (i : Fin n) :
    fstVec z i = z (Fin.castAdd m i) := rfl
@[simp] lemma sndVec_apply (z : EuclideanSpace ℝ (Fin (n + m))) (j : Fin m) :
    sndVec z j = z (Fin.natAdd n j) := rfl
@[simp] lemma fstVec_pairVec (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    fstVec (pairVec x y) = x := by ext i; simp
@[simp] lemma sndVec_pairVec (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    sndVec (pairVec x y) = y := by ext j; simp
@[simp] lemma pairVec_fstVec_sndVec (z : EuclideanSpace ℝ (Fin (n + m))) :
    pairVec (fstVec z) (sndVec z) = z := by
  ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
@[simp] lemma pairVec_eq_iff {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} :
    pairVec x₁ y₁ = pairVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by rw [← fstVec_pairVec x₁ y₁, h, fstVec_pairVec],
    by rw [← sndVec_pairVec x₁ y₁, h, sndVec_pairVec]⟩,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
lemma ext_fstVec_sndVec {z₁ z₂ : EuclideanSpace ℝ (Fin (n + m))}
    (h₁ : fstVec z₁ = fstVec z₂) (h₂ : sndVec z₁ = sndVec z₂) : z₁ = z₂ := by
  rw [← pairVec_fstVec_sndVec z₁, ← pairVec_fstVec_sndVec z₂, h₁, h₂]
@[simp] lemma pairVec_zero :
    pairVec (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
@[simp] lemma pairVec_add (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    pairVec (x₁ + x₂) (y₁ + y₂) = pairVec x₁ y₁ + pairVec x₂ y₂ := by
  ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
@[simp] lemma pairVec_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    pairVec (x₁ - x₂) (y₁ - y₂) = pairVec x₁ y₁ - pairVec x₂ y₂ := by
  ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
@[simp] lemma pairVec_neg (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    pairVec (-x) (-y) = -pairVec x y := by
  ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
@[simp] lemma pairVec_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    pairVec (r • x) (r • y) = r • pairVec x y := by
  ext k; exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
@[simp] lemma fstVec_zero : fstVec (0 : EuclideanSpace ℝ (Fin (n + m))) = 0 := by ext i; simp
@[simp] lemma sndVec_zero : sndVec (0 : EuclideanSpace ℝ (Fin (n + m))) = 0 := by ext j; simp
@[simp] lemma fstVec_add (z₁ z₂ : EuclideanSpace ℝ (Fin (n + m))) :
    fstVec (z₁ + z₂) = fstVec z₁ + fstVec z₂ := by ext i; simp
@[simp] lemma sndVec_add (z₁ z₂ : EuclideanSpace ℝ (Fin (n + m))) :
    sndVec (z₁ + z₂) = sndVec z₁ + sndVec z₂ := by ext j; simp
@[simp] lemma fstVec_sub (z₁ z₂ : EuclideanSpace ℝ (Fin (n + m))) :
    fstVec (z₁ - z₂) = fstVec z₁ - fstVec z₂ := by ext i; simp
@[simp] lemma sndVec_sub (z₁ z₂ : EuclideanSpace ℝ (Fin (n + m))) :
    sndVec (z₁ - z₂) = sndVec z₁ - sndVec z₂ := by ext j; simp
@[simp] lemma fstVec_neg (z : EuclideanSpace ℝ (Fin (n + m))) :
    fstVec (-z) = -fstVec z := by ext i; simp
@[simp] lemma sndVec_neg (z : EuclideanSpace ℝ (Fin (n + m))) :
    sndVec (-z) = -sndVec z := by ext j; simp
@[simp] lemma fstVec_smul (r : ℝ) (z : EuclideanSpace ℝ (Fin (n + m))) :
    fstVec (r • z) = r • fstVec z := by ext i; simp
@[simp] lemma sndVec_smul (r : ℝ) (z : EuclideanSpace ℝ (Fin (n + m))) :
    sndVec (r • z) = r • sndVec z := by ext j; simp

/-- Orthogonal inner-product decomposition on `EuclideanSpace ℝ (Fin (n + m))`. -/
lemma inner_pairVec (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪pairVec x₁ y₁, pairVec x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]; simp

lemma norm_pairVec_sq (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ‖pairVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]; simp

/-- Canonical linear isometric equivalence between
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))` and
`EuclideanSpace ℝ (Fin (n + m))`. -/
@[expose] def pairWithLpLinearIsometryEquiv (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n + m)) :=
  LinearEquiv.isometryOfInner
    { toFun := fun p ↦ pairVec (WithLp.ofLp p).1 (WithLp.ofLp p).2
      map_add' := fun _ _ ↦ pairVec_add _ _ _ _
      map_smul' := fun r _ ↦ pairVec_smul r _ _
      invFun := fun z ↦ WithLp.toLp 2 (fstVec z, sndVec z)
      left_inv := fun _ ↦ (WithLp.ofLp_injective 2) (Prod.ext (by simp) (by simp))
      right_inv := fun z ↦ pairVec_fstVec_sndVec z }
    fun p₁ p₂ ↦ by
      change ⟪pairVec (WithLp.ofLp p₁).1 (WithLp.ofLp p₁).2,
        pairVec (WithLp.ofLp p₂).1 (WithLp.ofLp p₂).2⟫_ℝ = ⟪p₁, p₂⟫_ℝ
      rw [inner_pairVec, WithLp.prod_inner_apply]

/-- Canonical continuous linear equivalence between
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin (n + m))`. -/
@[expose] def pairContinuousLinearEquiv (n m : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m))).symm.trans
    (pairWithLpLinearIsometryEquiv n m).toContinuousLinearEquiv

@[simp] lemma pairContinuousLinearEquiv_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pairContinuousLinearEquiv n m p = pairVec p.1 p.2 := by
  ext k; exact Fin.addCases (fun _ ↦ rfl) (fun _ ↦ rfl) k
@[simp] lemma pairContinuousLinearEquiv_symm_apply (z : EuclideanSpace ℝ (Fin (n + m))) :
    (pairContinuousLinearEquiv n m).symm z = (fstVec z, sndVec z) := by
  apply (pairContinuousLinearEquiv n m).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, pairContinuousLinearEquiv_apply,
    pairVec_fstVec_sndVec]

lemma tauVec_def (t : EuclideanSpace ℝ (Fin n)) : tauVec (m := m) t = pairVec t 0 := rfl
@[simp] lemma tauVec_apply_castAdd (t : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tauVec (m := m) t (Fin.castAdd m i) = t i := by simp [tauVec_def]
@[simp] lemma tauVec_apply_natAdd (t : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    tauVec (m := m) t (Fin.natAdd n j) = 0 := by simp [tauVec_def]
@[simp] lemma fstVec_tauVec (t : EuclideanSpace ℝ (Fin n)) :
    fstVec (tauVec (m := m) t) = t := by simp [tauVec_def]
@[simp] lemma sndVec_tauVec (t : EuclideanSpace ℝ (Fin n)) :
    sndVec (tauVec (m := m) t) = 0 := by simp [tauVec_def]
@[simp] lemma tauVec_zero :
    tauVec (m := m) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [tauVec_def]
@[simp] lemma tauVec_add (t₁ t₂ : EuclideanSpace ℝ (Fin n)) :
    tauVec (m := m) (t₁ + t₂) = tauVec t₁ + tauVec t₂ := by
  rw [tauVec_def, tauVec_def, tauVec_def, ← pairVec_add, add_zero]
@[simp] lemma tauVec_neg (t : EuclideanSpace ℝ (Fin n)) :
    tauVec (m := m) (-t) = -tauVec t := by
  rw [tauVec_def, tauVec_def, ← pairVec_neg, neg_zero]
@[simp] lemma tauVec_sub (t₁ t₂ : EuclideanSpace ℝ (Fin n)) :
    tauVec (m := m) (t₁ - t₂) = tauVec t₁ - tauVec t₂ := by
  rw [tauVec_def, tauVec_def, tauVec_def, ← pairVec_sub, sub_zero]

lemma expChar_pairVec_right (ξ : EuclideanSpace ℝ (Fin (n + m)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    MeasureTheory.expChar ξ (pairVec x y) =
      MeasureTheory.expChar (fstVec ξ) x * MeasureTheory.expChar (sndVec ξ) y := by
  conv_lhs => rw [← pairVec_fstVec_sndVec ξ]
  rw [MeasureTheory.expChar_def, MeasureTheory.expChar_def, MeasureTheory.expChar_def,
    inner_pairVec, Complex.ofReal_add, mul_add, Complex.exp_add]

@[fun_prop] lemma continuous_fstVec : Continuous (fstVec (n := n) (m := m)) := by
  have heq : fstVec (n := n) (m := m) = Prod.fst ∘ (pairContinuousLinearEquiv n m).symm :=
    funext fun _ ↦ by simp
  rw [heq]; exact continuous_fst.comp (pairContinuousLinearEquiv n m).symm.continuous
@[fun_prop] lemma continuous_sndVec : Continuous (sndVec (n := n) (m := m)) := by
  have heq : sndVec (n := n) (m := m) = Prod.snd ∘ (pairContinuousLinearEquiv n m).symm :=
    funext fun _ ↦ by simp
  rw [heq]; exact continuous_snd.comp (pairContinuousLinearEquiv n m).symm.continuous
@[fun_prop] lemma measurable_pairVec :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ pairVec p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ pairVec p.1 p.2) =
      pairContinuousLinearEquiv n m := funext fun p ↦ (pairContinuousLinearEquiv_apply p).symm
  rw [heq]; exact (pairContinuousLinearEquiv n m).continuous.measurable

/-- Cartesian product $A \times B \subseteq \mathbb{R}^{n+m}$ of subsets $A \subseteq \mathbb{R}^n$
and $B \subseteq \mathbb{R}^m$. -/
@[expose] def prodSet (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin m))) :
    Set (EuclideanSpace ℝ (Fin (n + m))) := {z | fstVec z ∈ A ∧ sndVec z ∈ B}
lemma prodSet_def (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin m))) :
    prodSet A B = {z | fstVec z ∈ A ∧ sndVec z ∈ B} := rfl
@[simp, grind =] lemma mem_prodSet_iff {A : Set (EuclideanSpace ℝ (Fin n))}
    {B : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin (n + m))} :
    z ∈ prodSet A B ↔ fstVec z ∈ A ∧ sndVec z ∈ B := Iff.rfl
lemma pairVec_mem_prodSet_iff {A : Set (EuclideanSpace ℝ (Fin n))}
    {B : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} :
    pairVec x y ∈ prodSet A B ↔ x ∈ A ∧ y ∈ B := by simp

lemma prodSet_eq_image (A : Set (EuclideanSpace ℝ (Fin n))) (B : Set (EuclideanSpace ℝ (Fin m))) :
    prodSet A B = (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ pairVec p.1 p.2) ''
      (A ×ˢ B) := by
  ext z
  refine ⟨fun ⟨hA, hB⟩ ↦ ⟨(fstVec z, sndVec z), ⟨hA, hB⟩, pairVec_fstVec_sndVec z⟩, ?_⟩
  rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact ⟨by simpa using hx, by simpa using hy⟩

lemma measurableSet_prodSet {A : Set (EuclideanSpace ℝ (Fin n))}
    {B : Set (EuclideanSpace ℝ (Fin m))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (prodSet A B) :=
  (hA.preimage continuous_fstVec.measurable).inter (hB.preimage continuous_sndVec.measurable)

/-- Product Borel measure $\mu \times \nu$ on `EuclideanSpace ℝ (Fin (n + m))`, defined as the
pushforward of `μ.prod ν` along coordinate concatenation `pairVec`. -/
@[expose] def prodMeasure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) : Measure (EuclideanSpace ℝ (Fin (n + m))) :=
  (μ.prod ν).map (fun p ↦ pairVec p.1 p.2)
lemma prodMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) :
    prodMeasure μ ν = (μ.prod ν).map (fun p ↦ pairVec p.1 p.2) := rfl
instance instIsFiniteMeasureProdMeasure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (prodMeasure μ ν) := by rw [prodMeasure_def]; infer_instance

@[simp] lemma prodMeasure_apply_univ (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [SFinite ν] :
    (prodMeasure μ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [prodMeasure_def, Measure.map_apply measurable_pairVec MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

@[simp] lemma prodMeasure_real_univ (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [SFinite ν] :
    (prodMeasure μ ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
  simp [Measure.real_def, ENNReal.toReal_mul]

/-- For finite Borel measures $\mu$ and $\nu$, $\mu \times \nu \neq 0$ if and only if both
$\mu \neq 0$ and $\nu \neq 0$. -/
theorem prodMeasure_ne_zero_iff (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    prodMeasure μ ν ≠ 0 ↔ μ ≠ 0 ∧ ν ≠ 0 := by
  simp only [Ne, ← Measure.measure_univ_eq_zero, prodMeasure_apply_univ, mul_eq_zero, not_or]

/-- **Fourier transform of a product measure.** For $\sigma$-finite (in particular finite) Borel
measures $\mu$ on $\mathbb{R}^n$ and $\nu$ on $\mathbb{R}^m$,
$\widehat{\mu \times \nu}(\xi) = \widehat{\mu}(\xi_1) \cdot \widehat{\nu}(\xi_2)$. -/
theorem fourierMeasure_prodMeasure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [SFinite μ] [SFinite ν]
    (ξ : EuclideanSpace ℝ (Fin (n + m))) :
    MeasureTheory.fourierMeasure (prodMeasure μ ν) ξ =
      MeasureTheory.fourierMeasure μ (fstVec ξ) * MeasureTheory.fourierMeasure ν (sndVec ξ) := by
  rw [MeasureTheory.fourierMeasure_def, prodMeasure_def,
    integral_map measurable_pairVec.aemeasurable
      (MeasureTheory.measurable_expChar ξ).aestronglyMeasurable]
  simp_rw [expChar_pairVec_right]
  rw [integral_prod_mul, ← MeasureTheory.fourierMeasure_def, ← MeasureTheory.fourierMeasure_def]

/-- **Fourier zero set of a product measure**: $\mathcal{Z}(\widehat{\mu \times \nu}) =
\{\xi = (\xi_1, \xi_2) : \xi_1 \in \mathcal{Z}(\widehat{\mu}) \text{ or }
\xi_2 \in \mathcal{Z}(\widehat{\nu})\}$. -/
theorem fourierZeroSet_prodMeasure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [SFinite μ] [SFinite ν] :
    fourierZeroSet (prodMeasure μ ν) =
      {ξ | fstVec ξ ∈ fourierZeroSet μ ∨ sndVec ξ ∈ fourierZeroSet ν} := by
  ext ξ
  simp only [mem_fourierZeroSet_iff, Set.mem_ofPred_eq, fourierMeasure_prodMeasure, mul_eq_zero]

private lemma measurePreserving_pairVec :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ pairVec p.1 p.2)
      (volume.prod volume) volume := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) =
      volume.prod volume := rfl
  rw [← hvol]
  exact (pairWithLpLinearIsometryEquiv n m).measurePreserving.comp
    (WithLp.volume_preserving_toLp _ _)

/-- Product of restricted Lebesgue measures equals restricted Lebesgue measure on `prodSet`. -/
theorem prodMeasure_restrict_volume (Ω₁ : Set (EuclideanSpace ℝ (Fin n)))
    (Ω₂ : Set (EuclideanSpace ℝ (Fin m))) :
    prodMeasure (volume.restrict Ω₁) (volume.restrict Ω₂) = volume.restrict (prodSet Ω₁ Ω₂) := by
  have hemb : MeasurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ pairVec p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ pairVec p.1 p.2) =
        (pairContinuousLinearEquiv n m).toHomeomorph :=
      funext fun p ↦ (pairContinuousLinearEquiv_apply p).symm
    rw [heq]; exact (pairContinuousLinearEquiv n m).toHomeomorph.measurableEmbedding
  rw [prodMeasure_def, Measure.prod_restrict, prodSet_eq_image]
  exact (measurePreserving_pairVec.restrict_image_emb hemb (Ω₁ ×ˢ Ω₂)).map_eq

/-- Lebesgue measure of a product set factors as $\mathrm{vol}(\Omega_1 \times \Omega_2) =
\mathrm{vol}(\Omega_1) \mathrm{vol}(\Omega_2)$. -/
@[simp] theorem volume_prodSet (Ω₁ : Set (EuclideanSpace ℝ (Fin n)))
    (Ω₂ : Set (EuclideanSpace ℝ (Fin m))) :
    volume (prodSet Ω₁ Ω₂) = volume Ω₁ * volume Ω₂ := by
  rw [← Measure.restrict_apply_univ (prodSet Ω₁ Ω₂), ← prodMeasure_restrict_volume,
    prodMeasure_apply_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ]

/-- **Forward product spectrality.** If $\Lambda_1$ is a spectrum of $\mu$ and $\Lambda_2$ is a
spectrum of $\nu$, then $\Lambda_1 \times \Lambda_2$ is a spectrum of $\mu \times \nu$. -/
theorem isSpectrumOf_prodSet_of_isSpectrumOf {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} {Λ₁ : Set (EuclideanSpace ℝ (Fin n))}
    {Λ₂ : Set (EuclideanSpace ℝ (Fin m))} (h₁ : IsSpectrumOf μ Λ₁) (h₂ : IsSpectrumOf ν Λ₂) :
    IsSpectrumOf (prodMeasure μ ν) (prodSet Λ₁ Λ₂) := by
  have := h₁.isFiniteMeasure
  have := h₂.isFiniteMeasure
  have : NeZero μ := ⟨h₁.ne_zero⟩
  have : NeZero ν := ⟨h₂.ne_zero⟩
  have : NeZero (prodMeasure μ ν) := ⟨(prodMeasure_ne_zero_iff μ ν).mpr ⟨h₁.ne_zero, h₂.ne_zero⟩⟩
  rw [isSpectrumOf_iff_spectralSum_eq]
  intro ξ
  rw [MeasureTheory.spectralSum_def]
  let e : Λ₁ × Λ₂ ≃ prodSet Λ₁ Λ₂ :=
    { toFun := fun p ↦ ⟨pairVec p.1.1 p.2.1, pairVec_mem_prodSet_iff.mpr ⟨p.1.2, p.2.2⟩⟩
      invFun := fun z ↦ (⟨fstVec z.1, z.2.1⟩, ⟨sndVec z.1, z.2.2⟩)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun z ↦ by ext1; simp }
  rw [← e.tsum_eq]
  have hterm : ∀ p : Λ₁ × Λ₂,
      ‖MeasureTheory.fourierMeasure (prodMeasure μ ν) (ξ + (e p).1)‖ ^ 2 =
        ‖MeasureTheory.fourierMeasure μ (fstVec ξ + p.1.1)‖ ^ 2 *
          ‖MeasureTheory.fourierMeasure ν (sndVec ξ + p.2.1)‖ ^ 2 := fun p ↦ by
    change ‖MeasureTheory.fourierMeasure (prodMeasure μ ν) (ξ + pairVec p.1.1 p.2.1)‖ ^ 2 = _
    rw [fourierMeasure_prodMeasure, fstVec_add, fstVec_pairVec, sndVec_add, sndVec_pairVec,
      norm_mul, mul_pow]
  simp_rw [hterm]
  have hs₁ : Summable fun l : Λ₁ ↦ ‖‖MeasureTheory.fourierMeasure μ (fstVec ξ + l.1)‖ ^ 2‖ := by
    simpa using
      ((isExpOrthogonalSet_iff_spectralSum_le μ Λ₁).mp h₁.isExpOrthogonalSet (fstVec ξ)).1
  have hs₂ : Summable fun l : Λ₂ ↦ ‖‖MeasureTheory.fourierMeasure ν (sndVec ξ + l.1)‖ ^ 2‖ := by
    simpa using
      ((isExpOrthogonalSet_iff_spectralSum_le ν Λ₂).mp h₂.isExpOrthogonalSet (sndVec ξ)).1
  rw [← tsum_mul_tsum_of_summable_norm hs₁ hs₂,
    ← MeasureTheory.spectralSum_def, ← MeasureTheory.spectralSum_def,
    (isSpectrumOf_iff_spectralSum_eq μ Λ₁).mp h₁ (fstVec ξ),
    (isSpectrumOf_iff_spectralSum_eq ν Λ₂).mp h₂ (sndVec ξ), prodMeasure_real_univ, mul_pow]

/-- The product of two finite spectral measures is a finite spectral measure. -/
theorem IsFiniteSpectralMeasure.prodMeasure {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} (h₁ : IsFiniteSpectralMeasure μ)
    (h₂ : IsFiniteSpectralMeasure ν) :
    IsFiniteSpectralMeasure (prodMeasure μ ν) := by
  obtain ⟨Λ₁, hΛ₁⟩ := h₁
  obtain ⟨Λ₂, hΛ₂⟩ := h₂
  exact ⟨prodSet Λ₁ Λ₂, isSpectrumOf_prodSet_of_isSpectrumOf hΛ₁ hΛ₂⟩

/-- The Cartesian product of two spectral sets is a spectral set. -/
theorem IsSpectralSet.prodSet {Ω₁ : Set (EuclideanSpace ℝ (Fin n))}
    {Ω₂ : Set (EuclideanSpace ℝ (Fin m))} (h₁ : MeasureTheory.IsSpectralSet Ω₁)
    (h₂ : MeasureTheory.IsSpectralSet Ω₂) :
    MeasureTheory.IsSpectralSet (prodSet Ω₁ Ω₂) := by
  rw [isSpectralSet_iff_isFiniteSpectralMeasure_restrict] at h₁ h₂ ⊢
  refine ⟨measurableSet_prodSet h₁.1 h₂.1, ?_⟩
  rw [← prodMeasure_restrict_volume]
  exact h₁.2.prodMeasure h₂.2

/-- **Invertible continuous linear pushforward of spectra.** For any continuous linear equivalence
$L : \mathbb{R}^d \simeq_L \mathbb{R}^{d'}$, $\Lambda$ is a spectrum of the pushforward measure
$L_\# \mu$ if and only if $L^*(\Lambda)$ is a spectrum of $\mu$. -/
theorem IsSpectrumOf.map_continuousLinearEquiv {d d' : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {Λ : Set (EuclideanSpace ℝ (Fin d'))}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d')) :
    IsSpectrumOf (μ.map L) Λ ↔ IsSpectrumOf μ (L.toContinuousLinearMap.adjoint '' Λ) := by
  have hmeasL : Measurable L := L.continuous.measurable
  have huniv : (μ.map L) Set.univ = μ Set.univ := by
    rw [Measure.map_apply hmeasL MeasurableSet.univ, Set.preimage_univ]
  have hfin_iff : IsFiniteMeasure (μ.map L) ↔ IsFiniteMeasure μ :=
    ⟨fun h ↦ ⟨huniv ▸ h.measure_univ_lt_top⟩, fun h ↦ ⟨huniv.symm ▸ h.measure_univ_lt_top⟩⟩
  have hzero_iff : μ.map L = 0 ↔ μ = 0 := by
    simp only [← Measure.measure_univ_eq_zero, huniv]
  by_cases hvalid : IsFiniteMeasure μ ∧ μ ≠ 0
  · obtain ⟨hfin, hne⟩ := hvalid
    have : IsFiniteMeasure (μ.map L) := hfin_iff.mpr hfin
    have : NeZero μ := ⟨hne⟩
    have : NeZero (μ.map L) := ⟨mt hzero_iff.mp hne⟩
    rw [isSpectrumOf_iff_spectralSum_eq, isSpectrumOf_iff_spectralSum_eq]
    have hcomp1 : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d')) := by ext v; simp
    have hcomp2 : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by ext v; simp
    have hlinv : Function.LeftInverse L.symm.toContinuousLinearMap.adjoint
        L.toContinuousLinearMap.adjoint := fun ξ ↦ by
      change (L.symm.toContinuousLinearMap.adjoint.comp L.toContinuousLinearMap.adjoint) ξ = ξ
      rw [← ContinuousLinearMap.adjoint_comp, hcomp1, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
    have hrinv : Function.RightInverse L.symm.toContinuousLinearMap.adjoint
        L.toContinuousLinearMap.adjoint := fun η ↦ by
      change (L.toContinuousLinearMap.adjoint.comp L.symm.toContinuousLinearMap.adjoint) η = η
      rw [← ContinuousLinearMap.adjoint_comp, hcomp2, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
    let e : Λ ≃ L.toContinuousLinearMap.adjoint '' Λ :=
      Equiv.Set.image L.toContinuousLinearMap.adjoint Λ hlinv.injective
    have hsum_eq : ∀ ξ : EuclideanSpace ℝ (Fin d'),
        MeasureTheory.spectralSum (μ.map L) Λ ξ =
          MeasureTheory.spectralSum μ (L.toContinuousLinearMap.adjoint '' Λ)
            (L.toContinuousLinearMap.adjoint ξ) := fun ξ ↦ by
      rw [MeasureTheory.spectralSum_def, MeasureTheory.spectralSum_def, ← e.tsum_eq]
      refine tsum_congr fun l ↦ ?_
      change ‖MeasureTheory.fourierMeasure (μ.map L.toContinuousLinearMap) (ξ + l.1)‖ ^ 2 =
        ‖MeasureTheory.fourierMeasure μ
          (L.toContinuousLinearMap.adjoint ξ + L.toContinuousLinearMap.adjoint l.1)‖ ^ 2
      rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, map_add]
    have hreal : (μ.map L).real Set.univ = μ.real Set.univ := by simp [Measure.real_def, huniv]
    rw [hreal]
    exact ⟨fun h η ↦ by
      have hη := h (L.symm.toContinuousLinearMap.adjoint η)
      rwa [hsum_eq, hrinv η] at hη,
      fun h ξ ↦ by rw [hsum_eq]; exact h _⟩
  · refine iff_of_false (fun h ↦ hvalid ⟨hfin_iff.mp h.isFiniteMeasure, mt hzero_iff.mpr h.ne_zero⟩)
      (fun h ↦ hvalid ⟨h.isFiniteMeasure, h.ne_zero⟩)

/-- Pushforward by a continuous linear equivalence preserves `IsFiniteSpectralMeasure`. -/
theorem isFiniteSpectralMeasure_map_continuousLinearEquiv {d d' : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d')) :
    IsFiniteSpectralMeasure (μ.map L) ↔ IsFiniteSpectralMeasure μ := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    exact ⟨_, (IsSpectrumOf.map_continuousLinearEquiv L).mp hΛ⟩
  · rintro ⟨Λ, hΛ⟩
    refine ⟨L.symm.toContinuousLinearMap.adjoint '' Λ,
      (IsSpectrumOf.map_continuousLinearEquiv L).mpr ?_⟩
    have himg : L.toContinuousLinearMap.adjoint '' (L.symm.toContinuousLinearMap.adjoint '' Λ) =
        Λ := by
      rw [← Set.image_comp]
      have hcomp2 : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by ext v; simp
      have hcomp : (L.toContinuousLinearMap.adjoint : _ → _) ∘
          L.symm.toContinuousLinearMap.adjoint = id := funext fun η ↦ by
        change (L.toContinuousLinearMap.adjoint.comp L.symm.toContinuousLinearMap.adjoint) η = η
        rw [← ContinuousLinearMap.adjoint_comp, hcomp2, ContinuousLinearMap.adjoint_id,
          ContinuousLinearMap.id_apply]
      rw [hcomp, Set.image_id]
    rwa [himg]

end ProductMeasures

end Papers.arxiv_2607_01500

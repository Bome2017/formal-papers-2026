module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.HadamardTriple
public import PaperLib.Probability.Independence.InfiniteConvolution.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Topology.MetricSpace.Bounded

/-!
# One-Dimensional Exponentials, Fourier Transform, and Spectrality

Foundational one-dimensional harmonic analysis for Borel probability measures on $\mathbb{R}$ in
standard Lean axioms:

1. **Exponential characters and $L^2(\mu)$ classes**: `posExp`
   ($e_\lambda(x) = e^{2\pi i \lambda x}$) and `posExpLp` ($L^2(\mu)$ equivalence classes).
2. **One-dimensional Fourier transform**:
   $\widehat{\mu}(\xi) = \int_{\mathbb{R}} e^{-2\pi i \xi x}\,\mathrm{d}\mu(x)$
   (`fourierTransform`), bridged to `MeasureTheory.charFun`, with convolution, continuity,
   uniqueness (`ext_of_fourierTransform`), and $L^2(\mu)$ inner-product formulas.
3. **Orthogonality, spectra, and the Jorgensen–Pedersen criterion**: zero sets (`zeroSet`),
   exponential orthogonality (`IsOrthogonalSpectrum`) via
   $(\Lambda - \Lambda) \setminus \{0\} \subseteq \mathcal{Z}(\widehat{\mu})$, countability of
   orthonormal exponential sets, spectra (`IsSpectrum`), one-dimensional spectral measures
   (`IsSpectralMeasure1D`), Parseval sums (`parsevalSum`), isometric equivalence with
   `MeasureTheory.IsSpectralPair` on `EuclideanSpace ℝ (Fin 1)`, and the Jorgensen–Pedersen
   Parseval criterion (`isSpectrum_iff_parsevalSum_eq_one`) with negation and translation
   invariance.

## Main declarations

* `Papers.«arxiv-2610.26146».posExp`, `Papers.«arxiv-2610.26146».posExpLp`,
  `Papers.«arxiv-2610.26146».fourierTransform`, `Papers.«arxiv-2610.26146».zeroSet`,
  `Papers.«arxiv-2610.26146».IsOrthogonalSpectrum`, `Papers.«arxiv-2610.26146».IsSpectrum`,
  `Papers.«arxiv-2610.26146».IsSpectralMeasure1D`, `Papers.«arxiv-2610.26146».parsevalSum`,
  `Papers.«arxiv-2610.26146».isSpectrum_iff_parsevalSum_eq_one`,
  `Papers.«arxiv-2610.26146».isSpectrum_neg`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 1, lines 122–143: `posExp`, `posExpLp`, `IsSpectrum`, `IsSpectralMeasure1D`.
  * Section 2, `\eqref{(2.2)}` (lines 327–338): `fourierTransform`, `zeroSet`,
    `IsOrthogonalSpectrum`, `orthonormal_posExpLp_iff_sub_subset_zeroSet`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate
  Pointwise

namespace Papers.arxiv_2610_26146

/-! ### 1. One-Dimensional Exponentials and Fourier Transform -/

/-- One-dimensional exponential character $e_\lambda(x) = e^{2\pi i \lambda x}$ on $\mathbb{R}$. -/
def posExp (lam x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * lam * x)

lemma posExp_def (lam x : ℝ) :
    posExp lam x = Complex.exp (2 * Real.pi * Complex.I * lam * x) := rfl

@[simp] lemma norm_posExp (lam x : ℝ) : ‖posExp lam x‖ = 1 := by
  rw [posExp_def, show (2 : ℂ) * Real.pi * Complex.I * lam * x =
      ((2 * Real.pi * lam * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp] lemma posExp_ne_zero (lam x : ℝ) : posExp lam x ≠ 0 := Complex.exp_ne_zero _
@[simp] lemma posExp_zero_left (x : ℝ) : posExp 0 x = 1 := by simp [posExp_def]
@[simp] lemma posExp_zero_right (lam : ℝ) : posExp lam 0 = 1 := by simp [posExp_def]
lemma posExp_comm (lam x : ℝ) : posExp lam x = posExp x lam := by
  rw [posExp_def, posExp_def]; ring_nf

lemma posExp_add_left (lam₁ lam₂ x : ℝ) :
    posExp (lam₁ + lam₂) x = posExp lam₁ x * posExp lam₂ x := by
  rw [posExp_def, posExp_def, posExp_def, ← Complex.exp_add]; congr 1; push_cast; ring

lemma posExp_add_right (lam x₁ x₂ : ℝ) :
    posExp lam (x₁ + x₂) = posExp lam x₁ * posExp lam x₂ := by
  rw [posExp_comm, posExp_add_left, posExp_comm x₁, posExp_comm x₂]

@[simp] lemma star_posExp (lam x : ℝ) : star (posExp lam x) = posExp (-lam) x := by
  rw [posExp_def, posExp_def, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [Complex.ofReal_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

lemma posExp_neg_left (lam x : ℝ) : posExp (-lam) x = star (posExp lam x) :=
  (star_posExp lam x).symm

lemma posExp_neg_right (lam x : ℝ) : posExp lam (-x) = star (posExp lam x) := by
  rw [posExp_comm, posExp_neg_left, posExp_comm]

lemma star_mul_posExp (lam₁ lam₂ x : ℝ) :
    star (posExp lam₁ x) * posExp lam₂ x = posExp (lam₂ - lam₁) x := by
  rw [star_posExp, ← posExp_add_left, neg_add_eq_sub]

@[fun_prop] lemma continuous_posExp (lam : ℝ) : Continuous (posExp lam) := by
  unfold posExp; fun_prop

@[fun_prop] lemma measurable_posExp (lam : ℝ) : Measurable (posExp lam) :=
  (continuous_posExp lam).measurable

lemma memLp_posExp (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℝ≥0∞) (lam : ℝ) :
    MemLp (posExp lam) p μ :=
  MemLp.of_bound (measurable_posExp lam).aestronglyMeasurable 1 (ae_of_all μ fun _ ↦ by simp)

/-- Equivalence class of $e_\lambda(x) = e^{2\pi i \lambda x}$ in $L^2(\mu)$. -/
def posExpLp (μ : Measure ℝ) [IsFiniteMeasure μ] (lam : ℝ) : Lp ℂ 2 μ :=
  (memLp_posExp μ 2 lam).toLp (posExp lam)

lemma posExpLp_def (μ : Measure ℝ) [IsFiniteMeasure μ] (lam : ℝ) :
    posExpLp μ lam = (memLp_posExp μ 2 lam).toLp (posExp lam) := rfl

lemma posExpLp_ae_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (lam : ℝ) :
    (posExpLp μ lam : ℝ → ℂ) =ᵐ[μ] posExp lam :=
  MemLp.coeFn_toLp _

/-- Fourier transform $\widehat{\mu}(\xi) = \int_{\mathbb{R}} e^{-2\pi i \xi x}\,\mathrm{d}\mu(x)$
of a Borel measure $\mu$ on $\mathbb{R}$. -/
def fourierTransform (μ : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ξ * x)) ∂μ

lemma fourierTransform_def (μ : Measure ℝ) (ξ : ℝ) :
    fourierTransform μ ξ = ∫ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * ξ * x)) ∂μ := rfl

lemma fourierTransform_eq_integral_posExp_neg (μ : Measure ℝ) (ξ : ℝ) :
    fourierTransform μ ξ = ∫ x : ℝ, posExp (-ξ) x ∂μ := by
  rw [fourierTransform_def]; congr 1; ext x; rw [posExp_def]; push_cast; ring_nf

/-- Bridge between `fourierTransform` and `MeasureTheory.charFun`. -/
@[simp] theorem fourierTransform_eq_charFun (μ : Measure ℝ) (ξ : ℝ) :
    fourierTransform μ ξ = charFun μ (-(2 * Real.pi * ξ)) := by
  rw [fourierTransform_def, charFun_apply_real]
  congr 1; ext x; congr 1; push_cast; ring

theorem fourierTransform_zero_measure (ξ : ℝ) :
    fourierTransform (0 : Measure ℝ) ξ = 0 := by simp

theorem fourierTransform_zero_raw (μ : Measure ℝ) :
    fourierTransform μ 0 = (μ.real Set.univ : ℂ) := by simp

theorem fourierTransform_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    fourierTransform μ 0 = 1 := by simp

theorem norm_fourierTransform_le (μ : Measure ℝ) (ξ : ℝ) :
    ‖fourierTransform μ ξ‖ ≤ μ.real Set.univ := by
  rw [fourierTransform_eq_charFun]; exact norm_charFun_le _

theorem norm_fourierTransform_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (ξ : ℝ) :
    ‖fourierTransform μ ξ‖ ≤ 1 := by
  rw [fourierTransform_eq_charFun]; exact norm_charFun_le_one _

theorem fourierTransform_neg (μ : Measure ℝ) (ξ : ℝ) :
    fourierTransform μ (-ξ) = star (fourierTransform μ ξ) := by
  rw [fourierTransform_eq_charFun, fourierTransform_eq_charFun,
    show -(2 * Real.pi * -ξ) = -(-(2 * Real.pi * ξ)) by ring, charFun_neg, Complex.star_def]

theorem fourierTransform_conv (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : ℝ) :
    fourierTransform (μ ∗ ν) ξ = fourierTransform μ ξ * fourierTransform ν ξ := by
  simp only [fourierTransform_eq_charFun, charFun_conv]

theorem fourierTransform_dirac (x ξ : ℝ) :
    fourierTransform (Measure.dirac x) ξ = Complex.exp (-(2 * Real.pi * Complex.I * ξ * x)) := by
  rw [fourierTransform_def, integral_dirac]

@[fun_prop] theorem continuous_fourierTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fourierTransform μ) := by
  have heq : fourierTransform μ = fun ξ ↦ charFun μ (-(2 * Real.pi * ξ)) :=
    funext (fourierTransform_eq_charFun μ)
  rw [heq]; exact (continuous_charFun (μ := μ)).comp (by fun_prop)

/-- Two finite Borel measures on $\mathbb{R}$ with identical `fourierTransform` are equal. -/
theorem ext_of_fourierTransform {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ξ : ℝ, fourierTransform μ ξ = fourierTransform ν ξ) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have ht := h (-t / (2 * Real.pi))
  have key : -(2 * Real.pi * (-t / (2 * Real.pi))) = t := by field_simp [hpi]
  simpa only [fourierTransform_eq_charFun, key] using ht

/-- Inner product of $L^2(\mu)$ exponential classes:
$\langle e_{\lambda_1}, e_{\lambda_2} \rangle_{L^2(\mu)} = \widehat{\mu}(\lambda_1 - \lambda_2)$. -/
theorem inner_posExpLp (μ : Measure ℝ) [IsFiniteMeasure μ] (lam₁ lam₂ : ℝ) :
    ⟪posExpLp μ lam₁, posExpLp μ lam₂⟫_ℂ = fourierTransform μ (lam₁ - lam₂) := by
  rw [L2.inner_def, fourierTransform_eq_integral_posExp_neg]
  refine integral_congr_ae ?_
  filter_upwards [posExpLp_ae_eq μ lam₁, posExpLp_ae_eq μ lam₂] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_mul_posExp,
    show -(lam₁ - lam₂) = lam₂ - lam₁ by ring]

@[simp] theorem norm_posExpLp_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (lam : ℝ) :
    ‖posExpLp μ lam‖ = 1 := by
  have h : ⟪posExpLp μ lam, posExpLp μ lam⟫_ℂ = 1 := by
    rw [inner_posExpLp, sub_self, fourierTransform_zero]
  have hre := congrArg (RCLike.re (K := ℂ)) h
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  have hsq : ‖posExpLp μ lam‖ ^ 2 = 1 := by simpa using hre
  nlinarith [norm_nonneg (posExpLp μ lam)]

/-! ### 2. Orthogonality, Spectra, and the Jorgensen–Pedersen Criterion -/

/-- Zero set $\mathcal{Z}(f) = \{x \in \mathbb{R} : f(x) = 0\}$ of a complex-valued function. -/
def zeroSet (f : ℝ → ℂ) : Set ℝ := {x : ℝ | f x = 0}
lemma zeroSet_def (f : ℝ → ℂ) : zeroSet f = {x : ℝ | f x = 0} := rfl
@[simp, grind =] lemma mem_zeroSet_iff {f : ℝ → ℂ} {x : ℝ} : x ∈ zeroSet f ↔ f x = 0 := Iff.rfl

/-- Orthogonal exponential spectrum condition on $\mathbb{R}$: $\mu$ is a Borel probability measure
and $\{e_\lambda : \lambda \in \Lambda\}$ is orthonormal in $L^2(\mu)$. -/
def IsOrthogonalSpectrum (μ : Measure ℝ) (Λ : Set ℝ) : Prop :=
  ∃ hμ : IsProbabilityMeasure μ,
    have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
    Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1)

lemma isOrthogonalSpectrum_def (μ : Measure ℝ) (Λ : Set ℝ) :
    IsOrthogonalSpectrum μ Λ =
      ∃ hμ : IsProbabilityMeasure μ,
        have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
        Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) := rfl

@[simp, grind =] lemma isOrthogonalSpectrum_iff (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ]
    (Λ : Set ℝ) :
    IsOrthogonalSpectrum μ Λ ↔ Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ, h⟩⟩

/-- Difference-set characterization of exponential orthonormality:
$\{e_\lambda : \lambda \in \Lambda\}$ is orthonormal in $L^2(\mu)$ if and only if
$(\Lambda - \Lambda) \setminus \{0\} \subseteq \mathcal{Z}(\widehat{\mu})$. -/
theorem orthonormal_posExpLp_iff_sub_subset_zeroSet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Λ : Set ℝ) :
    Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) ↔
      ((Λ - Λ) \ {0}) ⊆ zeroSet (fourierTransform μ) := by
  rw [orthonormal_iff_ite]
  constructor
  · rintro h x ⟨⟨l₁, hl₁, l₂, hl₂, rfl⟩, hx0⟩
    rw [mem_zeroSet_iff]
    have hne : (⟨l₁, hl₁⟩ : Λ) ≠ ⟨l₂, hl₂⟩ := fun heq ↦
      hx0 (sub_eq_zero.mpr (congrArg Subtype.val heq))
    simpa [hne, inner_posExpLp] using h ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
  · intro h l₁ l₂
    by_cases heq : l₁ = l₂
    · subst heq; simp
    · simp only [heq, ↓reduceIte, inner_posExpLp]
      exact h ⟨Set.sub_mem_sub l₁.2 l₂.2, fun h0 ↦ heq (Subtype.ext (sub_eq_zero.mp h0))⟩

theorem isOrthogonalSpectrum_iff_sub_subset_zeroSet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Λ : Set ℝ) :
    IsOrthogonalSpectrum μ Λ ↔ ((Λ - Λ) \ {0}) ⊆ zeroSet (fourierTransform μ) :=
  (isOrthogonalSpectrum_iff μ Λ).trans (orthonormal_posExpLp_iff_sub_subset_zeroSet μ Λ)

/-- Isometric isomorphism $\mathbb{R} \simeq \mathbb{R}^1$ used to bridge one-dimensional spectra
with `MeasureTheory.IsSpectralPair` on `EuclideanSpace ℝ (Fin 1)`. -/
def realToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' x := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_realToEuclid1 (x y : ℝ) :
    ⟪realToEuclid1 x, realToEuclid1 y⟫_ℝ = x * y := by
  rw [PiLp.inner_apply]; simp [realToEuclid1, mul_comm]

private lemma expChar_neg_realToEuclid1 (lam x : ℝ) :
    MeasureTheory.expChar (realToEuclid1 (-lam)) (realToEuclid1 x) = posExp lam x := by
  rw [MeasureTheory.expChar_def, posExp_def, inner_realToEuclid1]; congr 1; push_cast; ring

private lemma fourierMeasure_map_realToEuclid1 (μ : Measure ℝ) (ξ : ℝ) :
    MeasureTheory.fourierMeasure (μ.map realToEuclid1) (realToEuclid1 ξ) =
      fourierTransform μ ξ := by
  rw [MeasureTheory.fourierMeasure_def,
    integral_map realToEuclid1.continuous.measurable.aemeasurable
      (MeasureTheory.measurable_expChar _).aestronglyMeasurable,
    fourierTransform_def]
  congr 1; ext x; rw [MeasureTheory.expChar_def, inner_realToEuclid1]; congr 1; push_cast; ring

/-- Any orthonormal exponential family in $L^2(\mu)$ for a Borel probability measure $\mu$ on
$\mathbb{R}$ is countable. -/
theorem countable_of_orthonormal_posExpLp {μ : Measure ℝ} [IsProbabilityMeasure μ] {Λ : Set ℝ}
    (h : Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1)) : Λ.Countable := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_fourierTransform μ).continuousAt (1 / 2) (by norm_num)
  have hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂ := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    by_contra hlt; push Not at hlt
    have hclose := hball (by simpa [dist_eq_norm] using hlt : dist (l₁ - l₂) 0 < δ)
    have hz : fourierTransform μ (l₁ - l₂) = 0 :=
      (orthonormal_posExpLp_iff_sub_subset_zeroSet μ Λ).mp h
        ⟨Set.sub_mem_sub hl₁ hl₂, sub_ne_zero.mpr hne⟩
    rw [hz, fourierTransform_zero, dist_zero_left, norm_one] at hclose
    linarith
  have : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]; intro l
    have heq : ({l} : Set Λ) = Metric.ball l δ := by
      ext x; refine ⟨by rintro rfl; simpa using hδ, fun hx ↦ ?_⟩
      by_contra hne
      exact not_lt_of_ge (hsep x.1 x.2 l.1 l.2 (fun hv ↦ hne (Subtype.ext hv))) hx
    rw [heq]; exact Metric.isOpen_ball
  exact (TopologicalSpace.separableSpace_iff_countable (α := Λ)).mp inferInstance

/-- A set $\Lambda \subseteq \mathbb{R}$ is a spectrum of a Borel measure $\mu$ on $\mathbb{R}$ if
$\mu$ is a probability measure, $\Lambda$ is countable, and $\{e_\lambda : \lambda \in \Lambda\}$
is an orthonormal basis of $L^2(\mu)$. -/
def IsSpectrum (μ : Measure ℝ) (Λ : Set ℝ) : Prop :=
  ∃ hμ : IsProbabilityMeasure μ,
    have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
    Λ.Countable ∧ Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) ∧
      (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1)).topologicalClosure = ⊤

lemma isSpectrum_def (μ : Measure ℝ) (Λ : Set ℝ) :
    IsSpectrum μ Λ =
      ∃ hμ : IsProbabilityMeasure μ,
        have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
        Λ.Countable ∧ Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) ∧
          (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1)).topologicalClosure = ⊤ :=
  rfl

@[simp, grind =] lemma isSpectrum_iff (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ] (Λ : Set ℝ) :
    IsSpectrum μ Λ ↔
      Λ.Countable ∧ Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) ∧
        (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1)).topologicalClosure = ⊤ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ, h⟩⟩

/-- A Borel measure $\mu$ on $\mathbb{R}$ is a one-dimensional spectral measure if it admits a
spectrum $\Lambda \subseteq \mathbb{R}$. -/
def IsSpectralMeasure1D (μ : Measure ℝ) : Prop := ∃ Λ : Set ℝ, IsSpectrum μ Λ
lemma isSpectralMeasure1D_def (μ : Measure ℝ) :
    IsSpectralMeasure1D μ = ∃ Λ : Set ℝ, IsSpectrum μ Λ := rfl
@[simp, grind =] lemma isSpectralMeasure1D_iff (μ : Measure ℝ) :
    IsSpectralMeasure1D μ ↔ ∃ Λ : Set ℝ, IsSpectrum μ Λ := Iff.rfl

theorem IsSpectrum.isProbabilityMeasure {μ : Measure ℝ} {Λ : Set ℝ} (h : IsSpectrum μ Λ) :
    IsProbabilityMeasure μ := h.1
theorem IsSpectrum.countable {μ : Measure ℝ} {Λ : Set ℝ} (h : IsSpectrum μ Λ) :
    Λ.Countable := h.2.1
theorem IsSpectrum.orthonormal {μ : Measure ℝ} [IsProbabilityMeasure μ] {Λ : Set ℝ}
    (h : IsSpectrum μ Λ) : Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) :=
  ((isSpectrum_iff μ Λ).mp h).2.1
theorem IsSpectrum.isOrthogonalSpectrum {μ : Measure ℝ} {Λ : Set ℝ} (h : IsSpectrum μ Λ) :
    IsOrthogonalSpectrum μ Λ :=
  have := h.isProbabilityMeasure; ⟨‹_›, h.orthonormal⟩
theorem IsSpectrum.dense_span {μ : Measure ℝ} [IsProbabilityMeasure μ] {Λ : Set ℝ}
    (h : IsSpectrum μ Λ) :
    (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1)).topologicalClosure = ⊤ :=
  ((isSpectrum_iff μ Λ).mp h).2.2

/-- Equivalence between `IsSpectrum` and existence of a `HilbertBasis` of $L^2(\mu)$ formed by
`posExpLp`. -/
theorem isSpectrum_iff_exists_hilbertBasis (μ : Measure ℝ) [IsProbabilityMeasure μ] (Λ : Set ℝ) :
    IsSpectrum μ Λ ↔ ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 μ), ∀ l : Λ, b l = posExpLp μ l.1 := by
  rw [isSpectrum_iff]
  refine ⟨fun ⟨_, horth, hdense⟩ ↦
    ⟨HilbertBasis.mk horth hdense.ge, fun l ↦ congrFun (HilbertBasis.coe_mk horth hdense.ge) l⟩,
    fun ⟨b, hb⟩ ↦ ?_⟩
  have hfun : (fun l : Λ ↦ posExpLp μ l.1) = (b : Λ → Lp ℂ 2 μ) := funext fun l ↦ (hb l).symm
  have horth : Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) := hfun ▸ b.orthonormal
  exact ⟨countable_of_orthonormal_posExpLp horth, horth, hfun ▸ b.dense_span⟩

/-- One-dimensional Parseval sum
$Q_{\mu,\Lambda}(\xi) = \sum_{\lambda \in \Lambda} |\widehat{\mu}(\xi + \lambda)|^2$. -/
def parsevalSum (μ : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) : ℝ :=
  ∑' l : Λ, ‖fourierTransform μ (ξ + l.1)‖ ^ 2

lemma parsevalSum_def (μ : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) :
    parsevalSum μ Λ ξ = ∑' l : Λ, ‖fourierTransform μ (ξ + l.1)‖ ^ 2 := rfl

lemma parsevalSum_nonneg (μ : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) : 0 ≤ parsevalSum μ Λ ξ :=
  tsum_nonneg fun _ ↦ sq_nonneg _

lemma parsevalSum_eq_sum_of_finset (μ : Measure ℝ) (F : Finset ℝ) (ξ : ℝ) :
    parsevalSum μ (F : Set ℝ) ξ = ∑ l ∈ F, ‖fourierTransform μ (ξ + l)‖ ^ 2 := by
  rw [parsevalSum_def, tsum_fintype]
  exact Finset.sum_coe_sort F (fun l ↦ ‖fourierTransform μ (ξ + l)‖ ^ 2)

private lemma spectralSum_map_realToEuclid1 (μ : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) :
    MeasureTheory.spectralSum (μ.map realToEuclid1)
      ((fun l : ℝ ↦ realToEuclid1 (-l)) '' Λ) (realToEuclid1 (-ξ)) = parsevalSum μ Λ ξ := by
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun l ↦ realToEuclid1 (-l)
  have hfinj : Function.Injective f := fun a b h ↦ neg_injective (realToEuclid1.injective h)
  let e : Λ ≃ f '' Λ := Equiv.Set.image f Λ hfinj
  rw [MeasureTheory.spectralSum_def, parsevalSum_def, ← e.tsum_eq]
  congr 1; ext l
  change ‖MeasureTheory.fourierMeasure (μ.map realToEuclid1)
      (realToEuclid1 (-ξ) + realToEuclid1 (-l.1))‖ ^ 2 =
    ‖fourierTransform μ (ξ + l.1)‖ ^ 2
  rw [← map_add, show -ξ + -l.1 = -(ξ + l.1) by ring, fourierMeasure_map_realToEuclid1,
    fourierTransform_neg, norm_star]

/-- Bridge between one-dimensional `IsSpectrum μ Λ` and `MeasureTheory.IsSpectralPair` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isSpectrum_iff_isSpectralPair_map (μ : Measure ℝ) (Λ : Set ℝ) :
    IsSpectrum μ Λ ↔
      MeasureTheory.IsSpectralPair (μ.map realToEuclid1)
        ((fun l : ℝ ↦ realToEuclid1 (-l)) '' Λ) := by
  let ν := μ.map realToEuclid1
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun l ↦ realToEuclid1 (-l)
  have hfinj : Function.Injective f := fun a b h ↦ neg_injective (realToEuclid1.injective h)
  have hprob_iff : IsProbabilityMeasure μ ↔ IsProbabilityMeasure ν := by
    rw [Measure.isProbabilityMeasure_map_iff realToEuclid1.continuous.measurable.aemeasurable]
  by_cases hμ : IsProbabilityMeasure μ
  · have hν : IsProbabilityMeasure ν := hprob_iff.mp hμ
    rw [isSpectrum_iff, MeasureTheory.isSpectralPair_iff]
    have hmp : MeasurePreserving realToEuclid1 μ ν :=
      ⟨realToEuclid1.continuous.measurable, rfl⟩
    have hmp_symm : MeasurePreserving realToEuclid1.symm ν μ := by
      refine ⟨realToEuclid1.symm.continuous.measurable, ?_⟩
      rw [Measure.map_map realToEuclid1.symm.continuous.measurable
          realToEuclid1.continuous.measurable,
        show (⇑realToEuclid1.symm ∘ ⇑realToEuclid1) = id from
          funext fun _ ↦ realToEuclid1.symm_apply_apply _,
        Measure.map_id]
    let U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
      LinearIsometryEquiv.ofLinearIsometry
        (Lp.compMeasurePreservingₗᵢ ℂ realToEuclid1 hmp)
        (Lp.compMeasurePreservingₗᵢ ℂ realToEuclid1.symm hmp_symm).toLinearMap
        (by
          ext g : 1
          change Lp.compMeasurePreserving realToEuclid1 hmp
            (Lp.compMeasurePreserving realToEuclid1.symm hmp_symm g) = g
          rw [← Lp.compMeasurePreserving_comp_apply g hmp_symm hmp]
          have hid : ((realToEuclid1.symm : EuclideanSpace ℝ (Fin 1) → ℝ) ∘ realToEuclid1) = id :=
            funext fun x ↦ realToEuclid1.symm_apply_apply x
          simpa only [hid] using Lp.compMeasurePreserving_id_apply g)
        (by
          ext g : 1
          change Lp.compMeasurePreserving realToEuclid1.symm hmp_symm
            (Lp.compMeasurePreserving realToEuclid1 hmp g) = g
          rw [← Lp.compMeasurePreserving_comp_apply g hmp hmp_symm]
          have hid : ((realToEuclid1 : ℝ → EuclideanSpace ℝ (Fin 1)) ∘ realToEuclid1.symm) = id :=
            funext fun v ↦ realToEuclid1.apply_symm_apply v
          simpa only [hid] using Lp.compMeasurePreserving_id_apply g)
    have hU_exp (l : ℝ) : U (MeasureTheory.expCharLp ν (f l)) = posExpLp μ l := by
      refine Lp.ext ?_
      have hae1 : (U (MeasureTheory.expCharLp ν (f l)) : ℝ → ℂ) =ᵐ[μ]
          fun x ↦ MeasureTheory.expChar (f l) (realToEuclid1 x) := by
        have hcomp : U (MeasureTheory.expCharLp ν (f l)) =
            Lp.compMeasurePreserving (⇑realToEuclid1) hmp (MeasureTheory.expCharLp ν (f l)) := rfl
        rw [hcomp]
        exact (Lp.coeFn_compMeasurePreserving _ hmp).trans
          (hmp.quasiMeasurePreserving.ae_eq_comp (MeasureTheory.expCharLp_ae_eq ν (f l)))
      filter_upwards [hae1, posExpLp_ae_eq μ l] with x hx1 hx2
      rw [hx1, hx2, expChar_neg_realToEuclid1]
    have hrange_eq : (Set.range fun y : f '' Λ ↦ U (MeasureTheory.expCharLp ν y.1)) =
        Set.range fun l : Λ ↦ posExpLp μ l.1 := by
      ext g; simp only [Set.mem_range]
      constructor
      · rintro ⟨⟨y, l, hl, rfl⟩, rfl⟩; exact ⟨⟨l, hl⟩, (hU_exp l).symm⟩
      · rintro ⟨⟨l, hl⟩, rfl⟩; exact ⟨⟨f l, l, hl, rfl⟩, hU_exp l⟩
    constructor
    · rintro ⟨hcnt, horth, hdense⟩
      have hcnt' : (f '' Λ).Countable := hcnt.image f
      have horth' : Orthonormal ℂ (fun y : f '' Λ ↦ MeasureTheory.expCharLp ν y.1) := by
        rw [orthonormal_iff_ite]; intro y₁ y₂
        obtain ⟨l₁, hl₁, hy₁⟩ := y₁.2; obtain ⟨l₂, hl₂, hy₂⟩ := y₂.2
        have h1 : MeasureTheory.expCharLp ν y₁.1 = U.symm (posExpLp μ l₁) := by
          rw [← hy₁]; exact (U.symm_apply_eq.mpr (hU_exp l₁).symm).symm
        have h2 : MeasureTheory.expCharLp ν y₂.1 = U.symm (posExpLp μ l₂) := by
          rw [← hy₂]; exact (U.symm_apply_eq.mpr (hU_exp l₂).symm).symm
        rw [h1, h2, U.symm.inner_map_map]
        have heq_sub : (⟨l₁, hl₁⟩ : Λ) = ⟨l₂, hl₂⟩ ↔ y₁ = y₂ :=
          ⟨fun h ↦ Subtype.ext (by rw [← hy₁, ← hy₂, congrArg (fun x : Λ ↦ f x.1) h]),
           fun h ↦ Subtype.ext (hfinj (by rw [hy₁, hy₂, Subtype.ext_iff.mp h]))⟩
        by_cases hy : y₁ = y₂
        · have hl := heq_sub.mpr hy; simp only [hy, ↓reduceIte]
          simpa [hl] using orthonormal_iff_ite.mp horth ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
        · have hl : (⟨l₁, hl₁⟩ : Λ) ≠ ⟨l₂, hl₂⟩ := fun h ↦ hy (heq_sub.mp h)
          simp only [hy, ↓reduceIte]
          simpa [hl] using orthonormal_iff_ite.mp horth ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
      have hdense' : (Submodule.span ℂ
          (Set.range fun y : f '' Λ ↦ MeasureTheory.expCharLp ν y.1)).topologicalClosure = ⊤ := by
        have hrange_pre : (Set.range fun y : f '' Λ ↦ MeasureTheory.expCharLp ν y.1) =
            (U.symm : Lp ℂ 2 μ → Lp ℂ 2 ν) '' (Set.range fun l : Λ ↦ posExpLp μ l.1) := by
          ext g; simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨⟨y, l, hl, rfl⟩, rfl⟩
            exact ⟨posExpLp μ l, ⟨⟨l, hl⟩, rfl⟩, U.symm_apply_eq.mpr (hU_exp l).symm⟩
          · rintro ⟨g₀, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
            exact ⟨⟨f l, l, hl, rfl⟩, (U.symm_apply_eq.mpr (hU_exp l).symm).symm⟩
        rw [hrange_pre, show (U.symm : Lp ℂ 2 μ → Lp ℂ 2 ν) ''
            (Set.range fun l : Λ ↦ posExpLp μ l.1) =
            ⇑U.symm.toLinearMap '' (Set.range fun l : Λ ↦ posExpLp μ l.1) from rfl,
          ← Submodule.map_span U.symm.toLinearMap]
        have hcl : (Submodule.map U.symm.toLinearMap
            (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1))).topologicalClosure =
            Submodule.map U.symm.toLinearMap
              (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1)).topologicalClosure :=
          SetLike.coe_injective
            (U.symm.toContinuousLinearEquiv.toHomeomorph.image_closure _).symm
        rw [hcl, hdense]
        exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr U.symm.surjective)
      exact ⟨hcnt', horth', hdense'⟩
    · rintro ⟨hcnt', horth', hdense'⟩
      have hcnt : Λ.Countable := Set.countable_of_injective_of_countable_image hfinj.injOn hcnt'
      have horth : Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1) := by
        rw [orthonormal_iff_ite]; intro l₁ l₂
        rw [← hU_exp l₁.1, ← hU_exp l₂.1, U.inner_map_map]
        have heq_sub : (⟨f l₁.1, ⟨l₁.1, l₁.2, rfl⟩⟩ : f '' Λ) =
            ⟨f l₂.1, ⟨l₂.1, l₂.2, rfl⟩⟩ ↔ l₁ = l₂ :=
          ⟨fun h ↦ Subtype.ext (hfinj (Subtype.ext_iff.mp h)), fun h ↦ by rw [h]⟩
        by_cases hl : l₁ = l₂
        · subst hl; simp only [↓reduceIte]
          have h' := orthonormal_iff_ite.mp horth'
            ⟨f l₁.1, ⟨l₁.1, l₁.2, rfl⟩⟩ ⟨f l₁.1, ⟨l₁.1, l₁.2, rfl⟩⟩
          simp only [↓reduceIte] at h'
          exact h'
        · have hy : (⟨f l₁.1, ⟨l₁.1, l₁.2, rfl⟩⟩ : f '' Λ) ≠ ⟨f l₂.1, ⟨l₂.1, l₂.2, rfl⟩⟩ :=
            fun h ↦ hl (heq_sub.mp h)
          simp only [hl, ↓reduceIte]
          have h' := orthonormal_iff_ite.mp horth'
            ⟨f l₁.1, ⟨l₁.1, l₁.2, rfl⟩⟩ ⟨f l₂.1, ⟨l₂.1, l₂.2, rfl⟩⟩
          simp only [hy, ↓reduceIte] at h'
          exact h'
      have hdense : (Submodule.span ℂ (Set.range fun l : Λ ↦ posExpLp μ l.1)).topologicalClosure =
          ⊤ := by
        rw [← hrange_eq, Set.range_comp', show (⇑U '' Set.range fun y : f '' Λ ↦
            MeasureTheory.expCharLp ν y.1) =
            ⇑U.toLinearMap '' Set.range fun y : f '' Λ ↦ MeasureTheory.expCharLp ν y.1 from rfl,
          ← Submodule.map_span U.toLinearMap]
        have hcl : (Submodule.map U.toLinearMap
            (Submodule.span ℂ (Set.range fun y : f '' Λ ↦
              MeasureTheory.expCharLp ν y.1))).topologicalClosure =
            Submodule.map U.toLinearMap
              (Submodule.span ℂ (Set.range fun y : f '' Λ ↦
                MeasureTheory.expCharLp ν y.1)).topologicalClosure :=
          SetLike.coe_injective (U.toContinuousLinearEquiv.toHomeomorph.image_closure _).symm
        rw [hcl, hdense']
        exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr U.surjective)
      exact ⟨hcnt, horth, hdense⟩
  · refine ⟨fun h ↦ (hμ h.isProbabilityMeasure).elim,
      fun h ↦ (hμ (hprob_iff.mpr h.isProbabilityMeasure)).elim⟩

/-- **One-dimensional Jorgensen–Pedersen criterion**: for a Borel probability measure $\mu$ on
$\mathbb{R}$, $\Lambda$ is a spectrum of $\mu$ if and only if $Q_{\mu,\Lambda}(\xi) = 1$ for every
$\xi \in \mathbb{R}$. -/
theorem isSpectrum_iff_parsevalSum_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (Λ : Set ℝ) :
    IsSpectrum μ Λ ↔ ∀ ξ : ℝ, parsevalSum μ Λ ξ = 1 := by
  have : IsProbabilityMeasure (μ.map realToEuclid1) := inferInstance
  rw [isSpectrum_iff_isSpectralPair_map, MeasureTheory.isSpectralPair_iff_spectralSum_eq_one]
  constructor
  · intro h ξ; rw [← spectralSum_map_realToEuclid1]; exact h (realToEuclid1 (-ξ))
  · intro h v
    have hv : v = realToEuclid1 (-(-realToEuclid1.symm v)) := by
      simp [realToEuclid1.apply_symm_apply]
    rw [hv, spectralSum_map_realToEuclid1]; exact h (-realToEuclid1.symm v)

/-- Bessel inequality in one dimension: for an orthonormal exponential set $\Lambda$,
$Q_{\mu,\Lambda}(\xi) \le 1$ and the Parseval series is summable for every $\xi \in \mathbb{R}$. -/
theorem parsevalSum_le_one_of_orthonormal {μ : Measure ℝ} [IsProbabilityMeasure μ] {Λ : Set ℝ}
    (horth : Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1)) (ξ : ℝ) :
    parsevalSum μ Λ ξ ≤ 1 := by
  have hterm (l : Λ) : ‖⟪posExpLp μ l.1, posExpLp μ (-ξ)⟫_ℂ‖ = ‖fourierTransform μ (ξ + l.1)‖ := by
    rw [inner_posExpLp, show l.1 - -ξ = ξ + l.1 by ring]
  rw [parsevalSum_def]
  simpa only [hterm, norm_posExpLp_eq_one, one_pow] using
    horth.tsum_inner_products_le (posExpLp μ (-ξ))

theorem summable_norm_fourierTransform_sq_of_orthonormal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Λ : Set ℝ} (horth : Orthonormal ℂ (fun l : Λ ↦ posExpLp μ l.1)) (ξ : ℝ) :
    Summable fun l : Λ ↦ ‖fourierTransform μ (ξ + l.1)‖ ^ 2 := by
  have hterm (l : Λ) : ‖⟪posExpLp μ l.1, posExpLp μ (-ξ)⟫_ℂ‖ = ‖fourierTransform μ (ξ + l.1)‖ := by
    rw [inner_posExpLp, show l.1 - -ξ = ξ + l.1 by ring]
  simpa only [hterm] using horth.inner_products_summable (posExpLp μ (-ξ))

/-- Negating a frequency set reflects its Parseval sum. -/
theorem parsevalSum_neg (μ : Measure ℝ) (Λ : Set ℝ) (ξ : ℝ) :
    parsevalSum μ (-Λ) ξ = parsevalSum μ Λ (-ξ) := by
  let e : Λ ≃ (-Λ : Set ℝ) :=
    ⟨fun l ↦ ⟨-l.1, Set.neg_mem_neg.mpr l.2⟩, fun l ↦ ⟨-l.1, Set.mem_neg.mp l.2⟩,
     fun l ↦ Subtype.ext (neg_neg l.1), fun l ↦ Subtype.ext (neg_neg l.1)⟩
  rw [parsevalSum_def, parsevalSum_def, ← e.tsum_eq]
  congr 1; ext l
  change ‖fourierTransform μ (ξ + -l.1)‖ ^ 2 = ‖fourierTransform μ (-ξ + l.1)‖ ^ 2
  rw [show ξ + -l.1 = -(-ξ + l.1) by ring, fourierTransform_neg, norm_star]

/-- Negation invariance of spectra (complex conjugation of exponential bases). -/
@[simp] theorem isSpectrum_neg (μ : Measure ℝ) (Λ : Set ℝ) :
    IsSpectrum μ (-Λ) ↔ IsSpectrum μ Λ := by
  by_cases hμ : IsProbabilityMeasure μ
  · rw [isSpectrum_iff_parsevalSum_eq_one, isSpectrum_iff_parsevalSum_eq_one]
    exact ⟨fun h ξ ↦ by rw [← neg_neg ξ, ← parsevalSum_neg]; exact h (-ξ),
      fun h ξ ↦ by rw [parsevalSum_neg]; exact h (-ξ)⟩
  · exact ⟨fun h ↦ (hμ h.isProbabilityMeasure).elim, fun h ↦ (hμ h.isProbabilityMeasure).elim⟩

/-- Translation invariance of one-dimensional spectra. -/
theorem IsSpectrum.image_add_right {μ : Measure ℝ} {Λ : Set ℝ} (h : IsSpectrum μ Λ) (a : ℝ) :
    IsSpectrum μ ((· + a) '' Λ) := by
  have := h.isProbabilityMeasure
  rw [isSpectrum_iff_parsevalSum_eq_one] at h ⊢
  intro ξ
  let e : Λ ≃ (· + a) '' Λ := Equiv.Set.image (· + a) Λ (add_left_injective a)
  rw [parsevalSum_def, ← e.tsum_eq]
  change (∑' l : Λ, ‖fourierTransform μ (ξ + (l.1 + a))‖ ^ 2) = 1
  have heq : (fun l : Λ ↦ ‖fourierTransform μ (ξ + (l.1 + a))‖ ^ 2) =
      fun l : Λ ↦ ‖fourierTransform μ (ξ + a + l.1)‖ ^ 2 :=
    funext fun l ↦ by rw [show ξ + (l.1 + a) = ξ + a + l.1 by ring]
  rw [heq]; exact h (ξ + a)

end Papers.arxiv_2610_26146

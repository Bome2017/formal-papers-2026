module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yaiza Bermudez, Samir M. Perlaza, and
Iñaki Esnaola, "Equivalence Between Nested Gibbs Measures and Log-Linear Combinations of Gibbs
Measures", arXiv:2609.19988 (v1), https://arxiv.org/abs/2609.19988v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/
public import PaperLib.Analysis.GibbsMeasuresAs.Specification

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional Gibbs Measures, Support Preservation, and Variational Principle (`arXiv:2609.19988v1`)

Formalization of Section 2 (Preliminaries, conditional Gibbs probability measures, support
preservation, and the variational characterization `[PerlazaEntropy2025, Lemma 1]` for both
$\lambda > 0$ and $\lambda < 0$) of Bermudez, Perlaza, and Esnaola (`arXiv:2609.19988v1`).
Arbitrary measurable spaces are used (with topological/Lindelöf hypotheses added only where
`Measure.support` appears); Radon–Nikodym identities on $\mathrm{supp}\, Q$ are formalized via
$Q$-almost everywhere equality (equivalent on $\mathrm{supp}\, Q$ under
`[HereditarilyLindelofSpace Y]`); and the $\sigma$-finite variational problem uses
`MeasureTheory.variationalFreeEnergy` (`TauCeti.boltzmannEntropy`), specializing to
`InformationTheory.klDiv` when $Q$ is a probability measure.

## Main declarations

- **Gibbs probability measures and conditional Gibbs kernels**:
  - `Papers.arxiv_2609_19988.IsGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_def`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_iff`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_gibbsMeasure`,
    `Papers.arxiv_2609_19988.isGibbsProbMeasure_iff_eq_gibbsMeasure`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.eq_gibbsMeasure`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.unique`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.gibbsPartition_pos`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.sigmaFinite`: single-fiber
    $(h, Q, \lambda)$-Gibbs probability measure predicate at $x \in X$ and its API.
  - `Papers.arxiv_2609_19988.IsGibbsCondProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_def`,
    `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_iff`,
    `Papers.arxiv_2609_19988.gibbsCondProbKernel`,
    `Papers.arxiv_2609_19988.gibbsCondProbKernel_def`,
    `Papers.arxiv_2609_19988.gibbsCondProbKernel_apply`,
    `Papers.arxiv_2609_19988.isMarkovKernel_gibbsCondProbKernel`,
    `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_gibbsCondProbKernel`,
    `Papers.arxiv_2609_19988.isGibbsCondProbMeasure_iff_eq_gibbsCondProbKernel`: Markov kernel
    predicate and canonical `MeasureTheory.gibbsCondKernel` construction.
- **Support preservation and hereditarily Lindelöf support equivalence**:
  - `Papers.arxiv_2609_19988.support_gibbsMeasure_eq`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.support_eq`,
    `Papers.arxiv_2609_19988.IsGibbsCondProbMeasure.support_eq`,
    `Papers.arxiv_2609_19988.ae_support_iff_ae`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.ae_support_rnDeriv_eq`: topological support
    preservation and $Q$-a.e. equivalence on $\mathrm{supp}\, Q$ under
    `[HereditarilyLindelofSpace Y]`.
- **Variational principle for both $\lambda > 0$ and $\lambda < 0$**:
  - `Papers.arxiv_2609_19988.IsGibbsMaximizer`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_def`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_iff`,
    `Papers.arxiv_2609_19988.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg`,
    `Papers.arxiv_2609_19988.variationalFreeEnergy_le_helmholtzFreeEnergy_of_neg`,
    `Papers.arxiv_2609_19988.variationalFreeEnergy_gibbsMeasure_of_neg`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_gibbsMeasure`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_iff_eq_gibbsMeasure`,
    `Papers.arxiv_2609_19988.isGreatest_variationalFreeEnergy`: negative-temperature free-energy
    gap identity and uniqueness of Gibbs maximizers.
  - `Papers.arxiv_2609_19988.variationalFreeEnergy_inv_of_integrable`,
    `Papers.arxiv_2609_19988.variationalFreeEnergy_inv_eq_integral_add_klDiv`,
    `Papers.arxiv_2609_19988.klDiv_gibbsMeasure_ref_ne_top`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_ac`,
    `Papers.arxiv_2609_19988.isGreatest_variationalFreeEnergy_ac`,
    `Papers.arxiv_2609_19988.eq_gibbsMeasure_of_variationalFreeEnergy_eq_of_pos`,
    `Papers.arxiv_2609_19988.eq_gibbsMeasure_of_variationalFreeEnergy_eq_of_neg`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_klDiv_ac`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_klDiv_ac`,
    `Papers.arxiv_2609_19988.integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy`,
    `Papers.arxiv_2609_19988.isLeast_integral_add_mul_toReal_klDiv_ac`,
    `Papers.arxiv_2609_19988.isGreatest_integral_add_mul_toReal_klDiv_ac`,
    `Papers.arxiv_2609_19988.integral_add_mul_klDiv_eq_helmholtzFreeEnergy_iff`,
    `Papers.arxiv_2609_19988.integral_add_mul_toReal_klDiv_eq_helmholtzFreeEnergy_iff`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.isGibbsMinimizer`,
    `Papers.arxiv_2609_19988.IsGibbsProbMeasure.isGibbsMaximizer`,
    `Papers.arxiv_2609_19988.isGibbsMinimizer_iff_isGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_iff_isGibbsProbMeasure`: $\triangle_Q(Y)$
    variational characterization for general $\sigma$-finite $Q$ and probability-reference
    (`InformationTheory.klDiv`) specializations.
- **Non-degenerate real-line witnesses and negative checks**:
  - `Papers.arxiv_2609_19988.exists_isGibbsCondProbMeasure_real_pos`,
    `Papers.arxiv_2609_19988.exists_isGibbsCondProbMeasure_real_neg`,
    `Papers.arxiv_2609_19988.not_isGibbsProbMeasure_zero_lam`,
    `Papers.arxiv_2609_19988.not_isGibbsProbMeasure_dirac_volume`,
    `Papers.arxiv_2609_19988.not_isGibbsCondProbMeasure_det_volume`: real-line Gaussian witnesses
    and checks.

## Source correspondence

- Section 2 in
  `ArXiv_BERMUDEZ_ITW2026.tex`:
  - Definition 1: `Papers.arxiv_2609_19988.IsGibbsProbMeasure`,
    `Papers.arxiv_2609_19988.IsGibbsCondProbMeasure`,
    `Papers.arxiv_2609_19988.gibbsCondProbKernel`,
    `Papers.arxiv_2609_19988.support_gibbsMeasure_eq`,
    `Papers.arxiv_2609_19988.ae_support_iff_ae`.
  - Variational optimization (`\label{EqMarch5at14h56in2026SophiaA}`,
    `[PerlazaEntropy2025, Lemma 1]`): `Papers.arxiv_2609_19988.IsGibbsMaximizer`,
    `Papers.arxiv_2609_19988.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg`,
    `Papers.arxiv_2609_19988.isGibbsMaximizer_iff_eq_gibbsMeasure`,
    `Papers.arxiv_2609_19988.isGreatest_variationalFreeEnergy`,
    `Papers.arxiv_2609_19988.isLeast_variationalFreeEnergy_ac`,
    `Papers.arxiv_2609_19988.isGreatest_variationalFreeEnergy_ac`, and
    `InformationTheory.klDiv` forms.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2609_19988

open MeasureTheory

/-! ### Gibbs probability measures and conditional Gibbs kernels -/

section GibbsProbMeasureDef

variable {X Y : Type*} [MeasurableSpace Y]

/-- A probability measure $P$ on $Y$ is an **$(h, Q, \lambda)$-Gibbs probability measure**
conditioned on $x \in X$ if $\lambda \neq 0$, $Q \neq 0$, $\exp(-\lambda^{-1} h(x, \cdot))$ is
$Q$-integrable, $P \ll Q$, and $\frac{\mathrm{d}P}{\mathrm{d}Q}(y) =
\exp(-\lambda^{-1} h(x, y)) / Z_Q(\lambda^{-1}, h(x, \cdot))$ $Q$-almost everywhere. -/
def IsGibbsProbMeasure (h : X × Y → ℝ) (Q : Measure Y) (lam : ℝ) (x : X) (P : Measure Y) : Prop :=
  lam ≠ 0 ∧ NeZero Q ∧ Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q ∧
    IsProbabilityMeasure P ∧ P ≪ Q ∧
    P.rnDeriv Q =ᵐ[Q]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-(lam⁻¹ * h (x, y))) / gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)))

/-- Defining characterization of `Papers.arxiv_2609_19988.IsGibbsProbMeasure`. -/
theorem isGibbsProbMeasure_def (h : X × Y → ℝ) (Q : Measure Y) (lam : ℝ) (x : X)
    (P : Measure Y) :
    IsGibbsProbMeasure h Q lam x P ↔
      lam ≠ 0 ∧ NeZero Q ∧ Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q ∧
        IsProbabilityMeasure P ∧ P ≪ Q ∧
        P.rnDeriv Q =ᵐ[Q]
          fun y ↦ ENNReal.ofReal
            (Real.exp (-(lam⁻¹ * h (x, y))) / gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y))) :=
  Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsGibbsProbMeasure`. -/
@[simp, grind =]
theorem isGibbsProbMeasure_iff {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} :
    IsGibbsProbMeasure h Q lam x P ↔
      lam ≠ 0 ∧ NeZero Q ∧ Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q ∧
        IsProbabilityMeasure P ∧ P ≪ Q ∧
        P.rnDeriv Q =ᵐ[Q]
          fun y ↦ ENNReal.ofReal
            (Real.exp (-(lam⁻¹ * h (x, y))) / gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y))) :=
  Iff.rfl

/-- The regularization factor $\lambda$ of an $(h, Q, \lambda)$-Gibbs probability measure is
nonzero. -/
theorem IsGibbsProbMeasure.lam_ne_zero {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) : lam ≠ 0 :=
  hP.1

/-- The reference measure $Q$ of an $(h, Q, \lambda)$-Gibbs probability measure is nonzero. -/
theorem IsGibbsProbMeasure.neZero {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) : NeZero Q :=
  hP.2.1

/-- The Boltzmann factor $\exp(-\lambda^{-1} h(x, \cdot))$ is $Q$-integrable for any
$(h, Q, \lambda)$-Gibbs probability measure. -/
theorem IsGibbsProbMeasure.integrable_exp {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) :
    Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q :=
  hP.2.2.1

/-- Every $(h, Q, \lambda)$-Gibbs probability measure is a probability measure. -/
theorem IsGibbsProbMeasure.isProbabilityMeasure {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) : IsProbabilityMeasure P :=
  hP.2.2.2.1

/-- Every $(h, Q, \lambda)$-Gibbs probability measure is absolutely continuous with respect to
$Q$. -/
theorem IsGibbsProbMeasure.absolutelyContinuous {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) : P ≪ Q :=
  hP.2.2.2.2.1

/-- The Radon–Nikodym derivative of an $(h, Q, \lambda)$-Gibbs probability measure with respect to
$Q$ equals the normalized Boltzmann weight $Q$-almost everywhere. -/
theorem IsGibbsProbMeasure.rnDeriv_ae_eq {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) :
    P.rnDeriv Q =ᵐ[Q]
      fun y ↦ ENNReal.ofReal
        (Real.exp (-(lam⁻¹ * h (x, y))) / gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y))) :=
  hP.2.2.2.2.2

/-- Exponential integrability in `IsGibbsProbMeasure` automatically renders the reference measure
$Q$ $\sigma$-finite. -/
theorem IsGibbsProbMeasure.sigmaFinite {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) : SigmaFinite Q :=
  sigmaFinite_of_integrable_exp hP.integrable_exp

/-- The Gibbs partition function associated with an $(h, Q, \lambda)$-Gibbs probability measure is
strictly positive. -/
theorem IsGibbsProbMeasure.gibbsPartition_pos {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) :
    0 < gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y)) := by
  have : NeZero Q := hP.neZero
  exact MeasureTheory.gibbsPartition_pos hP.integrable_exp

/-- Any $(h, Q, \lambda)$-Gibbs probability measure at $x \in X$ coincides with the exponentially
tilted Gibbs measure `gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))`. -/
theorem IsGibbsProbMeasure.eq_gibbsMeasure {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) :
    P = gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y)) := by
  have : SigmaFinite Q := hP.sigmaFinite
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hG_ac : gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y)) ≪ Q :=
    gibbsMeasure_absolutelyContinuous Q lam⁻¹ (fun y ↦ h (x, y))
  have hrn : P.rnDeriv Q =ᵐ[Q] (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))).rnDeriv Q :=
    hP.rnDeriv_ae_eq.trans (rnDeriv_gibbsMeasure_self Q lam⁻¹ (fun y ↦ h (x, y))).symm
  rw [← Measure.withDensity_rnDeriv_eq P Q hP.absolutelyContinuous,
    ← Measure.withDensity_rnDeriv_eq (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))) Q hG_ac]
  exact withDensity_congr_ae hrn

/-- Uniqueness of $(h, Q, \lambda)$-Gibbs probability measures on each fiber $x \in X$. -/
theorem IsGibbsProbMeasure.unique {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X}
    {P₁ P₂ : Measure Y} (hP₁ : IsGibbsProbMeasure h Q lam x P₁)
    (hP₂ : IsGibbsProbMeasure h Q lam x P₂) : P₁ = P₂ :=
  hP₁.eq_gibbsMeasure.trans hP₂.eq_gibbsMeasure.symm

/-- When $\lambda \neq 0$, $Q \neq 0$, and $\exp(-\lambda^{-1} h(x, \cdot))$ is $Q$-integrable,
`gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))` is an $(h, Q, \lambda)$-Gibbs probability measure. -/
theorem isGibbsProbMeasure_gibbsMeasure {h : X × Y → ℝ} {Q : Measure Y} [NeZero Q] {lam : ℝ}
    {x : X} (hlam : lam ≠ 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q) :
    IsGibbsProbMeasure h Q lam x (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))) :=
  ⟨hlam, inferInstance, hZ, isProbabilityMeasure_gibbsMeasure hZ,
    gibbsMeasure_absolutelyContinuous Q lam⁻¹ _, rnDeriv_gibbsMeasure_self Q lam⁻¹ _⟩

/-- Equivalence characterizing `IsGibbsProbMeasure h Q lam x P` as equality with
`gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))`. -/
theorem isGibbsProbMeasure_iff_eq_gibbsMeasure {h : X × Y → ℝ} {Q : Measure Y} [NeZero Q]
    {lam : ℝ} {x : X} {P : Measure Y} (hlam : lam ≠ 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q) :
    IsGibbsProbMeasure h Q lam x P ↔ P = gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y)) :=
  ⟨fun hP ↦ hP.eq_gibbsMeasure, fun hP ↦ hP ▸ isGibbsProbMeasure_gibbsMeasure hlam hZ⟩

end GibbsProbMeasureDef

section GibbsCondProbMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A Markov kernel $P : \mathrm{Kernel}\ X\ Y$ is an **$(h, Q, \lambda)$-Gibbs conditional
probability measure** if every fiber $P(x)$ is an $(h, Q, \lambda)$-Gibbs probability measure. -/
def IsGibbsCondProbMeasure (h : X × Y → ℝ) (Q : Measure Y) (lam : ℝ)
    (P : ProbabilityTheory.Kernel X Y) : Prop :=
  ProbabilityTheory.IsMarkovKernel P ∧ ∀ x, IsGibbsProbMeasure h Q lam x (P x)

/-- Defining characterization of `Papers.arxiv_2609_19988.IsGibbsCondProbMeasure`. -/
theorem isGibbsCondProbMeasure_def (h : X × Y → ℝ) (Q : Measure Y) (lam : ℝ)
    (P : ProbabilityTheory.Kernel X Y) :
    IsGibbsCondProbMeasure h Q lam P ↔
      ProbabilityTheory.IsMarkovKernel P ∧ ∀ x, IsGibbsProbMeasure h Q lam x (P x) :=
  Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsGibbsCondProbMeasure`. -/
@[simp, grind =]
theorem isGibbsCondProbMeasure_iff {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {P : ProbabilityTheory.Kernel X Y} :
    IsGibbsCondProbMeasure h Q lam P ↔
      ProbabilityTheory.IsMarkovKernel P ∧ ∀ x, IsGibbsProbMeasure h Q lam x (P x) :=
  Iff.rfl

/-- Every $(h, Q, \lambda)$-Gibbs conditional probability measure is a Markov kernel. -/
theorem IsGibbsCondProbMeasure.isMarkovKernel {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {P : ProbabilityTheory.Kernel X Y} (hP : IsGibbsCondProbMeasure h Q lam P) :
    ProbabilityTheory.IsMarkovKernel P :=
  hP.1

/-- Each fiber `P x` of an $(h, Q, \lambda)$-Gibbs conditional probability measure is an
$(h, Q, \lambda)$-Gibbs probability measure. -/
theorem IsGibbsCondProbMeasure.apply {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {P : ProbabilityTheory.Kernel X Y} (hP : IsGibbsCondProbMeasure h Q lam P) (x : X) :
    IsGibbsProbMeasure h Q lam x (P x) :=
  hP.2 x

/-- The canonical **$(h, Q, \lambda)$-Gibbs conditional probability kernel** from $X$ to $Y$,
constructed from `MeasureTheory.gibbsCondKernel` by swapping coordinates. -/
noncomputable def gibbsCondProbKernel (h : X × Y → ℝ) (hh : Measurable h) (Q : Measure Y)
    (lam : ℝ) : ProbabilityTheory.Kernel X Y :=
  gibbsCondKernel Q lam⁻¹ (fun p : Y × X ↦ h (p.2, p.1)) (hh.comp measurable_swap)

/-- Defining formula for `Papers.arxiv_2609_19988.gibbsCondProbKernel` in terms of
`MeasureTheory.gibbsCondKernel`. -/
theorem gibbsCondProbKernel_def (h : X × Y → ℝ) (hh : Measurable h) (Q : Measure Y) (lam : ℝ) :
    gibbsCondProbKernel h hh Q lam =
      gibbsCondKernel Q lam⁻¹ (fun p : Y × X ↦ h (p.2, p.1)) (hh.comp measurable_swap) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_19988.gibbsCondProbKernel` at `x : X` as the
fiberwise Gibbs measure on `Y`. -/
@[simp, grind =]
theorem gibbsCondProbKernel_apply (h : X × Y → ℝ) (hh : Measurable h) (Q : Measure Y) (lam : ℝ)
    (x : X) :
    gibbsCondProbKernel h hh Q lam x = gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y)) := by
  rw [gibbsCondProbKernel_def, gibbsCondKernel_apply]

/-- Every canonical Gibbs conditional probability kernel is a finite kernel. -/
instance instIsFiniteKernelGibbsCondProbKernel (h : X × Y → ℝ) (hh : Measurable h)
    (Q : Measure Y) (lam : ℝ) :
    ProbabilityTheory.IsFiniteKernel (gibbsCondProbKernel h hh Q lam) := by
  rw [gibbsCondProbKernel_def]
  infer_instance

/-- When $Q \neq 0$ and $\exp(-\lambda^{-1} h(x, \cdot))$ is $Q$-integrable for every $x \in X$,
`gibbsCondProbKernel h hh Q lam` is a Markov kernel. -/
theorem isMarkovKernel_gibbsCondProbKernel {h : X × Y → ℝ} (hh : Measurable h) {Q : Measure Y}
    [NeZero Q] {lam : ℝ} (hZ : ∀ x, Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q) :
    ProbabilityTheory.IsMarkovKernel (gibbsCondProbKernel h hh Q lam) := by
  rw [gibbsCondProbKernel_def]
  exact isMarkovKernel_gibbsCondKernel (hh.comp measurable_swap) hZ

/-- Under $\lambda \neq 0$, $Q \neq 0$, and fiberwise exponential integrability,
`gibbsCondProbKernel h hh Q lam` is an $(h, Q, \lambda)$-Gibbs conditional probability
measure. -/
theorem isGibbsCondProbMeasure_gibbsCondProbKernel {h : X × Y → ℝ} (hh : Measurable h)
    {Q : Measure Y} [NeZero Q] {lam : ℝ} (hlam : lam ≠ 0)
    (hZ : ∀ x, Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q) :
    IsGibbsCondProbMeasure h Q lam (gibbsCondProbKernel h hh Q lam) := by
  refine ⟨isMarkovKernel_gibbsCondProbKernel hh hZ, fun x ↦ ?_⟩
  rw [gibbsCondProbKernel_apply]
  exact isGibbsProbMeasure_gibbsMeasure hlam (hZ x)

/-- Any $(h, Q, \lambda)$-Gibbs conditional probability measure for measurable $h$ equals
`gibbsCondProbKernel h hh Q lam`. -/
theorem IsGibbsCondProbMeasure.eq_gibbsCondProbKernel {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {P : ProbabilityTheory.Kernel X Y} (hP : IsGibbsCondProbMeasure h Q lam P)
    (hh : Measurable h) :
    P = gibbsCondProbKernel h hh Q lam := by
  ext x : 1
  rw [gibbsCondProbKernel_apply]
  exact (hP.apply x).eq_gibbsMeasure

/-- Uniqueness of $(h, Q, \lambda)$-Gibbs conditional probability measures. -/
theorem IsGibbsCondProbMeasure.unique {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {P₁ P₂ : ProbabilityTheory.Kernel X Y} (hP₁ : IsGibbsCondProbMeasure h Q lam P₁)
    (hP₂ : IsGibbsCondProbMeasure h Q lam P₂) : P₁ = P₂ := by
  ext x : 1
  exact (hP₁.apply x).unique (hP₂.apply x)

/-- Equivalence characterizing `IsGibbsCondProbMeasure h Q lam P` as equality with
`gibbsCondProbKernel h hh Q lam`. -/
theorem isGibbsCondProbMeasure_iff_eq_gibbsCondProbKernel {h : X × Y → ℝ} (hh : Measurable h)
    {Q : Measure Y} [NeZero Q] {lam : ℝ} (hlam : lam ≠ 0)
    (hZ : ∀ x, Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    {P : ProbabilityTheory.Kernel X Y} :
    IsGibbsCondProbMeasure h Q lam P ↔ P = gibbsCondProbKernel h hh Q lam :=
  ⟨fun hP ↦ hP.eq_gibbsCondProbKernel hh,
    fun hP ↦ hP ▸ isGibbsCondProbMeasure_gibbsCondProbKernel hh hlam hZ⟩

end GibbsCondProbMeasure

/-! ### Topological support preservation and Lindelöf support equivalence -/

section SupportPreservation

/-- When $\exp(-\beta H)$ is $Q$-integrable, the Gibbs measure `gibbsMeasure Q β H` has the exact
same topological support as the reference measure $Q$. -/
theorem support_gibbsMeasure_eq {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {Q : Measure Y} {β : ℝ} {H : Y → ℝ}
    (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) Q) :
    (gibbsMeasure Q β H).support = Q.support := by
  rw [gibbsMeasure_def, Measure.tilted]
  refine Measure.support_withDensity_eq (hZ.1.aemeasurable.div_const _).ennreal_ofReal ?_
  rcases eq_zero_or_neZero Q with rfl | hQ
  · simp
  · have hZ_pos : 0 < ∫ y, Real.exp (-(β * H y)) ∂Q := by
      simpa only [← gibbsPartition_def] using gibbsPartition_pos hZ
    exact .of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ_pos)).ne'

/-- Any $(h, Q, \lambda)$-Gibbs probability measure has the same topological support as its
reference measure $Q$. -/
theorem IsGibbsProbMeasure.support_eq {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ} {x : X} {P : Measure Y}
    (hP : IsGibbsProbMeasure h Q lam x P) :
    P.support = Q.support := by
  rw [hP.eq_gibbsMeasure, support_gibbsMeasure_eq hP.integrable_exp]

/-- Every fiber of an $(h, Q, \lambda)$-Gibbs conditional probability measure has the same
topological support as its reference measure $Q$. -/
theorem IsGibbsCondProbMeasure.support_eq {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] {h : X × Y → ℝ} {Q : Measure Y} {lam : ℝ}
    {P : ProbabilityTheory.Kernel X Y} (hP : IsGibbsCondProbMeasure h Q lam P) (x : X) :
    (P x).support = Q.support :=
  (hP.apply x).support_eq

/-- On a hereditarily Lindelöf space, holding $Q$-almost everywhere on `Q.support` is equivalent
to holding $Q$-almost everywhere everywhere. -/
theorem ae_support_iff_ae {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [HereditarilyLindelofSpace Y] {Q : Measure Y} {p : Y → Prop} :
    (∀ᵐ y ∂Q, y ∈ Q.support → p y) ↔ ∀ᵐ y ∂Q, p y :=
  ⟨fun h ↦ ((Filter.eventually_mem_set.mpr Measure.support_mem_ae).and h).mono
      fun _ ⟨hs, hp⟩ ↦ hp hs,
    fun h ↦ h.mono fun _ hp _ ↦ hp⟩

/-- On a hereditarily Lindelöf space, the Radon–Nikodym identity of an $(h, Q, \lambda)$-Gibbs
probability measure holds $Q$-almost everywhere on `Q.support`. -/
theorem IsGibbsProbMeasure.ae_support_rnDeriv_eq {X Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [HereditarilyLindelofSpace Y] {h : X × Y → ℝ} {Q : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) :
    ∀ᵐ y ∂Q, y ∈ Q.support →
      P.rnDeriv Q y = ENNReal.ofReal
        (Real.exp (-(lam⁻¹ * h (x, y))) / gibbsPartition Q lam⁻¹ (fun y ↦ h (x, y))) :=
  ae_support_iff_ae.mpr hP.rnDeriv_ae_eq

end SupportPreservation

/-! ### Variational principle for both positive and negative regularization -/

section GibbsMaximizerDef

variable {Y : Type*} [MeasurableSpace Y]

/-- A measure $\mu$ is a **Gibbs maximizer** for $(\nu, \beta, H)$ if $\mu$ is a probability
measure with $\mu$-integrable $H$ that maximizes `variationalFreeEnergy ν β H` among all
probability measures with integrable $H$. -/
def IsGibbsMaximizer (ν : Measure Y) (β : ℝ) (H : Y → ℝ) (μ : Measure Y) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable H μ ∧
    ∀ σ : Measure Y, IsProbabilityMeasure σ → Integrable H σ →
      variationalFreeEnergy ν β H σ ≤ variationalFreeEnergy ν β H μ

/-- Defining characterization of `Papers.arxiv_2609_19988.IsGibbsMaximizer`. -/
theorem isGibbsMaximizer_def (ν : Measure Y) (β : ℝ) (H : Y → ℝ) (μ : Measure Y) :
    IsGibbsMaximizer ν β H μ ↔
      IsProbabilityMeasure μ ∧ Integrable H μ ∧
        ∀ σ : Measure Y, IsProbabilityMeasure σ → Integrable H σ →
          variationalFreeEnergy ν β H σ ≤ variationalFreeEnergy ν β H μ :=
  Iff.rfl

/-- Simp characterization unfolding `Papers.arxiv_2609_19988.IsGibbsMaximizer`. -/
@[simp, grind =]
theorem isGibbsMaximizer_iff {ν : Measure Y} {β : ℝ} {H : Y → ℝ} {μ : Measure Y} :
    IsGibbsMaximizer ν β H μ ↔
      IsProbabilityMeasure μ ∧ Integrable H μ ∧
        ∀ σ : Measure Y, IsProbabilityMeasure σ → Integrable H σ →
          variationalFreeEnergy ν β H σ ≤ variationalFreeEnergy ν β H μ :=
  Iff.rfl

/-- Every Gibbs maximizer is a probability measure. -/
theorem IsGibbsMaximizer.isProbabilityMeasure {ν : Measure Y} {β : ℝ} {H : Y → ℝ} {μ : Measure Y}
    (h : IsGibbsMaximizer ν β H μ) : IsProbabilityMeasure μ :=
  h.1

/-- The Hamiltonian $H$ is integrable against any Gibbs maximizer $\mu$. -/
theorem IsGibbsMaximizer.integrable {ν : Measure Y} {β : ℝ} {H : Y → ℝ} {μ : Measure Y}
    (h : IsGibbsMaximizer ν β H μ) : Integrable H μ :=
  h.2.1

/-- A Gibbs maximizer achieves at least the variational free energy of any probability measure with
integrable Hamiltonian. -/
theorem IsGibbsMaximizer.le {ν : Measure Y} {β : ℝ} {H : Y → ℝ} {μ σ : Measure Y}
    (h : IsGibbsMaximizer ν β H μ) (hσ : IsProbabilityMeasure σ) (hHσ : Integrable H σ) :
    variationalFreeEnergy ν β H σ ≤ variationalFreeEnergy ν β H μ :=
  h.2.2 σ hσ hHσ

end GibbsMaximizerDef

section NegativeTemperature

variable {Y : Type*} [MeasurableSpace Y]

/-- **Free-energy Kullback–Leibler gap identity for negative inverse temperature** (`EReal` form).
For a nonzero reference measure $\nu$ (possibly infinite), $\beta < 0$, $\nu$-integrable
$\exp(-\beta H)$, and any probability measure $\mu$ against which $H$ is integrable,
$\mathcal{F}_{\nu,\beta,H}(\mu) =
  F_\nu(\beta, H) + \beta^{-1} D_{\mathrm{KL}}(\mu \Vert \mu_{\nu,\beta,H}).$ -/
theorem variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg {ν : Measure Y} [NeZero ν]
    {μ : Measure Y} [IsProbabilityMeasure μ] {β : ℝ} {H : Y → ℝ} (hβ : β < 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) ν) (hH : Integrable H μ) :
    variationalFreeEnergy ν β H μ =
      (helmholtzFreeEnergy ν β H : EReal) +
        ((β⁻¹ : ℝ) : EReal) * (InformationTheory.klDiv μ (gibbsMeasure ν β H) : EReal) := by
  have hfμ : Integrable (fun y ↦ -(β * H y)) μ := (hH.const_mul β).neg
  have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy hZ hfμ
  have hbot : TauCeti.boltzmannEntropy ν μ ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hZ hfμ
  rw [← gibbsMeasure_def, ← gibbsPartition_def, ← logPartition_def, probReal_univ, one_mul,
    integral_neg, integral_const_mul, ← EReal.coe_one, EReal.add_sub_cancel_right] at hkl
  rw [variationalFreeEnergy_of_integrable hH, hkl]
  generalize TauCeti.boltzmannEntropy ν μ = S at hbot ⊢
  induction S with
  | bot => exact absurd rfl hbot
  | top =>
    have hβi : β⁻¹ < 0 := inv_lt_zero.2 hβ
    rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.coe_mul_top_of_neg hβi,
      EReal.add_bot, EReal.add_bot]
  | coe s =>
    rw [helmholtzFreeEnergy_def]
    norm_cast
    have hβ0 : β ≠ 0 := hβ.ne
    field_simp
    ring

/-- **Negative-temperature variational upper bound**: for $\beta < 0$, the Helmholtz free energy
$F_\nu(\beta, H)$ bounds `variationalFreeEnergy ν β H μ` from above for every probability
measure $\mu$ against which $H$ is integrable. -/
theorem variationalFreeEnergy_le_helmholtzFreeEnergy_of_neg {ν : Measure Y} [NeZero ν]
    {μ : Measure Y} [IsProbabilityMeasure μ] {β : ℝ} {H : Y → ℝ} (hβ : β < 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) ν) (hH : Integrable H μ) :
    variationalFreeEnergy ν β H μ ≤ (helmholtzFreeEnergy ν β H : EReal) := by
  rw [variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg hβ hZ hH]
  have hβi : β⁻¹ < 0 := inv_lt_zero.2 hβ
  by_cases htop : InformationTheory.klDiv μ (gibbsMeasure ν β H) = ∞
  · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_neg hβi, EReal.add_bot]
    exact bot_le
  · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h0 : 0 ≤ (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal :=
      ENNReal.toReal_nonneg
    nlinarith

/-- For $\beta < 0$, when $H$ is integrable against the Gibbs measure $\mu_{\nu,\beta,H}$, its
variational free energy equals the Helmholtz free energy $F_\nu(\beta, H)$. -/
theorem variationalFreeEnergy_gibbsMeasure_of_neg {ν : Measure Y} [NeZero ν] {β : ℝ} {H : Y → ℝ}
    (hβ : β < 0) (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    variationalFreeEnergy ν β H (gibbsMeasure ν β H) = (helmholtzFreeEnergy ν β H : EReal) := by
  have : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  rw [variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg hβ hZ hHg,
    InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero, add_zero]

/-- For $\beta < 0$, when $H$ is integrable against $\mu_{\nu,\beta,H}$, the Gibbs measure
$\mu_{\nu,\beta,H}$ is a Gibbs maximizer of the variational free energy. -/
theorem isGibbsMaximizer_gibbsMeasure {ν : Measure Y} [NeZero ν] {β : ℝ} {H : Y → ℝ}
    (hβ : β < 0) (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsGibbsMaximizer ν β H (gibbsMeasure ν β H) := by
  refine ⟨isProbabilityMeasure_gibbsMeasure hZ, hHg, fun σ hσ hHσ ↦ ?_⟩
  have : IsProbabilityMeasure σ := hσ
  rw [variationalFreeEnergy_gibbsMeasure_of_neg hβ hZ hHg]
  exact variationalFreeEnergy_le_helmholtzFreeEnergy_of_neg hβ hZ hHσ

/-- **Negative-temperature Gibbs variational principle (uniqueness)**: for $\nu \neq 0$,
$\beta < 0$, $\nu$-integrable $\exp(-\beta H)$, and $\mu_{\nu,\beta,H}$-integrable $H$, a measure
$\mu$ is a Gibbs maximizer for $(\nu, \beta, H)$ if and only if $\mu = \mu_{\nu,\beta,H}$. -/
theorem isGibbsMaximizer_iff_eq_gibbsMeasure {ν : Measure Y} [NeZero ν] {β : ℝ} {H : Y → ℝ}
    {μ : Measure Y} (hβ : β < 0) (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsGibbsMaximizer ν β H μ ↔ μ = gibbsMeasure ν β H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isGibbsMaximizer_gibbsMeasure hβ hZ hHg⟩
  have hprob_μ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hprob_g : IsProbabilityMeasure (gibbsMeasure ν β H) := isProbabilityMeasure_gibbsMeasure hZ
  have hle := h.le hprob_g hHg
  rw [variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg hβ hZ h.integrable,
    variationalFreeEnergy_gibbsMeasure_of_neg hβ hZ hHg] at hle
  have hβi : β⁻¹ < 0 := inv_lt_zero.2 hβ
  have hne_top : InformationTheory.klDiv μ (gibbsMeasure ν β H) ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_neg hβi, EReal.add_bot] at hle
    exact (EReal.bot_lt_coe _).not_ge hle
  rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  have h0 : 0 ≤ (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal :=
    ENNReal.toReal_nonneg
  have htoReal_zero : (InformationTheory.klDiv μ (gibbsMeasure ν β H)).toReal = 0 :=
    le_antisymm (by nlinarith) ENNReal.toReal_nonneg
  have hkl_zero : InformationTheory.klDiv μ (gibbsMeasure ν β H) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal_zero).resolve_right hne_top
  exact InformationTheory.klDiv_eq_zero_iff.mp hkl_zero

/-- **Negative-temperature Gibbs variational principle (`IsGreatest` formulation)**: for
$\beta < 0$, the Helmholtz free energy $F_\nu(\beta, H)$ is the greatest element of the image of
`variationalFreeEnergy ν β H` over all probability measures $\mu$ with $\mu$-integrable $H$. -/
theorem isGreatest_variationalFreeEnergy {ν : Measure Y} [NeZero ν] {β : ℝ} {H : Y → ℝ}
    (hβ : β < 0) (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) ν)
    (hHg : Integrable H (gibbsMeasure ν β H)) :
    IsGreatest
      ((variationalFreeEnergy ν β H) '' {μ : Measure Y | IsProbabilityMeasure μ ∧ Integrable H μ})
      (helmholtzFreeEnergy ν β H : EReal) := by
  refine ⟨⟨gibbsMeasure ν β H, ⟨isProbabilityMeasure_gibbsMeasure hZ, hHg⟩,
    variationalFreeEnergy_gibbsMeasure_of_neg hβ hZ hHg⟩, ?_⟩
  rintro _ ⟨μ, ⟨hμ, hHμ⟩, rfl⟩
  have : IsProbabilityMeasure μ := hμ
  exact variationalFreeEnergy_le_helmholtzFreeEnergy_of_neg hβ hZ hHμ

end NegativeTemperature

section VariationalCharacterization

variable {Y : Type*} [MeasurableSpace Y]

/-- At inverse temperature $\beta = \lambda^{-1}$, the variational free energy of any measure $P$
integrating $H$ equals $\int H\,dP + \lambda\,\mathrm{Ent}_Q(P)$. -/
theorem variationalFreeEnergy_inv_of_integrable (Q : Measure Y) (lam : ℝ) {H : Y → ℝ}
    {P : Measure Y} (hH : Integrable H P) :
    variationalFreeEnergy Q lam⁻¹ H P =
      ((∫ y, H y ∂P : ℝ) : EReal) + (lam : EReal) * TauCeti.boltzmannEntropy Q P := by
  rw [variationalFreeEnergy_of_integrable hH, inv_inv]

/-- When $Q$ and $P$ are probability measures and $H$ is $P$-integrable,
`variationalFreeEnergy Q lam⁻¹ H P` equals $\int H\,dP + \lambda D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem variationalFreeEnergy_inv_eq_integral_add_klDiv {Q : Measure Y} [IsProbabilityMeasure Q]
    (lam : ℝ) {H : Y → ℝ} {P : Measure Y} [IsProbabilityMeasure P] (hH : Integrable H P) :
    variationalFreeEnergy Q lam⁻¹ H P =
      ((∫ y, H y ∂P : ℝ) : EReal) + (lam : EReal) * (InformationTheory.klDiv P Q : EReal) := by
  rw [variationalFreeEnergy_eq_potentialEnergy_add_klDiv, TauCeti.potentialEnergy_of_integrable hH,
    inv_inv]

/-- For a probability reference measure $Q$, whenever $\exp(-\beta H)$ is $Q$-integrable and
$H$ is integrable against `gibbsMeasure Q β H`, the relative entropy
$D_{\mathrm{KL}}(\mu_{Q,\beta,H} \Vert Q)$ is finite. -/
theorem klDiv_gibbsMeasure_ref_ne_top {Q : Measure Y} [IsProbabilityMeasure Q] {β : ℝ}
    {H : Y → ℝ} (hZ : Integrable (fun y ↦ Real.exp (-(β * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q β H)) :
    InformationTheory.klDiv (gibbsMeasure Q β H) Q ≠ ∞ := by
  have : IsProbabilityMeasure (gibbsMeasure Q β H) := isProbabilityMeasure_gibbsMeasure hZ
  exact (klDiv_gibbsMeasure_ne_top_iff hZ hHg).mp (by simp)

/-- **Variational principle on $\triangle_Q(Y)$ ($\lambda > 0$)**: for a nonzero reference
measure $Q$ (possibly infinite), $\lambda > 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$, and
$H$ integrable against `gibbsMeasure Q lam⁻¹ H`, the minimum of `variationalFreeEnergy Q lam⁻¹ H`
over $\{P \in \triangle_Q(Y) \mid H \in L^1(P)\}$ is $F_Q(\lambda^{-1}, H)$, attained at
`gibbsMeasure Q lam⁻¹ H`. -/
theorem isLeast_variationalFreeEnergy_ac {Q : Measure Y} [NeZero Q] {lam : ℝ} {H : Y → ℝ}
    (hlam : 0 < lam) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    IsLeast
      ((variationalFreeEnergy Q lam⁻¹ H) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P})
      (helmholtzFreeEnergy Q lam⁻¹ H : EReal) := by
  refine ⟨⟨gibbsMeasure Q lam⁻¹ H,
    ⟨isProbabilityMeasure_gibbsMeasure hZ, gibbsMeasure_absolutelyContinuous Q lam⁻¹ H, hHg⟩,
    variationalFreeEnergy_gibbsMeasure (inv_pos.2 hlam) hZ hHg⟩, ?_⟩
  rintro _ ⟨P, ⟨hP, -, hHP⟩, rfl⟩
  have : IsProbabilityMeasure P := hP
  exact helmholtzFreeEnergy_le_variationalFreeEnergy (inv_pos.2 hlam) hZ hHP

/-- **Variational principle on $\triangle_Q(Y)$ ($\lambda < 0$)**: for a nonzero reference
measure $Q$ (possibly infinite), $\lambda < 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$, and
$H$ integrable against `gibbsMeasure Q lam⁻¹ H`, the maximum of `variationalFreeEnergy Q lam⁻¹ H`
over $\{P \in \triangle_Q(Y) \mid H \in L^1(P)\}$ is $F_Q(\lambda^{-1}, H)$, attained at
`gibbsMeasure Q lam⁻¹ H`. -/
theorem isGreatest_variationalFreeEnergy_ac {Q : Measure Y} [NeZero Q] {lam : ℝ} {H : Y → ℝ}
    (hlam : lam < 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    IsGreatest
      ((variationalFreeEnergy Q lam⁻¹ H) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P})
      (helmholtzFreeEnergy Q lam⁻¹ H : EReal) := by
  refine ⟨⟨gibbsMeasure Q lam⁻¹ H,
    ⟨isProbabilityMeasure_gibbsMeasure hZ, gibbsMeasure_absolutelyContinuous Q lam⁻¹ H, hHg⟩,
    variationalFreeEnergy_gibbsMeasure_of_neg (inv_lt_zero.2 hlam) hZ hHg⟩, ?_⟩
  rintro _ ⟨P, ⟨hP, -, hHP⟩, rfl⟩
  have : IsProbabilityMeasure P := hP
  exact variationalFreeEnergy_le_helmholtzFreeEnergy_of_neg (inv_lt_zero.2 hlam) hZ hHP

private lemma eq_gibbsMeasure_of_variationalFreeEnergy_eq_aux {Q : Measure Y}
    {lam : ℝ} {H : Y → ℝ} {P : Measure Y} [IsProbabilityMeasure P] (hlam : lam ≠ 0)
    (hgap : variationalFreeEnergy Q lam⁻¹ H P =
      (helmholtzFreeEnergy Q lam⁻¹ H : EReal) +
        (lam : EReal) * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) : EReal)) :
    variationalFreeEnergy Q lam⁻¹ H P = (helmholtzFreeEnergy Q lam⁻¹ H : EReal) ↔
      P = gibbsMeasure Q lam⁻¹ H := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have heq' : (helmholtzFreeEnergy Q lam⁻¹ H : EReal) +
        (lam : EReal) * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) : EReal) =
        (helmholtzFreeEnergy Q lam⁻¹ H : EReal) := hgap.symm.trans heq
    have hne_top : InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) ≠ ∞ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top] at heq'
      rcases lt_or_gt_of_ne hlam with hneg | hpos
      · rw [EReal.coe_mul_top_of_neg hneg, EReal.add_bot] at heq'
        exact (EReal.bot_lt_coe _).ne heq'
      · rw [EReal.coe_mul_top_of_pos hpos, EReal.coe_add_top] at heq'
        exact (EReal.coe_lt_top _).ne' heq'
    rw [← EReal.coe_ennreal_toReal hne_top, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at heq'
    have hmul : lam * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal = 0 := by
      linarith
    have htoReal : (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hlam
    have hkl : InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right hne_top
    exact InformationTheory.klDiv_eq_zero_iff.mp hkl
  · subst heq
    rw [hgap, InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero, add_zero]

/-- Unique attainment at `gibbsMeasure Q lam⁻¹ H` for $\lambda > 0$. -/
theorem eq_gibbsMeasure_of_variationalFreeEnergy_eq_of_pos {Q : Measure Y} [NeZero Q] {lam : ℝ}
    {H : Y → ℝ} {P : Measure Y} [IsProbabilityMeasure P] (hlam : 0 < lam)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q) (hHP : Integrable H P) :
    variationalFreeEnergy Q lam⁻¹ H P = (helmholtzFreeEnergy Q lam⁻¹ H : EReal) ↔
      P = gibbsMeasure Q lam⁻¹ H := by
  have hgap := variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv (inv_pos.2 hlam) hZ hHP
  rw [inv_inv] at hgap
  exact eq_gibbsMeasure_of_variationalFreeEnergy_eq_aux hlam.ne' hgap

/-- Unique attainment at `gibbsMeasure Q lam⁻¹ H` for $\lambda < 0$. -/
theorem eq_gibbsMeasure_of_variationalFreeEnergy_eq_of_neg {Q : Measure Y} [NeZero Q] {lam : ℝ}
    {H : Y → ℝ} {P : Measure Y} [IsProbabilityMeasure P] (hlam : lam < 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q) (hHP : Integrable H P) :
    variationalFreeEnergy Q lam⁻¹ H P = (helmholtzFreeEnergy Q lam⁻¹ H : EReal) ↔
      P = gibbsMeasure Q lam⁻¹ H := by
  have hgap :=
    variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg (inv_lt_zero.2 hlam) hZ hHP
  rw [inv_inv] at hgap
  exact eq_gibbsMeasure_of_variationalFreeEnergy_eq_aux hlam.ne hgap

private lemma image_integral_add_mul_klDiv_eq {Q : Measure Y} [IsProbabilityMeasure Q]
    (lam : ℝ) (H : Y → ℝ) :
    ((fun P : Measure Y ↦
        ((∫ y, H y ∂P : ℝ) : EReal) + (lam : EReal) * (InformationTheory.klDiv P Q : EReal)) ''
      {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P}) =
    ((variationalFreeEnergy Q lam⁻¹ H) ''
      {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P}) := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨P, ⟨hP, hPQ, hHP⟩, rfl⟩ <;>
    exact ⟨P, ⟨hP, hPQ, hHP⟩, by
      have : IsProbabilityMeasure P := hP
      rw [variationalFreeEnergy_inv_eq_integral_add_klDiv lam hHP]⟩

/-- **Probability-reference variational principle ($\lambda > 0$, `EReal` form)**: for a
probability reference measure $Q$, $\lambda > 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$, and $H$
integrable against `gibbsMeasure Q lam⁻¹ H`, the minimum of
$\int H\,dP + \lambda D_{\mathrm{KL}}(P \Vert Q)$ over $\{P \in \triangle_Q(Y) \mid H \in L^1(P)\}$
is $F_Q(\lambda^{-1}, H)$, attained at `gibbsMeasure Q lam⁻¹ H`. -/
theorem isLeast_integral_add_mul_klDiv_ac {Q : Measure Y} [IsProbabilityMeasure Q] {lam : ℝ}
    {H : Y → ℝ} (hlam : 0 < lam) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    IsLeast
      ((fun P : Measure Y ↦
          ((∫ y, H y ∂P : ℝ) : EReal) + (lam : EReal) * (InformationTheory.klDiv P Q : EReal)) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P})
      (helmholtzFreeEnergy Q lam⁻¹ H : EReal) := by
  rw [image_integral_add_mul_klDiv_eq]
  exact isLeast_variationalFreeEnergy_ac hlam hZ hHg

/-- **Probability-reference variational principle ($\lambda < 0$, `EReal` form)**: for a
probability reference measure $Q$, $\lambda < 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$, and $H$
integrable against `gibbsMeasure Q lam⁻¹ H`, the maximum of
$\int H\,dP + \lambda D_{\mathrm{KL}}(P \Vert Q)$ over $\{P \in \triangle_Q(Y) \mid H \in L^1(P)\}$
is $F_Q(\lambda^{-1}, H)$, attained at `gibbsMeasure Q lam⁻¹ H`. -/
theorem isGreatest_integral_add_mul_klDiv_ac {Q : Measure Y} [IsProbabilityMeasure Q] {lam : ℝ}
    {H : Y → ℝ} (hlam : lam < 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    IsGreatest
      ((fun P : Measure Y ↦
          ((∫ y, H y ∂P : ℝ) : EReal) + (lam : EReal) * (InformationTheory.klDiv P Q : EReal)) ''
        {P : Measure Y | IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P})
      (helmholtzFreeEnergy Q lam⁻¹ H : EReal) := by
  rw [image_integral_add_mul_klDiv_eq]
  exact isGreatest_variationalFreeEnergy_ac hlam hZ hHg

/-- **Free-energy Kullback–Leibler gap identity** (`ℝ` form, signed $\lambda \neq 0$): for
probability measures $Q$ and $P$, $\lambda \neq 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$,
$P$-integrable $H$, and finite $D_{\mathrm{KL}}(P \Vert Q)$,
$\left(\int H\,dP + \lambda D_{\mathrm{KL}}(P \Vert Q)\right) - F_Q(\lambda^{-1}, H) =
  \lambda D_{\mathrm{KL}}(P \Vert \mu_{Q,\lambda^{-1},H})$. -/
theorem integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy {Q : Measure Y}
    [IsProbabilityMeasure Q] {P : Measure Y} [IsProbabilityMeasure P] {lam : ℝ} {H : Y → ℝ}
    (hlam : lam ≠ 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hH : Integrable H P) (hkl : InformationTheory.klDiv P Q ≠ ∞) :
    (∫ y, H y ∂P + lam * (InformationTheory.klDiv P Q).toReal) - helmholtzFreeEnergy Q lam⁻¹ H =
      lam * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal := by
  have hkl_g : InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) ≠ ∞ :=
    klDiv_gibbsMeasure_ne_top hZ hH hkl
  have h₁ := variationalFreeEnergy_inv_eq_integral_add_klDiv (Q := Q) lam hH
  rw [← EReal.coe_ennreal_toReal hkl] at h₁
  have h₂ : variationalFreeEnergy Q lam⁻¹ H P = (helmholtzFreeEnergy Q lam⁻¹ H : EReal) +
      (lam : EReal) * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) : EReal) := by
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have htmp :=
        variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv_of_neg (inv_lt_zero.2 hneg) hZ hH
      rwa [inv_inv] at htmp
    · have htmp :=
        variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv (inv_pos.2 hpos) hZ hH
      rwa [inv_inv] at htmp
  rw [← EReal.coe_ennreal_toReal hkl_g] at h₂
  have heq : ((∫ y, H y ∂P + lam * (InformationTheory.klDiv P Q).toReal : ℝ) : EReal) =
      ((helmholtzFreeEnergy Q lam⁻¹ H +
        lam * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_add, EReal.coe_mul] using h₁.symm.trans h₂
  linarith [EReal.coe_eq_coe_iff.mp heq]

private lemma integral_add_mul_toReal_klDiv_gibbsMeasure {Q : Measure Y}
    [IsProbabilityMeasure Q] {lam : ℝ} {H : Y → ℝ} (hlam : lam ≠ 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    ∫ y, H y ∂(gibbsMeasure Q lam⁻¹ H) +
        lam * (InformationTheory.klDiv (gibbsMeasure Q lam⁻¹ H) Q).toReal =
      helmholtzFreeEnergy Q lam⁻¹ H := by
  have : IsProbabilityMeasure (gibbsMeasure Q lam⁻¹ H) := isProbabilityMeasure_gibbsMeasure hZ
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy hlam hZ hHg
    (klDiv_gibbsMeasure_ref_ne_top hZ hHg)
  simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero] at hgap
  linarith

/-- **Probability-reference variational principle ($\lambda > 0$, `ℝ` form)**: for a probability
reference measure $Q$, $\lambda > 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$, and $H$ integrable
against `gibbsMeasure Q lam⁻¹ H`, the minimum of
$\int H\,dP + \lambda D_{\mathrm{KL}}(P \Vert Q)$ over $\{P \in \triangle_Q(Y) \mid H \in L^1(P),
D_{\mathrm{KL}}(P \Vert Q) < \infty\}$ is $F_Q(\lambda^{-1}, H)$. -/
theorem isLeast_integral_add_mul_toReal_klDiv_ac {Q : Measure Y} [IsProbabilityMeasure Q]
    {lam : ℝ} {H : Y → ℝ} (hlam : 0 < lam)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    IsLeast
      ((fun P : Measure Y ↦ ∫ y, H y ∂P + lam * (InformationTheory.klDiv P Q).toReal) ''
        {P : Measure Y |
          IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P ∧ InformationTheory.klDiv P Q ≠ ∞})
      (helmholtzFreeEnergy Q lam⁻¹ H) := by
  refine ⟨⟨gibbsMeasure Q lam⁻¹ H,
    ⟨isProbabilityMeasure_gibbsMeasure hZ, gibbsMeasure_absolutelyContinuous Q lam⁻¹ H, hHg,
      klDiv_gibbsMeasure_ref_ne_top hZ hHg⟩,
    integral_add_mul_toReal_klDiv_gibbsMeasure hlam.ne' hZ hHg⟩, ?_⟩
  rintro _ ⟨P, ⟨hP, -, hHP, hkl⟩, rfl⟩
  have : IsProbabilityMeasure P := hP
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy hlam.ne' hZ hHP hkl
  have hnonneg : 0 ≤ lam * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal :=
    mul_nonneg hlam.le ENNReal.toReal_nonneg
  linarith

/-- **Probability-reference variational principle ($\lambda < 0$, `ℝ` form)**: for a probability
reference measure $Q$, $\lambda < 0$, $Q$-integrable $\exp(-\lambda^{-1} H)$, and $H$ integrable
against `gibbsMeasure Q lam⁻¹ H`, the maximum of
$\int H\,dP + \lambda D_{\mathrm{KL}}(P \Vert Q)$ over $\{P \in \triangle_Q(Y) \mid H \in L^1(P),
D_{\mathrm{KL}}(P \Vert Q) < \infty\}$ is $F_Q(\lambda^{-1}, H)$. -/
theorem isGreatest_integral_add_mul_toReal_klDiv_ac {Q : Measure Y} [IsProbabilityMeasure Q]
    {lam : ℝ} {H : Y → ℝ} (hlam : lam < 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHg : Integrable H (gibbsMeasure Q lam⁻¹ H)) :
    IsGreatest
      ((fun P : Measure Y ↦ ∫ y, H y ∂P + lam * (InformationTheory.klDiv P Q).toReal) ''
        {P : Measure Y |
          IsProbabilityMeasure P ∧ P ≪ Q ∧ Integrable H P ∧ InformationTheory.klDiv P Q ≠ ∞})
      (helmholtzFreeEnergy Q lam⁻¹ H) := by
  refine ⟨⟨gibbsMeasure Q lam⁻¹ H,
    ⟨isProbabilityMeasure_gibbsMeasure hZ, gibbsMeasure_absolutelyContinuous Q lam⁻¹ H, hHg,
      klDiv_gibbsMeasure_ref_ne_top hZ hHg⟩,
    integral_add_mul_toReal_klDiv_gibbsMeasure hlam.ne hZ hHg⟩, ?_⟩
  rintro _ ⟨P, ⟨hP, -, hHP, hkl⟩, rfl⟩
  have : IsProbabilityMeasure P := hP
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy hlam.ne hZ hHP hkl
  have hnonpos : lam * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlam.le ENNReal.toReal_nonneg
  linarith

/-- Unique attainment in the `ℝ`-valued probability-reference variational principle for any
nonzero regularization $\lambda \neq 0$. -/
theorem integral_add_mul_toReal_klDiv_eq_helmholtzFreeEnergy_iff {Q : Measure Y}
    [IsProbabilityMeasure Q] {P : Measure Y} [IsProbabilityMeasure P] {lam : ℝ} {H : Y → ℝ}
    (hlam : lam ≠ 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hH : Integrable H P) (hkl : InformationTheory.klDiv P Q ≠ ∞) :
    ∫ y, H y ∂P + lam * (InformationTheory.klDiv P Q).toReal = helmholtzFreeEnergy Q lam⁻¹ H ↔
      P = gibbsMeasure Q lam⁻¹ H := by
  have hkl_g : InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H) ≠ ∞ :=
    klDiv_gibbsMeasure_ne_top hZ hH hkl
  have hgap := integral_add_mul_toReal_klDiv_sub_helmholtzFreeEnergy hlam hZ hH hkl
  have hiff : ∫ y, H y ∂P + lam * (InformationTheory.klDiv P Q).toReal =
      helmholtzFreeEnergy Q lam⁻¹ H ↔
      (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal = 0 := by
    constructor <;> intro h
    · have hmul : lam * (InformationTheory.klDiv P (gibbsMeasure Q lam⁻¹ H)).toReal = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hlam
    · rw [h, mul_zero, sub_eq_zero] at hgap
      exact hgap
  rw [hiff, ENNReal.toReal_eq_zero_iff, or_iff_left hkl_g, InformationTheory.klDiv_eq_zero_iff]

/-- Unique attainment in the `EReal`-valued probability-reference variational principle for any
nonzero regularization $\lambda \neq 0$. -/
theorem integral_add_mul_klDiv_eq_helmholtzFreeEnergy_iff {Q : Measure Y}
    [IsProbabilityMeasure Q] {P : Measure Y} [IsProbabilityMeasure P] {lam : ℝ} {H : Y → ℝ}
    (hlam : lam ≠ 0) (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * H y))) Q)
    (hHP : Integrable H P) :
    ((∫ y, H y ∂P : ℝ) : EReal) + (lam : EReal) * (InformationTheory.klDiv P Q : EReal) =
      (helmholtzFreeEnergy Q lam⁻¹ H : EReal) ↔ P = gibbsMeasure Q lam⁻¹ H := by
  rw [← variationalFreeEnergy_inv_eq_integral_add_klDiv lam hHP]
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · exact eq_gibbsMeasure_of_variationalFreeEnergy_eq_of_neg hneg hZ hHP
  · exact eq_gibbsMeasure_of_variationalFreeEnergy_eq_of_pos hpos hZ hHP

/-- When $\lambda > 0$, an $(h, Q, \lambda)$-Gibbs probability measure integrating $h(x, \cdot)$ is
a Gibbs free-energy minimizer. -/
theorem IsGibbsProbMeasure.isGibbsMinimizer {X : Type*} {h : X × Y → ℝ} {Q : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hlam : 0 < lam)
    (hHP : Integrable (fun y ↦ h (x, y)) P) :
    IsGibbsMinimizer Q lam⁻¹ (fun y ↦ h (x, y)) P := by
  have : NeZero Q := hP.neZero
  have hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))) := by
    rwa [← hP.eq_gibbsMeasure]
  rw [hP.eq_gibbsMeasure]
  exact isGibbsMinimizer_gibbsMeasure (inv_pos.2 hlam) hP.integrable_exp hHg

/-- When $\lambda < 0$, an $(h, Q, \lambda)$-Gibbs probability measure integrating $h(x, \cdot)$ is
a Gibbs free-energy maximizer. -/
theorem IsGibbsProbMeasure.isGibbsMaximizer {X : Type*} {h : X × Y → ℝ} {Q : Measure Y}
    {lam : ℝ} {x : X} {P : Measure Y} (hP : IsGibbsProbMeasure h Q lam x P) (hlam : lam < 0)
    (hHP : Integrable (fun y ↦ h (x, y)) P) :
    IsGibbsMaximizer Q lam⁻¹ (fun y ↦ h (x, y)) P := by
  have : NeZero Q := hP.neZero
  have hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y))) := by
    rwa [← hP.eq_gibbsMeasure]
  rw [hP.eq_gibbsMeasure]
  exact isGibbsMaximizer_gibbsMeasure (inv_lt_zero.2 hlam) hP.integrable_exp hHg

/-- Equivalence between `IsGibbsProbMeasure h Q lam x P` and being a Gibbs free-energy
minimizer when $\lambda > 0$ and $h(x, \cdot)$ is integrable against the Gibbs measure. -/
theorem isGibbsMinimizer_iff_isGibbsProbMeasure {X : Type*} {h : X × Y → ℝ} {Q : Measure Y}
    [NeZero Q] {lam : ℝ} {x : X} {P : Measure Y} (hlam : 0 < lam)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    (hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y)))) :
    IsGibbsMinimizer Q lam⁻¹ (fun y ↦ h (x, y)) P ↔ IsGibbsProbMeasure h Q lam x P := by
  rw [isGibbsMinimizer_iff_eq_gibbsMeasure (inv_pos.2 hlam) hZ hHg,
    isGibbsProbMeasure_iff_eq_gibbsMeasure hlam.ne' hZ]

/-- Equivalence between `IsGibbsProbMeasure h Q lam x P` and being a Gibbs free-energy
maximizer when $\lambda < 0$ and $h(x, \cdot)$ is integrable against the Gibbs measure. -/
theorem isGibbsMaximizer_iff_isGibbsProbMeasure {X : Type*} {h : X × Y → ℝ} {Q : Measure Y}
    [NeZero Q] {lam : ℝ} {x : X} {P : Measure Y} (hlam : lam < 0)
    (hZ : Integrable (fun y ↦ Real.exp (-(lam⁻¹ * h (x, y)))) Q)
    (hHg : Integrable (fun y ↦ h (x, y)) (gibbsMeasure Q lam⁻¹ (fun y ↦ h (x, y)))) :
    IsGibbsMaximizer Q lam⁻¹ (fun y ↦ h (x, y)) P ↔ IsGibbsProbMeasure h Q lam x P := by
  rw [isGibbsMaximizer_iff_eq_gibbsMeasure (inv_lt_zero.2 hlam) hZ hHg,
    isGibbsProbMeasure_iff_eq_gibbsMeasure hlam.ne hZ]

end VariationalCharacterization

/-! ### Non-degenerate real-line witnesses and negative non-tautology checks -/

section RealLineWitnesses

private lemma neZero_volume_real : NeZero (volume : Measure ℝ) :=
  ⟨fun h ↦ by
    have h01 : (volume : Measure ℝ) (Set.Ioo 0 1) = 0 := by simp [h]
    simp at h01⟩

private lemma integrable_exp_neg_half_sq_sub (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * (y - x) ^ 2))) volume := by
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-((2 : ℝ)⁻¹ * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  exact hg.comp_sub_right x

/-- Positive intended-domain witness on `ℝ` (`volume`): for $\lambda = 2 > 0$ and the quadratic
objective $h(x, y) = (y - x)^2$, there exists an $(h, \mathrm{volume}, 2)$-Gibbs conditional
probability measure. -/
theorem exists_isGibbsCondProbMeasure_real_pos :
    ∃ P : ProbabilityTheory.Kernel ℝ ℝ,
      IsGibbsCondProbMeasure (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) volume 2 P := by
  have : NeZero (volume : Measure ℝ) := neZero_volume_real
  have hh : Measurable (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) := by fun_prop
  exact ⟨gibbsCondProbKernel _ hh volume 2,
    isGibbsCondProbMeasure_gibbsCondProbKernel hh (by norm_num) integrable_exp_neg_half_sq_sub⟩

/-- Negative-regularization intended-domain witness on `ℝ` (`volume`): for $\lambda = -2 < 0$ and
the concave quadratic objective $h(x, y) = -(y - x)^2$, there exists an
$(h, \mathrm{volume}, -2)$-Gibbs conditional probability measure. -/
theorem exists_isGibbsCondProbMeasure_real_neg :
    ∃ P : ProbabilityTheory.Kernel ℝ ℝ,
      IsGibbsCondProbMeasure (fun p : ℝ × ℝ ↦ -(p.2 - p.1) ^ 2) volume (-2) P := by
  have : NeZero (volume : Measure ℝ) := neZero_volume_real
  have hh : Measurable (fun p : ℝ × ℝ ↦ -(p.2 - p.1) ^ 2) := by fun_prop
  refine ⟨gibbsCondProbKernel _ hh volume (-2),
    isGibbsCondProbMeasure_gibbsCondProbKernel hh (by norm_num) fun x ↦ ?_⟩
  simpa [inv_neg, neg_mul, mul_neg] using integrable_exp_neg_half_sq_sub x

/-- Negative non-tautology check: no measure can be an $(h, Q, 0)$-Gibbs probability measure. -/
theorem not_isGibbsProbMeasure_zero_lam {X Y : Type*} [MeasurableSpace Y] (h : X × Y → ℝ)
    (Q : Measure Y) (x : X) (P : Measure Y) : ¬ IsGibbsProbMeasure h Q 0 x P :=
  fun hP ↦ hP.lam_ne_zero rfl

/-- Negative non-tautology check on `ℝ`: the Dirac mass $\delta_x$ is not a Gibbs probability
measure relative to Lebesgue measure `volume` for $\lambda = 2$ and $h(x, y) = (y - x)^2$. -/
theorem not_isGibbsProbMeasure_dirac_volume (x : ℝ) :
    ¬ IsGibbsProbMeasure (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) volume 2 x (Measure.dirac x) := by
  intro hP
  have hsing : (Measure.dirac x : Measure ℝ) {x} = 1 := by simp
  have hnull : (Measure.dirac x : Measure ℝ) {x} = 0 :=
    hP.absolutelyContinuous Real.volume_singleton
  simp [hsing] at hnull

/-- Negative non-tautology check on `ℝ`: the identity deterministic kernel is not a Gibbs
conditional probability measure relative to Lebesgue measure `volume`. -/
theorem not_isGibbsCondProbMeasure_det_volume :
    ¬ IsGibbsCondProbMeasure (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) volume 2
      (ProbabilityTheory.Kernel.deterministic id measurable_id) :=
  fun hP ↦ not_isGibbsProbMeasure_dirac_volume 0
    (by simpa [ProbabilityTheory.Kernel.deterministic_apply] using hP.apply 0)

end RealLineWitnesses

end Papers.arxiv_2609_19988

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

public import Papers.arxiv_2607_01500.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectrality of Factors Under Subgroup Zero-Set Containment

Section 2 and the main subgroup results of §1.3 of `arXiv:2607.01500` (*"Spectrality of factors of
product spectral measures"* by Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li),
formalized under standard Lean axioms:

1. **Symmetric translation of spectrum pieces**: if $\Lambda = \Lambda_1 \cup \Lambda_2$ is a
   spectrum of a finite Borel measure $\rho$ and both $\Lambda_1 \cup (\Lambda_2 + \gamma)$ and
   $\Lambda_1 \cup (\Lambda_2 - \gamma)$ are disjoint orthogonal exponential sets for $\rho$, then
   both $\Lambda_1 \cup (\Lambda_2 + \gamma)$ and $\Lambda_1 \cup (\Lambda_2 - \gamma)$ are spectra
   of $\rho$ (`isSpectrumOf_union_translate_of_isExpOrthogonalSet`,
   `isSpectrumOf_prodMeasure_union_translate`).
2. **Product orthogonality and piecewise local translations**: characterization of orthogonal
   exponentials for $\rho = \mu \times \nu$ via factor Fourier zero sets
   (`inner_expFuncLp_prodMeasure_eq_zero_iff`, `fourierMeasure_prodMeasure_sub_eq_zero_iff`),
   definition of the piecewise first-factor translation $\phi_t$ (`phiMap`) relative to an additive
   subgroup $\Gamma \le \mathbb{R}^n$, and invariance of spectra of $\mu \times \nu$ under $\phi_t$
   when $\mathcal{Z}(\widehat{\mu}) \cup \{0\} \subseteq \Gamma$ (`isSpectrumOf_image_phiMap`).
3. **Fiber spectrum criterion**: if $\Upsilon \subseteq \mathbb{R}^n$ is an orthogonal exponential
   set for $\mu$ and $\rho = \mu \times \nu$ admits a spectrum $\Lambda \subseteq \Upsilon \times
   \mathbb{R}^m$, then every fiber $\Lambda_\gamma = \{\lambda \in \mathbb{R}^m : (\gamma, \lambda)
   \in \Lambda\}$ for $\gamma \in \Upsilon$ is a spectrum of $\nu$ and $\Upsilon$ is a spectrum of
   $\mu$ (`isSpectrumOf_fiber_and_factor_of_subset_prodSet`).
4. **Main subgroup theorem and corollaries**:
   * **Subgroup compression** (`exists_spectrum_subset_prodSet_addSubgroup`): if
     $\mathcal{Z}(\widehat{\mu}) \cup \{0\} \subseteq \Gamma$ for an additive subgroup
     $\Gamma \le \mathbb{R}^n$ and $\mu \times \nu$ is a finite spectral measure, then $\mu \times
     \nu$ admits a spectrum $\Lambda' \subseteq \Gamma \times \mathbb{R}^m$.
   * **Factor spectrality under subgroup equality**
     (`isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq`): if
     $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = \Gamma$ and $\mu \times \nu$ is a finite spectral
     measure, then $\nu$ is a finite spectral measure and $\Gamma$ is a spectrum of $\mu$.
   * **Iterated product corollary** (`iteratedProdMeasure`,
     `isFiniteSpectralMeasure_right_of_iteratedProdMeasure`) and **unit-cube corollary**
     (`fourierZeroSet_restrict_unitCube`,
     `isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff`,
     `isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff_of_isCompact_support`,
     `isSpectralSet_prodSet_unitCube_iff`).

## Main declarations

* `Papers.«arxiv-2607.01500».isSpectrumOf_union_translate_of_isExpOrthogonalSet`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_prodMeasure_union_translate`
* `Papers.«arxiv-2607.01500».inner_expFuncLp_prodMeasure_eq_zero_iff`,
  `Papers.«arxiv-2607.01500».fourierMeasure_prodMeasure_sub_eq_zero_iff`
* `Papers.«arxiv-2607.01500».phiMap`, `Papers.«arxiv-2607.01500».isSpectrumOf_image_phiMap`
* `Papers.«arxiv-2607.01500».spectrumFiber`,
  `Papers.«arxiv-2607.01500».isSpectrumOf_fiber_and_factor_of_subset_prodSet`
* `Papers.«arxiv-2607.01500».exists_spectrum_subset_prodSet_addSubgroup`,
  `isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq`
* `Papers.«arxiv-2607.01500».iteratedProdMeasure`,
  `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_right_of_iteratedProdMeasure`
* `Papers.«arxiv-2607.01500».fourierZeroSet_restrict_unitCube`,
  `Papers.«arxiv-2607.01500».isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff`,
  `isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff_of_isCompact_support`,
  `Papers.«arxiv-2607.01500».isSpectralSet_prodSet_unitCube_iff`

## Source correspondence

* `factor.tex`:
  * §1.3, Theorem 1.2 (`\label{spectral}`, lines 322–335):
    `exists_spectrum_subset_prodSet_addSubgroup`,
    `isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq`
  * §1.3, Corollary 1.3 (`\label{cor-spectral}`, lines 342–344):
    `iteratedProdMeasure`, `isFiniteSpectralMeasure_right_of_iteratedProdMeasure`
  * §1.3, Corollary 1.4 (`\label{interval}`, lines 347–349):
    `fourierZeroSet_restrict_unitCube`,
    `isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff`,
    `isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff_of_isCompact_support`,
    `isSpectralSet_prodSet_unitCube_iff`
  * §2.1, Lemma 2.1 (`\label{3or}`, lines 406–408):
    `isSpectrumOf_union_translate_of_isExpOrthogonalSet`,
    `isSpectrumOf_prodMeasure_union_translate`
  * §2.1, Lemma 2.2 (`\label{zero}`, lines 469–471):
    `inner_expFuncLp_prodMeasure_eq_zero_iff`, `fourierMeasure_prodMeasure_sub_eq_zero_iff`
  * §2.1, Proposition 2.3 (`\label{mapspectrum}`, lines 475–522):
    `phiMap`, `isSpectrumOf_image_phiMap`
  * §2.1, Lemma 2.4 (`\label{spectrum}`, lines 529–553):
    `spectrumFiber`, `isSpectrumOf_fiber_and_factor_of_subset_prodSet`
  * §2.2 (lines 559–709): proofs of Theorem 1.2(1) and Theorem 1.2(2)
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Symmetric translation of spectrum pieces (Lemma 2.1) -/

section SymmetricTranslation

private lemma spectralSum_union_disjoint {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ρ] {A B : Set (EuclideanSpace ℝ (Fin d))} (hdisj : Disjoint A B)
    (horth : IsExpOrthogonalSet ρ (A ∪ B)) (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.spectralSum ρ (A ∪ B) ξ =
      MeasureTheory.spectralSum ρ A ξ + MeasureTheory.spectralSum ρ B ξ := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun l ↦ ‖MeasureTheory.fourierMeasure ρ (ξ + l)‖ ^ 2
  have hA : Summable (f ∘ (↑) : A → ℝ) :=
    ((isExpOrthogonalSet_iff_spectralSum_le ρ A).mp (horth.subset Set.subset_union_left) ξ).1
  have hB : Summable (f ∘ (↑) : B → ℝ) :=
    ((isExpOrthogonalSet_iff_spectralSum_le ρ B).mp (horth.subset Set.subset_union_right) ξ).1
  simpa only [MeasureTheory.spectralSum_def, f, Function.comp_def] using
    hA.tsum_union_of_disjoint (f := f) hdisj hB

/-- **Symmetric translation of spectrum pieces.** Suppose $\Lambda_1$ and $\Lambda_2$ are subsets of
$\mathbb{R}^d$ such that $\Lambda_2$, $\Lambda_2 + \gamma$, and $\Lambda_2 - \gamma$ are disjoint
from $\Lambda_1$. If $\Lambda = \Lambda_1 \cup \Lambda_2$ is a spectrum of $\rho$ and both
$\Lambda_\gamma^+ = \Lambda_1 \cup (\Lambda_2 + \gamma)$ and
$\Lambda_\gamma^- = \Lambda_1 \cup (\Lambda_2 - \gamma)$ index orthogonal exponential sets in
$L^2(\rho)$, then both $\Lambda_\gamma^+$ and $\Lambda_\gamma^-$ are spectra of $\rho$. -/
theorem isSpectrumOf_union_translate_of_isExpOrthogonalSet {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin d))} {γ : EuclideanSpace ℝ (Fin d)}
    (hdisj : Disjoint Λ₁ Λ₂)
    (hdisj_pos : Disjoint Λ₁ ((· + γ) '' Λ₂))
    (hdisj_neg : Disjoint Λ₁ ((· - γ) '' Λ₂))
    (hΛ : IsSpectrumOf ρ (Λ₁ ∪ Λ₂))
    (hpos : IsExpOrthogonalSet ρ (Λ₁ ∪ ((· + γ) '' Λ₂)))
    (hneg : IsExpOrthogonalSet ρ (Λ₁ ∪ ((· - γ) '' Λ₂))) :
    IsSpectrumOf ρ (Λ₁ ∪ ((· + γ) '' Λ₂)) ∧
      IsSpectrumOf ρ (Λ₁ ∪ ((· - γ) '' Λ₂)) := by
  have := hΛ.isFiniteMeasure
  have : NeZero ρ := ⟨hΛ.ne_zero⟩
  have hQ_eq := (isSpectrumOf_iff_spectralSum_eq ρ (Λ₁ ∪ Λ₂)).mp hΛ
  have hQ_pos : ∀ ξ,
      MeasureTheory.spectralSum ρ (Λ₁ ∪ ((· + γ) '' Λ₂)) ξ ≤ (ρ.real Set.univ) ^ 2 :=
    fun ξ ↦ ((isExpOrthogonalSet_iff_spectralSum_le ρ _).mp hpos ξ).2
  have hQ_neg : ∀ ξ,
      MeasureTheory.spectralSum ρ (Λ₁ ∪ ((· - γ) '' Λ₂)) ξ ≤ (ρ.real Set.univ) ^ 2 :=
    fun ξ ↦ ((isExpOrthogonalSet_iff_spectralSum_le ρ _).mp hneg ξ).2
  have hsub_img : (· - γ) '' Λ₂ = (· + -γ) '' Λ₂ := by ext x; simp [sub_eq_add_neg]
  have hle_pos : ∀ ξ,
      MeasureTheory.spectralSum ρ Λ₂ (ξ + γ) ≤ MeasureTheory.spectralSum ρ Λ₂ ξ := fun ξ ↦ by
    have h1 := spectralSum_union_disjoint ρ hdisj hΛ.isExpOrthogonalSet ξ
    have h2 := spectralSum_union_disjoint ρ hdisj_pos hpos ξ
    rw [MeasureTheory.spectralSum_image_add_right] at h2
    have hle := hQ_pos ξ
    rw [hQ_eq ξ] at h1
    linarith
  have hle_neg : ∀ ξ,
      MeasureTheory.spectralSum ρ Λ₂ (ξ - γ) ≤ MeasureTheory.spectralSum ρ Λ₂ ξ := fun ξ ↦ by
    have h1 := spectralSum_union_disjoint ρ hdisj hΛ.isExpOrthogonalSet ξ
    have h3 := spectralSum_union_disjoint ρ hdisj_neg hneg ξ
    rw [hsub_img, MeasureTheory.spectralSum_image_add_right, ← sub_eq_add_neg] at h3
    have hle := hQ_neg ξ
    rw [hsub_img] at hle
    rw [hQ_eq ξ] at h1
    linarith
  have heq_pos : ∀ ξ,
      MeasureTheory.spectralSum ρ Λ₂ (ξ + γ) = MeasureTheory.spectralSum ρ Λ₂ ξ := fun ξ ↦
    le_antisymm (hle_pos ξ) (by simpa [add_sub_cancel_right] using hle_neg (ξ + γ))
  have heq_neg : ∀ ξ,
      MeasureTheory.spectralSum ρ Λ₂ (ξ - γ) = MeasureTheory.spectralSum ρ Λ₂ ξ := fun ξ ↦
    le_antisymm (hle_neg ξ) (by simpa [sub_add_cancel] using hle_pos (ξ - γ))
  refine ⟨(isSpectrumOf_iff_spectralSum_eq ρ _).mpr fun ξ ↦ ?_,
    (isSpectrumOf_iff_spectralSum_eq ρ _).mpr fun ξ ↦ ?_⟩
  · rw [spectralSum_union_disjoint ρ hdisj_pos hpos ξ, MeasureTheory.spectralSum_image_add_right,
      heq_pos ξ, ← spectralSum_union_disjoint ρ hdisj hΛ.isExpOrthogonalSet ξ, hQ_eq ξ]
  · rw [spectralSum_union_disjoint ρ hdisj_neg hneg ξ, hsub_img,
      MeasureTheory.spectralSum_image_add_right, ← sub_eq_add_neg, heq_neg ξ,
      ← spectralSum_union_disjoint ρ hdisj hΛ.isExpOrthogonalSet ξ, hQ_eq ξ]

/-- Product-measure specialization of `isSpectrumOf_union_translate_of_isExpOrthogonalSet` matching
the setup $\rho = \mu \times \nu$ in $\mathbb{R}^{n+m}$. -/
theorem isSpectrumOf_prodMeasure_union_translate {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℝ (Fin (n + m)))} {γ : EuclideanSpace ℝ (Fin (n + m))}
    (hdisj : Disjoint Λ₁ Λ₂)
    (hdisj_pos : Disjoint Λ₁ ((· + γ) '' Λ₂))
    (hdisj_neg : Disjoint Λ₁ ((· - γ) '' Λ₂))
    (hΛ : IsSpectrumOf (prodMeasure μ ν) (Λ₁ ∪ Λ₂))
    (hpos : IsExpOrthogonalSet (prodMeasure μ ν) (Λ₁ ∪ ((· + γ) '' Λ₂)))
    (hneg : IsExpOrthogonalSet (prodMeasure μ ν) (Λ₁ ∪ ((· - γ) '' Λ₂))) :
    IsSpectrumOf (prodMeasure μ ν) (Λ₁ ∪ ((· + γ) '' Λ₂)) ∧
      IsSpectrumOf (prodMeasure μ ν) (Λ₁ ∪ ((· - γ) '' Λ₂)) :=
  isSpectrumOf_union_translate_of_isExpOrthogonalSet hdisj hdisj_pos hdisj_neg hΛ hpos hneg

end SymmetricTranslation

/-! ### 2. Product orthogonality and piecewise local translations (Lemma 2.2 & Proposition 2.3) -/

section PiecewiseTranslation

variable {n m : ℕ}

private lemma isFiniteMeasure_factors_of_prodMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin m))}
    (hfin : IsFiniteMeasure (prodMeasure μ ν)) (hne : prodMeasure μ ν ≠ 0) :
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧ IsFiniteMeasure ν ∧ ν ≠ 0 := by
  have hμ0 : μ ≠ 0 := fun h0 ↦
    hne (by rw [prodMeasure_def, h0, Measure.zero_prod, Measure.map_zero])
  have hν0 : ν ≠ 0 := fun h0 ↦
    hne (by rw [prodMeasure_def, h0, Measure.prod_zero, Measure.map_zero])
  have hsν : SFinite ν := by
    by_contra hns
    exact hne (by rw [prodMeasure_def, Measure.prod_eq_zero_of_not_sfinite hns, Measure.map_zero])
  have huniv := prodMeasure_apply_univ μ ν
  have hlt := hfin.measure_univ_lt_top
  rw [huniv] at hlt
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul (Measure.measure_univ_pos.mpr hν0).ne'] at hlt
    exact lt_irrefl ⊤ hlt⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (Measure.measure_univ_pos.mpr hμ0).ne'] at hlt
    exact lt_irrefl ⊤ hlt⟩
  exact ⟨hμ_fin, hμ0, hν_fin, hν0⟩

/-- **Orthogonality of exponentials for a product measure.** For finite Borel measures $\mu$ on
$\mathbb{R}^n$ and $\nu$ on $\mathbb{R}^m$ and distinct points $\lambda, \lambda' \in
\mathbb{R}^{n+m}$, $e_\lambda$ and $e_{\lambda'}$ are orthogonal in $L^2(\mu \times \nu)$ if and
only if $\lambda_1 - \lambda'_1 \in \mathcal{Z}(\widehat{\mu})$ or
$\lambda_2 - \lambda'_2 \in \mathcal{Z}(\widehat{\nu})$. -/
theorem inner_expFuncLp_prodMeasure_eq_zero_iff (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l l' : EuclideanSpace ℝ (Fin (n + m))} (_hne : l ≠ l') :
    ⟪expFuncLp (prodMeasure μ ν) l, expFuncLp (prodMeasure μ ν) l'⟫_ℂ = 0 ↔
      fstVec l - fstVec l' ∈ fourierZeroSet μ ∨ sndVec l - sndVec l' ∈ fourierZeroSet ν := by
  rw [inner_expFuncLp, fourierMeasure_prodMeasure, fstVec_sub, sndVec_sub, mul_eq_zero,
    mem_fourierZeroSet_iff, mem_fourierZeroSet_iff]

/-- Fourier-transform version of product orthogonality for $\sigma$-finite measures $\mu, \nu$. -/
theorem fourierMeasure_prodMeasure_sub_eq_zero_iff (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [SFinite μ] [SFinite ν]
    (l l' : EuclideanSpace ℝ (Fin (n + m))) :
    MeasureTheory.fourierMeasure (prodMeasure μ ν) (l - l') = 0 ↔
      fstVec l - fstVec l' ∈ fourierZeroSet μ ∨ sndVec l - sndVec l' ∈ fourierZeroSet ν := by
  rw [fourierMeasure_prodMeasure, fstVec_sub, sndVec_sub, mul_eq_zero, mem_fourierZeroSet_iff,
    mem_fourierZeroSet_iff]

/-- Piecewise first-factor translation $\phi_t : \mathbb{R}^{n+m} \to \mathbb{R}^{n+m}$ relative to
an additive subgroup $\Gamma \le \mathbb{R}^n$:
$\phi_t(\lambda) = \lambda$ if $\pi_1(\lambda) \in \Gamma$, and $\lambda + (t, 0)$ if
$\pi_1(\lambda) \notin \Gamma$. -/
@[expose] def phiMap (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin (n + m))) :
    EuclideanSpace ℝ (Fin (n + m)) :=
  have := Classical.propDecidable (fstVec l ∈ Γ)
  if fstVec l ∈ Γ then l else l + tauVec t

lemma phiMap_def (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin (n + m))) :
    phiMap Γ t l =
      (let _ := Classical.propDecidable (fstVec l ∈ Γ)
       if fstVec l ∈ Γ then l else l + tauVec t) := rfl

lemma phiMap_of_mem {Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {t : EuclideanSpace ℝ (Fin n)} {l : EuclideanSpace ℝ (Fin (n + m))} (hl : fstVec l ∈ Γ) :
    phiMap Γ t l = l := by
  classical
  dsimp only [phiMap]
  exact ite_eq_left_iff.mpr fun h ↦ (h hl).elim

lemma phiMap_of_notMem {Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {t : EuclideanSpace ℝ (Fin n)} {l : EuclideanSpace ℝ (Fin (n + m))} (hl : fstVec l ∉ Γ) :
    phiMap Γ t l = l + tauVec t := by
  classical
  dsimp only [phiMap]
  exact ite_eq_right_iff.mpr fun h ↦ (hl h).elim

@[simp] lemma sndVec_phiMap (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) (l : EuclideanSpace ℝ (Fin (n + m))) :
    sndVec (phiMap Γ t l) = sndVec l := by
  by_cases h : fstVec l ∈ Γ
  · rw [phiMap_of_mem h]
  · rw [phiMap_of_notMem h, sndVec_add, sndVec_tauVec, add_zero]

@[simp] lemma phiMap_zero (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (l : EuclideanSpace ℝ (Fin (n + m))) :
    phiMap Γ 0 l = l := by
  by_cases h : fstVec l ∈ Γ
  · rw [phiMap_of_mem h]
  · rw [phiMap_of_notMem h, tauVec_zero, add_zero]

/-- **Invariance of spectra under piecewise first-factor translation $\phi_t$.** Let
$\rho = \mu \times \nu$ for Borel measures $\mu$ on $\mathbb{R}^n$ and $\nu$ on $\mathbb{R}^m$, and
let $\Gamma$ be an additive subgroup of $\mathbb{R}^n$ containing $\mathcal{Z}(\widehat{\mu}) \cup
\{0\}$. If $\Lambda$ is a spectrum of $\rho$, then $\phi_t(\Lambda)$ is also a spectrum of $\rho$
for every $t \in \mathbb{R}^n$. -/
theorem isSpectrumOf_image_phiMap {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (hZ : fourierZeroSet μ ∪ {0} ⊆ (Γ : Set (EuclideanSpace ℝ (Fin n))))
    {Λ : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hΛ : IsSpectrumOf (prodMeasure μ ν) Λ)
    (t : EuclideanSpace ℝ (Fin n)) :
    IsSpectrumOf (prodMeasure μ ν) (phiMap Γ t '' Λ) := by
  have hZ_sub : fourierZeroSet μ ⊆ (Γ : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.subset_union_left.trans hZ
  obtain ⟨hfin_μ, _, hfin_ν, hne_ν⟩ :=
    isFiniteMeasure_factors_of_prodMeasure hΛ.isFiniteMeasure hΛ.ne_zero
  have : NeZero ν := ⟨hne_ν⟩
  let Λ₁ : Set (EuclideanSpace ℝ (Fin (n + m))) := {l ∈ Λ | fstVec l ∈ Γ}
  let Λ₂ : Set (EuclideanSpace ℝ (Fin (n + m))) := {l ∈ Λ | fstVec l ∉ Γ}
  have hunion : Λ₁ ∪ Λ₂ = Λ := by
    ext l; simp only [Λ₁, Λ₂, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hl ↦ (em (fstVec l ∈ Γ)).imp (⟨hl, ·⟩) (⟨hl, ·⟩)⟩
  have hdisj : Disjoint Λ₁ Λ₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hphi_eq : ∀ s : EuclideanSpace ℝ (Fin n),
      phiMap Γ s '' Λ = Λ₁ ∪ ((· + tauVec s) '' Λ₂) := fun s ↦ by
    ext z
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, Λ₁, Λ₂]
    constructor
    · rintro ⟨l, hl, rfl⟩
      by_cases hγ : fstVec l ∈ Γ
      · rw [phiMap_of_mem hγ]; exact Or.inl ⟨hl, hγ⟩
      · rw [phiMap_of_notMem hγ]; exact Or.inr ⟨l, ⟨hl, hγ⟩, rfl⟩
    · rintro (⟨hz, hγ⟩ | ⟨l, ⟨hl, hγ⟩, rfl⟩)
      · exact ⟨z, hz, phiMap_of_mem hγ⟩
      · exact ⟨l, hl, phiMap_of_notMem hγ⟩
  have hdisj_shift : ∀ s : EuclideanSpace ℝ (Fin n),
      Disjoint Λ₁ ((· + tauVec s) '' Λ₂) := fun s ↦ by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨hzΛ, hzΓ⟩ ⟨l, ⟨hlΛ, hlΓ⟩, hzl⟩
    have hne_zl : z ≠ l := fun heq ↦ hlΓ (heq ▸ hzΓ)
    have horth := (fourierMeasure_prodMeasure_sub_eq_zero_iff μ ν z l).mp
      (hΛ.isExpOrthogonalSet z hzΛ l hlΛ hne_zl)
    have hsnd_eq : sndVec z = sndVec l := by
      rw [← hzl, sndVec_add, sndVec_tauVec, add_zero]
    have hsnd_not : sndVec z - sndVec l ∉ fourierZeroSet ν := by
      rw [hsnd_eq, sub_self]; exact zero_notMem_fourierZeroSet ν
    have hfst_Z : fstVec z - fstVec l ∈ fourierZeroSet μ := horth.resolve_right hsnd_not
    exact hlΓ (by simpa only [sub_sub_cancel] using Γ.sub_mem hzΓ (hZ_sub hfst_Z))
  have horth_phi : ∀ s : EuclideanSpace ℝ (Fin n),
      IsExpOrthogonalSet (prodMeasure μ ν) (phiMap Γ s '' Λ) := fun s ↦ by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩ hne_img
    have hne : l ≠ l' := fun heq ↦ hne_img (congrArg (phiMap Γ s) heq)
    have horth_ll' := (fourierMeasure_prodMeasure_sub_eq_zero_iff μ ν l l').mp
      (hΛ.isExpOrthogonalSet l hl l' hl' hne)
    by_cases h1 : fstVec l ∈ Γ <;> by_cases h2 : fstVec l' ∈ Γ
    · rw [phiMap_of_mem h1, phiMap_of_mem h2]
      exact hΛ.isExpOrthogonalSet l hl l' hl' hne
    · rw [fourierMeasure_prodMeasure_sub_eq_zero_iff, sndVec_phiMap, sndVec_phiMap]
      have hnotΓ : fstVec l - fstVec l' ∉ Γ := fun hsub ↦
        h2 (by simpa only [sub_sub_cancel] using Γ.sub_mem h1 hsub)
      exact Or.inr (horth_ll'.resolve_left fun hz ↦ hnotΓ (hZ_sub hz))
    · rw [fourierMeasure_prodMeasure_sub_eq_zero_iff, sndVec_phiMap, sndVec_phiMap]
      have hnotΓ : fstVec l - fstVec l' ∉ Γ := fun hsub ↦
        h1 (by simpa only [sub_add_cancel] using Γ.add_mem hsub h2)
      exact Or.inr (horth_ll'.resolve_left fun hz ↦ hnotΓ (hZ_sub hz))
    · rw [phiMap_of_notMem h1, phiMap_of_notMem h2, add_sub_add_right_eq_sub]
      exact hΛ.isExpOrthogonalSet l hl l' hl' hne
  have hsub_tau : ((· - tauVec t) '' Λ₂) = ((· + tauVec (-t)) '' Λ₂) := by
    ext z; simp [tauVec_neg, sub_eq_add_neg]
  have hΛ_union : IsSpectrumOf (prodMeasure μ ν) (Λ₁ ∪ Λ₂) := by rwa [hunion]
  have hpos : IsExpOrthogonalSet (prodMeasure μ ν) (Λ₁ ∪ ((· + tauVec t) '' Λ₂)) := by
    rw [← hphi_eq t]; exact horth_phi t
  have hneg : IsExpOrthogonalSet (prodMeasure μ ν) (Λ₁ ∪ ((· - tauVec t) '' Λ₂)) := by
    rw [hsub_tau, ← hphi_eq (-t)]; exact horth_phi (-t)
  have hdisj_neg : Disjoint Λ₁ ((· - tauVec t) '' Λ₂) := by
    rw [hsub_tau]; exact hdisj_shift (-t)
  rw [hphi_eq t]
  exact (isSpectrumOf_prodMeasure_union_translate hdisj (hdisj_shift t) hdisj_neg hΛ_union
    hpos hneg).1

end PiecewiseTranslation

/-! ### 3. Fiber spectrum criterion (Lemma 2.4) -/

section FiberSpectrum

variable {n m : ℕ}

/-- Second-factor fiber $\Lambda_\gamma = \{\lambda \in \mathbb{R}^m : (\gamma, \lambda) \in
\Lambda\}$ over $\gamma \in \mathbb{R}^n$. -/
@[expose] def spectrumFiber (Λ : Set (EuclideanSpace ℝ (Fin (n + m))))
    (γ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {l | pairVec γ l ∈ Λ}

lemma spectrumFiber_def (Λ : Set (EuclideanSpace ℝ (Fin (n + m))))
    (γ : EuclideanSpace ℝ (Fin n)) :
    spectrumFiber Λ γ = {l | pairVec γ l ∈ Λ} := rfl

@[simp, grind =] lemma mem_spectrumFiber_iff {Λ : Set (EuclideanSpace ℝ (Fin (n + m)))}
    {γ : EuclideanSpace ℝ (Fin n)} {l : EuclideanSpace ℝ (Fin m)} :
    l ∈ spectrumFiber Λ γ ↔ pairVec γ l ∈ Λ := Iff.rfl

/-- **Fiber spectrum criterion.** Let $\rho = \mu \times \nu$ on $\mathbb{R}^{n+m}$, and suppose
$\Upsilon \subseteq \mathbb{R}^n$ is an orthogonal exponential set for $\mu$. If $\rho$ admits a
spectrum $\Lambda \subseteq \Upsilon \times \mathbb{R}^m$, then $\Upsilon$ is a spectrum of $\mu$
and every fiber $\Lambda_\gamma = \{\lambda \in \mathbb{R}^m : (\gamma, \lambda) \in \Lambda\}$ for
$\gamma \in \Upsilon$ is a spectrum of $\nu$. -/
theorem isSpectrumOf_fiber_and_factor_of_subset_prodSet
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin m))}
    {Υ : Set (EuclideanSpace ℝ (Fin n))} {Λ : Set (EuclideanSpace ℝ (Fin (n + m)))}
    (hΥ : IsExpOrthogonalSet μ Υ) (hΛ : IsSpectrumOf (prodMeasure μ ν) Λ)
    (hsub : Λ ⊆ prodSet Υ Set.univ) :
    IsSpectrumOf μ Υ ∧ ∀ γ ∈ Υ, IsSpectrumOf ν (spectrumFiber Λ γ) := by
  obtain ⟨hfin_μ, hne_μ, hfin_ν, hne_ν⟩ :=
    isFiniteMeasure_factors_of_prodMeasure hΛ.isFiniteMeasure hΛ.ne_zero
  have : NeZero μ := ⟨hne_μ⟩
  have : NeZero ν := ⟨hne_ν⟩
  have : NeZero (prodMeasure μ ν) := ⟨hΛ.ne_zero⟩
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hne_μ).ne' (measure_ne_top μ Set.univ)
  have hν_pos : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hne_ν).ne' (measure_ne_top ν Set.univ)
  have horth_fiber : ∀ γ ∈ Υ, IsExpOrthogonalSet ν (spectrumFiber Λ γ) := by
    intro γ _ l₁ hl₁ l₂ hl₂ hne
    have hne_pair : pairVec γ l₁ ≠ pairVec γ l₂ := fun heq ↦ hne (pairVec_eq_iff.mp heq).2
    have h0 := (fourierMeasure_prodMeasure_sub_eq_zero_iff μ ν (pairVec γ l₁) (pairVec γ l₂)).mp
      (hΛ.isExpOrthogonalSet _ hl₁ _ hl₂ hne_pair)
    simp only [fstVec_pairVec, sndVec_pairVec, sub_self] at h0
    exact h0.resolve_left (zero_notMem_fourierZeroSet μ)
  let e : (Σ γ : Υ, spectrumFiber Λ γ.1) ≃ Λ :=
    { toFun := fun p ↦ ⟨pairVec p.1.1 p.2.1, p.2.2⟩
      invFun := fun z ↦ ⟨⟨fstVec z.1, (hsub z.2).1⟩,
        ⟨sndVec z.1, by simp [spectrumFiber_def, z.2]⟩⟩
      left_inv := fun p ↦ by rcases p with ⟨⟨γ, hγ⟩, ⟨l, hl⟩⟩; ext <;> simp
      right_inv := fun z ↦ by ext1; simp }
  have hsigma_eq : ∀ (ξ₁ : EuclideanSpace ℝ (Fin n)) (ξ₂ : EuclideanSpace ℝ (Fin m)),
      (∑' γ : Υ, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ (ξ₁ + γ.1)‖ ^ 2) *
          ENNReal.ofReal (MeasureTheory.spectralSum ν (spectrumFiber Λ γ.1) ξ₂)) =
        ENNReal.ofReal ((μ.real Set.univ) ^ 2 * (ν.real Set.univ) ^ 2) := fun ξ₁ ξ₂ ↦ by
    have hQ := (isSpectrumOf_iff_spectralSum_eq (prodMeasure μ ν) Λ).mp hΛ (pairVec ξ₁ ξ₂)
    have hsum_Λ := ((isExpOrthogonalSet_iff_spectralSum_le (prodMeasure μ ν) Λ).mp
      hΛ.isExpOrthogonalSet (pairVec ξ₁ ξ₂)).1
    rw [prodMeasure_real_univ, mul_pow] at hQ
    rw [← hQ, MeasureTheory.spectralSum_def,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_Λ, ← e.tsum_eq,
      tsum_sigma (fun (γ : Υ) (l : spectrumFiber Λ γ.1) ↦
        ENNReal.ofReal (‖MeasureTheory.fourierMeasure (prodMeasure μ ν)
          (pairVec ξ₁ ξ₂ + ↑(e ⟨γ, l⟩))‖ ^ 2))]
    refine tsum_congr fun γ ↦ ?_
    have hsum_ν := ((isExpOrthogonalSet_iff_spectralSum_le ν _).mp
      (horth_fiber γ.1 γ.2) ξ₂).1
    rw [MeasureTheory.spectralSum_def,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_ν, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    change ‖MeasureTheory.fourierMeasure μ (ξ₁ + γ.1)‖ ^ 2 *
        ‖MeasureTheory.fourierMeasure ν (ξ₂ + l.1)‖ ^ 2 =
      ‖MeasureTheory.fourierMeasure (prodMeasure μ ν) (pairVec ξ₁ ξ₂ + pairVec γ.1 l.1)‖ ^ 2
    rw [← pairVec_add, fourierMeasure_prodMeasure, fstVec_pairVec, sndVec_pairVec, norm_mul,
      mul_pow]
  have hle_fiber : ∀ (γ : Υ) (ξ₂ : EuclideanSpace ℝ (Fin m)),
      MeasureTheory.spectralSum ν (spectrumFiber Λ γ.1) ξ₂ ≤ (ν.real Set.univ) ^ 2 :=
    fun γ ξ₂ ↦ ((isExpOrthogonalSet_iff_spectralSum_le ν _).mp (horth_fiber γ.1 γ.2) ξ₂).2
  have hsum_Υ : ∀ ξ₁ : EuclideanSpace ℝ (Fin n),
      Summable (fun γ : Υ ↦ ‖MeasureTheory.fourierMeasure μ (ξ₁ + γ.1)‖ ^ 2) ∧
        MeasureTheory.spectralSum μ Υ ξ₁ ≤ (μ.real Set.univ) ^ 2 :=
    (isExpOrthogonalSet_iff_spectralSum_le μ Υ).mp hΥ
  have hΥ_spec : IsSpectrumOf μ Υ := by
    rw [isSpectrumOf_iff_spectralSum_eq]
    intro ξ₁
    apply le_antisymm (hsum_Υ ξ₁).2
    have henn := hsigma_eq ξ₁ 0
    have hle_enn : (∑' γ : Υ, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ (ξ₁ + γ.1)‖ ^ 2) *
        ENNReal.ofReal (MeasureTheory.spectralSum ν (spectrumFiber Λ γ.1) 0)) ≤
      ENNReal.ofReal (MeasureTheory.spectralSum μ Υ ξ₁ * (ν.real Set.univ) ^ 2) := by
      calc _ ≤ ∑' γ : Υ, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ (ξ₁ + γ.1)‖ ^ 2) *
            ENNReal.ofReal ((ν.real Set.univ) ^ 2) :=
          tsum_le_tsum fun γ ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (hle_fiber γ 0)) _
        _ = (∑' γ : Υ, ENNReal.ofReal (‖MeasureTheory.fourierMeasure μ (ξ₁ + γ.1)‖ ^ 2)) *
            ENNReal.ofReal ((ν.real Set.univ) ^ 2) := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (MeasureTheory.spectralSum μ Υ ξ₁ * (ν.real Set.univ) ^ 2) := by
          rw [MeasureTheory.spectralSum_def,
            ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hsum_Υ ξ₁).1]
    rw [henn] at hle_enn
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (MeasureTheory.spectralSum_nonneg μ Υ ξ₁) (sq_nonneg _))).mp hle_enn
    exact le_of_mul_le_mul_right hreal_le (sq_pos_of_pos hν_pos)
  refine ⟨hΥ_spec, fun γ hγ ↦ ?_⟩
  rw [isSpectrumOf_iff_spectralSum_eq]
  intro ξ₂
  let γ₀ : Υ := ⟨γ, hγ⟩
  apply le_antisymm (hle_fiber γ₀ ξ₂)
  by_contra hlt
  push Not at hlt
  have hsum_lhs : Summable fun u : Υ ↦
      ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 *
        MeasureTheory.spectralSum ν (spectrumFiber Λ u.1) ξ₂ :=
    .of_nonneg_of_le
      (fun u ↦ mul_nonneg (sq_nonneg _) (MeasureTheory.spectralSum_nonneg _ _ _))
      (fun u ↦ mul_le_mul_of_nonneg_left (hle_fiber u ξ₂) (sq_nonneg _))
      ((hsum_Υ (-γ)).1.mul_right ((ν.real Set.univ) ^ 2))
  have hreal_sum : ∑' u : Υ, ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 *
      MeasureTheory.spectralSum ν (spectrumFiber Λ u.1) ξ₂ =
        (μ.real Set.univ) ^ 2 * (ν.real Set.univ) ^ 2 := by
    have heq_ofReal : ENNReal.ofReal (∑' u : Υ, ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 *
        MeasureTheory.spectralSum ν (spectrumFiber Λ u.1) ξ₂) =
        ENNReal.ofReal ((μ.real Set.univ) ^ 2 * (ν.real Set.univ) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun u ↦ mul_nonneg (sq_nonneg _) (MeasureTheory.spectralSum_nonneg _ _ _)) hsum_lhs]
      simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
      have hsig := hsigma_eq (-γ) ξ₂
      rw [ENNReal.ofReal_mul (sq_nonneg _)] at hsig
      exact hsig
    have htr := congrArg ENNReal.toReal heq_ofReal
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun u ↦
        mul_nonneg (sq_nonneg _) (MeasureTheory.spectralSum_nonneg _ _ _)),
      ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at htr
  have hsum_rhs : Summable fun u : Υ ↦
      ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 * (ν.real Set.univ) ^ 2 :=
    (hsum_Υ (-γ)).1.mul_right ((ν.real Set.univ) ^ 2)
  have hstrict : ∑' u : Υ, ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 *
      MeasureTheory.spectralSum ν (spectrumFiber Λ u.1) ξ₂ <
    ∑' u : Υ, ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 * (ν.real Set.univ) ^ 2 := by
    refine hsum_lhs.tsum_lt_tsum (i := γ₀)
      (fun u ↦ mul_le_mul_of_nonneg_left (hle_fiber u ξ₂) (sq_nonneg _)) ?_ hsum_rhs
    have h0 : ‖MeasureTheory.fourierMeasure μ (-γ + γ₀.1)‖ ^ 2 = (μ.real Set.univ) ^ 2 := by
      change ‖MeasureTheory.fourierMeasure μ (-γ + γ)‖ ^ 2 = _
      rw [neg_add_cancel, MeasureTheory.fourierMeasure_zero, Complex.norm_of_nonneg hμ_pos.le]
    rw [h0]
    exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hμ_pos)
  have hrhs_val : (∑' u : Υ, ‖MeasureTheory.fourierMeasure μ (-γ + u.1)‖ ^ 2 *
      (ν.real Set.univ) ^ 2) = (μ.real Set.univ) ^ 2 * (ν.real Set.univ) ^ 2 := by
    rw [tsum_mul_right, ← MeasureTheory.spectralSum_def,
      (isSpectrumOf_iff_spectralSum_eq μ Υ).mp hΥ_spec (-γ)]
  linarith

end FiberSpectrum

/-! ### 4. Main subgroup theorem and corollaries (Theorem 1.2, Corollaries 1.3 & 1.4) -/

section MainSubgroupTheorem

private lemma exists_compressed_coset_pieces {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hZ : fourierZeroSet μ ∪ {0} ⊆ (Γ : Set (EuclideanSpace ℝ (Fin n))))
    (hρ : IsFiniteSpectralMeasure (prodMeasure μ ν)) :
    ∃ (ι : Type) (c₀ : ι)
      (Piece Shifted : ι → Set (EuclideanSpace ℝ (Fin (n + m)))),
      IsSpectrumOf (prodMeasure μ ν) (⋃ c, Piece c) ∧
      (∀ c, Shifted c ⊆ prodSet (Γ : Set (EuclideanSpace ℝ (Fin n))) Set.univ) ∧
      Pairwise (Disjoint on Piece) ∧
      Pairwise (Disjoint on Shifted) ∧
      (∀ T : Finset ι,
        IsSpectrumOf (prodMeasure μ ν)
          ((⋃ c ∈ insert c₀ (T : Set ι), Shifted c) ∪
            (⋃ c ∉ insert c₀ (T : Set ι), Piece c)) ∧
        Disjoint (⋃ c ∈ insert c₀ (T : Set ι), Shifted c)
          (⋃ c ∉ insert c₀ (T : Set ι), Piece c)) := by
  classical
  let ρ := prodMeasure μ ν
  obtain ⟨Λ₀, hΛ₀⟩ := hρ
  obtain ⟨l₀, hl₀⟩ := hΛ₀.nonempty
  let Λ : Set (EuclideanSpace ℝ (Fin (n + m))) := (· - l₀) '' Λ₀
  have hΛ : IsSpectrumOf ρ Λ := hΛ₀.image_sub_const l₀
  have h0Λ : (0 : EuclideanSpace ℝ (Fin (n + m))) ∈ Λ := ⟨l₀, hl₀, sub_self l₀⟩
  have : NeZero ρ := ⟨hΛ.ne_zero⟩
  let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ⧸ Γ := QuotientAddGroup.mk
  let Qset : Set (EuclideanSpace ℝ (Fin n) ⧸ Γ) := (q ∘ fstVec) '' Λ
  have h0Q : (0 : EuclideanSpace ℝ (Fin n) ⧸ Γ) ∈ Qset := ⟨0, h0Λ, by simp [q]⟩
  let c₀ : Qset := ⟨0, h0Q⟩
  let rep : Qset → EuclideanSpace ℝ (Fin n) := fun c ↦
    if c = c₀ then 0 else fstVec (Classical.choose c.2)
  have hrep_zero : rep c₀ = 0 := by
    dsimp only [rep]
    exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hrep_q : ∀ c : Qset, q (rep c) = c.1 := fun c ↦ by
    dsimp only [rep]
    split_ifs with hc
    · rw [hc]; rfl
    · exact (Classical.choose_spec c.2).2
  have hq_sub_iff : ∀ u v : EuclideanSpace ℝ (Fin n), q u = q v ↔ u - v ∈ Γ := fun u v ↦ by
    dsimp only [q]
    rw [QuotientAddGroup.eq, ← sub_eq_neg_add, ← neg_sub, Γ.neg_mem_iff]
  let Piece : Qset → Set (EuclideanSpace ℝ (Fin (n + m))) :=
    fun c ↦ {l ∈ Λ | q (fstVec l) = c.1}
  let Shifted : Qset → Set (EuclideanSpace ℝ (Fin (n + m))) :=
    fun c ↦ (· - tauVec (rep c)) '' Piece c
  have hPiece_c₀ : Shifted c₀ = Piece c₀ := by
    simp [Shifted, hrep_zero]
  have hShifted_mem_Γ : ∀ (c : Qset) {z}, z ∈ Shifted c → fstVec z ∈ Γ := by
    rintro c _ ⟨l, hl, rfl⟩
    rw [fstVec_sub, fstVec_tauVec, ← hq_sub_iff, hl.2, hrep_q]
  have hPiece_notMem_Γ : ∀ {c : Qset}, c ≠ c₀ → ∀ {l}, l ∈ Piece c → fstVec l ∉ Γ := by
    intro c hc l hl hmem
    apply hc
    ext1
    rw [← hl.2]
    exact (hq_sub_iff (fstVec l) 0).mpr (by simpa using hmem)
  let A_fin : Finset Qset → Set (EuclideanSpace ℝ (Fin (n + m))) :=
    fun S ↦ ⋃ c ∈ S, Shifted c
  let B_fin : Finset Qset → Set (EuclideanSpace ℝ (Fin (n + m))) :=
    fun S ↦ ⋃ c ∉ S, Piece c
  have hspec_fin : ∀ T : Finset Qset,
      IsSpectrumOf ρ (A_fin (insert c₀ T) ∪ B_fin (insert c₀ T)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have heq : A_fin (insert c₀ ∅) ∪ B_fin (insert c₀ ∅) = Λ := by
        ext z
        simp only [A_fin, B_fin, Finset.mem_insert, Finset.notMem_empty, or_false,
          Set.iUnion_iUnion_eq_left, hPiece_c₀, Set.mem_union, Set.mem_iUnion, Piece,
          Set.mem_ofPred_eq]
        constructor
        · rintro (⟨hz, _⟩ | ⟨c, _, hz, _⟩) <;> exact hz
        · intro hz
          let cz : Qset := ⟨q (fstVec z), ⟨z, hz, rfl⟩⟩
          by_cases hcz : cz = c₀
          · exact Or.inl ⟨hz, congrArg Subtype.val hcz⟩
          · exact Or.inr ⟨cz, hcz, hz, rfl⟩
      rwa [heq]
    | @insert c T hcT ih =>
      by_cases hcc₀ : c = c₀
      · subst hcc₀; simpa using ih
      · let S := insert c₀ T
        have hcS : c ∉ S := by simp [S, hcc₀, hcT]
        have hc₀S : c₀ ∈ S := Finset.mem_insert_self c₀ T
        have hstep1 : IsSpectrumOf ρ (phiMap Γ (-rep c) '' (A_fin S ∪ B_fin S)) :=
          isSpectrumOf_image_phiMap hZ ih (-rep c)
        have hstep2 : IsSpectrumOf ρ
            (phiMap Γ (rep c) '' (phiMap Γ (-rep c) '' (A_fin S ∪ B_fin S))) :=
          isSpectrumOf_image_phiMap hZ hstep1 (rep c)
        have himg_eq :
            phiMap Γ (rep c) '' (phiMap Γ (-rep c) '' (A_fin S ∪ B_fin S)) =
              A_fin (insert c S) ∪ B_fin (insert c S) := by
          rw [← Set.image_comp]
          have hA_fix : ∀ d ∈ S, (phiMap Γ (rep c) ∘ phiMap Γ (-rep c)) '' Shifted d = Shifted d :=
            fun d hd ↦ by
              refine (Set.image_congr fun z hz ↦ ?_).trans (Set.image_id (Shifted d))
              have hzΓ := hShifted_mem_Γ d hz
              simp [Function.comp_apply, phiMap_of_mem hzΓ]
          have hB_c : (phiMap Γ (rep c) ∘ phiMap Γ (-rep c)) '' Piece c = Shifted c := by
            dsimp only [Shifted]
            refine Set.image_congr fun l hl ↦ ?_
            have hl_not : fstVec l ∉ Γ := hPiece_notMem_Γ hcc₀ hl
            have h1 : phiMap Γ (-rep c) l = l - tauVec (rep c) := by
              rw [phiMap_of_notMem hl_not, tauVec_neg, ← sub_eq_add_neg]
            have h2_mem : fstVec (l - tauVec (rep c)) ∈ Γ :=
              hShifted_mem_Γ c ⟨l, hl, rfl⟩
            simp only [Function.comp_apply, h1, phiMap_of_mem h2_mem]
          have hB_other : ∀ d, d ∉ insert c S →
              (phiMap Γ (rep c) ∘ phiMap Γ (-rep c)) '' Piece d = Piece d := fun d hd ↦ by
            have hdS : d ∉ S := fun h ↦ hd (Finset.mem_insert_of_mem h)
            have hdc : d ≠ c := fun h ↦ hd (h ▸ Finset.mem_insert_self c S)
            have hdc₀ : d ≠ c₀ := fun h ↦ hdS (h ▸ hc₀S)
            refine (Set.image_congr fun l hl ↦ ?_).trans (Set.image_id (Piece d))
            have hl_not : fstVec l ∉ Γ := hPiece_notMem_Γ hdc₀ hl
            have h1 : phiMap Γ (-rep c) l = l - tauVec (rep c) := by
              rw [phiMap_of_notMem hl_not, tauVec_neg, ← sub_eq_add_neg]
            have h2_not : fstVec (l - tauVec (rep c)) ∉ Γ := fun hmem ↦ by
              rw [fstVec_sub, fstVec_tauVec, ← hq_sub_iff, hl.2, hrep_q] at hmem
              exact hdc (Subtype.ext hmem)
            simp only [Function.comp_apply, h1, phiMap_of_notMem h2_not, sub_add_cancel]
            rfl
          ext z
          simp only [Set.image_union, A_fin, B_fin, Set.image_iUnion, Set.mem_union,
            Set.mem_iUnion]
          constructor
          · rintro (⟨d, hdS, hz⟩ | ⟨d, hdS, hz⟩)
            · rw [hA_fix d hdS] at hz
              exact Or.inl ⟨d, Finset.mem_insert_of_mem hdS, hz⟩
            · by_cases hdc : d = c
              · subst hdc; rw [hB_c] at hz
                exact Or.inl ⟨d, Finset.mem_insert_self d S, hz⟩
              · have hd_ins : d ∉ insert c S := by simp [hdc, hdS]
                rw [hB_other d hd_ins] at hz
                exact Or.inr ⟨d, hd_ins, hz⟩
          · rintro (⟨d, hd_ins, hz⟩ | ⟨d, hd_ins, hz⟩)
            · rcases Finset.mem_insert.mp hd_ins with rfl | hdS
              · refine Or.inr ⟨d, hcS, ?_⟩; rwa [hB_c]
              · refine Or.inl ⟨d, hdS, ?_⟩; rwa [hA_fix d hdS]
            · have hdS : d ∉ S := fun h ↦ hd_ins (Finset.mem_insert_of_mem h)
              refine Or.inr ⟨d, hdS, ?_⟩
              rwa [hB_other d hd_ins]
        have hins_comm : insert c S = insert c₀ (insert c T) := Finset.insert_comm c c₀ T
        rwa [himg_eq, hins_comm] at hstep2
  have hU_eq : (⋃ c : Qset, Piece c) = Λ := by
    ext l; simp only [Set.mem_iUnion, Piece, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hl, _⟩ ↦ hl, fun hl ↦ ⟨⟨q (fstVec l), ⟨l, hl, rfl⟩⟩, hl, rfl⟩⟩
  have hShifted_disj : Pairwise (Disjoint on Shifted) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, heq⟩
    have hl₁_ne_l₂ : l₁ ≠ l₂ := fun h ↦ by
      apply hne; ext1; rw [← hl₁.2, h, hl₂.2]
    have horth := (fourierMeasure_prodMeasure_sub_eq_zero_iff μ ν l₁ l₂).mp
      (hΛ.isExpOrthogonalSet l₁ hl₁.1 l₂ hl₂.1 hl₁_ne_l₂)
    have hsnd_eq : sndVec l₁ = sndVec l₂ := by
      have h := congrArg sndVec heq
      simp only [sndVec_sub, sndVec_tauVec, sub_zero] at h
      exact h.symm
    obtain ⟨_, _, _, hne_ν⟩ := isFiniteMeasure_factors_of_prodMeasure hΛ.isFiniteMeasure hΛ.ne_zero
    have : NeZero ν := ⟨hne_ν⟩
    have hsnd_not : sndVec l₁ - sndVec l₂ ∉ fourierZeroSet ν := by
      rw [hsnd_eq, sub_self]; exact zero_notMem_fourierZeroSet ν
    have hfst_Z : fstVec l₁ - fstVec l₂ ∈ fourierZeroSet μ := horth.resolve_right hsnd_not
    have hfst_Γ : fstVec l₁ - fstVec l₂ ∈ Γ := (Set.subset_union_left.trans hZ) hfst_Z
    apply hne; ext1
    rw [← hl₁.2, ← hl₂.2, hq_sub_iff]
    exact hfst_Γ
  have hAB_disj : ∀ S : Finset Qset, c₀ ∈ S → Disjoint (A_fin S) (B_fin S) := by
    intro S hc₀S
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨_, ⟨c, rfl⟩, ⟨_, ⟨hcS, rfl⟩, hzA⟩⟩ ⟨_, ⟨d, rfl⟩, ⟨_, ⟨hdS, rfl⟩, hzB⟩⟩
    have hzΓ : fstVec z ∈ Γ := hShifted_mem_Γ c hzA
    have hdc₀ : d ≠ c₀ := fun h ↦ hdS (h ▸ hc₀S)
    exact hPiece_notMem_Γ hdc₀ hzB hzΓ
  have hPiece_disj : Pairwise (Disjoint on Piece) := fun c₁ c₂ hne ↦
    Set.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne (Subtype.ext (hl₁.2.symm.trans hl₂.2))
  refine ⟨Qset, c₀, Piece, Shifted, hU_eq ▸ hΛ, ?_, hPiece_disj, hShifted_disj, fun T ↦ ?_⟩
  · rintro c z hz
    exact ⟨hShifted_mem_Γ c hz, Set.mem_univ _⟩
  · simpa only [← Finset.coe_insert, Finset.mem_coe] using
      And.intro (hspec_fin T) (hAB_disj _ (Finset.mem_insert_self c₀ T))

/-- **Subgroup compression of product spectra.** Let $\mu$ and $\nu$ be finite Borel measures on
$\mathbb{R}^n$ and $\mathbb{R}^m$, and let $\Gamma$ be an additive subgroup of $\mathbb{R}^n$ such
that $\mathcal{Z}(\widehat{\mu}) \cup \{0\} \subseteq \Gamma$. If $\rho = \mu \times \nu$ is a
finite spectral measure on $\mathbb{R}^{n+m}$, then $\rho$ admits a spectrum
$\Lambda' \subseteq \Gamma \times \mathbb{R}^m$. -/
theorem exists_spectrum_subset_prodSet_addSubgroup {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hZ : fourierZeroSet μ ∪ {0} ⊆ (Γ : Set (EuclideanSpace ℝ (Fin n))))
    (hρ : IsFiniteSpectralMeasure (prodMeasure μ ν)) :
    ∃ Λ' : Set (EuclideanSpace ℝ (Fin (n + m))),
      IsSpectrumOf (prodMeasure μ ν) Λ' ∧
        Λ' ⊆ prodSet (Γ : Set (EuclideanSpace ℝ (Fin n))) Set.univ := by
  classical
  obtain ⟨ι, c₀, Piece, Shifted, hΛ, hShifted_sub, hPiece_disj, _, hfin_pieces⟩ :=
    exists_compressed_coset_pieces Γ hZ hρ
  let ρ := prodMeasure μ ν
  let Λ : Set (EuclideanSpace ℝ (Fin (n + m))) := ⋃ c, Piece c
  let Λ' : Set (EuclideanSpace ℝ (Fin (n + m))) := ⋃ c, Shifted c
  have : NeZero ρ := ⟨hΛ.ne_zero⟩
  have hΛ'_sub : Λ' ⊆ prodSet (Γ : Set (EuclideanSpace ℝ (Fin n))) Set.univ :=
    Set.iUnion_subset hShifted_sub
  refine ⟨Λ', (isSpectrumOf_iff_spectralSum_eq ρ Λ').mpr fun ξ ↦ ?_, hΛ'_sub⟩
  have horth_Λ' : IsExpOrthogonalSet ρ Λ' := by
    rintro z₁ ⟨_, ⟨c₁, rfl⟩, hz₁⟩ z₂ ⟨_, ⟨c₂, rfl⟩, hz₂⟩ hne
    have hmem1 : z₁ ∈ (⋃ c ∈ insert c₀ (({c₁, c₂} : Finset ι) : Set ι), Shifted c) ∪
        (⋃ c ∉ insert c₀ (({c₁, c₂} : Finset ι) : Set ι), Piece c) :=
      Or.inl (Set.mem_biUnion (by simp) hz₁)
    have hmem2 : z₂ ∈ (⋃ c ∈ insert c₀ (({c₁, c₂} : Finset ι) : Set ι), Shifted c) ∪
        (⋃ c ∉ insert c₀ (({c₁, c₂} : Finset ι) : Set ι), Piece c) :=
      Or.inl (Set.mem_biUnion (by simp) hz₂)
    exact (hfin_pieces {c₁, c₂}).1.isExpOrthogonalSet z₁ hmem1 z₂ hmem2 hne
  have hΛ'_le := ((isExpOrthogonalSet_iff_spectralSum_le ρ Λ').mp horth_Λ' ξ).2
  apply le_antisymm hΛ'_le
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (ρ.real Set.univ) ^ 2 - MeasureTheory.spectralSum ρ Λ' ξ
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  have hsum_Λ := ((isExpOrthogonalSet_iff_spectralSum_le ρ Λ).mp hΛ.isExpOrthogonalSet ξ).1
  let w : ι → ℝ := fun c ↦ MeasureTheory.spectralSum ρ (Piece c) ξ
  have hw_nonneg : ∀ c, 0 ≤ w c := fun c ↦ MeasureTheory.spectralSum_nonneg ρ (Piece c) ξ
  have hw_summable : Summable w := by
    have henn_le :
        (∑' c : ι, ENNReal.ofReal (w c)) ≤ ENNReal.ofReal ((ρ.real Set.univ) ^ 2) := by
      have hpiece_eq : ∀ c : ι,
          ENNReal.ofReal (w c) =
            ∑' x : Piece c, ENNReal.ofReal (‖MeasureTheory.fourierMeasure ρ (ξ + x.1)‖ ^ 2) :=
        fun c ↦ by
          have hs := ((isExpOrthogonalSet_iff_spectralSum_le ρ (Piece c)).mp
            (hΛ.isExpOrthogonalSet.subset (Set.subset_iUnion Piece c)) ξ).1
          exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs
      simp_rw [hpiece_eq]
      rw [← tsum_iUnion (f := fun x ↦ ENNReal.ofReal (‖MeasureTheory.fourierMeasure ρ (ξ + x)‖ ^ 2))
        (by intro c₁ _ c₂ _ hne; exact hPiece_disj hne),
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_Λ,
        ← MeasureTheory.spectralSum_def, (isSpectrumOf_iff_spectralSum_eq ρ Λ).mp hΛ ξ]
    exact summable_of_sum_le hw_nonneg fun s ↦
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp <| by
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ ↦ hw_nonneg c]
        exact (sum_le_tsum s).trans henn_le
  have htend := tendsto_tsum_compl_atTop_zero w
  obtain ⟨T₀, hT₀⟩ := (tendsto_order.mp htend).2 ε hε_pos |>.exists
  let S : Finset ι := insert c₀ T₀
  let A_S := ⋃ c ∈ S, Shifted c
  let B_S := ⋃ c ∉ S, Piece c
  obtain ⟨hspecS, hdisjS⟩ := hfin_pieces T₀
  simp only [← Finset.coe_insert, Finset.mem_coe] at hspecS hdisjS
  have hQ_S := (isSpectrumOf_iff_spectralSum_eq ρ _).mp hspecS ξ
  rw [spectralSum_union_disjoint ρ hdisjS hspecS.isExpOrthogonalSet ξ] at hQ_S
  have hA_sub_Λ' : A_S ⊆ Λ' := by
    rintro z ⟨_, ⟨c, rfl⟩, ⟨_, ⟨_, rfl⟩, hz⟩⟩
    exact Set.mem_iUnion.mpr ⟨c, hz⟩
  have hA_le : MeasureTheory.spectralSum ρ A_S ξ ≤ MeasureTheory.spectralSum ρ Λ' ξ := by
    have hsΛ' := ((isExpOrthogonalSet_iff_spectralSum_le ρ Λ').mp horth_Λ' ξ).1
    have hsA := ((isExpOrthogonalSet_iff_spectralSum_le ρ A_S).mp
      (horth_Λ'.subset hA_sub_Λ') ξ).1
    have henn : ENNReal.ofReal (MeasureTheory.spectralSum ρ A_S ξ) ≤
        ENNReal.ofReal (MeasureTheory.spectralSum ρ Λ' ξ) := by
      rw [MeasureTheory.spectralSum_def, MeasureTheory.spectralSum_def,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsA,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsΛ']
      exact tsum_comp_le_tsum_of_injective (Set.inclusion_injective hA_sub_Λ')
        (fun x : Λ' ↦ ENNReal.ofReal (‖MeasureTheory.fourierMeasure ρ (ξ + x.1)‖ ^ 2))
    exact (ENNReal.ofReal_le_ofReal_iff (MeasureTheory.spectralSum_nonneg ρ Λ' ξ)).mp henn
  have hB_le : MeasureTheory.spectralSum ρ B_S ξ ≤ ∑' c : {x : ι // x ∉ S}, w ↑c := by
    have hsB := ((isExpOrthogonalSet_iff_spectralSum_le ρ B_S).mp
      (hspecS.isExpOrthogonalSet.subset Set.subset_union_right) ξ).1
    have hsSc : Summable (fun c : {x : ι // x ∉ S} ↦ w ↑c) :=
      hw_summable.subtype (fun x : ι ↦ x ∉ S)
    have henn : ENNReal.ofReal (MeasureTheory.spectralSum ρ B_S ξ) =
        ENNReal.ofReal (∑' c : {x : ι // x ∉ S}, w ↑c) := by
      rw [MeasureTheory.spectralSum_def,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsB,
        ENNReal.ofReal_tsum_of_nonneg (f := fun c : {x : ι // x ∉ S} ↦ w ↑c)
          (fun c ↦ hw_nonneg c.1) hsSc]
      have hB_eq : B_S = ⋃ c : {x : ι // x ∉ S}, Piece c.1 := by
        ext z; simp [B_S]
      rw [hB_eq,
        tsum_iUnion (f := fun x ↦ ENNReal.ofReal (‖MeasureTheory.fourierMeasure ρ (ξ + x)‖ ^ 2))
          (by intro c₁ _ c₂ _ hne; exact hPiece_disj (fun h ↦ hne (Subtype.ext h)))]
      refine tsum_congr fun c ↦ ?_
      have hsP := ((isExpOrthogonalSet_iff_spectralSum_le ρ (Piece c.1)).mp
        (hΛ.isExpOrthogonalSet.subset (Set.subset_iUnion Piece c.1)) ξ).1
      dsimp only [w]
      rw [MeasureTheory.spectralSum_def,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsP]
    exact le_of_eq <| (ENNReal.ofReal_eq_ofReal_iff
      (MeasureTheory.spectralSum_nonneg ρ B_S ξ)
      (tsum_nonneg fun (c : {x : ι // x ∉ S}) ↦ hw_nonneg c.1)).mp henn
  have hSc_le_T₀c :
      (∑' c : {x : ι // x ∉ S}, w ↑c) ≤ ∑' a : {x : ι // x ∉ T₀}, w ↑a := by
    let incl : {x : ι // x ∉ S} → {x : ι // x ∉ T₀} :=
      fun c ↦ ⟨c.1, fun hxT₀ ↦ c.2 (Finset.mem_insert_of_mem hxT₀)⟩
    have hinj : Function.Injective incl :=
      fun a b h ↦ Subtype.ext (congrArg (fun x : {x : ι // x ∉ T₀} ↦ x.1) h)
    have hsSc : Summable (fun c : {x : ι // x ∉ S} ↦ w ↑c) :=
      hw_summable.subtype (fun x : ι ↦ x ∉ S)
    have hsTc : Summable (fun c : {x : ι // x ∉ T₀} ↦ w ↑c) :=
      hw_summable.subtype (fun x : ι ↦ x ∉ T₀)
    have henn : ENNReal.ofReal (∑' c : {x : ι // x ∉ S}, w ↑c) ≤
        ENNReal.ofReal (∑' a : {x : ι // x ∉ T₀}, w ↑a) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (f := fun c : {x : ι // x ∉ S} ↦ w ↑c)
          (fun c ↦ hw_nonneg c.1) hsSc,
        ENNReal.ofReal_tsum_of_nonneg (f := fun c : {x : ι // x ∉ T₀} ↦ w ↑c)
          (fun c ↦ hw_nonneg c.1) hsTc]
      exact tsum_comp_le_tsum_of_injective hinj (fun a : {x : ι // x ∉ T₀} ↦ ENNReal.ofReal (w ↑a))
    exact (ENNReal.ofReal_le_ofReal_iff
      (tsum_nonneg fun (c : {x : ι // x ∉ T₀}) ↦ hw_nonneg c.1)).mp henn
  linarith

/-- **Factor spectrality under subgroup Fourier-zero equality.** Let $\mu$ and $\nu$ be finite
Borel measures on $\mathbb{R}^n$ and $\mathbb{R}^m$, and let $\Gamma$ be an additive subgroup of
$\mathbb{R}^n$ such that $\mathcal{Z}(\widehat{\mu}) \cup \{0\} = \Gamma$. If $\rho = \mu \times
\nu$ is a finite spectral measure on $\mathbb{R}^{n+m}$, then $\nu$ is a finite spectral measure on
$\mathbb{R}^m$ and $\mu$ is a finite spectral measure on $\mathbb{R}^n$ with spectrum $\Gamma$. -/
theorem isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {ν : Measure (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hZ : fourierZeroSet μ ∪ {0} = (Γ : Set (EuclideanSpace ℝ (Fin n))))
    (hρ : IsFiniteSpectralMeasure (prodMeasure μ ν)) :
    IsFiniteSpectralMeasure ν ∧ IsSpectrumOf μ (Γ : Set (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨Λ', hΛ', hsub⟩ := exists_spectrum_subset_prodSet_addSubgroup Γ hZ.le hρ
  have horth_Γ : IsExpOrthogonalSet μ (Γ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    have hdiff_Γ : γ₁ - γ₂ ∈ (Γ : Set (EuclideanSpace ℝ (Fin n))) := Γ.sub_mem hγ₁ hγ₂
    rw [← hZ] at hdiff_Γ
    rcases hdiff_Γ with h0 | h0
    · exact h0
    · exact (hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))).elim
  obtain ⟨hμ_Γ, hν_fib⟩ := isSpectrumOf_fiber_and_factor_of_subset_prodSet horth_Γ hΛ' hsub
  exact ⟨⟨spectrumFiber Λ' 0, hν_fib 0 Γ.zero_mem⟩, hμ_Γ⟩

/-- Total dimension $\sum_{i \in \mathrm{Fin}\, k} d_i$ of a finite tuple of Euclidean factors. -/
@[expose] def sumDim : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, d => d 0 + sumDim (fun i ↦ d i.succ)

/-- Iterated product measure $\mu_1 \times \cdots \times \mu_k$ on
`EuclideanSpace ℝ (Fin (sumDim d))`. -/
@[expose] def iteratedProdMeasure :
    ∀ {k : ℕ} {d : Fin k → ℕ}, (∀ i, Measure (EuclideanSpace ℝ (Fin (d i)))) →
      Measure (EuclideanSpace ℝ (Fin (sumDim d)))
  | 0, _, _ => Measure.dirac 0
  | _ + 1, _, μ => prodMeasure (μ 0) (iteratedProdMeasure (fun i ↦ μ i.succ))

instance instIsFiniteMeasureIteratedProdMeasure :
    ∀ {k : ℕ} {d : Fin k → ℕ} (μ : ∀ i, Measure (EuclideanSpace ℝ (Fin (d i))))
      [∀ i, IsFiniteMeasure (μ i)], IsFiniteMeasure (iteratedProdMeasure μ)
  | 0, _, _, _ => by dsimp only [iteratedProdMeasure]; infer_instance
  | k + 1, _, μ, h => by
      have : IsFiniteMeasure (μ 0) := h 0
      have : ∀ i : Fin k, IsFiniteMeasure (μ i.succ) := fun i ↦ h i.succ
      have : IsFiniteMeasure (iteratedProdMeasure (fun i ↦ μ i.succ)) :=
        instIsFiniteMeasureIteratedProdMeasure (fun i ↦ μ i.succ)
      dsimp only [iteratedProdMeasure]
      exact instIsFiniteMeasureProdMeasure (μ 0) (iteratedProdMeasure (fun i ↦ μ i.succ))

private def finCongrCLE {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    EuclideanSpace ℝ (Fin n₁) ≃L[ℝ] EuclideanSpace ℝ (Fin n₂) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).toContinuousLinearEquiv

private lemma finCongrCLE_apply {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : EuclideanSpace ℝ (Fin n₁)) (k : Fin n₂) :
    finCongrCLE h x k = x (Fin.cast h.symm k) := rfl

private def prodMeasure_assoc_equiv {n₁ n₂ n₃ : ℕ} :
    EuclideanSpace ℝ (Fin ((n₁ + n₂) + n₃)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n₁ + (n₂ + n₃))) :=
  finCongrCLE (Nat.add_assoc n₁ n₂ n₃)

private lemma prodMeasure_assoc_equiv_apply {n₁ n₂ n₃ : ℕ}
    (x : EuclideanSpace ℝ (Fin ((n₁ + n₂) + n₃))) (k : Fin (n₁ + (n₂ + n₃))) :
    prodMeasure_assoc_equiv (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) x k =
      x (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm k) := rfl

private lemma map_prodMeasure_assoc {n₁ n₂ n₃ : ℕ}
    (μ₁ : Measure (EuclideanSpace ℝ (Fin n₁)))
    (μ₂ : Measure (EuclideanSpace ℝ (Fin n₂)))
    (μ₃ : Measure (EuclideanSpace ℝ (Fin n₃)))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    (prodMeasure (prodMeasure μ₁ μ₂) μ₃).map
      (prodMeasure_assoc_equiv (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)) =
      prodMeasure μ₁ (prodMeasure μ₂ μ₃) := by
  let L := prodMeasure_assoc_equiv (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  change MeasureTheory.fourierMeasure
      ((prodMeasure (prodMeasure μ₁ μ₂) μ₃).map L.toContinuousLinearMap) ξ = _
  rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_prodMeasure,
    fourierMeasure_prodMeasure, fourierMeasure_prodMeasure, fourierMeasure_prodMeasure, mul_assoc]
  have h1 : fstVec (fstVec (L.toContinuousLinearMap.adjoint ξ)) = fstVec ξ := by
    apply ext_inner_right ℝ; intro v
    have hadj := ContinuousLinearMap.adjoint_inner_left
      L.toContinuousLinearMap (pairVec (pairVec v 0) 0) ξ
    have himg : L (pairVec (pairVec v 0) 0) = pairVec v 0 := by
      ext k
      dsimp only [L]
      rw [prodMeasure_assoc_equiv_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hval : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) i) =
            Fin.castAdd n₃ (Fin.castAdd n₂ i) := by ext; simp
        rw [hval]; simp
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ j₁))) =
              Fin.castAdd n₃ (Fin.natAdd n₁ j₁) := by ext; simp
          rw [hval]; simp
        · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ j₂))) =
              Fin.natAdd (n₁ + n₂) j₂ := by ext; simp [Nat.add_assoc]
          rw [hval]; simp
    simp only [ContinuousLinearEquiv.coe_coe, himg] at hadj
    conv_lhs at hadj =>
      rw [← pairVec_fstVec_sndVec (L.toContinuousLinearMap.adjoint ξ),
        inner_pairVec, inner_zero_right, add_zero,
        ← pairVec_fstVec_sndVec (fstVec (L.toContinuousLinearMap.adjoint ξ)),
        inner_pairVec, inner_zero_right, add_zero]
    conv_rhs at hadj =>
      rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, add_zero]
    exact hadj
  have h2 : sndVec (fstVec (L.toContinuousLinearMap.adjoint ξ)) = fstVec (sndVec ξ) := by
    apply ext_inner_right ℝ; intro v
    have hadj := ContinuousLinearMap.adjoint_inner_left
      L.toContinuousLinearMap (pairVec (pairVec 0 v) 0) ξ
    have himg : L (pairVec (pairVec 0 v) 0) = pairVec 0 (pairVec v 0) := by
      ext k
      dsimp only [L]
      rw [prodMeasure_assoc_equiv_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) i)) =
            Fin.castAdd n₃ (Fin.castAdd n₂ i) := by ext; simp
        rw [hval]; simp
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ j₁))) =
              Fin.castAdd n₃ (Fin.natAdd n₁ j₁) := by ext; simp
          rw [hval]; simp
        · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ j₂))) =
              Fin.natAdd (n₁ + n₂) j₂ := by ext; simp [Nat.add_assoc]
          rw [hval]; simp
    simp only [ContinuousLinearEquiv.coe_coe, himg] at hadj
    conv_lhs at hadj =>
      rw [← pairVec_fstVec_sndVec (L.toContinuousLinearMap.adjoint ξ),
        inner_pairVec, inner_zero_right, add_zero,
        ← pairVec_fstVec_sndVec (fstVec (L.toContinuousLinearMap.adjoint ξ)),
        inner_pairVec, inner_zero_right, zero_add]
    conv_rhs at hadj =>
      rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, zero_add,
        ← pairVec_fstVec_sndVec (sndVec ξ), inner_pairVec, inner_zero_right, add_zero]
    exact hadj
  have h3 : sndVec (L.toContinuousLinearMap.adjoint ξ) = sndVec (sndVec ξ) := by
    apply ext_inner_right ℝ; intro v
    have hadj := ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap (pairVec 0 v) ξ
    have himg : L (pairVec 0 v) = pairVec 0 (pairVec 0 v) := by
      ext k
      dsimp only [L]
      rw [prodMeasure_assoc_equiv_apply]
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) i)) =
            Fin.castAdd n₃ (Fin.castAdd n₂ i) := by ext; simp
        rw [hval]; simp
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ j₁))) =
              Fin.castAdd n₃ (Fin.natAdd n₁ j₁) := by ext; simp
          rw [hval]; simp
        · have hval : (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ j₂))) =
              Fin.natAdd (n₁ + n₂) j₂ := by ext; simp [Nat.add_assoc]
          rw [hval]; simp
    simp only [ContinuousLinearEquiv.coe_coe, himg] at hadj
    conv_lhs at hadj =>
      rw [← pairVec_fstVec_sndVec (L.toContinuousLinearMap.adjoint ξ),
        inner_pairVec, inner_zero_right, zero_add]
    conv_rhs at hadj =>
      rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, zero_add,
        ← pairVec_fstVec_sndVec (sndVec ξ), inner_pairVec, inner_zero_right, zero_add]
    exact hadj
  rw [h1, h2, h3]

private lemma map_dirac_zero_prodMeasure {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    (prodMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))) ν).map
      (finCongrCLE (Nat.zero_add d)) = ν := by
  let L : EuclideanSpace ℝ (Fin (0 + d)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    finCongrCLE (Nat.zero_add d)
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  change MeasureTheory.fourierMeasure
    ((prodMeasure (Measure.dirac 0) ν).map L.toContinuousLinearMap) ξ = _
  rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_prodMeasure,
    MeasureTheory.fourierMeasure_dirac, MeasureTheory.expChar_zero_right, one_mul]
  have hsnd : sndVec (L.toContinuousLinearMap.adjoint ξ) = ξ := by
    apply ext_inner_right ℝ; intro v
    have hadj := ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap (pairVec 0 v) ξ
    have himg : L (pairVec 0 v) = v := by
      ext j
      dsimp only [L]
      rw [finCongrCLE_apply]
      have hval : Fin.cast (Nat.zero_add d).symm j = Fin.natAdd 0 j := by ext; simp
      rw [hval, pairVec_apply_natAdd]
    simp only [ContinuousLinearEquiv.coe_coe, himg] at hadj
    conv_lhs at hadj =>
      rw [← pairVec_fstVec_sndVec (L.toContinuousLinearMap.adjoint ξ),
        inner_pairVec, inner_zero_right, zero_add]
    exact hadj
  rw [hsnd]

/-- **Iterated product spectrality corollary.** Let $\rho = (\mu_1 \times \cdots \times \mu_k)
\times \nu$, where each $\mu_i$ is a finite Borel measure on $\mathbb{R}^{d_i}$ such that
$\mathcal{Z}(\widehat{\mu_i}) \cup \{0\}$ is an additive subgroup of $\mathbb{R}^{d_i}$, and $\nu$
is a finite Borel measure on $\mathbb{R}^m$. If $\rho$ is a finite spectral measure, then $\nu$ is
also a finite spectral measure. -/
theorem isFiniteSpectralMeasure_right_of_iteratedProdMeasure :
    ∀ {k : ℕ} {d : Fin k → ℕ} {m : ℕ}
      (μ : ∀ i, Measure (EuclideanSpace ℝ (Fin (d i))))
      [∀ i, IsFiniteMeasure (μ i)]
      (Γ : ∀ i, AddSubgroup (EuclideanSpace ℝ (Fin (d i))))
      (_hZ : ∀ i, fourierZeroSet (μ i) ∪ {0} = (Γ i : Set (EuclideanSpace ℝ (Fin (d i)))))
      {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsFiniteMeasure ν],
      IsFiniteSpectralMeasure (prodMeasure (iteratedProdMeasure μ) ν) →
        IsFiniteSpectralMeasure ν
  | 0, _, m, _, _, _, _, ν, _, hρ => by
      change IsFiniteSpectralMeasure
        (prodMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 0))) ν) at hρ
      have hmap :=
        (isFiniteSpectralMeasure_map_continuousLinearEquiv (finCongrCLE (Nat.zero_add m))).mpr hρ
      rwa [map_dirac_zero_prodMeasure ν] at hmap
  | k + 1, _, _, μ, hfin, Γ, hZ, _, _, hρ => by
      have : IsFiniteMeasure (μ 0) := hfin 0
      have : ∀ i : Fin k, IsFiniteMeasure (μ i.succ) := fun i ↦ hfin i.succ
      have : IsFiniteMeasure (iteratedProdMeasure (fun i ↦ μ i.succ)) :=
        instIsFiniteMeasureIteratedProdMeasure (fun i ↦ μ i.succ)
      dsimp only [sumDim, iteratedProdMeasure] at hρ
      have hmap :=
        (isFiniteSpectralMeasure_map_continuousLinearEquiv prodMeasure_assoc_equiv).mpr hρ
      rw [map_prodMeasure_assoc] at hmap
      have hstep := (isFiniteSpectralMeasure_and_isSpectrumOf_of_fourierZeroSet_union_zero_eq
        (Γ 0) (hZ 0) hmap).1
      exact isFiniteSpectralMeasure_right_of_iteratedProdMeasure
        (fun i ↦ μ i.succ) (fun i ↦ Γ i.succ) (fun i ↦ hZ i.succ) hstep

/-! #### Unit-cube Fourier zero set and Corollary 1.4 -/

private lemma fourierMeasure_restrict_Ico_zero_one_eq_zero_iff (u : ℝ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)) = 0 ↔
      u ∈ (Set.range (Int.cast : ℤ → ℝ)) \ {0} := by
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu0))) Complex.I_ne_zero
    have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * u * t : ℝ) * Complex.I := fun t ↦ by
      dsimp only [c]; push_cast; ring
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (-(2 * Real.pi * u * x : ℝ) * Complex.I)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using h1.cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1), ← sub_div,
      div_eq_zero_iff, or_iff_left hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.ofReal_one, mul_one, sub_eq_zero, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨-k, ?_⟩, hu0⟩
      have hk' : (-(2 * Real.pi * u : ℝ) : ℂ) * Complex.I = ((k : ℂ) * (2 * Real.pi)) * Complex.I :=
        by dsimp only [c] at hk; linear_combination hk
      have hk_real : -(2 * Real.pi * u) = (k : ℝ) * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk'
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      push_cast
      have hcancel := mul_left_cancel₀ hpi
        (show (2 * Real.pi) * (-u) = (2 * Real.pi) * (k : ℝ) by linarith)
      linarith
    · rintro ⟨⟨k, rfl⟩, _⟩
      exact ⟨-k, by dsimp only [c]; push_cast; ring⟩

/-- Fourier zero set of Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}^1$:
$\mathcal{Z}(\widehat{\mathrm{vol}|_{[0,1]}}) = \mathbb{Z} \setminus \{0\}$. -/
theorem fourierZeroSet_restrict_unitCube_one :
    fourierZeroSet (volume.restrict (MeasureTheory.unitCubeIcc 1)) =
      (Set.range (MeasureTheory.zLatticeVec (d := 1))) \ {0} := by
  ext ξ
  rw [mem_fourierZeroSet_iff, ← MeasureTheory.volume_restrict_unitCubeIco_eq,
    MeasureTheory.unitCubeIco_def,
    MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) ξ,
    Fin.prod_univ_one, fourierMeasure_restrict_Ico_zero_one_eq_zero_iff]
  simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, hne0⟩
    refine ⟨⟨fun _ ↦ k, ?_⟩, fun hξ0 ↦ hne0 (by simp [hξ0])⟩
    ext i; fin_cases i; simp [MeasureTheory.zLatticeVec_apply, hk]
  · rintro ⟨⟨f, rfl⟩, hne0⟩
    refine ⟨⟨f 0, by simp [MeasureTheory.zLatticeVec_apply]⟩, fun hf0 ↦ hne0 ?_⟩
    ext i; fin_cases i
    change ((f 0 : ℤ) : ℝ) = 0
    exact hf0

/-- Fourier zero set of Lebesgue measure restricted to $[0, 1]^d \subseteq \mathbb{R}^d$:
$\mathcal{Z}(\widehat{\mathrm{vol}|_{[0,1]^d}}) =
\{\xi \in \mathbb{R}^d : \exists i,\, \xi_i \in \mathbb{Z} \setminus \{0\}\}$. -/
theorem fourierZeroSet_restrict_unitCube (d : ℕ) :
    fourierZeroSet (volume.restrict (MeasureTheory.unitCubeIcc d)) =
      {ξ : EuclideanSpace ℝ (Fin d) | ∃ i : Fin d, ξ i ∈ (Set.range (Int.cast : ℤ → ℝ)) \ {0}} := by
  ext ξ
  rw [mem_fourierZeroSet_iff, ← MeasureTheory.volume_restrict_unitCubeIco_eq,
    MeasureTheory.unitCubeIco_def,
    MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) ξ,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    fourierMeasure_restrict_Ico_zero_one_eq_zero_iff]

private lemma sumDim_const_one : ∀ d : ℕ, sumDim (fun _ : Fin d ↦ 1) = d
  | 0 => rfl
  | d + 1 => by
      change 1 + sumDim (fun _ : Fin d ↦ 1) = d + 1
      rw [sumDim_const_one d, Nat.add_comm]

private lemma iteratedProdMeasure_unitCube_one_eq :
    ∀ d : ℕ,
      (iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
          (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))).map
        (finCongrCLE (sumDim_const_one d)) =
        volume.restrict (MeasureTheory.unitCubeIcc d)
  | 0 => by
      have : IsProbabilityMeasure (volume.restrict (MeasureTheory.unitCubeIcc 0)) :=
        ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]⟩
      apply MeasureTheory.Measure.ext_of_fourierMeasure
      ext ξ
      have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
      subst hξ0
      dsimp only [iteratedProdMeasure]
      change MeasureTheory.fourierMeasure
        ((Measure.dirac 0).map (finCongrCLE (sumDim_const_one 0)).toContinuousLinearMap) 0 = _
      rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, map_zero,
        MeasureTheory.fourierMeasure_dirac, MeasureTheory.expChar_zero_left,
        MeasureTheory.fourierMeasure_zero_eq_one]
  | d + 1 => by
      have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1)) :=
        ⟨by
          rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
          exact ENNReal.one_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc (d + 1))) :=
        ⟨by
          rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
          exact ENNReal.one_lt_top⟩
      have : IsFiniteMeasure
          (iteratedProdMeasure (k := d + 1) (d := fun _ ↦ 1)
            (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))) :=
        instIsFiniteMeasureIteratedProdMeasure _
      have ih := iteratedProdMeasure_unitCube_one_eq d
      have hdim_succ : 1 + sumDim (fun _ : Fin d ↦ 1) = d + 1 := sumDim_const_one (d + 1)
      let L_d : EuclideanSpace ℝ (Fin (sumDim (fun _ : Fin d ↦ 1))) ≃L[ℝ]
          EuclideanSpace ℝ (Fin d) :=
        finCongrCLE (sumDim_const_one d)
      let L_succ : EuclideanSpace ℝ (Fin (1 + sumDim (fun _ : Fin d ↦ 1))) ≃L[ℝ]
          EuclideanSpace ℝ (Fin (d + 1)) :=
        finCongrCLE hdim_succ
      apply MeasureTheory.Measure.ext_of_fourierMeasure
      ext ξ
      change MeasureTheory.fourierMeasure
        ((prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1))
          (iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
            (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1)))).map
          L_succ.toContinuousLinearMap) ξ = _
      rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_prodMeasure]
      have hfst_eq : MeasureTheory.fourierMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1))
          (fstVec (L_succ.toContinuousLinearMap.adjoint ξ)) =
          ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ 0 * t : ℝ) * Complex.I) := by
        rw [← MeasureTheory.volume_restrict_unitCubeIco_eq, MeasureTheory.unitCubeIco_def,
          MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
            (fun _ ↦ zero_le_one), Fin.prod_univ_one]
        have hcoord : fstVec (L_succ.toContinuousLinearMap.adjoint ξ) 0 = ξ 0 := by
          let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
          have h1 : fstVec (L_succ.toContinuousLinearMap.adjoint ξ) 0 =
              ⟪fstVec (L_succ.toContinuousLinearMap.adjoint ξ), e0⟫_ℝ := by
            simp [e0, PiLp.inner_apply]
          have h2 : ξ 0 = ⟪ξ, L_succ (pairVec e0 0)⟫_ℝ := by
            have himg : L_succ (pairVec e0 0) = EuclideanSpace.single 0 1 := by
              ext k
              dsimp only [L_succ]
              rw [finCongrCLE_apply hdim_succ]
              refine Fin.cases ?_ (fun j ↦ ?_) k
              · have h0 : Fin.cast hdim_succ.symm 0 =
                    Fin.castAdd (sumDim (fun _ : Fin d ↦ 1)) (0 : Fin 1) := by ext; simp
                rw [h0, pairVec_apply_castAdd]; simp [e0]
              · have hj : Fin.cast hdim_succ.symm j.succ =
                    Fin.natAdd 1 (Fin.cast (sumDim_const_one d).symm j) := by
                  ext; simp [Nat.add_comm]
                rw [hj, pairVec_apply_natAdd]; simp
            rw [himg]; simp [PiLp.inner_apply]
          have hadj := ContinuousLinearMap.adjoint_inner_left L_succ.toContinuousLinearMap
            (pairVec e0 0) ξ
          simp only [ContinuousLinearEquiv.coe_coe] at hadj
          rw [h1, h2, ← hadj]
          conv_rhs =>
            rw [← pairVec_fstVec_sndVec (L_succ.toContinuousLinearMap.adjoint ξ),
              inner_pairVec, inner_zero_right, add_zero]
        rw [hcoord]
      have hsnd_eq : MeasureTheory.fourierMeasure
          (iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
            (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1)))
          (sndVec (L_succ.toContinuousLinearMap.adjoint ξ)) =
          ∏ j : Fin d, ∫ t in (0 : ℝ)..1,
            Complex.exp (-(2 * Real.pi * ξ j.succ * t : ℝ) * Complex.I) := by
        let η : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ ξ j.succ)
        have hadj_snd : sndVec (L_succ.toContinuousLinearMap.adjoint ξ) =
            L_d.toContinuousLinearMap.adjoint η := by
          apply ext_inner_right ℝ; intro v
          have hadj1 := ContinuousLinearMap.adjoint_inner_left L_succ.toContinuousLinearMap
            (pairVec 0 v) ξ
          have hadj2 := ContinuousLinearMap.adjoint_inner_left L_d.toContinuousLinearMap v η
          simp only [ContinuousLinearEquiv.coe_coe] at hadj1 hadj2
          conv_lhs at hadj1 =>
            rw [← pairVec_fstVec_sndVec (L_succ.toContinuousLinearMap.adjoint ξ),
              inner_pairVec, inner_zero_right, zero_add]
          rw [hadj1, hadj2, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
          simp only [RCLike.inner_apply, conj_trivial]
          have h0 : L_succ (pairVec 0 v) 0 * ξ 0 = 0 := by
            have hc0 : L_succ (pairVec 0 v) 0 =
                pairVec (0 : EuclideanSpace ℝ (Fin 1)) v
                  (Fin.castAdd (sumDim (fun _ : Fin d ↦ 1)) 0) := by
              dsimp only [L_succ]
              rw [finCongrCLE_apply hdim_succ]
              have hcast0 : Fin.cast hdim_succ.symm 0 =
                  Fin.castAdd (sumDim (fun _ : Fin d ↦ 1)) (0 : Fin 1) := by ext; simp
              rw [hcast0]
            rw [hc0, pairVec_apply_castAdd, PiLp.zero_apply, zero_mul]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcj : L_succ (pairVec 0 v) j.succ = L_d v j := by
            dsimp only [L_succ, L_d]
            rw [finCongrCLE_apply hdim_succ, finCongrCLE_apply (sumDim_const_one d)]
            have hj : Fin.cast hdim_succ.symm j.succ =
                Fin.natAdd 1 (Fin.cast (sumDim_const_one d).symm j) := by ext; simp [Nat.add_comm]
            rw [hj, pairVec_apply_natAdd]
          simp [hcj, η]
        rw [hadj_snd, ← MeasureTheory.fourierMeasure_map_continuousLinearMap]
        change MeasureTheory.fourierMeasure
          ((iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
            (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))).map L_d) η = _
        rw [ih, ← MeasureTheory.volume_restrict_unitCubeIco_eq, MeasureTheory.unitCubeIco_def,
          MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)
            (fun _ ↦ zero_le_one)]
      rw [hfst_eq, hsnd_eq,
        ← Fin.prod_univ_succ (fun j : Fin (d + 1) ↦
          ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ j * t : ℝ) * Complex.I)),
        ← MeasureTheory.volume_restrict_unitCubeIco_eq (d + 1), MeasureTheory.unitCubeIco_def,
        MeasureTheory.fourierMeasure_restrict_pi_Ico (fun _ : Fin (d + 1) ↦ (0 : ℝ)) (fun _ ↦ 1)
          (fun _ ↦ zero_le_one)]

/-- **Unit-cube product spectrality corollary.** For any finite Borel measure $\nu$ on
$\mathbb{R}^m$, the product measure $\mathrm{vol}|_{[0,1]^d} \times \nu$ on $\mathbb{R}^{d+m}$ is a
finite spectral measure if and only if $\nu$ is a finite spectral measure on $\mathbb{R}^m$. -/
theorem isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff (d m : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν] :
    IsFiniteSpectralMeasure (prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν) ↔
      IsFiniteSpectralMeasure ν := by
  have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
      exact ENNReal.one_lt_top⟩
  have hunit_spec : IsFiniteSpectralMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) :=
    ((isSpectralSet_iff_isFiniteSpectralMeasure_restrict (MeasureTheory.unitCubeIcc d)).mp
      (MeasureTheory.isSpectralSet_unitCube d)).2
  refine ⟨fun hρ ↦ ?_, fun hν ↦ hunit_spec.prodMeasure hν⟩
  have : IsFiniteMeasure
      (iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
        (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))) :=
    instIsFiniteMeasureIteratedProdMeasure _
  let L_d : EuclideanSpace ℝ (Fin (sumDim (fun _ : Fin d ↦ 1))) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    finCongrCLE (sumDim_const_one d)
  let L_prod : EuclideanSpace ℝ (Fin (sumDim (fun _ : Fin d ↦ 1) + m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + m)) :=
    finCongrCLE (congrArg (· + m) (sumDim_const_one d))
  have hmap_prod :
      (prodMeasure
        (iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
          (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))) ν).map L_prod =
        prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν := by
    have : IsFiniteMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) :=
      ⟨by
        rw [Measure.restrict_apply_univ, MeasureTheory.volume_unitCubeIcc]
        exact ENNReal.one_lt_top⟩
    apply MeasureTheory.Measure.ext_of_fourierMeasure
    ext ξ
    change MeasureTheory.fourierMeasure
      ((prodMeasure _ ν).map L_prod.toContinuousLinearMap) ξ = _
    rw [MeasureTheory.fourierMeasure_map_continuousLinearMap, fourierMeasure_prodMeasure,
      fourierMeasure_prodMeasure, ← iteratedProdMeasure_unitCube_one_eq d]
    change _ = MeasureTheory.fourierMeasure
      ((iteratedProdMeasure (k := d) (d := fun _ ↦ 1)
        (fun _ ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))).map L_d.toContinuousLinearMap)
      (fstVec ξ) * _
    rw [MeasureTheory.fourierMeasure_map_continuousLinearMap]
    have hfst : fstVec (L_prod.toContinuousLinearMap.adjoint ξ) =
        L_d.toContinuousLinearMap.adjoint (fstVec ξ) := by
      apply ext_inner_right ℝ; intro u
      have hadj1 := ContinuousLinearMap.adjoint_inner_left L_prod.toContinuousLinearMap
        (pairVec u 0) ξ
      have hadj2 := ContinuousLinearMap.adjoint_inner_left L_d.toContinuousLinearMap u (fstVec ξ)
      have himg : L_prod (pairVec u 0) = pairVec (L_d u) 0 := by
        ext k
        dsimp only [L_prod]
        rw [finCongrCLE_apply]
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have hi : Fin.cast (congrArg (· + m) (sumDim_const_one d)).symm (Fin.castAdd m i) =
              Fin.castAdd m (Fin.cast (sumDim_const_one d).symm i) := by ext; simp
          rw [hi, pairVec_apply_castAdd, pairVec_apply_castAdd]; rfl
        · have hj : Fin.cast (congrArg (· + m) (sumDim_const_one d)).symm (Fin.natAdd d j) =
              Fin.natAdd (sumDim (fun _ : Fin d ↦ 1)) j := by ext; simp [sumDim_const_one d]
          rw [hj, pairVec_apply_natAdd, pairVec_apply_natAdd]
      simp only [ContinuousLinearEquiv.coe_coe, himg] at hadj1
      conv_lhs at hadj1 =>
        rw [← pairVec_fstVec_sndVec (L_prod.toContinuousLinearMap.adjoint ξ),
          inner_pairVec, inner_zero_right, add_zero]
      conv_rhs at hadj1 =>
        rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, add_zero]
      exact hadj1.trans hadj2.symm
    have hsnd : sndVec (L_prod.toContinuousLinearMap.adjoint ξ) = sndVec ξ := by
      apply ext_inner_right ℝ; intro v
      have hadj := ContinuousLinearMap.adjoint_inner_left L_prod.toContinuousLinearMap
        (pairVec 0 v) ξ
      have himg : L_prod (pairVec 0 v) = pairVec 0 v := by
        ext k
        dsimp only [L_prod]
        rw [finCongrCLE_apply]
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · have hi : Fin.cast (congrArg (· + m) (sumDim_const_one d)).symm (Fin.castAdd m i) =
              Fin.castAdd m (Fin.cast (sumDim_const_one d).symm i) := by ext; simp
          rw [hi, pairVec_apply_castAdd, pairVec_apply_castAdd]; simp
        · have hj : Fin.cast (congrArg (· + m) (sumDim_const_one d)).symm (Fin.natAdd d j) =
              Fin.natAdd (sumDim (fun _ : Fin d ↦ 1)) j := by ext; simp [sumDim_const_one d]
          rw [hj, pairVec_apply_natAdd, pairVec_apply_natAdd]
      simp only [ContinuousLinearEquiv.coe_coe, himg] at hadj
      conv_lhs at hadj =>
        rw [← pairVec_fstVec_sndVec (L_prod.toContinuousLinearMap.adjoint ξ),
          inner_pairVec, inner_zero_right, zero_add]
      conv_rhs at hadj =>
        rw [← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_right, zero_add]
      exact hadj
    rw [hfst, hsnd]
  rw [← hmap_prod, isFiniteSpectralMeasure_map_continuousLinearEquiv] at hρ
  let Γ₁ : AddSubgroup (EuclideanSpace ℝ (Fin 1)) :=
    { carrier := Set.range (MeasureTheory.zLatticeVec (d := 1))
      zero_mem' := ⟨0, MeasureTheory.zLatticeVec_zero 1⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, MeasureTheory.zLatticeVec_add a b⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, MeasureTheory.zLatticeVec_neg a⟩ }
  have hZ₁ : fourierZeroSet (volume.restrict (MeasureTheory.unitCubeIcc 1)) ∪ {0} =
      (Γ₁ : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [fourierZeroSet_restrict_unitCube_one]
    exact Set.sdiff_union_of_subset
      (Set.singleton_subset_iff.mpr ⟨0, MeasureTheory.zLatticeVec_zero 1⟩)
  exact isFiniteSpectralMeasure_right_of_iteratedProdMeasure
    (fun _ : Fin d ↦ volume.restrict (MeasureTheory.unitCubeIcc 1))
    (fun _ ↦ Γ₁) (fun _ ↦ hZ₁) hρ

/-- Exact source statement of the unit-cube corollary with the compact-support hypothesis on
$\nu$. -/
theorem isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff_of_isCompact_support (d m : ℕ)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure ν]
    (_hsupp : IsCompact (Measure.support ν)) :
    IsFiniteSpectralMeasure (prodMeasure (volume.restrict (MeasureTheory.unitCubeIcc d)) ν) ↔
      IsFiniteSpectralMeasure ν :=
  isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff d m ν

/-- Spectral-set specialization of the unit-cube product theorem (recovering Greenfeld–Lev): for a
measurable set $\Omega \subseteq \mathbb{R}^m$ of finite Lebesgue measure, $[0, 1]^d \times \Omega$
is a spectral set in $\mathbb{R}^{d+m}$ if and only if $\Omega$ is a spectral set in
$\mathbb{R}^m$. -/
theorem isSpectralSet_prodSet_unitCube_iff (d m : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hmeas : MeasurableSet Ω) (hfin : volume Ω < ⊤) :
    MeasureTheory.IsSpectralSet (prodSet (MeasureTheory.unitCubeIcc d) Ω) ↔
      MeasureTheory.IsSpectralSet Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    isSpectralSet_iff_isFiniteSpectralMeasure_restrict,
    and_iff_right (measurableSet_prodSet (MeasureTheory.measurableSet_unitCubeIcc d) hmeas),
    and_iff_right hmeas, ← prodMeasure_restrict_volume,
    isFiniteSpectralMeasure_prodMeasure_restrict_unitCube_iff]

end MainSubgroupTheorem

end Papers.arxiv_2607_01500


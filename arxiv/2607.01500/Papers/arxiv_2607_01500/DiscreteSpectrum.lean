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

public import Papers.arxiv_2607_01500.ComplementaryPair
public import Papers.arxiv_2607_01500.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Discrete Spectra, Fourier Zero Partitions, and Convolution Completeness

Discrete measure harmonic analysis for Section 3 of `arXiv:2607.01500` (*"Spectrality of factors
of product spectral measures"* by Mihail N. Kolountzakis, Chun-Kit Lai, Kailing Lai, and Jinjun Li),
formalized under standard Lean axioms:

1. **Unnormalized finite Dirac measures**: `diracFinsetMeasure` ($\delta_D = \sum_{x \in D}
   \delta_x$) on `EuclideanSpace ℝ (Fin d)`, its Fourier transform
   `fourierMeasure_diracFinsetMeasure`, convolution factorization
   `fourierMeasure_conv_diracFinsetMeasure`, and translation-sum expansion
   `conv_diracFinsetMeasure_eq_sum_map`.
2. **One-dimensional integer Dirac measures**: `intVec`, `intDiracMeasure`,
   `fourierMeasure_intDiracMeasure`, and the Fourier zero set of $\delta_{\mathbb{N}_n}$
   (`fourierZeroSet_intDiracMeasure_natPrefixSet`).
3. **Fourier zero partition and explicit spectra for complementary pairs (Lemma 3.1)**:
   `fourierZeroSet_intDiracMeasure_complementaryPair_partition` proving that
   $\mathcal{Z}(\widehat{\delta_A})$ and $\mathcal{Z}(\widehat{\delta_B})$ partition
   $\frac{1}{N}\mathbb{O}_N$, and `exists_spectrum_intDiracMeasure_of_isComplementaryPair`
   constructing explicit finite spectra $\Lambda_A, \Lambda_B \subseteq \frac{1}{N}\mathbb{Z}$.
4. **Completeness of direct-sum frequencies under packing convolutions (Lemma 3.2)**:
   `isSpectrumOf_convFinsetDirac_add` proving that $\Lambda + T$ is a spectrum of
   $\varrho \ast \delta_D$ whenever $\Lambda$ is a spectrum of $\varrho$, $(\mathrm{supp}\,\varrho)
   + D$ is a $\varrho$-packing, $|T| = |D|$, $\Lambda + T$ is a direct sum, and $E(\Lambda + T)$ is
   orthogonal in $L^2(\varrho \ast \delta_D)$.

## Main declarations

* `Papers.«arxiv-2607.01500».diracFinsetMeasure`,
  `Papers.«arxiv-2607.01500».fourierMeasure_diracFinsetMeasure`,
  `Papers.«arxiv-2607.01500».fourierMeasure_conv_diracFinsetMeasure`,
  `Papers.«arxiv-2607.01500».conv_diracFinsetMeasure_eq_sum_map`
* `Papers.«arxiv-2607.01500».intVec`, `Papers.«arxiv-2607.01500».intDiracMeasure`,
  `Papers.«arxiv-2607.01500».fourierMeasure_intDiracMeasure`,
  `Papers.«arxiv-2607.01500».fourierZeroSet_intDiracMeasure_natPrefixSet`
* `Papers.«arxiv-2607.01500».fourierZeroSet_intDiracMeasure_complementaryPair_partition`,
  `Papers.«arxiv-2607.01500».exists_finset_spectrum_intDiracMeasure_of_isComplementaryPair`,
  `Papers.«arxiv-2607.01500».exists_spectrum_intDiracMeasure_of_isComplementaryPair`
* `Papers.«arxiv-2607.01500».isSpectrumOf_convFinsetDirac_add`

## Source correspondence

* `factor.tex`:
  * §3 (lines 748–753): `intVec`, `intDiracMeasure`, `fourierMeasure_intDiracMeasure`,
    `fourierZeroSet_intDiracMeasure_natPrefixSet`
  * §3, Lemma 3.1 (`\label{partitiion-lemma}`, lines 761–783):
    `fourierZeroSet_intDiracMeasure_complementaryPair_partition`
  * §3, equations `\eqref{LambdaA}`–`\eqref{LambdaB}` (lines 785–793):
    `exists_finset_spectrum_intDiracMeasure_of_isComplementaryPair`,
    `exists_spectrum_intDiracMeasure_of_isComplementaryPair`
  * §3 (lines 796–800) and Lemma 3.2 (`\label{lm:conv}`, lines 802–846):
    `diracFinsetMeasure`, `fourierMeasure_diracFinsetMeasure`,
    `fourierMeasure_conv_diracFinsetMeasure`, `isSpectrumOf_convFinsetDirac_add`
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2607_01500

/-! ### 1. Unnormalized finite Dirac measures -/

section DiracFinset

variable {d : ℕ}

/-- The unnormalized counting Dirac measure $\delta_D = \sum_{x \in D} \delta_x$ associated to a
finite subset $D \subseteq \mathbb{R}^d$. -/
@[expose] def diracFinsetMeasure (D : Finset (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ x ∈ D, Measure.dirac x

lemma diracFinsetMeasure_def (D : Finset (EuclideanSpace ℝ (Fin d))) :
    diracFinsetMeasure D = ∑ x ∈ D, Measure.dirac x := rfl

@[simp] lemma diracFinsetMeasure_empty :
    diracFinsetMeasure (∅ : Finset (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [diracFinsetMeasure_def]

@[simp] lemma diracFinsetMeasure_singleton (x : EuclideanSpace ℝ (Fin d)) :
    diracFinsetMeasure {x} = Measure.dirac x := by
  simp [diracFinsetMeasure_def]

instance instIsFiniteMeasureDiracFinsetMeasure (D : Finset (EuclideanSpace ℝ (Fin d))) :
    IsFiniteMeasure (diracFinsetMeasure D) := by
  classical
  rw [diracFinsetMeasure_def]
  induction D using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      infer_instance

lemma diracFinsetMeasure_apply (D : Finset (EuclideanSpace ℝ (Fin d)))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    diracFinsetMeasure D E = ∑ x ∈ D, Measure.dirac x E := by
  classical
  rw [diracFinsetMeasure_def]
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma diracFinsetMeasure_apply_univ (D : Finset (EuclideanSpace ℝ (Fin d))) :
    diracFinsetMeasure D Set.univ = D.card := by
  simp [diracFinsetMeasure_apply]

@[simp] lemma diracFinsetMeasure_real_univ (D : Finset (EuclideanSpace ℝ (Fin d))) :
    (diracFinsetMeasure D).real Set.univ = D.card := by
  simp [Measure.real_def]

lemma diracFinsetMeasure_ne_zero_of_nonempty {D : Finset (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) : diracFinsetMeasure D ≠ 0 := by
  intro h0
  have hcard := congrArg (fun m : Measure _ ↦ m Set.univ) h0
  simp only [diracFinsetMeasure_apply_univ, FunLike.coe_zero, Pi.zero_apply,
    Nat.cast_eq_zero] at hcard
  exact hD.ne_empty (Finset.card_eq_zero.mp hcard)

lemma neZero_diracFinsetMeasure_of_nonempty {D : Finset (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) : NeZero (diracFinsetMeasure D) :=
  ⟨diracFinsetMeasure_ne_zero_of_nonempty hD⟩

/-- Fourier transform of $\delta_D = \sum_{x \in D} \delta_x$:
$\widehat{\delta_D}(\xi) = \sum_{x \in D} e^{-2\pi i \langle \xi, x \rangle}$. -/
theorem fourierMeasure_diracFinsetMeasure (D : Finset (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fourierMeasure (diracFinsetMeasure D) ξ =
      ∑ x ∈ D, MeasureTheory.expChar ξ x := by
  rw [diracFinsetMeasure_def]
  simpa using MeasureTheory.fourierMeasure_finset_sum_dirac D (fun _ ↦ 1)
    (fun _ _ ↦ ENNReal.one_ne_top) id ξ

/-- Fourier transform of a convolution with $\delta_D$:
$\widehat{\varrho \ast \delta_D}(\xi) = \widehat{\varrho}(\xi) \cdot \widehat{\delta_D}(\xi)$. -/
theorem fourierMeasure_conv_diracFinsetMeasure (ϱ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ϱ] (D : Finset (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fourierMeasure (ϱ ∗ diracFinsetMeasure D) ξ =
      MeasureTheory.fourierMeasure ϱ ξ *
        MeasureTheory.fourierMeasure (diracFinsetMeasure D) ξ :=
  MeasureTheory.fourierMeasure_conv ξ

/-- Convolution of a finite Borel measure $\varrho$ with $\delta_D$ decomposes as the sum of
translates $\sum_{x \in D} (\cdot + x)_\# \varrho$. -/
theorem conv_diracFinsetMeasure_eq_sum_map (ϱ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ϱ] (D : Finset (EuclideanSpace ℝ (Fin d))) :
    ϱ ∗ diracFinsetMeasure D = ∑ x ∈ D, ϱ.map (· + x) := by
  classical
  have hfin_sum : IsFiniteMeasure (∑ x ∈ D, ϱ.map (· + x)) := by
    induction D using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; infer_instance
    | @insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  rw [fourierMeasure_conv_diracFinsetMeasure, fourierMeasure_diracFinsetMeasure]
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfin_s : IsFiniteMeasure (∑ x ∈ s, ϱ.map (· + x)) := by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; infer_instance
        | @insert b t hb iht => rw [Finset.sum_insert hb]; infer_instance
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MeasureTheory.fourierMeasure_add,
        MeasureTheory.fourierMeasure_map_add_const,
        mul_add (MeasureTheory.fourierMeasure ϱ ξ), ih hfin_s,
        mul_comm (MeasureTheory.fourierMeasure ϱ ξ)]

end DiracFinset

/-! ### 2. One-dimensional integer Dirac measures and `natPrefixSet` zeros -/

section OneDimIntegerDirac

/-- Canonical embedding $z \mapsto (z) \in \mathbb{R}^1$ of an integer into
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def intVec (z : ℤ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (z : ℝ))

lemma intVec_def (z : ℤ) : intVec z = WithLp.toLp 2 (fun _ ↦ (z : ℝ)) := rfl

@[simp] lemma intVec_apply (z : ℤ) (i : Fin 1) : intVec z i = (z : ℝ) := rfl

@[simp] lemma intVec_zero : intVec 0 = 0 := by
  ext i; simp

@[simp] lemma intVec_add (z₁ z₂ : ℤ) : intVec (z₁ + z₂) = intVec z₁ + intVec z₂ := by
  ext i; simp

@[simp] lemma intVec_neg (z : ℤ) : intVec (-z) = -intVec z := by
  ext i; simp

@[simp] lemma intVec_sub (z₁ z₂ : ℤ) : intVec (z₁ - z₂) = intVec z₁ - intVec z₂ := by
  ext i; simp

@[simp] lemma intVec_inj {z₁ z₂ : ℤ} : intVec z₁ = intVec z₂ ↔ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h0 : (z₁ : ℝ) = (z₂ : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  exact Int.cast_inj.mp h0

lemma intVec_injective : Function.Injective intVec := fun _ _ h ↦ intVec_inj.mp h

lemma inner_intVec (ξ : EuclideanSpace ℝ (Fin 1)) (z : ℤ) :
    ⟪ξ, intVec z⟫_ℝ = ξ 0 * (z : ℝ) := by
  simp [PiLp.inner_apply, mul_comm]

/-- Unnormalized counting Dirac measure $\delta_A = \sum_{a \in A} \delta_{(a)}$ on
`EuclideanSpace ℝ (Fin 1)` for a finite set of integers $A \subseteq \mathbb{Z}$. -/
@[expose] def intDiracMeasure (A : Finset ℤ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  diracFinsetMeasure (A.image intVec)

lemma intDiracMeasure_def (A : Finset ℤ) :
    intDiracMeasure A = diracFinsetMeasure (A.image intVec) := rfl

instance instIsFiniteMeasureIntDiracMeasure (A : Finset ℤ) :
    IsFiniteMeasure (intDiracMeasure A) := by
  rw [intDiracMeasure_def]; infer_instance

lemma intDiracMeasure_apply_univ (A : Finset ℤ) :
    intDiracMeasure A Set.univ = A.card := by
  rw [intDiracMeasure_def, diracFinsetMeasure_apply_univ,
    Finset.card_image_of_injective _ intVec_injective]

lemma intDiracMeasure_real_univ (A : Finset ℤ) :
    (intDiracMeasure A).real Set.univ = A.card := by
  simp [Measure.real_def, intDiracMeasure_apply_univ]

lemma intDiracMeasure_ne_zero_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    intDiracMeasure A ≠ 0 :=
  diracFinsetMeasure_ne_zero_of_nonempty (hA.image intVec)

lemma neZero_intDiracMeasure_of_nonempty {A : Finset ℤ} (hA : A.Nonempty) :
    NeZero (intDiracMeasure A) :=
  ⟨intDiracMeasure_ne_zero_of_nonempty hA⟩

lemma fourierMeasure_intDiracMeasure_eq_sum_expChar (A : Finset ℤ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure (intDiracMeasure A) ξ =
      ∑ a ∈ A, MeasureTheory.expChar ξ (intVec a) := by
  rw [intDiracMeasure_def, fourierMeasure_diracFinsetMeasure,
    Finset.sum_image (fun _ _ _ _ h ↦ intVec_injective h)]

/-- Explicit exponential sum formula for $\widehat{\delta_A}(\xi)$ on $\mathbb{R}^1$:
$\widehat{\delta_A}(\xi) = \sum_{a \in A} e^{-2\pi i a \xi_0}$. -/
theorem fourierMeasure_intDiracMeasure (A : Finset ℤ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure (intDiracMeasure A) ξ =
      ∑ a ∈ A, Complex.exp (-(2 * Real.pi * ξ 0 * (a : ℝ)) * Complex.I) := by
  rw [fourierMeasure_intDiracMeasure_eq_sum_expChar]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.expChar_def, inner_intVec]
  congr 1; push_cast; ring

lemma intDiracMeasure_image_add (A : Finset ℤ) (c : ℤ) :
    intDiracMeasure (A.image (· + c)) = (intDiracMeasure A).map (· + intVec c) := by
  apply MeasureTheory.Measure.ext_of_fourierMeasure
  ext ξ
  rw [MeasureTheory.fourierMeasure_map_add_const, fourierMeasure_intDiracMeasure_eq_sum_expChar,
    fourierMeasure_intDiracMeasure_eq_sum_expChar,
    Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intVec_add, MeasureTheory.expChar_add_right, mul_comm]

lemma fourierZeroSet_intDiracMeasure_image_add (A : Finset ℤ) (c : ℤ) :
    fourierZeroSet (intDiracMeasure (A.image (· + c))) = fourierZeroSet (intDiracMeasure A) := by
  ext ξ
  rw [mem_fourierZeroSet_iff, mem_fourierZeroSet_iff, intDiracMeasure_image_add,
    MeasureTheory.fourierMeasure_map_add_const, mul_eq_zero,
    or_iff_right (MeasureTheory.expChar_ne_zero ξ (intVec c))]

lemma fourierZeroSet_intDiracMeasure_image_sub (A : Finset ℤ) (c : ℤ) :
    fourierZeroSet (intDiracMeasure (A.image (· - c))) = fourierZeroSet (intDiracMeasure A) := by
  have himg : A.image (· - c) = A.image (· + -c) := by ext x; simp [sub_eq_add_neg]
  rw [himg, fourierZeroSet_intDiracMeasure_image_add]

/-- Fourier zero set of $\delta_{\mathbb{N}_n}$ for $n \ge 1$:
$\mathcal{Z}(\widehat{\delta_{\mathbb{N}_n}}) = \frac{1}{n}\mathbb{O}_n =
\{\xi \in \mathbb{R}^1 \mid \exists z \in \mathrm{notMultipleSet}\ n,\ \xi_0 = z / n\}$. -/
theorem fourierZeroSet_intDiracMeasure_natPrefixSet {n : ℕ} (hn : 1 ≤ n) :
    fourierZeroSet (intDiracMeasure ((natPrefixSet n).image (Nat.cast : ℕ → ℤ))) =
      {ξ : EuclideanSpace ℝ (Fin 1) |
        ∃ z ∈ notMultipleSet n, ξ 0 = (z : ℝ) / (n : ℝ)} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  ext ξ
  rw [mem_fourierZeroSet_iff, fourierMeasure_intDiracMeasure,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_inj.mp h), natPrefixSet_def]
  set w : ℂ := Complex.exp (-(2 * Real.pi * ξ 0) * Complex.I)
  have hsum_pow : (∑ j ∈ Finset.range n,
      Complex.exp (-(2 * Real.pi * ξ 0 * ((j : ℤ) : ℝ)) * Complex.I)) =
      ∑ j ∈ Finset.range n, w ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_pow]
  by_cases hw1 : w = 1
  · have hsum_ne : (∑ j ∈ Finset.range n, w ^ j) ≠ 0 := by
      simp [hw1, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    refine iff_of_false hsum_ne ?_
    rintro ⟨z, hz_nd, hξz⟩
    apply hz_nd
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hw1
    have hk' : (-(2 * Real.pi * ξ 0) : ℂ) * Complex.I =
        ((k : ℂ) * (2 * Real.pi)) * Complex.I := by
      linear_combination hk
    have hk_real : -(2 * Real.pi * ξ 0) = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hξk : ξ 0 = (-k : ℤ) := by
      push_cast
      have hcancel := mul_left_cancel₀ hpi
        (show (2 * Real.pi) * (-ξ 0) = (2 * Real.pi) * (k : ℝ) by linarith)
      linarith
    rw [hξk, eq_div_iff hn_pos.ne'] at hξz
    have hz_eq : z = -k * (n : ℤ) := by exact_mod_cast hξz.symm
    exact ⟨-k, by linarith⟩
  · have hw_sub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have hgeom : (∑ j ∈ Finset.range n, w ^ j) * (w - 1) = w ^ n - 1 := geom_sum_mul w n
    have hzero_iff : (∑ j ∈ Finset.range n, w ^ j) = 0 ↔ w ^ n = 1 := by
      conv_rhs => rw [← sub_eq_zero, ← hgeom, mul_eq_zero, or_iff_left hw_sub]
    rw [hzero_iff]
    have hwn : w ^ n = Complex.exp (-(2 * Real.pi * ((n : ℝ) * ξ 0)) * Complex.I) := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hwn, Complex.exp_eq_one_iff]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    constructor
    · rintro ⟨k, hk⟩
      have hk' : (-(2 * Real.pi * ((n : ℝ) * ξ 0)) : ℂ) * Complex.I =
          ((k : ℂ) * (2 * Real.pi)) * Complex.I := by linear_combination hk
      have hk_real : -(2 * Real.pi * ((n : ℝ) * ξ 0)) = (k : ℝ) * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hk'
      have hnk : (n : ℝ) * ξ 0 = ((-k : ℤ) : ℝ) := by
        push_cast
        have hcancel := mul_left_cancel₀ hpi
          (show (2 * Real.pi) * (-((n : ℝ) * ξ 0)) = (2 * Real.pi) * (k : ℝ) by linarith)
        linarith
      refine ⟨-k, ?_, (eq_div_iff hn_pos.ne').mpr (by linarith)⟩
      rintro ⟨m, hm⟩
      apply hw1
      dsimp only [w]
      rw [Complex.exp_eq_one_iff]
      refine ⟨-m, ?_⟩
      have hξm : ξ 0 = (m : ℝ) := by
        have hm_real : ((-k : ℤ) : ℝ) = (n : ℝ) * (m : ℝ) := by
          have : (-k : ℤ) = (n : ℤ) * m := hm
          exact_mod_cast this
        exact mul_left_cancel₀ hn_pos.ne' (hnk.trans hm_real)
      rw [hξm]
      push_cast; ring
    · rintro ⟨z, _, hξz⟩
      refine ⟨-z, ?_⟩
      have hnz : (n : ℝ) * ξ 0 = (z : ℝ) := by
        rw [hξz, mul_div_cancel₀ _ hn_pos.ne']
      have harg : -(2 * Real.pi * ((n : ℝ) * ξ 0)) = ((-z : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hnz]; push_cast; ring
      calc (-(2 * (Real.pi : ℂ) * ((n : ℂ) * (ξ 0 : ℂ)))) * Complex.I
          = ((-(2 * Real.pi * ((n : ℝ) * ξ 0)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = ((((-z : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [harg]
        _ = ((-z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring

end OneDimIntegerDirac

/-! ### 3. Fourier zero partition and explicit spectra (Lemma 3.1) -/

section ComplementaryPairFourier

private lemma fourierMeasure_intDiracMeasure_partialSumSet {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) (ξ : EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.fourierMeasure
      (intDiracMeasure ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ))) ξ =
      ∏ j ∈ S, MeasureTheory.fourierMeasure
        (intDiracMeasure ((natPrefixSet (D.digits j)).image (Nat.cast : ℕ → ℤ)))
        ((D.prefixProdBefore j : ℝ) • ξ) := by
  classical
  rw [fourierMeasure_intDiracMeasure,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_inj.mp h),
    LongDecomposition.partialSumSet_def,
    Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ D.partialSumSet_injOn S hc₁ hc₂ h)]
  have hprod_eq :
      (∏ j ∈ S, MeasureTheory.fourierMeasure
        (intDiracMeasure ((natPrefixSet (D.digits j)).image (Nat.cast : ℕ → ℤ)))
        ((D.prefixProdBefore j : ℝ) • ξ)) =
      ∏ j : S, ∑ x ∈ natPrefixSet (D.digits j.1),
        Complex.exp (-(2 * Real.pi * ((D.prefixProdBefore j.1 : ℝ) * ξ 0) *
          ((x : ℤ) : ℝ)) * Complex.I) := by
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [fourierMeasure_intDiracMeasure,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_inj.mp h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]
  rw [hprod_eq, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fourierZeroSet_intDiracMeasure_partialSumSet {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) :
    fourierZeroSet (intDiracMeasure ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ))) =
      {ξ : EuclideanSpace ℝ (Fin 1) |
        ∃ j ∈ S, ∃ z ∈ notMultipleSet (D.digits j),
          ξ 0 = (z : ℝ) / (D.prefixProd j : ℝ)} := by
  ext ξ
  rw [mem_fourierZeroSet_iff, fourierMeasure_intDiracMeasure_partialSumSet,
    Finset.prod_eq_zero_iff]
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  have hd_ge : 1 ≤ D.digits j := le_of_lt (D.digits_gt_one j)
  have hm_pos : (0 : ℝ) < (D.prefixProdBefore j : ℝ) :=
    Nat.cast_pos.mpr (D.prefixProdBefore_pos j)
  change (D.prefixProdBefore j : ℝ) • ξ ∈
      fourierZeroSet (intDiracMeasure ((natPrefixSet (D.digits j)).image (Nat.cast : ℕ → ℤ))) ↔ _
  rw [fourierZeroSet_intDiracMeasure_natPrefixSet hd_ge]
  simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [D.prefixProd_eq_prefixProdBefore_mul j, Nat.cast_mul,
    div_mul_eq_div_div_swap, eq_div_iff hm_pos.ne', mul_comm]

private lemma notMultipleSet_prefixProd_iff :
    ∀ {k : ℕ} (d : Fin k → ℕ), (∀ j, 1 ≤ d j) → ∀ (ξ0 : ℝ),
      (∃ z ∈ notMultipleSet (∏ j, d j), ξ0 = (z : ℝ) / ((∏ j, d j : ℕ) : ℝ)) ↔
        ∃ (j : Fin k) (w : ℤ), w ∈ notMultipleSet (d j) ∧
          ξ0 = (w : ℝ) / ((∏ i ∈ Finset.Iic j, d i : ℕ) : ℝ)
  | 0, _, _, _ => by
      simp [notMultipleSet_def]
  | k + 1, d, hd, ξ0 => by
      let P_init : ℕ := ∏ j : Fin k, d j.castSucc
      let a_last : ℕ := d (Fin.last k)
      have ha_pos : 0 < a_last := lt_of_lt_of_le zero_lt_one (hd (Fin.last k))
      have ha_ne : (a_last : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
      have hprod_all : (∏ j : Fin (k + 1), d j) = a_last * P_init := by
        rw [Fin.prod_univ_castSucc, mul_comm]
      have hprod_Iic_last : (∏ i ∈ Finset.Iic (Fin.last k), d i) = a_last * P_init := by
        have hIic : Finset.Iic (Fin.last k) = Finset.univ := by ext x; simp [Fin.le_last]
        rw [hIic, hprod_all]
      have hprod_Iic_castSucc : ∀ j : Fin k,
          (∏ i ∈ Finset.Iic j.castSucc, d i) = (∏ i ∈ Finset.Iic j, d i.castSucc) := fun j ↦ by
        have hIic : Finset.Iic j.castSucc = (Finset.Iic j).image Fin.castSucc := by
          ext x
          refine Fin.lastCases ?_ ?_ x <;> simp [Fin.castSucc_le_castSucc_iff]
        rw [hIic, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
      rw [hprod_all, notMultipleSet_mul (Nat.succ_le_of_lt ha_pos)]
      simp only [Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨z, hz | ⟨w, hw, hzw⟩, hξ⟩
        · refine ⟨Fin.last k, z, hz, ?_⟩
          rw [hprod_Iic_last]
          exact hξ
        · have hzw_real : (z : ℝ) = (a_last : ℝ) * (w : ℝ) := by exact_mod_cast hzw.symm
          have hξw : ξ0 = (w : ℝ) / (P_init : ℝ) := by
            rw [hξ, Nat.cast_mul, hzw_real, mul_div_mul_left _ _ ha_ne]
          obtain ⟨j, w', hw', hξw'⟩ :=
            (notMultipleSet_prefixProd_iff (fun j : Fin k ↦ d j.castSucc)
              (fun j ↦ hd j.castSucc) ξ0).mp ⟨w, hw, hξw⟩
          refine ⟨j.castSucc, w', hw', ?_⟩
          rw [hprod_Iic_castSucc]
          exact hξw'
      · rintro ⟨j, w', hw', hξw'⟩
        revert hw' hξw'
        refine Fin.lastCases ?_ ?_ j
        · intro hw' hξw'
          rw [hprod_Iic_last] at hξw'
          exact ⟨w', Or.inl hw', hξw'⟩
        · intro j₀ hw' hξw'
          rw [hprod_Iic_castSucc] at hξw'
          obtain ⟨w, hw, hξw⟩ :=
            (notMultipleSet_prefixProd_iff (fun j : Fin k ↦ d j.castSucc)
              (fun j ↦ hd j.castSucc) ξ0).mpr ⟨j₀, w', hw', hξw'⟩
          refine ⟨(a_last : ℤ) * w, Or.inr ⟨w, hw, rfl⟩, ?_⟩
          rw [hξw, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_left _ _ ha_ne]

private lemma fourierZeroSet_long_disjoint {N : ℕ} (D : LongDecomposition N) :
    Disjoint
      (fourierZeroSet (intDiracMeasure (D.longOddSet.image (Nat.cast : ℕ → ℤ))))
      (fourierZeroSet (intDiracMeasure (D.longEvenSet.image (Nat.cast : ℕ → ℤ)))) := by
  rw [LongDecomposition.longOddSet_def, LongDecomposition.longEvenSet_def,
    fourierZeroSet_intDiracMeasure_partialSumSet, fourierZeroSet_intDiracMeasure_partialSumSet,
    Set.disjoint_left]
  rintro ξ ⟨j₁, hj₁, z₁, hz₁, hξ₁⟩ ⟨j₂, hj₂, z₂, hz₂, hξ₂⟩
  have hodd₁ : Odd j₁.1 := (Finset.mem_filter.mp hj₁).2
  have heven₂ : Even j₂.1 := (Finset.mem_filter.mp hj₂).2
  have hne : j₁ ≠ j₂ := fun h ↦ by subst h; exact (Nat.not_odd_iff_even.mpr heven₂) hodd₁
  have hdiv_case : ∀ {i j : Fin D.k} {zi zj : ℤ},
      i < j → zi ∈ notMultipleSet (D.digits i) → zj ∈ notMultipleSet (D.digits j) →
      (zi : ℝ) / (D.prefixProd i : ℝ) = (zj : ℝ) / (D.prefixProd j : ℝ) → False := by
    intro i j zi zj hij _ hzj heq
    have hi_ne : ((D.prefixProd i : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (D.prefixProd_pos i).ne'
    have hj_ne : ((D.prefixProd j : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (D.prefixProd_pos j).ne'
    rw [div_eq_div_iff hi_ne hj_ne] at heq
    have heq_int : zi * (D.prefixProd j : ℤ) = zj * (D.prefixProd i : ℤ) := by exact_mod_cast heq
    obtain ⟨q, hq⟩ := D.prefixProd_mul_digits_dvd_prefixProd_of_lt hij
    have hq_int : (D.prefixProd j : ℤ) =
        (D.prefixProd i : ℤ) * (D.digits j : ℤ) * (q : ℤ) := by exact_mod_cast hq
    rw [hq_int] at heq_int
    have hi_int_ne : (D.prefixProd i : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (D.prefixProd_pos i).ne'
    have hz_eq : zj = (D.digits j : ℤ) * (zi * (q : ℤ)) :=
      mul_left_cancel₀ hi_int_ne (by linear_combination -heq_int)
    exact hzj ⟨zi * (q : ℤ), hz_eq⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdiv_case hlt hz₁ hz₂ (hξ₁.symm.trans hξ₂)
  · exact hdiv_case hgt hz₂ hz₁ (hξ₂.symm.trans hξ₁)

/-- **Lemma 3.1 (Fourier zero partition for complementary pairs).** If $(A, B)$ is a complementary
pair for $N \ge 1$, then $\mathcal{Z}(\widehat{\delta_A})$ and $\mathcal{Z}(\widehat{\delta_B})$
form a disjoint partition of $\frac{1}{N}\mathbb{O}_N$. -/
theorem fourierZeroSet_intDiracMeasure_complementaryPair_partition {N : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    (fourierZeroSet (intDiracMeasure A) ∪ fourierZeroSet (intDiracMeasure B) =
      {ξ : EuclideanSpace ℝ (Fin 1) | ∃ z ∈ notMultipleSet N, ξ 0 = (z : ℝ) / (N : ℝ)}) ∧
    Disjoint (fourierZeroSet (intDiracMeasure A)) (fourierZeroSet (intDiracMeasure B)) := by
  obtain ⟨c, D, hcases⟩ := exists_longDecomposition_of_isComplementaryPair hN hAB
  have hunion_long :
      fourierZeroSet (intDiracMeasure (D.longOddSet.image (Nat.cast : ℕ → ℤ))) ∪
        fourierZeroSet (intDiracMeasure (D.longEvenSet.image (Nat.cast : ℕ → ℤ))) =
      {ξ : EuclideanSpace ℝ (Fin 1) | ∃ z ∈ notMultipleSet N, ξ 0 = (z : ℝ) / (N : ℝ)} := by
    rw [LongDecomposition.longOddSet_def, LongDecomposition.longEvenSet_def,
      fourierZeroSet_intDiracMeasure_partialSumSet, fourierZeroSet_intDiracMeasure_partialSumSet]
    ext ξ
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← D.prod_eq]
    constructor
    · rintro (⟨j, _, z, hz, hξ⟩ | ⟨j, _, z, hz, hξ⟩)
      · exact (notMultipleSet_prefixProd_iff D.digits
          (fun i ↦ le_of_lt (D.digits_gt_one i)) (ξ 0)).mpr ⟨j, z, hz, hξ⟩
      · exact (notMultipleSet_prefixProd_iff D.digits
          (fun i ↦ le_of_lt (D.digits_gt_one i)) (ξ 0)).mpr ⟨j, z, hz, hξ⟩
    · rintro ⟨z, hz, hξ⟩
      obtain ⟨j, w, hw, hξw⟩ := (notMultipleSet_prefixProd_iff D.digits
        (fun i ↦ le_of_lt (D.digits_gt_one i)) (ξ 0)).mp ⟨z, hz, hξ⟩
      rcases Nat.even_or_odd j.1 with hev | hodd
      · exact Or.inr ⟨j, hev, w, hw, hξw⟩
      · exact Or.inl ⟨j, hodd, w, hw, hξw⟩
  rcases hcases with ⟨hAeq, hBeq⟩ | ⟨hAeq, hBeq⟩
  · have hZA : fourierZeroSet (intDiracMeasure A) =
        fourierZeroSet (intDiracMeasure (D.longOddSet.image (Nat.cast : ℕ → ℤ))) := by
      rw [← hAeq, fourierZeroSet_intDiracMeasure_image_sub]
    have hZB : fourierZeroSet (intDiracMeasure B) =
        fourierZeroSet (intDiracMeasure (D.longEvenSet.image (Nat.cast : ℕ → ℤ))) := by
      rw [← hBeq, fourierZeroSet_intDiracMeasure_image_add]
    rw [hZA, hZB]
    exact ⟨hunion_long, fourierZeroSet_long_disjoint D⟩
  · have hZA : fourierZeroSet (intDiracMeasure A) =
        fourierZeroSet (intDiracMeasure (D.longEvenSet.image (Nat.cast : ℕ → ℤ))) := by
      rw [← hAeq, fourierZeroSet_intDiracMeasure_image_sub]
    have hZB : fourierZeroSet (intDiracMeasure B) =
        fourierZeroSet (intDiracMeasure (D.longOddSet.image (Nat.cast : ℕ → ℤ))) := by
      rw [← hBeq, fourierZeroSet_intDiracMeasure_image_add]
    rw [hZA, hZB, Set.union_comm, disjoint_comm]
    exact ⟨hunion_long, fourierZeroSet_long_disjoint D⟩

private def realVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ r)

@[simp] private lemma realVec_apply (r : ℝ) (i : Fin 1) : realVec r i = r := rfl

private def longSpectrumFinset {N : ℕ} (D : LongDecomposition N) (S : Finset (Fin D.k)) :
    Finset (EuclideanSpace ℝ (Fin 1)) :=
  (Fintype.piFinset fun j : S ↦ natPrefixSet (D.digits j.1)).image
    fun c ↦ realVec (∑ j : S, (c j : ℝ) / (D.prefixProd j.1 : ℝ))

private lemma longSpectrum_diff_mem_fourierZeroSet {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) {c₁ c₂ : S → ℕ}
    (hc₁ : ∀ j : S, c₁ j < D.digits j.1) (hc₂ : ∀ j : S, c₂ j < D.digits j.1)
    (hne : c₁ ≠ c₂) :
    realVec ((∑ j : S, (c₁ j : ℝ) / (D.prefixProd j.1 : ℝ)) -
        (∑ j : S, (c₂ j : ℝ) / (D.prefixProd j.1 : ℝ))) ∈
      fourierZeroSet (intDiracMeasure ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ))) := by
  classical
  let diffS : Finset S := Finset.univ.filter fun j : S ↦ c₁ j ≠ c₂ j
  have hdiff_ne : diffS.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext j
    by_contra hj
    have : j ∈ diffS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hemp] at this; exact Finset.notMem_empty j this
  let j₀ : S := diffS.max' hdiff_ne
  have hj₀_mem : j₀ ∈ diffS := Finset.max'_mem diffS hdiff_ne
  have hj₀_ne : c₁ j₀ ≠ c₂ j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_max : ∀ j : S, j₀ < j → c₁ j = c₂ j := fun j hgt ↦ by
    by_contra hj
    exact not_lt_of_ge (Finset.le_max' diffS j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)) hgt
  have hquot : ∀ j : S, j < j₀ →
      ∃ q : ℕ, D.prefixProd j₀.1 = D.prefixProd j.1 * (D.digits j₀.1 * q) := fun j hlt ↦ by
    obtain ⟨q, hq⟩ := D.prefixProd_mul_digits_dvd_prefixProd_of_lt hlt
    exact ⟨q, by rw [hq]; ring⟩
  let qFun : S → ℕ := fun j ↦
    if hj : j < j₀ then Classical.choose (hquot j hj) else 0
  have hqFun_spec : ∀ j : S, (hj : j < j₀) →
      D.prefixProd j₀.1 = D.prefixProd j.1 * (D.digits j₀.1 * qFun j) := fun j hj ↦ by
    dsimp only [qFun]; rw [dite_eq_left hj]; exact Classical.choose_spec (hquot j hj)
  let tailInt : ℤ := ∑ j ∈ Finset.univ.filter (fun j : S ↦ j < j₀),
    ((c₁ j : ℤ) - (c₂ j : ℤ)) * (qFun j : ℤ)
  let z : ℤ := ((c₁ j₀ : ℤ) - (c₂ j₀ : ℤ)) + (D.digits j₀.1 : ℤ) * tailInt
  rw [fourierZeroSet_intDiracMeasure_partialSumSet]
  simp only [Set.mem_ofPred_eq, realVec_apply]
  refine ⟨j₀.1, j₀.2, z, ?_, ?_⟩
  · intro hdvd
    have hdiff_dvd : (D.digits j₀.1 : ℤ) ∣ (c₁ j₀ : ℤ) - (c₂ j₀ : ℤ) := by
      have hsub := dvd_sub hdvd (dvd_mul_right (D.digits j₀.1 : ℤ) tailInt)
      simpa [z] using hsub
    have hlt1 := hc₁ j₀
    have hlt2 := hc₂ j₀
    have hd_pos : 0 < (D.digits j₀.1 : ℤ) :=
      Nat.cast_pos.mpr (lt_trans zero_lt_one (D.digits_gt_one j₀.1))
    obtain ⟨r, hr⟩ := hdiff_dvd
    have hr_ne : r ≠ 0 := by
      rintro rfl
      simp only [mul_zero, sub_eq_zero, Nat.cast_inj] at hr
      exact hj₀_ne hr
    rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
    · have hle : (D.digits j₀.1 : ℤ) * r ≤ (D.digits j₀.1 : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega : r ≤ -1) hd_pos.le
      omega
    · have hle : (D.digits j₀.1 : ℤ) * 1 ≤ (D.digits j₀.1 : ℤ) * r :=
        mul_le_mul_of_nonneg_left (by omega : 1 ≤ r) hd_pos.le
      omega
  · have hm₀_pos : (0 : ℝ) < (D.prefixProd j₀.1 : ℝ) :=
      Nat.cast_pos.mpr (D.prefixProd_pos j₀.1)
    rw [eq_div_iff hm₀_pos.ne', ← Finset.sum_sub_distrib]
    have hzero_gt : ∀ j ∈ (Finset.univ : Finset S),
        j ∉ insert j₀ (Finset.univ.filter fun j : S ↦ j < j₀) →
        ((c₁ j : ℝ) / (D.prefixProd j.1 : ℝ) - (c₂ j : ℝ) / (D.prefixProd j.1 : ℝ)) = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hj
      have hgt : j₀ < j := lt_of_le_of_ne hj.2 (Ne.symm hj.1)
      rw [hj₀_max j hgt, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero_gt,
      Finset.sum_insert (by simp), add_mul, sub_mul,
      div_mul_cancel₀ _ hm₀_pos.ne', div_mul_cancel₀ _ hm₀_pos.ne']
    dsimp only [z]
    push_cast
    congr 1
    rw [Finset.sum_mul, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < j₀ := (Finset.mem_filter.mp hj).2
    have hq_nat := hqFun_spec j hj_lt
    have hq_real : ((D.prefixProd j₀.1 : ℕ) : ℝ) =
        ((D.prefixProd j.1 : ℕ) : ℝ) * (((D.digits j₀.1 : ℕ) : ℝ) * (qFun j : ℝ)) := by
      exact_mod_cast hq_nat
    have hmj_ne : ((D.prefixProd j.1 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (D.prefixProd_pos j.1).ne'
    rw [← sub_div, hq_real, ← mul_assoc, div_mul_cancel₀ _ hmj_ne]
    push_cast; ring

private lemma longSpectrumFinset_injOn {N : ℕ} (D : LongDecomposition N) (S : Finset (Fin D.k)) :
    Set.InjOn (fun c : S → ℕ ↦ realVec (∑ j : S, (c j : ℝ) / (D.prefixProd j.1 : ℝ)))
      (Fintype.piFinset fun j : S ↦ natPrefixSet (D.digits j.1)) := by
  intro c₁ hc₁ c₂ hc₂ heq
  by_contra hne
  simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_natPrefixSet_iff] at hc₁ hc₂
  have hmem := longSpectrum_diff_mem_fourierZeroSet D S hc₁ hc₂ hne
  have hdiff0 : realVec ((∑ j : S, (c₁ j : ℝ) / (D.prefixProd j.1 : ℝ)) -
      (∑ j : S, (c₂ j : ℝ) / (D.prefixProd j.1 : ℝ))) = 0 := by
    have h0 : (∑ j : S, (c₁ j : ℝ) / (D.prefixProd j.1 : ℝ)) =
        ∑ j : S, (c₂ j : ℝ) / (D.prefixProd j.1 : ℝ) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    ext i
    rw [realVec_apply, h0, sub_self]
    rfl
  rw [hdiff0] at hmem
  have hne_img : ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_image_of_injective _ Nat.cast_injective,
      LongDecomposition.card_partialSumSet]
    exact Finset.prod_pos fun j _ ↦ lt_trans zero_lt_one (D.digits_gt_one j)
  have : NeZero (intDiracMeasure ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ))) :=
    neZero_intDiracMeasure_of_nonempty hne_img
  exact zero_notMem_fourierZeroSet _ hmem

private lemma isSpectrumOf_intDiracMeasure_of_card_eq {A : Finset ℤ} (hA : A.Nonempty)
    {Λ : Finset (EuclideanSpace ℝ (Fin 1))} (hcard : Λ.card = A.card)
    (horth : IsExpOrthogonalSet (intDiracMeasure A) (Λ : Set (EuclideanSpace ℝ (Fin 1)))) :
    IsSpectrumOf (intDiracMeasure A) (Λ : Set (EuclideanSpace ℝ (Fin 1))) := by
  classical
  have : NeZero (intDiracMeasure A) := neZero_intDiracMeasure_of_nonempty hA
  rw [isSpectrumOf_iff]
  refine ⟨NeZero.ne _, Λ.countable_toSet, horth, ?_⟩
  let μ := intDiracMeasure A
  let Φ : Lp ℂ 2 μ →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun f a ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (intVec a.1)
      map_add' := fun f g ↦ funext fun a ↦ by
        have hae := Lp.coeFn_add f g
        rw [Filter.EventuallyEq, ae_iff] at hae
        have hmem_zero : intVec a.1 ∉ {x | (f + g : _ → ℂ) x ≠ (f : _ → ℂ) x + (g : _ → ℂ) x} := by
          intro hbad
          have hpos : (0 : ℝ≥0∞) < μ {x | (f + g : _ → ℂ) x ≠ (f : _ → ℂ) x + (g : _ → ℂ) x} := by
            calc (0 : ℝ≥0∞) < Measure.dirac (intVec a.1)
                  {x | (f + g : _ → ℂ) x ≠ (f : _ → ℂ) x + (g : _ → ℂ) x} := by
                    rw [Measure.dirac_apply_of_mem hbad]
                    exact zero_lt_one
              _ ≤ μ {x | (f + g : _ → ℂ) x ≠ (f : _ → ℂ) x + (g : _ → ℂ) x} := by
                    dsimp only [μ, intDiracMeasure]
                    rw [diracFinsetMeasure_apply]
                    exact Finset.single_le_sum (f := fun x ↦ Measure.dirac x _)
                      (fun _ _ ↦ zero_le) (Finset.mem_image_of_mem intVec a.2)
          exact hpos.ne' hae
        simp only [Set.mem_ofPred_eq, not_not] at hmem_zero
        exact hmem_zero
      map_smul' := fun c f ↦ funext fun a ↦ by
        have hae := Lp.coeFn_smul c f
        rw [Filter.EventuallyEq, ae_iff] at hae
        have hmem_zero : intVec a.1 ∉ {x | (c • f : _ → ℂ) x ≠ c • (f : _ → ℂ) x} := by
          intro hbad
          have hpos : (0 : ℝ≥0∞) < μ {x | (c • f : _ → ℂ) x ≠ c • (f : _ → ℂ) x} := by
            calc (0 : ℝ≥0∞) < Measure.dirac (intVec a.1)
                  {x | (c • f : _ → ℂ) x ≠ c • (f : _ → ℂ) x} := by
                    rw [Measure.dirac_apply_of_mem hbad]
                    exact zero_lt_one
              _ ≤ μ {x | (c • f : _ → ℂ) x ≠ c • (f : _ → ℂ) x} := by
                    dsimp only [μ, intDiracMeasure]
                    rw [diracFinsetMeasure_apply]
                    exact Finset.single_le_sum (f := fun x ↦ Measure.dirac x _)
                      (fun _ _ ↦ zero_le) (Finset.mem_image_of_mem intVec a.2)
          exact hpos.ne' hae
        simp only [Set.mem_ofPred_eq, not_not] at hmem_zero
        exact hmem_zero }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    apply Lp.ext
    rw [Filter.EventuallyEq, ae_iff]
    dsimp only [μ, intDiracMeasure]
    rw [diracFinsetMeasure_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have hfa : (f : _ → ℂ) (intVec a) = 0 := congrFun hf ⟨a, ha⟩
    have h0a : ((0 : Lp ℂ 2 μ) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ] 0 := Lp.coeFn_zero ℂ 2 μ
    rw [Filter.EventuallyEq, ae_iff] at h0a
    have hzero_at : ((0 : Lp ℂ 2 μ) : EuclideanSpace ℝ (Fin 1) → ℂ) (intVec a) = 0 := by
      by_contra hne0
      have hmem0 : intVec a ∈
          {y | ¬((0 : Lp ℂ 2 μ) : _ → ℂ) y = (0 : EuclideanSpace ℝ (Fin 1) → ℂ) y} := by
        simp at hne0
      have hpos : (0 : ℝ≥0∞) <
          μ {y | ¬((0 : Lp ℂ 2 μ) : _ → ℂ) y = (0 : EuclideanSpace ℝ (Fin 1) → ℂ) y} := by
        calc (0 : ℝ≥0∞) < Measure.dirac (intVec a)
              {y | ¬((0 : Lp ℂ 2 μ) : _ → ℂ) y = (0 : EuclideanSpace ℝ (Fin 1) → ℂ) y} := by
                rw [Measure.dirac_apply_of_mem hmem0]
                exact zero_lt_one
          _ ≤ μ {y | ¬((0 : Lp ℂ 2 μ) : _ → ℂ) y = (0 : EuclideanSpace ℝ (Fin 1) → ℂ) y} := by
                dsimp only [μ, intDiracMeasure]
                rw [diracFinsetMeasure_apply]
                exact Finset.single_le_sum (f := fun x ↦ Measure.dirac x _)
                  (fun _ _ ↦ zero_le) (Finset.mem_image_of_mem intVec ha)
      exact hpos.ne' h0a
    rw [Measure.dirac_apply]
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_not]
    exact hfa.trans hzero_at.symm
  have : FiniteDimensional ℂ (Lp ℂ 2 μ) := Module.Finite.of_injective Φ hΦ_inj
  have hfinrank_le : Module.finrank ℂ (Lp ℂ 2 μ) ≤ A.card := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hΦ_inj
  let c : ℝ := (μ.real Set.univ).sqrt
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by
    dsimp only [μ]; rw [intDiracMeasure_real_univ]; exact Nat.cast_pos.mpr hA.card_pos)
  let e : Λ → Lp ℂ 2 μ := fun l ↦ ((c : ℂ)⁻¹) • expFuncLp μ l.1
  have horth_e : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro l₁ l₂
    by_cases heq : l₁ = l₂
    · subst heq
      simp only [e, ↓reduceIte, inner_smul_left, inner_smul_right, inner_expFuncLp, sub_self,
        MeasureTheory.fourierMeasure_zero, map_inv₀, Complex.conj_ofReal]
      have hsq : (μ.real Set.univ : ℂ) = (c : ℂ) * (c : ℂ) := by
        dsimp only [c]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      rw [hsq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'),
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
    · simp only [e, heq, ↓reduceIte, inner_smul_left, inner_smul_right, inner_expFuncLp]
      rw [horth l₁.1 (Finset.mem_coe.mpr l₁.2) l₂.1 (Finset.mem_coe.mpr l₂.2)
        (fun hv ↦ heq (Subtype.ext hv)), mul_zero, mul_zero]
  have hspan_eq : Submodule.span ℂ (Set.range e) =
      Submodule.span ℂ (Set.range fun l : (Λ : Set (EuclideanSpace ℝ (Fin 1))) ↦
        expFuncLp μ l.1) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨l, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l.1, Finset.mem_coe.mpr l.2⟩, rfl⟩)
    · change expFuncLp μ l.1 ∈ Submodule.span ℂ (Set.range e)
      rw [show expFuncLp μ l.1 = (c : ℂ) • e ⟨l.1, Finset.mem_coe.mp l.2⟩ by
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l.1, Finset.mem_coe.mp l.2⟩, rfl⟩)
  have hfinrank_span : Module.finrank ℂ (Submodule.span ℂ (Set.range e)) = A.card := by
    rw [finrank_span_eq_card horth_e.linearIndependent, Fintype.card_coe, hcard]
  have htop : Submodule.span ℂ (Set.range e) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (hfinrank_span ▸ hfinrank_le))
  rw [← hspan_eq, htop]
  exact eq_top_iff.mpr (Submodule.le_topologicalClosure ⊤)

private lemma isSpectrumOf_longPartialSumSet {N : ℕ} (D : LongDecomposition N)
    (S : Finset (Fin D.k)) :
    IsSpectrumOf (intDiracMeasure ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ)))
      (longSpectrumFinset D S : Set (EuclideanSpace ℝ (Fin 1))) ∧
    (longSpectrumFinset D S).card = (D.partialSumSet S).card ∧
    ∀ ξ ∈ longSpectrumFinset D S, ∃ z : ℤ, ξ 0 = (z : ℝ) / (N : ℝ) := by
  have hcard_eq : (longSpectrumFinset D S).card = (D.partialSumSet S).card := by
    rw [longSpectrumFinset, Finset.card_image_of_injOn (longSpectrumFinset_injOn D S),
      Fintype.card_piFinset, Finset.univ_eq_attach, LongDecomposition.card_partialSumSet]
    simp [Finset.prod_attach S (fun j ↦ D.digits j)]
  have hcard_img : ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ)).card = (D.partialSumSet S).card :=
    Finset.card_image_of_injective _ Nat.cast_injective
  have hne : ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ)).Nonempty := by
    rw [← Finset.card_pos, hcard_img, LongDecomposition.card_partialSumSet]
    exact Finset.prod_pos fun j _ ↦ lt_trans zero_lt_one (D.digits_gt_one j)
  have horth : IsExpOrthogonalSet
      (intDiracMeasure ((D.partialSumSet S).image (Nat.cast : ℕ → ℤ)))
      (longSpectrumFinset D S : Set (EuclideanSpace ℝ (Fin 1))) := by
    rintro _ h1 _ h2 hne_pt
    rw [Finset.mem_coe, longSpectrumFinset, Finset.mem_image] at h1 h2
    rcases h1 with ⟨c₁, hc₁, rfl⟩
    rcases h2 with ⟨c₂, hc₂, rfl⟩
    simp only [Fintype.mem_piFinset, mem_natPrefixSet_iff] at hc₁ hc₂
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne_pt
      (congrArg (fun x : S → ℕ ↦ realVec (∑ j : S, (x j : ℝ) / (D.prefixProd j.1 : ℝ))) h)
    have hdiff_eq : realVec (∑ j : S, (c₁ j : ℝ) / (D.prefixProd j.1 : ℝ)) -
        realVec (∑ j : S, (c₂ j : ℝ) / (D.prefixProd j.1 : ℝ)) =
        realVec ((∑ j : S, (c₁ j : ℝ) / (D.prefixProd j.1 : ℝ)) -
          (∑ j : S, (c₂ j : ℝ) / (D.prefixProd j.1 : ℝ))) := by
      ext i; simp
    rw [hdiff_eq]
    exact longSpectrum_diff_mem_fourierZeroSet D S hc₁ hc₂ hc_ne
  refine ⟨isSpectrumOf_intDiracMeasure_of_card_eq hne (hcard_eq.trans hcard_img.symm) horth,
    hcard_eq, ?_⟩
  intro ξ hξ
  rw [longSpectrumFinset, Finset.mem_image] at hξ
  rcases hξ with ⟨c, _, rfl⟩
  rw [realVec_apply]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [← D.prod_eq]
    exact Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ lt_trans zero_lt_one (D.digits_gt_one j))
  let q : S → ℕ := fun j ↦ Classical.choose (D.prefixProd_dvd_prod j.1)
  have hq : ∀ j : S, N = D.prefixProd j.1 * q j := fun j ↦
    Classical.choose_spec (D.prefixProd_dvd_prod j.1)
  refine ⟨∑ j : S, (c j : ℤ) * (q j : ℤ), ?_⟩
  rw [eq_div_iff hN_pos.ne', Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq_real : (N : ℝ) = (D.prefixProd j.1 : ℝ) * (q j : ℝ) := by exact_mod_cast hq j
  have hmj_ne : (D.prefixProd j.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (D.prefixProd_pos j.1).ne'
  rw [hq_real, ← mul_assoc, div_mul_cancel₀ _ hmj_ne]
  push_cast; ring

/-- **Explicit finite spectrum for a complementary pair factor**
(`\eqref{LambdaA}`–`\eqref{LambdaB}`). If $(A, B)$ is a complementary pair for $N \ge 1$, then
$\delta_A$ admits a finite spectrum $\Lambda_A \subseteq \frac{1}{N}\mathbb{Z}$ with
$|\Lambda_A| = |A|$. -/
theorem exists_finset_spectrum_intDiracMeasure_of_isComplementaryPair {N : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    ∃ Λ_A : Finset (EuclideanSpace ℝ (Fin 1)),
      Λ_A.card = A.card ∧
      (∀ ξ ∈ Λ_A, ∃ z : ℤ, ξ 0 = (z : ℝ) / (N : ℝ)) ∧
      IsSpectrumOf (intDiracMeasure A) (Λ_A : Set (EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨c, D, hcases⟩ := exists_longDecomposition_of_isComplementaryPair hN hAB
  have hshift_spec : ∀ (P : Finset ℕ) (Λ : Set (EuclideanSpace ℝ (Fin 1))),
      A.image (· - c) = P.image (Nat.cast : ℕ → ℤ) →
      IsSpectrumOf (intDiracMeasure (P.image (Nat.cast : ℕ → ℤ))) Λ →
      IsSpectrumOf (intDiracMeasure A) Λ := by
    intro P Λ hAP hΛ
    have hmeas_eq : intDiracMeasure A =
        (intDiracMeasure (P.image (Nat.cast : ℕ → ℤ))).map (· + intVec c) := by
      have himg : A = (A.image (· - c)).image (· + c) := by
        ext x
        simp only [Finset.mem_image]
        exact ⟨fun hx ↦ ⟨x - c, ⟨x, hx, rfl⟩, sub_add_cancel x c⟩,
          by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha⟩
      rw [himg, hAP, intDiracMeasure_image_add]
    rw [hmeas_eq]
    exact hΛ.map_add_const (intVec c)
  rcases hcases with ⟨hAeq, _⟩ | ⟨hAeq, _⟩
  · let Sodd := Finset.univ.filter fun j : Fin D.k ↦ Odd j.1
    obtain ⟨hspec, hcard, hgrid⟩ := isSpectrumOf_longPartialSumSet D Sodd
    have hcardA : (longSpectrumFinset D Sodd).card = A.card := by
      have hc1 : (A.image (· - c)).card = A.card :=
        Finset.card_image_of_injective _ sub_left_injective
      have hc2 : (D.longOddSet.image (Nat.cast : ℕ → ℤ)).card = D.longOddSet.card :=
        Finset.card_image_of_injective _ Nat.cast_injective
      rw [hcard, ← LongDecomposition.longOddSet_def, ← hc2, ← hAeq, hc1]
    exact ⟨longSpectrumFinset D Sodd, hcardA, hgrid, hshift_spec D.longOddSet _ hAeq hspec⟩
  · let Seven := Finset.univ.filter fun j : Fin D.k ↦ Even j.1
    obtain ⟨hspec, hcard, hgrid⟩ := isSpectrumOf_longPartialSumSet D Seven
    have hcardA : (longSpectrumFinset D Seven).card = A.card := by
      have hc1 : (A.image (· - c)).card = A.card :=
        Finset.card_image_of_injective _ sub_left_injective
      have hc2 : (D.longEvenSet.image (Nat.cast : ℕ → ℤ)).card = D.longEvenSet.card :=
        Finset.card_image_of_injective _ Nat.cast_injective
      rw [hcard, ← LongDecomposition.longEvenSet_def, ← hc2, ← hAeq, hc1]
    exact ⟨longSpectrumFinset D Seven, hcardA, hgrid, hshift_spec D.longEvenSet _ hAeq hspec⟩

/-- **Explicit spectrum in $\frac{1}{N}\mathbb{Z}$ for a complementary pair factor
(`\eqref{LambdaA}`–`\eqref{LambdaB}`).** -/
theorem exists_spectrum_intDiracMeasure_of_isComplementaryPair {N : ℕ} {A B : Finset ℤ}
    (hN : 1 ≤ N) (hAB : IsComplementaryPair N A B) :
    ∃ Λ_A ⊆ {ξ : EuclideanSpace ℝ (Fin 1) | ∃ z : ℤ, ξ 0 = (z : ℝ) / (N : ℝ)},
      IsSpectrumOf (intDiracMeasure A) Λ_A := by
  obtain ⟨Λ_A, _, hgrid, hspec⟩ :=
    exists_finset_spectrum_intDiracMeasure_of_isComplementaryPair hN hAB
  exact ⟨(Λ_A : Set _), fun ξ hξ ↦ hgrid ξ hξ, hspec⟩

end ComplementaryPairFourier

/-! ### 4. Completeness of direct-sum frequencies under packing convolutions (Lemma 3.2) -/

private lemma convFinsetDirac_piece_mem_span {n : ℕ}
    {ϱ μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure ϱ] [IsFiniteMeasure μ] [NeZero μ]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : IsSpectrumOf ϱ Λ)
    {T : Finset (EuclideanSpace ℝ (Fin n))}
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (e_sigma : ((_ : T) × Λ) ≃ Γ)
    (he_sigma : ∀ (t : T) (l : Λ), (e_sigma ⟨t, l⟩).1 = l.1 + t.1)
    (hcard_mass : (T.card : ℝ) * ϱ.real Set.univ = μ.real Set.univ)
    (horth : IsExpOrthogonalSet μ Γ)
    {d : EuclideanSpace ℝ (Fin n)}
    (hS_meas : MeasurableSet (Measure.support (ϱ.map (· + d))))
    (hμ_restrict : μ.restrict (Measure.support (ϱ.map (· + d))) = ϱ.map (· + d))
    (f : Lp ℂ 2 μ) :
    let S_d := Measure.support (ϱ.map (· + d))
    let hf_mem : MemLp (S_d.indicator (f : EuclideanSpace ℝ (Fin n) → ℂ)) 2 μ :=
      (Lp.memLp f).indicator hS_meas.nullMeasurableSet
    let cμ : ℝ := (μ.real Set.univ).sqrt
    let e : Γ → Lp ℂ 2 μ := fun γ ↦ ((cμ : ℂ)⁻¹) • expFuncLp μ γ.1
    hf_mem.toLp (S_d.indicator (f : EuclideanSpace ℝ (Fin n) → ℂ)) ∈
      (Submodule.span ℂ (Set.range e)).topologicalClosure := by
  intro S_d hf_mem cμ e
  let fd : Lp ℂ 2 μ := hf_mem.toLp (S_d.indicator (f : EuclideanSpace ℝ (Fin n) → ℂ))
  let f₀ : EuclideanSpace ℝ (Fin n) → ℂ := (f : EuclideanSpace ℝ (Fin n) → ℂ)
  let ϱd : Measure (EuclideanSpace ℝ (Fin n)) := ϱ.map (· + d)
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr (NeZero.ne μ)).ne' (measure_ne_top μ Set.univ)
  have huniv_ϱd : ϱd Set.univ = ϱ Set.univ := by
    dsimp only [ϱd]
    rw [Measure.map_apply (measurable_add_const d) MeasurableSet.univ, Set.preimage_univ]
  have : IsFiniteMeasure ϱd := ⟨huniv_ϱd ▸ measure_lt_top ϱ Set.univ⟩
  have : NeZero ϱd := ⟨fun h0 ↦
    hΛ.ne_zero (Measure.measure_univ_eq_zero.mp (by rw [← huniv_ϱd, h0]; simp))⟩
  have hmem_ϱd : MemLp f₀ 2 ϱd := by
    dsimp only [ϱd]
    rw [← hμ_restrict]
    exact (Lp.memLp f).restrict _
  let hd_lp : Lp ℂ 2 ϱd := hmem_ϱd.toLp f₀
  have hnorm_eq : ‖fd‖ ^ 2 = ‖hd_lp‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) fd,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) hd_lp, L2.inner_def, L2.inner_def]
    congr 1
    have h1 : (∫ x, ⟪(fd : _ → ℂ) x, (fd : _ → ℂ) x⟫_ℂ ∂μ) =
        ∫ x, ⟪S_d.indicator f₀ x, S_d.indicator f₀ x⟫_ℂ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp] with x hx
      rw [hx]
    have h2 : (∫ x, ⟪S_d.indicator f₀ x, S_d.indicator f₀ x⟫_ℂ ∂μ) =
        ∫ x, ⟪f₀ x, f₀ x⟫_ℂ ∂ϱd := by
      have hind : (fun x ↦ ⟪S_d.indicator f₀ x, S_d.indicator f₀ x⟫_ℂ) =
          S_d.indicator (fun x ↦ ⟪f₀ x, f₀ x⟫_ℂ) := by
        ext x; by_cases hx : x ∈ S_d <;> simp [hx]
      rw [hind, integral_indicator hS_meas]
      dsimp only [S_d, ϱd]
      rw [hμ_restrict]
    have h3 : (∫ x, ⟪(hd_lp : _ → ℂ) x, (hd_lp : _ → ℂ) x⟫_ℂ ∂ϱd) =
        ∫ x, ⟪f₀ x, f₀ x⟫_ℂ ∂ϱd := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_ϱd.coeFn_toLp] with x hx
      rw [hx]
    rw [h1, h2, h3]
  have hinner_eq : ∀ γ : EuclideanSpace ℝ (Fin n),
      ⟪fd, expFuncLp μ γ⟫_ℂ = ⟪hd_lp, expFuncLp ϱd γ⟫_ℂ := fun γ ↦ by
    rw [L2.inner_def, L2.inner_def]
    have h1 : (∫ x, ⟪(fd : _ → ℂ) x, (expFuncLp μ γ : _ → ℂ) x⟫_ℂ ∂μ) =
        ∫ x, ⟪S_d.indicator f₀ x, expFunc γ x⟫_ℂ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp, expFuncLp_ae_eq μ γ] with x hx1 hx2
      rw [hx1, hx2]
    have h2 : (∫ x, ⟪S_d.indicator f₀ x, expFunc γ x⟫_ℂ ∂μ) =
        ∫ x, ⟪f₀ x, expFunc γ x⟫_ℂ ∂ϱd := by
      have hind : (fun x ↦ ⟪S_d.indicator f₀ x, expFunc γ x⟫_ℂ) =
          S_d.indicator (fun x ↦ ⟪f₀ x, expFunc γ x⟫_ℂ) := by
        ext x; by_cases hx : x ∈ S_d <;> simp [hx]
      rw [hind, integral_indicator hS_meas]
      dsimp only [S_d, ϱd]
      rw [hμ_restrict]
    have h3 : (∫ x, ⟪(hd_lp : _ → ℂ) x, (expFuncLp ϱd γ : _ → ℂ) x⟫_ℂ ∂ϱd) =
        ∫ x, ⟪f₀ x, expFunc γ x⟫_ℂ ∂ϱd := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_ϱd.coeFn_toLp, expFuncLp_ae_eq ϱd γ] with x hx1 hx2
      rw [hx1, hx2]
    rw [h1, h2, h3]
  have hhasSum_t : ∀ t : T,
      HasSum (fun l : Λ ↦ ‖⟪fd, expFuncLp μ (e_sigma ⟨t, l⟩).1⟫_ℂ‖ ^ 2)
        (ϱ.real Set.univ * ‖fd‖ ^ 2) := fun t ↦ by
    have hspec_t : IsSpectrumOf ϱd ((· + t.1) '' Λ) :=
      (hΛ.map_add_const d).image_add_right t.1
    have hp := ((isSpectrumOf_iff_parseval ϱd ((· + t.1) '' Λ)).mp hspec_t).2 hd_lp
    let et : Λ ≃ ((· + t.1) '' Λ) :=
      Equiv.Set.image (· + t.1) Λ (add_left_injective t.1)
    rw [← et.hasSum_iff] at hp
    have hreal_ϱd : ϱd.real Set.univ = ϱ.real Set.univ := by simp [Measure.real_def, huniv_ϱd]
    rw [hreal_ϱd, ← hnorm_eq] at hp
    refine hp.congr_fun fun l ↦ ?_
    rw [he_sigma t l, hinner_eq]
    rfl
  have hcμ_pos : 0 < cμ := Real.sqrt_pos.mpr hμ_pos
  have horth_e : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro γ₁ γ₂
    by_cases heq : γ₁ = γ₂
    · subst heq
      simp only [e, ↓reduceIte, inner_smul_left, inner_smul_right, inner_expFuncLp, sub_self,
        MeasureTheory.fourierMeasure_zero, map_inv₀, Complex.conj_ofReal]
      have hsq : (μ.real Set.univ : ℂ) = (cμ : ℂ) * (cμ : ℂ) := by
        dsimp only [cμ]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hμ_pos.le]
      rw [hsq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hcμ_pos.ne'),
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hcμ_pos.ne')]
    · simp only [e, heq, ↓reduceIte, inner_smul_left, inner_smul_right, inner_expFuncLp]
      rw [horth γ₁.1 γ₁.2 γ₂.1 γ₂.2 (fun (hv : γ₁.1 = γ₂.1) ↦ heq (Subtype.ext hv)),
        mul_zero, mul_zero]
  have htsum_Γ : (∑' γ : Γ, ‖⟪fd, expFuncLp μ γ.1⟫_ℂ‖ ^ 2) =
      μ.real Set.univ * ‖fd‖ ^ 2 := by
    have hsumm : Summable fun γ : Γ ↦ ‖⟪fd, expFuncLp μ γ.1⟫_ℂ‖ ^ 2 := by
      refine ((horth_e.inner_products_summable fd).mul_left (μ.real Set.univ)).congr fun γ ↦ ?_
      dsimp only [e]
      rw [norm_inner_symm _ fd, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hcμ_pos.le, mul_pow, inv_pow, Real.sq_sqrt hμ_pos.le,
        ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
    have henn : ENNReal.ofReal (∑' γ : Γ, ‖⟪fd, expFuncLp μ γ.1⟫_ℂ‖ ^ 2) =
        ENNReal.ofReal (μ.real Set.univ * ‖fd‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm,
        ← e_sigma.tsum_eq,
        tsum_sigma (fun (t : T) (l : Λ) ↦
          ENNReal.ofReal (‖⟪fd, expFuncLp μ (e_sigma ⟨t, l⟩).1⟫_ℂ‖ ^ 2))]
      have hinner_t : ∀ t : T,
          (∑' l : Λ, ENNReal.ofReal (‖⟪fd, expFuncLp μ (e_sigma ⟨t, l⟩).1⟫_ℂ‖ ^ 2)) =
          ENNReal.ofReal (ϱ.real Set.univ * ‖fd‖ ^ 2) := fun t ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hhasSum_t t).summable,
          (hhasSum_t t).tsum_eq]
      simp_rw [hinner_t]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc, hcard_mass]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)).mp henn
  have htsum_e : (∑' γ : Γ, ‖⟪e γ, fd⟫_ℂ‖ ^ 2) = ‖fd‖ ^ 2 := by
    have hterm : ∀ γ : Γ, ‖⟪e γ, fd⟫_ℂ‖ ^ 2 =
        (μ.real Set.univ)⁻¹ * ‖⟪fd, expFuncLp μ γ.1⟫_ℂ‖ ^ 2 := fun γ ↦ by
      dsimp only [e]
      rw [norm_inner_symm _ fd, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hcμ_pos.le, mul_pow, inv_pow, Real.sq_sqrt hμ_pos.le]
    simp_rw [hterm]
    rw [tsum_mul_left, htsum_Γ, inv_mul_cancel_left₀ hμ_pos.ne']
  let K : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ (Set.range e)).topologicalClosure
  let p : Lp ℂ 2 μ := K.starProjection fd
  have horth_p : ∀ γ : Γ, ⟪e γ, p⟫_ℂ = ⟪e γ, fd⟫_ℂ := fun γ ↦ by
    have heK : e γ ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨γ, rfl⟩)
    have h1 : ⟪p, e γ⟫_ℂ = ⟪fd, e γ⟫_ℂ := by
      simpa [p, K.starProjection_eq_self_iff.mpr heK] using
        Submodule.inner_starProjection_left_eq_right K fd (e γ)
    calc ⟪e γ, p⟫_ℂ = star ⟪p, e γ⟫_ℂ := (inner_conj_symm (e γ) p).symm
      _ = star ⟪fd, e γ⟫_ℂ := congrArg star h1
      _ = ⟪e γ, fd⟫_ℂ := inner_conj_symm (e γ) fd
  have hle_p : ‖fd‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← htsum_e]
    simp_rw [← horth_p]
    exact horth_e.tsum_inner_products_le p
  have hpyth : ‖fd‖ ^ 2 = ‖p‖ ^ 2 + ‖fd - p‖ ^ 2 := by
    have h1 := K.norm_sq_eq_add_norm_sq_starProjection fd
    rwa [Submodule.starProjection_orthogonal_val] at h1
  have hnn : 0 ≤ ‖fd - p‖ ^ 2 := sq_nonneg _
  have hdiff0 : ‖fd - p‖ ^ 2 = 0 := by linarith
  have heq_p : fd = p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  have hfd_mem : fd ∈ K := by
    rw [heq_p]
    exact K.starProjection_apply_mem fd
  exact hfd_mem

/-- **Lemma 3.2 (Completeness of direct-sum frequencies for packing convolutions).**
Let $\varrho$ be a finite Borel measure on $\mathbb{R}^n$ with spectrum $\Lambda$, let
$D \subseteq \mathbb{R}^n$ be a nonempty finite set whose translates $(\mathrm{supp}\,\varrho) + d$
are pairwise $\varrho$-disjoint, and let $T \subseteq \mathbb{R}^n$ be a finite set with
$|T| = |D|$ such that $\Lambda + T$ is a direct sum and $E(\Lambda + T)$ is orthogonal in
$L^2(\varrho \ast \delta_D)$. Then $\Lambda + T$ is a spectrum of $\varrho \ast \delta_D$. -/
theorem isSpectrumOf_convFinsetDirac_add {n : ℕ}
    {ϱ : Measure (EuclideanSpace ℝ (Fin n))}
    {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsSpectrumOf ϱ Λ)
    {D : Finset (EuclideanSpace ℝ (Fin n))} (hD : D.Nonempty)
    (hpack : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ →
      (ϱ.map (· + d₁)) (Measure.support (ϱ.map (· + d₂))) = 0)
    {T : Finset (EuclideanSpace ℝ (Fin n))} (hcard : T.card = D.card)
    (hinj : ∀ l₁ ∈ Λ, ∀ t₁ ∈ T, ∀ l₂ ∈ Λ, ∀ t₂ ∈ T,
      l₁ + t₁ = l₂ + t₂ → l₁ = l₂ ∧ t₁ = t₂)
    (horth : IsExpOrthogonalSet (ϱ ∗ diracFinsetMeasure D)
      {γ | ∃ l ∈ Λ, ∃ t ∈ T, γ = l + t}) :
    IsSpectrumOf (ϱ ∗ diracFinsetMeasure D)
      {γ | ∃ l ∈ Λ, ∃ t ∈ T, γ = l + t} := by
  classical
  have : IsFiniteMeasure ϱ := hΛ.isFiniteMeasure
  have : NeZero ϱ := ⟨hΛ.ne_zero⟩
  let μ := ϱ ∗ diracFinsetMeasure D
  let Γ : Set (EuclideanSpace ℝ (Fin n)) := {γ | ∃ l ∈ Λ, ∃ t ∈ T, γ = l + t}
  have hμ_sum : μ = ∑ d ∈ D, ϱ.map (· + d) := conv_diracFinsetMeasure_eq_sum_map ϱ D
  have hμ_apply : ∀ E : Set (EuclideanSpace ℝ (Fin n)),
      μ E = ∑ d ∈ D, (ϱ.map (· + d)) E := fun E ↦ by
    rw [hμ_sum]
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  have hμ_univ : μ Set.univ = (D.card : ℝ≥0∞) * ϱ Set.univ := by
    rw [hμ_apply]
    have hterm : ∀ d ∈ D, (ϱ.map (· + d)) Set.univ = ϱ Set.univ := fun d _ ↦ by
      rw [Measure.map_apply (measurable_add_const d) MeasurableSet.univ, Set.preimage_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hu := congrArg (fun m : Measure _ ↦ m Set.univ) h0
    rw [hμ_univ, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero,
      Nat.cast_eq_zero, Measure.measure_univ_eq_zero] at hu
    rcases hu with hc | hϱ0
    · exact hD.ne_empty (Finset.card_eq_zero.mp hc)
    · exact hΛ.ne_zero hϱ0
  have : NeZero μ := ⟨hμ_ne⟩
  have hμ_real_univ : μ.real Set.univ = (D.card : ℝ) * ϱ.real Set.univ := by
    simp [Measure.real_def, hμ_univ, ENNReal.toReal_mul]
  have hcard_mass : (T.card : ℝ) * ϱ.real Set.univ = μ.real Set.univ := by
    rw [hcard, hμ_real_univ]
  let S : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun d ↦ Measure.support (ϱ.map (· + d))
  have hS_meas : ∀ d : EuclideanSpace ℝ (Fin n), MeasurableSet (S d) :=
    fun _ ↦ Measure.isClosed_support.measurableSet
  have hμ_restrict : ∀ d ∈ D, μ.restrict (S d) = ϱ.map (· + d) := fun d hd ↦ by
    ext E hE
    rw [Measure.restrict_apply hE, hμ_apply]
    have hsum_single : (∑ d' ∈ D, (ϱ.map (· + d')) (E ∩ S d)) =
        (ϱ.map (· + d)) (E ∩ S d) := by
      refine Finset.sum_eq_single d ?_ (fun h ↦ absurd hd h)
      intro d' hd' hne
      exact le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (hpack d' hd' d hd hne))
        zero_le
    rw [hsum_single]
    have hcompl : (ϱ.map (· + d)) (E \ S d) = 0 := by
      rw [Set.sdiff_eq]
      exact le_antisymm
        ((measure_mono Set.inter_subset_right).trans_eq (ϱ.map (· + d)).measure_compl_support)
        zero_le
    have hunion := measure_inter_add_sdiff E (hS_meas d) (μ := ϱ.map (· + d))
    rw [hcompl, add_zero] at hunion
    exact hunion
  have hμ_compl_union : μ ((⋃ d ∈ D, S d)ᶜ) = 0 := by
    rw [hμ_apply]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hsub : (⋃ d' ∈ D, S d')ᶜ ⊆ (S d)ᶜ :=
      Set.compl_subset_compl.mpr (Set.subset_biUnion_of_mem hd)
    exact le_antisymm
      ((measure_mono hsub).trans_eq (ϱ.map (· + d)).measure_compl_support) zero_le
  have hμ_inter_zero : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → μ (S d₁ ∩ S d₂) = 0 := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [hμ_apply]
    refine Finset.sum_eq_zero fun d' hd' ↦ ?_
    by_cases hd'1 : d' = d₁
    · subst hd'1
      exact le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (hpack d' hd₁ d₂ hd₂ hne))
        zero_le
    · exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (hpack d' hd' d₁ hd₁ hd'1))
        zero_le
  let cμ : ℝ := (μ.real Set.univ).sqrt
  have hcμ_pos : 0 < cμ := Real.sqrt_pos.mpr
    (ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ_ne).ne' (measure_ne_top μ Set.univ))
  let e : Γ → Lp ℂ 2 μ := fun γ ↦ ((cμ : ℂ)⁻¹) • expFuncLp μ γ.1
  let K : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ (Set.range e)).topologicalClosure
  let e_sigma : ((_ : T) × Λ) ≃ Γ :=
    { toFun := fun p ↦ ⟨p.2.1 + p.1.1, ⟨p.2.1, p.2.2, p.1.1, p.1.2, rfl⟩⟩
      invFun := fun γ ↦
        ⟨⟨Classical.choose (Classical.choose_spec γ.2).2,
            (Classical.choose_spec (Classical.choose_spec γ.2).2).1⟩,
          ⟨Classical.choose γ.2, (Classical.choose_spec γ.2).1⟩⟩
      left_inv := fun p ↦ by
        rcases p with ⟨⟨t, ht⟩, ⟨l, hl⟩⟩
        have hspec := (Classical.choose_spec
          (Classical.choose_spec (⟨l + t, ⟨l, hl, t, ht, rfl⟩⟩ : Γ).2).2).2
        have h1 := (Classical.choose_spec (⟨l + t, ⟨l, hl, t, ht, rfl⟩⟩ : Γ).2).1
        have h2 := (Classical.choose_spec
          (Classical.choose_spec (⟨l + t, ⟨l, hl, t, ht, rfl⟩⟩ : Γ).2).2).1
        obtain ⟨hl_eq, ht_eq⟩ := hinj _ h1 _ h2 l hl t ht hspec.symm
        exact Sigma.ext (Subtype.ext ht_eq) (heq_of_eq (Subtype.ext hl_eq))
      right_inv := fun γ ↦ Subtype.ext
        (Classical.choose_spec (Classical.choose_spec γ.2).2).2.symm }
  have hdense_e : K = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    let f₀ : EuclideanSpace ℝ (Fin n) → ℂ := (f : EuclideanSpace ℝ (Fin n) → ℂ)
    have hf_mem : ∀ d ∈ D, MemLp ((S d).indicator f₀) 2 μ := fun d _ ↦
      (Lp.memLp f).indicator (hS_meas d).nullMeasurableSet
    let fd : D → Lp ℂ 2 μ := fun d ↦ (hf_mem d.1 d.2).toLp ((S d.1).indicator f₀)
    have hf_sum : f = ∑ d : D, fd d := by
      apply Lp.ext
      have hnull : μ ((⋃ d ∈ D, S d)ᶜ ∪
          ⋃ d₁ ∈ D, ⋃ d₂ ∈ D, ⋃ (_ : d₁ ≠ d₂), (S d₁ ∩ S d₂)) = 0 := by
        refine measure_union_null hμ_compl_union ?_
        simp only [← Finset.mem_coe]
        rw [measure_biUnion_null_iff D.countable_toSet]
        intro d₁ hd₁
        rw [measure_biUnion_null_iff D.countable_toSet]
        intro d₂ hd₂
        by_cases hne : d₁ = d₂
        · simp [hne]
        · simp [hne, hμ_inter_zero d₁ (Finset.mem_coe.mp hd₁) d₂ (Finset.mem_coe.mp hd₂) hne]
      have hae_outside : ∀ᵐ x ∂μ,
          x ∉ ((⋃ d ∈ D, S d)ᶜ ∪
            ⋃ d₁ ∈ D, ⋃ d₂ ∈ D, ⋃ (_ : d₁ ≠ d₂), (S d₁ ∩ S d₂)) := by
        simp only [ae_iff, not_not]; exact hnull
      have hcoe_sum : ((∑ d : D, fd d : Lp ℂ 2 μ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[μ]
          fun x ↦ ∑ d : D, (fd d : EuclideanSpace ℝ (Fin n) → ℂ) x := by
        clear hnull hae_outside
        induction (Finset.univ : Finset D) using Finset.induction_on with
        | empty =>
            filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x _
            simp
        | @insert a s ha ih =>
            conv_lhs => rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (fd a) (∑ d ∈ s, fd d), ih] with x hadd hih
            rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      have hae_all : ∀ᵐ x ∂μ, ∀ d : D,
          (fd d : EuclideanSpace ℝ (Fin n) → ℂ) x = (S d.1).indicator f₀ x :=
        ae_all_iff.mpr fun d ↦ (hf_mem d.1 d.2).coeFn_toLp
      filter_upwards [hae_outside, hcoe_sum, hae_all] with x hx hsum_x hfd_x
      have hmem_one : ∃ d₀ ∈ D, x ∈ S d₀ := by
        by_contra hnone
        exact hx (Or.inl fun hu ↦ hnone (by simpa using hu))
      rcases hmem_one with ⟨d₀, hd₀, hxd₀⟩
      have hunique_d : ∀ d ∈ D, x ∈ S d → d = d₀ := fun d hd hxd ↦ by
        by_contra hne
        apply hx
        refine Or.inr (Set.mem_biUnion hd (Set.mem_biUnion hd₀ ?_))
        simp [hne, hxd, hxd₀]
      have hterm_eq : ∀ d : D, (fd d : _ → ℂ) x = if d.1 = d₀ then f₀ x else 0 := fun d ↦ by
        rw [hfd_x d]
        split_ifs with hdd₀
        · exact Set.indicator_of_mem (hdd₀ ▸ hxd₀) _
        · exact Set.indicator_of_notMem (fun hxd ↦ hdd₀ (hunique_d d.1 d.2 hxd)) _
      have hterm_eq' : ∀ d : D,
          (fd d : _ → ℂ) x = if d = ⟨d₀, hd₀⟩ then f₀ x else 0 := fun d ↦ by
        rw [hterm_eq]
        by_cases h : d = ⟨d₀, hd₀⟩
        · simp [h]
        · have h1 : d.1 ≠ d₀ := fun heq ↦ h (Subtype.ext heq)
          simp [h, h1]
      calc f₀ x = ∑ d : D, (fd d : _ → ℂ) x := by
            simp_rw [hterm_eq']
            rw [Finset.sum_ite_eq' Finset.univ (⟨d₀, hd₀⟩ : D) (fun _ ↦ f₀ x)]
            simp
        _ = ((∑ d : D, fd d : Lp ℂ 2 μ) : _ → ℂ) x := hsum_x.symm
    rw [hf_sum]
    refine Submodule.sum_mem K fun d _ ↦ ?_
    exact convFinsetDirac_piece_mem_span hΛ e_sigma (fun _ _ ↦ rfl) hcard_mass horth
      (hS_meas d.1) (hμ_restrict d.1 d.2) f
  have hspan_eq : Submodule.span ℂ (Set.range e) =
      Submodule.span ℂ (Set.range fun γ : Γ ↦ expFuncLp μ γ.1) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨γ, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
    · change expFuncLp μ γ.1 ∈ Submodule.span ℂ (Set.range e)
      rw [show expFuncLp μ γ.1 = (cμ : ℂ) • e γ by
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcμ_pos.ne'), one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
  rw [isSpectrumOf_iff]
  refine ⟨hμ_ne, horth.countable, horth, ?_⟩
  rw [← hspan_eq]
  exact hdense_e

end Papers.arxiv_2607_01500

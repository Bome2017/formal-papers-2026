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

public import PaperLib.NumberTheory.Real.MetallicRatio
public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2604_05010.DigitTile
public import Papers.arxiv_2604_05010.MomentFormula
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Twin Dragon Aspect Ratio $1/\varphi$ and Orientation $-\arctan\varphi$

This module formalizes the headline geometric theorems for the Twin Dragon fractal (`ex:twin-dragon`
and following Gaussian-prime remark in `arXiv:2604.05010`):
defines the Twin Dragon base $\lambda = 1 + i \in \mathbb{Z}[i]$, contraction
$a = (1 - i)/2 = \lambda^{-1}$, digits $t = (-1, 1)$, compact attractor
`Papers.arxiv_2604_05010.twinDragonAttractor`, and self-similar probability measure
`Papers.arxiv_2604_05010.twinDragonMeasure`; establishes homothety conjugacy to the
$\mathbb{Z}[i]$ complete residue system digit tile, nonempty interior, positive planar Lebesgue
measure, the Open Set Condition (`Dynamics.SatisfiesOSC`), exact identification of
`Papers.arxiv_2604_05010.twinDragonMeasure` with normalized planar Lebesgue and two-dimensional
Hausdorff measure on the attractor, the Gaussian-prime norm factorization $(2 + i)(2 - i) = 5$,
covariance matrix $\frac{1}{5}\begin{pmatrix} 2 & -1 \\ -1 & 3 \end{pmatrix}$, sorted
eigenvalues $(1 \mp 1/\sqrt{5})/2$, aspect ratio $1/\varphi$, and principal-axis angle
$-\arctan\varphi$ along $(1, -\varphi)$.

## Main declarations

- `Papers.arxiv_2604_05010.twinDragonBase`,
  `Papers.arxiv_2604_05010.twinDragonContraction`,
  `Papers.arxiv_2604_05010.twinDragonDigits`, `Papers.arxiv_2604_05010.twinDragonRot`,
  `Papers.arxiv_2604_05010.twinDragonPres`,
  `Papers.arxiv_2604_05010.twinDragonAttractor`,
  `Papers.arxiv_2604_05010.twinDragonMeasure`,
  `Papers.arxiv_2604_05010.twinDragonMajorAxisAngle`: Twin Dragon IFS data, attractor, invariant
  measure, and major-axis angle.
- `Papers.arxiv_2604_05010.nonempty_interior_twinDragonAttractor`,
  `Papers.arxiv_2604_05010.volume_twinDragonAttractor_pos`,
  `Papers.arxiv_2604_05010.satisfiesOSC_twinDragonIFS`,
  `Papers.arxiv_2604_05010.twinDragonMeasure_eq_normalizedVolume`,
  `Papers.arxiv_2604_05010.twinDragonMeasure_eq_normalizedHausdorffMeasure_two`: plane-filling
  tile regularity, Open Set Condition, and exact Lebesgue/Hausdorff measure identification.
- `Papers.arxiv_2604_05010.ifsSecondMoment_twinDragon`,
  `Papers.arxiv_2604_05010.ifsEllipticity_twinDragon`,
  `Papers.arxiv_2604_05010.prime_gaussianInt_two_add_I`,
  `Papers.arxiv_2604_05010.complexCovMatrix_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.covMinEigenval_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.covMaxEigenval_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio`,
  `Papers.arxiv_2604_05010.tan_twinDragonMajorAxisAngle`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_twinDragonMeasure_majorAxis`: headline Twin
  Dragon moments, Gaussian-prime origin of $5$, covariance matrix, eigenvalues, $1/\varphi$ aspect
  ratio, and $-\arctan\varphi$ orientation.

## Source correspondence

- `ex:twin-dragon` and following Gaussian-prime remark:
  `Papers.arxiv_2604_05010.twinDragonBase`,
  `Papers.arxiv_2604_05010.twinDragonContraction`,
  `Papers.arxiv_2604_05010.twinDragonDigits`,
  `Papers.arxiv_2604_05010.twinDragonAttractor`,
  `Papers.arxiv_2604_05010.twinDragonMeasure`,
  `Papers.arxiv_2604_05010.satisfiesOSC_twinDragonIFS`,
  `Papers.arxiv_2604_05010.twinDragonMeasure_eq_normalizedVolume`,
  `Papers.arxiv_2604_05010.twinDragonMeasure_eq_normalizedHausdorffMeasure_two`,
  `Papers.arxiv_2604_05010.ifsSecondMoment_twinDragon`,
  `Papers.arxiv_2604_05010.integral_norm_sq_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.ifsEllipticity_twinDragon`,
  `Papers.arxiv_2604_05010.gaussianInt_two_add_I_mul_conj`,
  `Papers.arxiv_2604_05010.prime_gaussianInt_two_add_I`,
  `Papers.arxiv_2604_05010.complexCovMatrix_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.covMinEigenval_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.covMaxEigenval_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_twinDragonMeasure_eq_div`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_twinDragonMeasure_eq_sub_div_two`,
  `Papers.arxiv_2604_05010.sq_measureAspectRatio_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_twinDragonMeasure`,
  `Papers.arxiv_2604_05010.twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio`,
  `Papers.arxiv_2604_05010.tan_twinDragonMajorAxisAngle`,
  `Papers.arxiv_2604_05010.mulVec_complexCovMatrix_twinDragonMeasure_majorAxis`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

open Dynamics

section TwinDragon

open MeasureTheory Set TopologicalSpace Matrix
open scoped Real ENNReal ComplexConjugate

/-- The Gaussian integer base $\lambda = 1 + i \in \mathbb{Z}[i]$ governing the Twin Dragon. -/
@[expose]
def twinDragonBase : GaussianInt := ⟨1, 1⟩
/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonBase`. -/
lemma twinDragonBase_def : twinDragonBase = ⟨1, 1⟩ := rfl
/-- Real coordinate of `Papers.arxiv_2604_05010.twinDragonBase`. -/
@[simp, grind =] lemma twinDragonBase_re : twinDragonBase.re = 1 := rfl
/-- Imaginary coordinate of `Papers.arxiv_2604_05010.twinDragonBase`. -/
@[simp, grind =] lemma twinDragonBase_im : twinDragonBase.im = 1 := rfl

/-- Complex embedding `(twinDragonBase : ℂ) = 1 + i`. -/
@[simp, grind =]
theorem toComplex_twinDragonBase : (twinDragonBase : ℂ) = 1 + Complex.I := by
  rw [twinDragonBase_def, GaussianInt.toComplex_def']; simp

/-- Field norm $\mathbf{N}(1 + i) = 2$ in $\mathbb{Z}[i]$. -/
@[simp, grind =]
theorem norm_twinDragonBase : twinDragonBase.norm = 2 := by decide

/-- The Twin Dragon linear contraction factor $a = (1 - i)/2 \in \mathbb{C}$. -/
@[expose]
noncomputable def twinDragonContraction : ℂ := (1 - Complex.I) / 2
/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonContraction`. -/
lemma twinDragonContraction_def : twinDragonContraction = (1 - Complex.I) / 2 := rfl

/-- Reciprocal identity $a = (1 + i)^{-1}$ relating
`Papers.arxiv_2604_05010.twinDragonContraction` to
`Papers.arxiv_2604_05010.twinDragonBase`. -/
theorem twinDragonContraction_eq_inv_base :
    twinDragonContraction = (twinDragonBase : ℂ)⁻¹ := by
  rw [twinDragonContraction_def, toComplex_twinDragonBase]
  exact (inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_mul_I / 2)).symm

/-- Square of the Twin Dragon contraction: $a^2 = -i / 2$. -/
theorem twinDragonContraction_sq : twinDragonContraction ^ 2 = -Complex.I / 2 := by
  rw [twinDragonContraction_def]; linear_combination Complex.I_mul_I / 4

/-- Complement of the squared contraction: $1 - a^2 = (2 + i) / 2$. -/
theorem one_sub_twinDragonContraction_sq :
    1 - twinDragonContraction ^ 2 = (2 + Complex.I) / 2 := by
  rw [twinDragonContraction_sq]; ring

/-- Squared modulus $\|a\|^2 = 1 / 2$ of `Papers.arxiv_2604_05010.twinDragonContraction`. -/
@[simp, grind =]
theorem norm_sq_twinDragonContraction : ‖twinDragonContraction‖ ^ 2 = 1 / 2 := by
  rw [← Complex.normSq_eq_norm_sq, twinDragonContraction_def]; simp [Complex.normSq_apply]; norm_num

/-- Strict positivity $0 < \|a\|$ of `Papers.arxiv_2604_05010.twinDragonContraction`. -/
theorem norm_twinDragonContraction_pos : 0 < ‖twinDragonContraction‖ := by
  by_contra! hle
  have h0 : ‖twinDragonContraction‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hsq := norm_sq_twinDragonContraction
  rw [h0] at hsq; norm_num at hsq

/-- Strict contractivity $\|a\| < 1$ of `Papers.arxiv_2604_05010.twinDragonContraction`. -/
theorem norm_twinDragonContraction_lt_one : ‖twinDragonContraction‖ < 1 := by
  have hsq : ‖twinDragonContraction‖ ^ 2 < 1 := by
    rw [norm_sq_twinDragonContraction]; norm_num
  nlinarith [norm_nonneg twinDragonContraction]

/-- Exact modulus $\|1 - a^2\| = \sqrt{5} / 2$ for
`Papers.arxiv_2604_05010.twinDragonContraction`. -/
theorem norm_one_sub_twinDragonContraction_sq :
    ‖1 - twinDragonContraction ^ 2‖ = √5 / 2 := by
  have hsq : ‖1 - twinDragonContraction ^ 2‖ ^ 2 = (√5 / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, one_sub_twinDragonContraction_sq]
    simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hs5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [norm_nonneg (1 - twinDragonContraction ^ 2)]

/-- Symmetric centered digit family $t = (-1, 1)$ of the Twin Dragon on `Fin 2`. -/
@[expose]
def twinDragonDigits : Fin 2 → ℂ := ![-1, 1]
/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonDigits`. -/
lemma twinDragonDigits_def : twinDragonDigits = ![-1, 1] := rfl
/-- First Twin Dragon digit $t_0 = -1$. -/
@[simp, grind =] lemma twinDragonDigits_zero : twinDragonDigits 0 = -1 := rfl
/-- Second Twin Dragon digit $t_1 = 1$. -/
@[simp, grind =] lemma twinDragonDigits_one : twinDragonDigits 1 = 1 := rfl

/-- Trivial rotation family $s_k = 1$ of the Twin Dragon on `Fin 2`. -/
@[expose]
def twinDragonRot : Fin 2 → ℂ := fun _ ↦ 1
/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonRot`. -/
lemma twinDragonRot_def : twinDragonRot = fun _ ↦ 1 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2604_05010.twinDragonRot`. -/
@[simp, grind =] lemma twinDragonRot_apply (k : Fin 2) : twinDragonRot k = 1 := rfl
/-- Unit-modulus property $\|s_k\| = 1$ for `Papers.arxiv_2604_05010.twinDragonRot`. -/
theorem norm_twinDragonRot (k : Fin 2) : ‖twinDragonRot k‖ = 1 := by simp

/-- Orientation-preserving flags `pres_k = true` of the Twin Dragon on `Fin 2`. -/
@[expose]
def twinDragonPres : Fin 2 → Bool := fun _ ↦ true
/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonPres`. -/
lemma twinDragonPres_def : twinDragonPres = fun _ ↦ true := rfl
/-- Pointwise evaluation of `Papers.arxiv_2604_05010.twinDragonPres`. -/
@[simp, grind =] lemma twinDragonPres_apply (k : Fin 2) : twinDragonPres k = true := rfl

/-- The Twin Dragon digits sum to zero: $t_0 + t_1 = 0$. -/
@[grind =]
theorem sum_twinDragonDigits : ∑ k : Fin 2, twinDragonDigits k = 0 := by
  rw [Fin.sum_univ_two, twinDragonDigits_zero, twinDragonDigits_one]; ring

/-- Non-degeneracy of `Papers.arxiv_2604_05010.twinDragonDigits`. -/
theorem exists_twinDragonDigits_ne_zero : ∃ k : Fin 2, twinDragonDigits k ≠ 0 := ⟨1, by simp⟩

/-- Unit digit variance $\sigma^2 = 1$ of `Papers.arxiv_2604_05010.twinDragonDigits`. -/
@[simp, grind =]
theorem digitVariance_twinDragonDigits : digitVariance twinDragonDigits = 1 := by
  rw [digitVariance_def, Fin.sum_univ_two, Fintype.card_fin]
  simp

/-- Unit algebraic variance $\tau = 1$ of `Papers.arxiv_2604_05010.twinDragonDigits`. -/
@[simp, grind =]
theorem algebraicVariance_twinDragonDigits : algebraicVariance twinDragonDigits = 1 := by
  rw [algebraicVariance_def, Fin.sum_univ_two, Fintype.card_fin]
  simp

/-- Collinear unit digit anisotropy $\kappa = 1$ of `Papers.arxiv_2604_05010.twinDragonDigits`. -/
@[simp, grind =]
theorem digitAnisotropy_twinDragonDigits : digitAnisotropy twinDragonDigits = 1 := by
  rw [digitAnisotropy_def, algebraicVariance_twinDragonDigits, digitVariance_twinDragonDigits,
    norm_one, div_one]

/-- The unique nonempty compact Twin Dragon attractor $A \subseteq \mathbb{C}$ satisfying
$A = f_0(A) \cup f_1(A)$ for $f_{0,1}(z) = \frac{1 - i}{2}(z \mp 1)$. -/
@[expose]
noncomputable def twinDragonAttractor : NonemptyCompacts ℂ :=
  ifsAttractor norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonAttractor`. -/
lemma twinDragonAttractor_def :
    twinDragonAttractor =
      ifsAttractor norm_twinDragonContraction_lt_one norm_twinDragonRot
        twinDragonDigits twinDragonPres := rfl

/-- The canonical equal-weight invariant self-similar Borel probability measure on the Twin
Dragon. -/
@[expose]
noncomputable def twinDragonMeasure : Measure ℂ :=
  ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonMeasure`. -/
lemma twinDragonMeasure_def :
    twinDragonMeasure =
      ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one norm_twinDragonRot
        twinDragonDigits twinDragonPres := rfl

/-- Principal-axis angle $\psi = \frac{1}{2}\arg E[Z^2] \in [-\pi/2, \pi/2]$ of the Twin Dragon
with the positive real axis. -/
@[expose]
noncomputable def twinDragonMajorAxisAngle : ℝ :=
  ifsMajorAxisAngle norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonDigits twinDragonPres

/-- Definitional unfolding of `Papers.arxiv_2604_05010.twinDragonMajorAxisAngle`. -/
lemma twinDragonMajorAxisAngle_def :
    twinDragonMajorAxisAngle =
      ifsMajorAxisAngle norm_twinDragonContraction_lt_one norm_twinDragonRot
        twinDragonDigits twinDragonPres := rfl

/-- The Twin Dragon base $\lambda = 1 + i$ and standard digits $\{0, 1\}$ form a
`Papers.arxiv_2604_05010.IsDiscreteSubringCRS` over `Papers.arxiv_2604_05010.gaussSubring`. -/
theorem isDiscreteSubringCRS_twinDragonBase :
    IsDiscreteSubringCRS gaussSubring (twinDragonBase : ℂ)
      (fun k : Fin 2 ↦ ((k : ℕ) : ℂ)) := by
  rw [toComplex_twinDragonBase]
  simpa using isDiscreteSubringCRS_gaussSubring_primitive (p := 1) (q := 1) (N := 2)
    (by decide) (by decide) (by decide)

/-- Exact homothety conjugacy under $z \mapsto 2 z$ between the shifted $\mathbb{Z}[i]$ digit-tile
IFS $z \mapsto (1 + i)^{-1}(z + k - 1/2)$ ($k \in \{0, 1\}$) and the Twin Dragon IFS
$z \mapsto \frac{1 - i}{2}(z \pm 1)$. -/
theorem twinDragonIFS_conj_digitTileIFS (k : Fin 2) (w : ℂ) :
    simIFS twinDragonContraction twinDragonRot twinDragonDigits twinDragonPres k w =
      (2 : ℂ) * digitTileIFS (twinDragonBase : ℂ)
        (fun j : Fin 2 ↦ ((j : ℕ) : ℂ) - 1 / 2) k (w / 2) := by
  rw [simIFS_apply, twinDragonPres_apply, simBranch_true, twinDragonRot_apply, one_mul,
    digitTileIFS_apply, ← twinDragonContraction_eq_inv_base]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, twinDragonDigits_zero, twinDragonDigits_one,
    Nat.cast_zero, Nat.cast_one] <;> ring

/-- Homothety relation identifying `Papers.arxiv_2604_05010.twinDragonAttractor` with the
scale-$2$ image of the
centered $\mathbb{Z}[i]$ CRS digit tile for $\lambda = 1 + i$. -/
theorem twinDragonAttractor_eq_smul_digitTile :
    (twinDragonAttractor : Set ℂ) =
      (fun z : ℂ ↦ (2 : ℂ) * z) ''
        ((isHyperbolicIFS_digitTileIFS isDiscreteSubringCRS_twinDragonBase.one_lt_norm
          (fun j : Fin 2 ↦ ((j : ℕ) : ℂ) - 1 / 2)).attractor : Set ℂ) := by
  set hcrs := isDiscreteSubringCRS_twinDragonBase
  set d' : Fin 2 → ℂ := fun j ↦ ((j : ℕ) : ℂ) - 1 / 2
  set hw_tile := isHyperbolicIFS_digitTileIFS hcrs.one_lt_norm d'
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero
  have hconj : ∀ (k : Fin 2) (w : ℂ),
      simIFS twinDragonContraction twinDragonRot twinDragonDigits twinDragonPres k w =
        e (digitTileIFS (twinDragonBase : ℂ) d' k (e.symm w)) := fun k w ↦ by
    simpa [e, d', div_eq_inv_mul] using twinDragonIFS_conj_digitTileIFS k w
  have hw_td := isHyperbolicIFS_simIFS norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonDigits twinDragonPres
  have hmap := map_homeomorph_attractor_eq e (iUnion_image_attractor hw_tile) hconj hw_td
  have hattr_eq : twinDragonAttractor = hw_td.attractor := by
    rw [twinDragonAttractor_def, ifsAttractor_def]
    exact (isHyperbolicIFSWith_simIFS norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres).attractor_eq
  rw [hattr_eq, ← hmap, NonemptyCompacts.coe_map]
  rfl

/-- The Twin Dragon attractor has nonempty topological interior in $\mathbb{C}$. -/
theorem nonempty_interior_twinDragonAttractor :
    (interior (twinDragonAttractor : Set ℂ)).Nonempty := by
  obtain ⟨hint, _, _, _, _⟩ :=
    crs_shifted_attractor_properties isDiscreteSubringCRS_twinDragonBase (1 / 2 : ℂ)
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero
  have hset : (twinDragonAttractor : Set ℂ) =
      e '' ((isHyperbolicIFS_digitTileIFS isDiscreteSubringCRS_twinDragonBase.one_lt_norm
        (fun j : Fin 2 ↦ ((j : ℕ) : ℂ) - 1 / 2)).attractor : Set ℂ) :=
    twinDragonAttractor_eq_smul_digitTile
  rw [hset, ← e.image_interior]
  exact hint.image e

/-- The Twin Dragon attractor has strictly positive planar Lebesgue measure. -/
theorem volume_twinDragonAttractor_pos :
    0 < volume (twinDragonAttractor : Set ℂ) :=
  (isOpen_interior.measure_pos volume nonempty_interior_twinDragonAttractor).trans_le
    (measure_mono interior_subset)

/-- The Twin Dragon IFS satisfies Bandt's Open Set Condition (`Dynamics.SatisfiesOSC`). -/
theorem satisfiesOSC_twinDragonIFS :
    SatisfiesOSC (simIFS twinDragonContraction twinDragonRot twinDragonDigits twinDragonPres) := by
  obtain ⟨_, _, hosc, _, _⟩ :=
    crs_shifted_attractor_properties isDiscreteSubringCRS_twinDragonBase (1 / 2 : ℂ)
  rcases hosc with ⟨U, hU_open, hU_bdd, hU_ne, hU_maps, hU_disj⟩
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero
  have hlip : LipschitzWith 2 (e : ℂ → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [e, Homeomorph.coe_mulLeft₀, dist_eq_norm, NNReal.coe_ofNat]
      rw [← mul_sub, norm_mul, Complex.norm_ofNat]
  have himg : ∀ k : Fin 2,
      simIFS twinDragonContraction twinDragonRot twinDragonDigits twinDragonPres k '' (e '' U) =
        e '' (digitTileIFS (twinDragonBase : ℂ)
          (fun j : Fin 2 ↦ ((j : ℕ) : ℂ) - 1 / 2) k '' U) := fun k ↦ by
    ext w
    simp only [mem_image, e, Homeomorph.coe_mulLeft₀]
    constructor
    · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩
      refine ⟨_, ⟨u, huU, rfl⟩, ?_⟩
      have h := twinDragonIFS_conj_digitTileIFS k ((2 : ℂ) * u)
      rw [mul_div_cancel_left₀ u two_ne_zero] at h
      exact h.symm
    · rintro ⟨_, ⟨u, huU, rfl⟩, rfl⟩
      refine ⟨(2 : ℂ) * u, ⟨u, huU, rfl⟩, ?_⟩
      have h := twinDragonIFS_conj_digitTileIFS k ((2 : ℂ) * u)
      rwa [mul_div_cancel_left₀ u two_ne_zero] at h
  refine ⟨e '' U, e.isOpenMap U hU_open, hlip.isBounded_image hU_bdd, hU_ne.image e,
    fun k ↦ by rw [himg k]; exact image_mono (hU_maps k), fun i j hij ↦ ?_⟩
  dsimp only
  rw [himg i, himg j]
  exact Set.disjoint_image_of_injective e.injective (hU_disj hij)

/-- **Exact Lebesgue Measure Identification for the Twin Dragon**: the invariant self-similar
measure `Papers.arxiv_2604_05010.twinDragonMeasure` coincides with the normalized planar Lebesgue
area measure on
`Papers.arxiv_2604_05010.twinDragonAttractor`. -/
theorem twinDragonMeasure_eq_normalizedVolume :
    twinDragonMeasure =
      (volume (twinDragonAttractor : Set ℂ))⁻¹ •
        volume.restrict (twinDragonAttractor : Set ℂ) := by
  let K : Set ℂ := (twinDragonAttractor : Set ℂ)
  let F := simIFS twinDragonContraction twinDragonRot twinDragonDigits twinDragonPres
  have hK_comp : IsCompact K := twinDragonAttractor.isCompact
  have hK_pos : 0 < volume K := volume_twinDragonAttractor_pos
  have _ : IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) :=
    isProbabilityMeasure_normalizedVolume hK_comp hK_pos
  have ha_ne : twinDragonContraction ≠ 0 := norm_pos_iff.mp norm_twinDragonContraction_pos
  have hf_vol : ∀ (k : Fin 2) (E : Set ℂ),
      volume (F k '' E) = (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ * volume E := fun k E ↦ by
    have hbranch : F k = fun z : ℂ ↦ twinDragonContraction * (1 * z + twinDragonDigits k) := by
      ext z; simp [F]
    rw [hbranch, volume_image_complexSimilarity ha_ne norm_one E, norm_sq_twinDragonContraction,
      Fintype.card_fin]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    norm_num
  have hK_eq : K = ⋃ k : Fin 2, F k '' K := by
    dsimp only [K, F]
    rw [twinDragonAttractor_def]
    exact (iUnion_image_ifsAttractor norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres).symm
  rw [twinDragonMeasure_def]
  exact (eq_ifsSelfSimilarMeasure_of_eq_sum_map norm_twinDragonContraction_lt_one
    norm_twinDragonRot (normalizedVolume_eq_sum_map
      (continuous_simIFS twinDragonContraction twinDragonRot twinDragonDigits twinDragonPres)
      hf_vol hK_comp hK_eq)).symm

/-- **Exact Hausdorff Measure Identification for the Twin Dragon**:
`Papers.arxiv_2604_05010.twinDragonMeasure`
coincides with the normalized two-dimensional Hausdorff measure
$\mathcal{H}^2|_A / \mathcal{H}^2(A)$ on `Papers.arxiv_2604_05010.twinDragonAttractor`. -/
theorem twinDragonMeasure_eq_normalizedHausdorffMeasure_two :
    twinDragonMeasure =
      (Measure.hausdorffMeasure 2 (twinDragonAttractor : Set ℂ))⁻¹ •
        (Measure.hausdorffMeasure 2).restrict (twinDragonAttractor : Set ℂ) := by
  rw [twinDragonMeasure_eq_normalizedVolume,
    normalizedVolume_eq_normalizedHausdorffMeasure_two]

/-- Gaussian-prime factorization $(2 + i)(2 - i) = 5$ in $\mathbb{Z}[i]$ explaining the appearance
of $\sqrt{5}$ and $\varphi$ in the Twin Dragon. -/
theorem gaussianInt_two_add_I_mul_conj :
    (⟨2, 1⟩ : GaussianInt) * ⟨2, -1⟩ = 5 := by decide

/-- Field norm $\mathbf{N}(2 + i) = 5$ in $\mathbb{Z}[i]$. -/
private lemma norm_gaussianInt_two_add_I : (⟨2, 1⟩ : GaussianInt).norm = 5 := by decide

/-- Primality of $2 + i$ in the Euclidean domain $\mathbb{Z}[i]$ (`GaussianInt`). -/
theorem prime_gaussianInt_two_add_I : Prime (⟨2, 1⟩ : GaussianInt) := by
  rw [← _root_.irreducible_iff_prime, irreducible_iff]
  refine ⟨fun hu ↦ by
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    have h5 : (⟨2, 1⟩ : GaussianInt).norm.natAbs = 5 := by decide
    omega, fun a b hab ↦ ?_⟩
  have hn : (a.norm * b.norm).natAbs = 5 := by
    rw [← Zsqrtd.norm_mul, ← hab]; decide
  rw [Int.natAbs_mul] at hn
  rcases Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 5) a.norm.natAbs
      ⟨b.norm.natAbs, hn.symm⟩ with ha1 | ha5
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
  · rw [ha5] at hn; exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by omega))

/-- Vanishing first moment $\int z\,d\mu(z) = 0$ of `Papers.arxiv_2604_05010.twinDragonMeasure`.
-/
@[simp]
theorem integral_id_twinDragonMeasure : ∫ z, z ∂twinDragonMeasure = 0 := by
  rw [twinDragonMeasure_def]
  exact integral_id_ifsSelfSimilarMeasure_eq_zero norm_twinDragonContraction_lt_one
    norm_twinDragonRot sum_twinDragonDigits twinDragonPres

/-- Exact radial second moment $\int \|z\|^2\,d\mu(z) = 1$ of
`Papers.arxiv_2604_05010.twinDragonMeasure`. -/
@[simp, grind =]
theorem integral_norm_sq_twinDragonMeasure : ∫ z, ‖z‖ ^ 2 ∂twinDragonMeasure = 1 := by
  rw [twinDragonMeasure_def, integral_norm_sq_ifsSelfSimilarMeasure
    norm_twinDragonContraction_lt_one norm_twinDragonRot sum_twinDragonDigits twinDragonPres,
    norm_sq_twinDragonContraction, digitVariance_twinDragonDigits]
  norm_num

/-- Exact complex second moment $E[Z^2] = (-1 - 2 i) / 5$ of the Twin Dragon. -/
theorem ifsSecondMoment_twinDragon :
    ifsSecondMoment norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres = (-1 - 2 * Complex.I) / 5 := by
  rw [ifsSecondMoment_of_rot_one norm_twinDragonContraction_lt_one norm_twinDragonRot
    twinDragonRot_apply sum_twinDragonDigits twinDragonPres_apply,
    algebraicVariance_twinDragonDigits, mul_one, one_sub_twinDragonContraction_sq,
    twinDragonContraction_sq]
  have h2i : (2 + Complex.I) / 2 ≠ 0 := fun h0 ↦ by simpa using congr_arg Complex.re h0
  rw [div_eq_iff h2i]
  linear_combination Complex.I_mul_I / 5

/-- Integral-form alias $\int z^2\,d\mu(z) = (-1 - 2 i) / 5$ for
`Papers.arxiv_2604_05010.twinDragonMeasure`. -/
theorem integral_sq_twinDragonMeasure :
    ∫ z, z ^ 2 ∂twinDragonMeasure = (-1 - 2 * Complex.I) / 5 := by
  rw [twinDragonMeasure_def, ← ifsSecondMoment_def]
  exact ifsSecondMoment_twinDragon

/-- Norm of the Twin Dragon complex second moment: $\|E[Z^2]\| = 1 / \sqrt{5}$. -/
theorem norm_ifsSecondMoment_twinDragon :
    ‖ifsSecondMoment norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres‖ = 1 / √5 := by
  rw [ifsSecondMoment_twinDragon]
  have hsq : ‖(-1 - 2 * Complex.I) / 5‖ ^ 2 = (1 / √5) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hpos : 0 < 1 / √5 := by positivity
  nlinarith [norm_nonneg ((-1 - 2 * Complex.I) / 5)]

/-- Exact ellipticity $\rho = 1 / \sqrt{5}$ of the Twin Dragon. -/
theorem ifsEllipticity_twinDragon :
    ifsEllipticity norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres = 1 / √5 := by
  rw [ifsEllipticity_eq_div norm_twinDragonContraction_lt_one norm_twinDragonRot
    sum_twinDragonDigits twinDragonPres, ← twinDragonMeasure_def,
    integral_norm_sq_twinDragonMeasure, norm_ifsSecondMoment_twinDragon, div_one]

/-- Exact $2 \times 2$ real covariance matrix of `Papers.arxiv_2604_05010.twinDragonMeasure`:
$M = \frac{1}{5}\begin{pmatrix} 2 & -1 \\ -1 & 3 \end{pmatrix}$. -/
theorem complexCovMatrix_twinDragonMeasure :
    complexCovMatrix twinDragonMeasure = (1 / 5 : ℝ) • Matrix.of ![![2, -1], ![-1, 3]] := by
  have hcov := complexCovMatrix_ifsSelfSimilarMeasure norm_twinDragonContraction_lt_one
    norm_twinDragonRot sum_twinDragonDigits twinDragonPres
  dsimp only at hcov
  rw [← twinDragonMeasure_def, integral_norm_sq_twinDragonMeasure, ifsSecondMoment_twinDragon]
    at hcov
  rw [hcov]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Smaller covariance eigenvalue $I_1 = (1 - 1/\sqrt{5}) / 2$ of
`Papers.arxiv_2604_05010.twinDragonMeasure`. -/
theorem covMinEigenval_twinDragonMeasure :
    covMinEigenval twinDragonMeasure = (1 - 1 / √5) / 2 := by
  rw [twinDragonMeasure_def, covMinEigenval_ifsSelfSimilarMeasure
    norm_twinDragonContraction_lt_one norm_twinDragonRot sum_twinDragonDigits twinDragonPres,
    ← twinDragonMeasure_def, integral_norm_sq_twinDragonMeasure, norm_ifsSecondMoment_twinDragon]

/-- Larger covariance eigenvalue $I_2 = (1 + 1/\sqrt{5}) / 2$ of
`Papers.arxiv_2604_05010.twinDragonMeasure`. -/
theorem covMaxEigenval_twinDragonMeasure :
    covMaxEigenval twinDragonMeasure = (1 + 1 / √5) / 2 := by
  rw [twinDragonMeasure_def, covMaxEigenval_ifsSelfSimilarMeasure
    norm_twinDragonContraction_lt_one norm_twinDragonRot sum_twinDragonDigits twinDragonPres,
    ← twinDragonMeasure_def, integral_norm_sq_twinDragonMeasure, norm_ifsSecondMoment_twinDragon]

/-- Cayley-quotient form of the squared Twin Dragon aspect ratio:
$\mathrm{AR}^2 = (\sqrt{5} - 1) / (\sqrt{5} + 1)$. -/
theorem sq_measureAspectRatio_twinDragonMeasure_eq_div :
    (measureAspectRatio twinDragonMeasure) ^ 2 = (√5 - 1) / (√5 + 1) := by
  rw [twinDragonMeasure_def, sq_measureAspectRatio_ifsSelfSimilarMeasure
    norm_twinDragonContraction_pos norm_twinDragonContraction_lt_one norm_twinDragonRot
    sum_twinDragonDigits exists_twinDragonDigits_ne_zero twinDragonPres,
    ifsEllipticity_twinDragon]
  have hs5 : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

/-- Radical form of the squared Twin Dragon aspect ratio:
$\mathrm{AR}^2 = (3 - \sqrt{5}) / 2$. -/
theorem sq_measureAspectRatio_twinDragonMeasure_eq_sub_div_two :
    (measureAspectRatio twinDragonMeasure) ^ 2 = (3 - √5) / 2 := by
  rw [sq_measureAspectRatio_twinDragonMeasure_eq_div]
  have hden : (√5 + 1 : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  symm
  calc (3 - √5) / 2 * (√5 + 1)
      = (3 - √5 ^ 2 + 2 * √5) / 2 := by ring
    _ = (3 - 5 + 2 * √5) / 2 := by rw [Real.sq_sqrt (by norm_num)]
    _ = √5 - 1 := by ring

private lemma inv_goldenRatio_eq_sqrt_five_sub_one_div_two :
    1 / Real.goldenRatio = (√5 - 1) / 2 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [Real.goldenRatio]
  calc (1 + √5) / 2 * ((√5 - 1) / 2)
      = (√5 ^ 2 - 1) / 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Squared golden-ratio form of the Twin Dragon aspect ratio:
$\mathrm{AR}^2 = 1 / \varphi^2$. -/
theorem sq_measureAspectRatio_twinDragonMeasure :
    (measureAspectRatio twinDragonMeasure) ^ 2 = 1 / Real.goldenRatio ^ 2 := by
  have hpow : 1 / Real.goldenRatio ^ 2 = (1 / Real.goldenRatio) ^ 2 := by
    generalize Real.goldenRatio = g; ring
  rw [sq_measureAspectRatio_twinDragonMeasure_eq_sub_div_two, hpow,
    inv_goldenRatio_eq_sqrt_five_sub_one_div_two]
  calc (3 - √5) / 2
      = (5 - 2 * √5 + 1) / 4 := by ring
    _ = (√5 ^ 2 - 2 * √5 + 1) / 4 := by rw [Real.sq_sqrt (by norm_num)]
    _ = ((√5 - 1) / 2) ^ 2 := by ring

/-- **Main Theorem (Twin Dragon Aspect Ratio)**: the geometric aspect ratio of the Twin Dragon
equals $1 / \varphi$, where $\varphi = (1 + \sqrt{5}) / 2$ is the golden ratio. -/
theorem measureAspectRatio_twinDragonMeasure :
    measureAspectRatio twinDragonMeasure = 1 / Real.goldenRatio := by
  have hpow : 1 / Real.goldenRatio ^ 2 = (1 / Real.goldenRatio) ^ 2 := by
    generalize Real.goldenRatio = g; ring
  have hsq : (measureAspectRatio twinDragonMeasure) ^ 2 = (1 / Real.goldenRatio) ^ 2 := by
    rw [sq_measureAspectRatio_twinDragonMeasure, hpow]
  have hnn₁ : 0 ≤ measureAspectRatio twinDragonMeasure := measureAspectRatio_nonneg _
  have hnn₂ : 0 < 1 / Real.goldenRatio := div_pos one_pos Real.goldenRatio_pos
  nlinarith

/-- First-metallic-ratio form of the Twin Dragon aspect ratio:
$\mathrm{AR} = (\mu_1)^{-1}$. -/
theorem measureAspectRatio_twinDragonMeasure_eq_inv_metallicRatio_one :
    measureAspectRatio twinDragonMeasure = (Real.metallicRatio 1)⁻¹ := by
  rw [measureAspectRatio_twinDragonMeasure, Real.metallicRatio_one, one_div]

/-- Radical form of the Twin Dragon aspect ratio: $\mathrm{AR} = (\sqrt{5} - 1) / 2$. -/
theorem measureAspectRatio_twinDragonMeasure_eq_sqrt_five_sub_one_div_two :
    measureAspectRatio twinDragonMeasure = (√5 - 1) / 2 := by
  rw [measureAspectRatio_twinDragonMeasure, inv_goldenRatio_eq_sqrt_five_sub_one_div_two]

/-- Geometric aspect ratio of the normalized two-dimensional Hausdorff measure on the Twin Dragon
attractor $A \subseteq \mathbb{C}$:
$\mathrm{AR}(\mathcal{H}^2|_A / \mathcal{H}^2(A)) = 1 / \varphi$. -/
theorem measureAspectRatio_normalizedHausdorff_twinDragonAttractor :
    measureAspectRatio
      ((Measure.hausdorffMeasure 2 (twinDragonAttractor : Set ℂ))⁻¹ •
        (Measure.hausdorffMeasure 2).restrict (twinDragonAttractor : Set ℂ)) =
      1 / Real.goldenRatio := by
  rw [← twinDragonMeasure_eq_normalizedHausdorffMeasure_two, measureAspectRatio_twinDragonMeasure]

/-- **Headline Orientation Formula**: the major axis of the Twin Dragon makes angle
$\psi = -\arctan\varphi$ with the positive horizontal axis. -/
theorem twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio :
    twinDragonMajorAxisAngle = -Real.arctan Real.goldenRatio := by
  rw [twinDragonMajorAxisAngle_def, ifsMajorAxisAngle_def, ifsSecondMoment_twinDragon]
  set φ : ℝ := Real.goldenRatio
  set θ : ℝ := -2 * Real.arctan φ
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_ne : φ ≠ 0 := hφ_pos.ne'
  have hs5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_ne : (√5 : ℝ) ≠ 0 := hs5_pos.ne'
  have h1φ2 : 1 + φ ^ 2 = √5 * φ := by
    rw [Real.goldenRatio_sq]
    dsimp only [φ]
    rw [Real.goldenRatio]
    calc 1 + ((1 + √5) / 2 + 1)
        = (5 + √5) / 2 := by ring
      _ = (√5 ^ 2 + √5) / 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = √5 * ((1 + √5) / 2) := by ring
  have hcos : Real.cos θ = -1 / √5 := by
    have hneg : θ = -(2 * Real.arctan φ) := by dsimp [θ]; ring
    rw [hneg, Real.cos_neg, Real.cos_two_mul', Real.cos_sq_arctan, Real.sin_sq_arctan,
      ← sub_div, show 1 - φ ^ 2 = -φ by linarith [Real.goldenRatio_sq], h1φ2,
      neg_div, show φ / (√5 * φ) = (φ * 1) / (φ * √5) by ring,
      mul_div_mul_left 1 √5 hφ_ne, neg_div]
  have hsin : Real.sin θ = -2 / √5 := by
    have hneg : θ = -(2 * Real.arctan φ) := by dsimp [θ]; ring
    rw [hneg, Real.sin_neg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc -(2 * (φ / √(1 + φ ^ 2)) * (1 / √(1 + φ ^ 2)))
        = -(2 * φ) / (√(1 + φ ^ 2) * √(1 + φ ^ 2)) := by ring
      _ = -(2 * φ) / (1 + φ ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = -(2 * φ) / (√5 * φ) := by rw [h1φ2]
      _ = -2 / √5 := by rw [neg_div, mul_div_mul_right 2 √5 hφ_ne, neg_div]
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo φ
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hpolar :
      (-1 - 2 * Complex.I) / 5 =
        ((1 / √5 : ℝ) : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp
  rw [hpolar, Complex.arg_mul_cos_add_sin_mul_I (by positivity : (0 : ℝ) < 1 / √5) hθ_mem]
  dsimp [θ, φ]; ring

/-- Unbundled alias of
`Papers.arxiv_2604_05010.twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio` directly on
`Papers.arxiv_2604_05010.ifsMajorAxisAngle`. -/
theorem ifsMajorAxisAngle_twinDragon :
    ifsMajorAxisAngle norm_twinDragonContraction_lt_one norm_twinDragonRot
      twinDragonDigits twinDragonPres = -Real.arctan Real.goldenRatio :=
  twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio

/-- Principal-axis slope formula $\tan\psi = -\varphi$ for the Twin Dragon. -/
theorem tan_twinDragonMajorAxisAngle :
    Real.tan twinDragonMajorAxisAngle = -Real.goldenRatio := by
  rw [twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio, Real.tan_neg, Real.tan_arctan]

/-- The vector $(1, -\varphi)^T$ is a principal-axis eigenvector of
`Papers.arxiv_2604_05010.complexCovMatrix twinDragonMeasure` for
`Papers.arxiv_2604_05010.covMaxEigenval`. -/
theorem mulVec_complexCovMatrix_twinDragonMeasure_majorAxis :
    complexCovMatrix twinDragonMeasure *ᵥ ![1, -Real.goldenRatio] =
      covMaxEigenval twinDragonMeasure • ![1, -Real.goldenRatio] := by
  have heig := mulVec_complexCovMatrix_ifsMajorAxisAngle norm_twinDragonContraction_lt_one
    norm_twinDragonRot sum_twinDragonDigits twinDragonPres
  dsimp only at heig
  rw [← twinDragonMeasure_def, ← twinDragonMajorAxisAngle_def] at heig
  let ψ := twinDragonMajorAxisAngle
  have hcos_ne : Real.cos ψ ≠ 0 := by
    rw [show ψ = -Real.arctan Real.goldenRatio from
      twinDragonMajorAxisAngle_eq_neg_arctan_goldenRatio, Real.cos_neg]
    exact (Real.cos_arctan_pos Real.goldenRatio).ne'
  have hvec : (Real.cos ψ)⁻¹ • ![Real.cos ψ, Real.sin ψ] = ![1, -Real.goldenRatio] := by
    ext i
    fin_cases i
    · simp [inv_mul_cancel₀ hcos_ne]
    · simp [ψ, inv_mul_eq_div, ← Real.tan_eq_sin_div_cos, tan_twinDragonMajorAxisAngle]
  rw [← hvec, Matrix.mulVec_smul, heig, smul_comm]

end TwinDragon

end Papers.arxiv_2604_05010

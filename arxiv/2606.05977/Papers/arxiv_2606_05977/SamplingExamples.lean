module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuutti Hyvönen, Lisa Schätzle, "Direct
   reconstruction for acoustic inverse Born scattering", arXiv:2606.05977 (v2),
   https://arxiv.org/abs/2606.05977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2606_05977.BornDataMatrix

import PaperLib.Analysis.Fourier.LommelIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Equiangular Far-Field Sampling, Disc Contrast Series, and Three-Disc Benchmark

Formalizes the equiangular illumination and measurement sampling matrices for two-dimensional
acoustic Born scattering, the discrete two-dimensional Fourier quadrature approximation of the
phase-modulated Born data matrix $(a_{m, n})_{m, n \in \mathbb{Z}}$ together with its convergence
as $L \to \infty$, the convergent Lommel–Bessel series for the Born far-field pattern of an
arbitrary shifted discoidal inclusion, and the three-disc piecewise constant contrast benchmark
under standard Lean axioms.

## Main declarations

- `equiangularAngle`, `equiangularDir`, `bornObservationMatrix`, `modulatedObservationMatrix`,
  `modulatedObservationMatrix_zero_center`
- `sampledBornDataCoeff`, `sampledBornDataCoeff_eq_sum_modulatedFourier`,
  `tendsto_sampledBornDataCoeff`
- `discContrastLp`, `coeFn_discContrastLp`, `bornFarFieldPattern_discContrastLp_eq`,
  `hasSum_bornFarFieldPattern_discContrastLp`
- `threeDiscsCenter`, `threeDiscsRadius`, `threeDiscsWeight`, `threeDiscsContrast`,
  `threeDiscs_subset_unitBall`, `threeDiscs_pairwise_disjoint`,
  `threeDiscs_bornFarFieldPattern_eq`
- `modulatedPlanarAngularMode`, `threeDiscsSourceFormula`, `summable_threeDiscsSourceFormula_term`,
  `equiangularDir_62_sub_63_ne_zero`, `threeDiscs_sourceFormula_ne_bornFarFieldPattern`

## Source correspondence

- `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`):
  - Section 4, Eqs. `(4.1)`–`(4.2)` (`\label{sec:NumericalExamples}`, `\label{eq:observation}`,
    `\label{eq:meas_a}`): `equiangularAngle`, `equiangularDir`,
    `bornObservationMatrix`, `modulatedObservationMatrix`,
    `modulatedObservationMatrix_zero_center`, `sampledBornDataCoeff`,
    `sampledBornDataCoeff_eq_sum_modulatedFourier`, `tendsto_sampledBornDataCoeff`.
  - Section 2, Example 2.5 (`\label{exa:analytic_example}`) and Section 4, Example 4.1
    (`\label{exa:three_discs}`): `discContrastLp`,
    `bornFarFieldPattern_discContrastLp_eq`, `hasSum_bornFarFieldPattern_discContrastLp`,
    `threeDiscsCenter`, `threeDiscsRadius`, `threeDiscsWeight`, `threeDiscsContrast`,
    `threeDiscs_subset_unitBall`, `threeDiscs_pairwise_disjoint`,
    `threeDiscs_bornFarFieldPattern_eq`, `modulatedPlanarAngularMode`, `threeDiscsSourceFormula`,
    `threeDiscs_sourceFormula_ne_bornFarFieldPattern`.

## Formalization notes

- In `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`),
  Section 4, Example 4.1 (`\label{exa:three_discs}`), the displayed formula for
  $u_B^\infty(\widehat{x}_m, d_n)$ omits the three inclusion weights $(1, -0.25, 0.5)$ from
  $q = \chi_{B_{r_1}(c_1)} - 0.25 \chi_{B_{r_2}(c_2)} + 0.5 \chi_{B_{r_3}(c_3)}$, sums over the
  one-sided index $l \ge 1$ rather than all angular frequencies $m \in \mathbb{Z}$, and evaluates
  $\mathbf{e}_l^{c_i}$ at the difference vector $\widehat{x}_m - d_n$ rather than forming the
  rank-one outer-product kernel
  $\mathbf{e}_m^{c_i}(\widehat{x}_m) \overline{\mathbf{e}_m^{c_i}(d_n)}$. The sharp analytical
  formula is proved in `threeDiscs_bornFarFieldPattern_eq`, and the concrete discrepancy at the
  benchmark parameters $\kappa = 30$, $L = 125$ is established in
  `threeDiscs_sourceFormula_ne_bornFarFieldPattern`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_05977

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private theorem norm_bornPhase_eq_one (κ : ℝ) (ξ y : E2) :
    ‖Complex.exp (-Complex.I * (κ : ℂ) * (⟪ξ, y⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (κ : ℂ) * (⟪ξ, y⟫_ℝ : ℂ) =
    ((-κ * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-! ### 1. Equiangular Sampling Matrices and 2D Discrete Fourier Approximation -/

/-- Equiangular sampling angle $\varphi_l = \pi l / L$ on $[0, 2\pi)$ for `l : Fin (2 * L)`. -/
def equiangularAngle (L : ℕ) (l : Fin (2 * L)) : ℝ := Real.pi * (l.1 : ℝ) / (L : ℝ)

/-- Unapplied definitional equality for `equiangularAngle`. -/
theorem equiangularAngle_def :
    equiangularAngle = fun (L : ℕ) (l : Fin (2 * L)) ↦ Real.pi * (l.1 : ℝ) / (L : ℝ) := by rfl

/-- Pointwise evaluation of `equiangularAngle`. -/
@[simp, grind =]
theorem equiangularAngle_apply (L : ℕ) (l : Fin (2 * L)) :
    equiangularAngle L l = Real.pi * (l.1 : ℝ) / (L : ℝ) := by rfl

/-- Nonnegativity of every equiangular sampling angle `equiangularAngle L l`. -/
theorem equiangularAngle_nonneg (L : ℕ) (l : Fin (2 * L)) : 0 ≤ equiangularAngle L l := by
  rw [equiangularAngle_apply]; positivity

/-- Strict upper bound `equiangularAngle L l < 2 * π` for every `l : Fin (2 * L)`. -/
theorem equiangularAngle_lt_two_pi (L : ℕ) (l : Fin (2 * L)) :
    equiangularAngle L l < 2 * Real.pi := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by have := l.2; omega)
  have hl : (l.1 : ℝ) < 2 * (L : ℝ) := by exact_mod_cast l.2
  rw [equiangularAngle_apply, div_lt_iff₀ hL]; nlinarith [Real.pi_pos]

/-- Equiangular illumination or observation direction $(\cos \varphi_l, \sin \varphi_l) \in S^1$
for `l : Fin (2 * L)`. -/
def equiangularDir (L : ℕ) (l : Fin (2 * L)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  InnerProductSpace.polarUnitSphere (equiangularAngle L l)

/-- Unapplied definitional equality for `equiangularDir`. -/
theorem equiangularDir_def :
    equiangularDir = fun (L : ℕ) (l : Fin (2 * L)) ↦
      InnerProductSpace.polarUnitSphere (equiangularAngle L l) := by rfl

/-- Pointwise evaluation of `equiangularDir`. -/
@[simp, grind =]
theorem equiangularDir_apply (L : ℕ) (l : Fin (2 * L)) :
    equiangularDir L l = InnerProductSpace.polarUnitSphere (equiangularAngle L l) := by rfl

/-- First Euclidean coordinate of `equiangularDir L l` equals `cos (equiangularAngle L l)`. -/
@[grind =]
theorem equiangularDir_apply_zero (L : ℕ) (l : Fin (2 * L)) :
    (equiangularDir L l : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos (equiangularAngle L l) := by
  simp [equiangularDir_apply, InnerProductSpace.polarUnitVec_apply]

/-- Second Euclidean coordinate of `equiangularDir L l` equals `sin (equiangularAngle L l)`. -/
@[grind =]
theorem equiangularDir_apply_one (L : ℕ) (l : Fin (2 * L)) :
    (equiangularDir L l : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (equiangularAngle L l) := by
  simp [equiangularDir_apply, InnerProductSpace.polarUnitVec_apply]

/-- Scaled $2L \times 2L$ Born far-field observation matrix
$(\pi / L) [u_B^\infty(\widehat{x}_m, d_n)]_{m, n}$. -/
def bornObservationMatrix (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ) : Matrix (Fin (2 * L)) (Fin (2 * L)) ℂ :=
  Matrix.of fun m n ↦ ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
    bornFarFieldPattern Ω κ q (equiangularDir L m) (equiangularDir L n)

/-- Entrywise evaluation of `bornObservationMatrix`. -/
@[simp, grind =]
theorem bornObservationMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ) (m n : Fin (2 * L)) :
    bornObservationMatrix Ω κ q L m n = ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
      bornFarFieldPattern Ω κ q (equiangularDir L m) (equiangularDir L n) := by rfl

/-- Center-modulated $2L \times 2L$ Born far-field observation matrix
$(\pi / L) [e^{-i \kappa c \cdot (d_n - \widehat{x}_m)} u_B^\infty(\widehat{x}_m, d_n)]_{m, n}$. -/
def modulatedObservationMatrix (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ) :
    Matrix (Fin (2 * L)) (Fin (2 * L)) ℂ :=
  Matrix.of fun m n ↦ ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (κ : ℂ) *
      (⟪c, (equiangularDir L n : EuclideanSpace ℝ (Fin 2)) -
        (equiangularDir L m : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
    bornFarFieldPattern Ω κ q (equiangularDir L m) (equiangularDir L n)

/-- Entrywise evaluation of `modulatedObservationMatrix`. -/
@[simp, grind =]
theorem modulatedObservationMatrix_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ)
    (m n : Fin (2 * L)) :
    modulatedObservationMatrix Ω c κ q L m n = ((Real.pi / (L : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (κ : ℂ) *
        (⟪c, (equiangularDir L n : EuclideanSpace ℝ (Fin 2)) -
          (equiangularDir L m : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
      bornFarFieldPattern Ω κ q (equiangularDir L m) (equiangularDir L n) := by rfl

/-- At origin center `c = 0`, `modulatedObservationMatrix` reduces to `bornObservationMatrix`. -/
@[simp, grind =]
theorem modulatedObservationMatrix_zero_center (Ω : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ) :
    modulatedObservationMatrix Ω 0 κ q L = bornObservationMatrix Ω κ q L := by
  ext m n; simp [modulatedObservationMatrix_apply, bornObservationMatrix_apply]

/-- Discrete two-dimensional Fourier approximation of the $(m, n)$-th Born data matrix entry formed
from `modulatedObservationMatrix Ω c κ q L`. -/
def sampledBornDataCoeff (Ω : Set (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ) (m n : ℤ) : ℂ :=
  ((2 * (L : ℝ))⁻¹ : ℂ) * ∑ p : Fin (2 * L), ∑ s : Fin (2 * L),
    modulatedObservationMatrix Ω c κ q L p s *
      Complex.exp (-Complex.I * (m : ℂ) * (equiangularAngle L p : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * (equiangularAngle L s : ℂ))

/-- Definitional formula for `sampledBornDataCoeff`. -/
theorem sampledBornDataCoeff_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) (L : ℕ) (m n : ℤ) :
    sampledBornDataCoeff Ω c κ q L m n = ((2 * (L : ℝ))⁻¹ : ℂ) *
      ∑ p : Fin (2 * L), ∑ s : Fin (2 * L),
        modulatedObservationMatrix Ω c κ q L p s *
          Complex.exp (-Complex.I * (m : ℂ) * (equiangularAngle L p : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (equiangularAngle L s : ℂ)) := by rfl

/-- Quadrature representation of `sampledBornDataCoeff` as a Riemann sum of `bornFarFieldPattern`
against `modulatedCircleFourierFun`. -/
theorem sampledBornDataCoeff_eq_sum_modulatedFourier (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (q : Lp ℂ 2 (volume.restrict Ω)) {L : ℕ}
    (hL : 0 < L) (m n : ℤ) :
    sampledBornDataCoeff Ω c κ q L m n =
      (((Real.pi / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ p : Fin (2 * L), ∑ s : Fin (2 * L),
          bornFarFieldPattern Ω κ q (equiangularDir L p) (equiangularDir L s) *
            conj (MeasureTheory.modulatedCircleFourierFun κ c m (equiangularDir L p)) *
            MeasureTheory.modulatedCircleFourierFun κ c n (equiangularDir L s) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) = 2 * (Real.pi : ℂ) :=
    by exact_mod_cast Real.mul_self_sqrt Real.two_pi_pos.le
  have hscalar : ((2 * (L : ℝ))⁻¹ : ℂ) * ((Real.pi / (L : ℝ) : ℝ) : ℂ) =
      (((Real.pi / (L : ℝ)) ^ 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) := by
    push_cast; field_simp [hL0, hpi0]
  rw [sampledBornDataCoeff_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set φp := equiangularAngle L p; set φs := equiangularAngle L s
  set up : S1 := InnerProductSpace.polarUnitSphere φp
  set us : S1 := InnerProductSpace.polarUnitSphere φs
  rw [modulatedObservationMatrix_apply, MeasureTheory.modulatedCircleFourierFun_def,
    MeasureTheory.modulatedCircleFourierFun_def, equiangularDir_apply L p,
    equiangularDir_apply L s, MeasureTheory.circleFourierFun_polarUnitSphere,
    MeasureTheory.circleFourierFun_polarUnitSphere, map_mul, map_div₀, ← Complex.exp_conj,
    ← Complex.exp_conj, Complex.conj_ofReal]
  change ((2 * (L : ℝ))⁻¹ : ℂ) * (((Real.pi / (L : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (us : E2) - (up : E2)⟫_ℝ : ℂ)) *
      bornFarFieldPattern Ω κ q up us *
      Complex.exp (-Complex.I * (m : ℂ) * (φp : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * (φs : ℂ))) =
    (((Real.pi / (L : ℝ)) ^ 2 : ℝ) : ℂ) * (bornFarFieldPattern Ω κ q up us *
      (Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c, (up : E2)⟫_ℝ : ℂ))) *
        (Complex.exp (conj (Complex.I * (m : ℂ) * (φp : ℂ))) / (Real.sqrt (2 * Real.pi) : ℂ))) *
      (Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (us : E2)⟫_ℝ : ℂ)) *
        (Complex.exp (Complex.I * (n : ℂ) * (φs : ℂ)) / (Real.sqrt (2 * Real.pi) : ℂ))))
  have hphase : Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (us : E2) - (up : E2)⟫_ℝ : ℂ)) =
      Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c, (up : E2)⟫_ℝ : ℂ))) *
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (us : E2)⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, inner_sub_right]; congr 1; simp; ring
  have hexp_m : conj (Complex.I * (m : ℂ) * (φp : ℂ)) = -Complex.I * (m : ℂ) * (φp : ℂ) := by simp
  rw [hphase, hexp_m]
  calc ((2 * (L : ℝ))⁻¹ : ℂ) * (((Real.pi / (L : ℝ) : ℝ) : ℂ) *
        (Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c, (up : E2)⟫_ℝ : ℂ))) *
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (us : E2)⟫_ℝ : ℂ))) *
        bornFarFieldPattern Ω κ q up us *
        Complex.exp (-Complex.I * (m : ℂ) * (φp : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (φs : ℂ)))
      = (((2 * (L : ℝ))⁻¹ : ℂ) * ((Real.pi / (L : ℝ) : ℝ) : ℂ)) *
          bornFarFieldPattern Ω κ q up us *
          Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c, (up : E2)⟫_ℝ : ℂ))) *
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (us : E2)⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (φp : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (φs : ℂ)) := by ring
    _ = _ := by rw [hscalar, ← hsq]; field_simp [Real.sqrt_ne_zero'.mpr Real.two_pi_pos]

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) volume a b := by
      rw [show (fun x ↦ ∑ j ∈ t, f j x) = ∑ j ∈ t, f j from
        funext fun x ↦ (Finset.sum_apply x t f).symm]
      exact IntervalIntegrable.sum t fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hit]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i t)) hsum_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem sum_fin_intervalIntegral {f : ℝ → ℂ} (hf : Continuous f) {L : ℕ} (hL : 0 < L) :
    (∑ p : Fin (2 * L),
        ∫ x in ((p.1 : ℝ) * (Real.pi / (L : ℝ)))..
          (((p.1 + 1 : ℕ) : ℝ) * (Real.pi / (L : ℝ))), f x) =
      ∫ x in (0 : ℝ)..2 * Real.pi, f x := by
  let h : ℝ := Real.pi / (L : ℝ)
  have hsum (k : ℕ) :
      (∑ p ∈ Finset.range k, ∫ x in ((p : ℝ) * h)..(((p + 1 : ℕ) : ℝ) * h), f x) =
        ∫ x in (0 : ℝ)..((k : ℝ) * h), f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [Fin.sum_univ_eq_sum_range
    (fun p : ℕ ↦ ∫ x in ((p : ℝ) * h)..(((p + 1 : ℕ) : ℝ) * h), f x) (2 * L), hsum (2 * L)]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [show ((2 * L : ℕ) : ℝ) * h = 2 * Real.pi by dsimp only [h]; push_cast; field_simp [hL0]]

/-- As the angular sampling resolution $L \to \infty$, the discrete Fourier quadrature
`sampledBornDataCoeff (Metric.ball c R) c κ q L m n` converges to `bornDataMatrix R c κ q m n`. -/
theorem tendsto_sampledBornDataCoeff (R : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ sampledBornDataCoeff (Metric.ball c R) c κ q L m n)
      Filter.atTop (nhds (bornDataMatrix R c κ q m n)) := by
  let Ω := Metric.ball c R
  let hΩ : volume Ω ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let F : S1 × S1 → ℂ := fun w ↦ bornFarFieldPattern Ω κ q w.1 w.2 *
    conj (MeasureTheory.modulatedCircleFourierFun κ c m w.1) *
    MeasureTheory.modulatedCircleFourierFun κ c n w.2
  let G : ℝ × ℝ → ℂ := fun z ↦
    F (InnerProductSpace.polarUnitSphere z.1, InnerProductSpace.polarUnitSphere z.2)
  have hF_cont : Continuous F := ((continuous_bornFarFieldPattern hΩ κ q).mul
    (Complex.continuous_conj.comp ((MeasureTheory.continuous_modulatedCircleFourierFun κ c m).comp
      continuous_fst))).mul
    ((MeasureTheory.continuous_modulatedCircleFourierFun κ c n).comp continuous_snd)
  have hG_cont : Continuous G := hF_cont.comp
    ((InnerProductSpace.continuous_polarUnitSphere.comp continuous_fst).prodMk
      (InnerProductSpace.continuous_polarUnitSphere.comp continuous_snd))
  let M : ℝ := κ ^ 2 * Real.sqrt (volume.real Ω) * ‖q‖ *
    ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
  have hcont_sub {a b : ℝ} (hab : a ≤ b) : Continuous fun θ : ℝ ↦ ∫ ψ in a..b, G (θ, ψ) := by
    have : Fact (volume (Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
    simp_rw [intervalIntegral.integral_of_le hab]
    refine continuous_of_dominated
      (fun _ ↦ (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun θ ↦ Eventually.of_forall fun ψ ↦ ?_) (integrable_const M)
      (Eventually.of_forall fun _ ↦ hG_cont.comp (continuous_id.prodMk continuous_const))
    dsimp only [G, F, M]
    rw [norm_mul, norm_mul, RCLike.norm_conj, MeasureTheory.norm_modulatedCircleFourierFun,
      MeasureTheory.norm_modulatedCircleFourierFun, mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_bornFarFieldPattern_le hΩ κ q _ _) (by positivity)
  have htarget : bornDataMatrix R c κ q m n =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ψ in (0 : ℝ)..2 * Real.pi, G (θ, ψ) := by
    rw [bornDataMatrix_def, toContinuousLinearMap_bornForwardMap, L2.inner_def]
    have h1 : (∫ xhat, ⟪MeasureTheory.modulatedCircleFourierBasis κ c m xhat,
          bornFarFieldCLM Ω hΩ κ q (MeasureTheory.modulatedCircleFourierBasis κ c n) xhat⟫_ℂ
          ∂MeasureTheory.unitCircleMeasure) =
        ∫ xhat, ∫ d, F (xhat, d)
          ∂MeasureTheory.unitCircleMeasure ∂MeasureTheory.unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [MeasureTheory.coeFn_modulatedCircleFourierBasis κ c m,
        coeFn_bornFarFieldCLM Ω hΩ κ q (MeasureTheory.modulatedCircleFourierBasis κ c n)]
        with xhat hm hclm
      rw [RCLike.inner_apply, hm, hclm, ← integral_mul_const]
      exact integral_congr_ae ((MeasureTheory.coeFn_modulatedCircleFourierBasis κ c n).mono
        fun d hn ↦ by dsimp only [F]; rw [hn]; ring)
    rw [h1, MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral_zero_two_pi]
    exact intervalIntegral.integral_congr fun θ _ ↦
      MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral_zero_two_pi
        (fun d ↦ F (InnerProductSpace.polarUnitSphere θ, d))
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have huc : UniformContinuousOn G K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε₀ : ℝ := ε / (4 * Real.pi ^ 2 + 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε₀ (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨max N₀ 1, fun L hL_ge ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hL_ge)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hL_gt : Real.pi / δ < (L : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hL_ge))
  let h : ℝ := Real.pi / (L : ℝ)
  have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr hL_pos)
  have hh_lt_δ : h < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hL_pos)]
    exact ((div_lt_iff₀ hδ_pos).mp hL_gt).trans_eq (mul_comm (L : ℝ) δ)
  let pt (k : ℕ) : ℝ := (k : ℝ) * h
  have hstep_le (p : Fin (2 * L)) : pt p.1 ≤ pt (p.1 + 1) := by dsimp only [pt]; gcongr; omega
  have hstep_sub (k : ℕ) : |pt (k + 1) - pt k| = h := by
    rw [show pt (k + 1) - pt k = h by dsimp only [pt]; push_cast; ring, abs_of_pos hh_pos]
  have hstep_top (p : Fin (2 * L)) : pt (p.1 + 1) ≤ 2 * Real.pi := by
    have hp1 : ((p.1 + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast p.2
    calc pt (p.1 + 1) ≤ (2 * (L : ℝ)) * (Real.pi / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hp1 hh_pos.le
      _ = 2 * Real.pi := by field_simp [hL0]
  have hsample : sampledBornDataCoeff Ω c κ q L m n =
      ∑ p : Fin (2 * L), ∑ s : Fin (2 * L),
        ∫ θ in pt p.1..pt (p.1 + 1), ∫ ψ in pt s.1..pt (s.1 + 1), G (pt p.1, pt s.1) := by
    rw [sampledBornDataCoeff_eq_sum_modulatedFourier Ω c κ q hL_pos m n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, Complex.real_smul,
      Complex.real_smul]
    dsimp only [G, F, pt, h]
    rw [equiangularDir_apply, equiangularDir_apply,
      show equiangularAngle L p = (p.1 : ℝ) * (Real.pi / (L : ℝ)) by
        dsimp only [equiangularAngle]; ring,
      show equiangularAngle L s = (s.1 : ℝ) * (Real.pi / (L : ℝ)) by
        dsimp only [equiangularAngle]; ring]
    push_cast; ring
  have hpart : bornDataMatrix R c κ q m n =
      ∑ p : Fin (2 * L), ∑ s : Fin (2 * L),
        ∫ θ in pt p.1..pt (p.1 + 1), ∫ ψ in pt s.1..pt (s.1 + 1), G (θ, ψ) := by
    rw [htarget, ← sum_fin_intervalIntegral (hcont_sub Real.two_pi_pos.le) hL_pos]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinner (θ : ℝ) : (∫ ψ in (0 : ℝ)..2 * Real.pi, G (θ, ψ)) =
        ∑ s : Fin (2 * L), ∫ ψ in pt s.1..pt (s.1 + 1), G (θ, ψ) :=
      (sum_fin_intervalIntegral (by fun_prop : Continuous fun ψ ↦ G (θ, ψ)) hL_pos).symm
    simp_rw [hinner]
    exact intervalIntegral_finset_sum Finset.univ fun s _ ↦
      (hcont_sub (hstep_le s)).intervalIntegrable (pt p.1) (pt (p.1 + 1))
  have hpt_succ (k : ℕ) : pt (k + 1) = pt k + h := by dsimp only [pt]; push_cast; ring
  have hcell (p s : Fin (2 * L)) :
      ‖(∫ θ in pt p.1..pt (p.1 + 1), ∫ ψ in pt s.1..pt (s.1 + 1), G (pt p.1, pt s.1)) -
        (∫ θ in pt p.1..pt (p.1 + 1), ∫ ψ in pt s.1..pt (s.1 + 1), G (θ, ψ))‖ ≤ ε₀ * h ^ 2 := by
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont_sub (hstep_le s)).intervalIntegrable _ _)]
    have houter : ∀ θ ∈ uIoc (pt p.1) (pt (p.1 + 1)),
        ‖(∫ ψ in pt s.1..pt (s.1 + 1), G (pt p.1, pt s.1)) -
          (∫ ψ in pt s.1..pt (s.1 + 1), G (θ, ψ))‖ ≤ ε₀ * h := by
      intro θ hθ; rw [uIoc_of_le (hstep_le p)] at hθ
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun ψ ↦ G (θ, ψ)).intervalIntegrable _ _)]
      have hinner : ∀ ψ ∈ uIoc (pt s.1) (pt (s.1 + 1)),
          ‖G (pt p.1, pt s.1) - G (θ, ψ)‖ ≤ ε₀ := by
        intro ψ hψ; rw [uIoc_of_le (hstep_le s)] at hψ
        have h1 : (pt p.1, pt s.1) ∈ K :=
          ⟨⟨by dsimp only [pt]; positivity, (hstep_le p).trans (hstep_top p)⟩,
            ⟨by dsimp only [pt]; positivity, (hstep_le s).trans (hstep_top s)⟩⟩
        have h2 : (θ, ψ) ∈ K :=
          ⟨⟨le_trans (by dsimp only [pt]; positivity) hθ.1.le, hθ.2.trans (hstep_top p)⟩,
            ⟨le_trans (by dsimp only [pt]; positivity) hψ.1.le, hψ.2.trans (hstep_top s)⟩⟩
        have hd : dist (pt p.1, pt s.1) (θ, ψ) < δ := by
          have hθ' := hθ; rw [hpt_succ] at hθ'
          have hψ' := hψ; rw [hpt_succ] at hψ'
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          refine (max_le ?_ ?_).trans_lt hh_lt_δ
          · rw [abs_le]; exact ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩
          · rw [abs_le]; exact ⟨by linarith [hψ'.2], by linarith [hψ'.1]⟩
        rw [← dist_eq_norm]; exact (hδ _ h1 _ h2 hd).le
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hinner).trans_eq
        (by rw [hstep_sub])
    exact (intervalIntegral.norm_integral_le_of_norm_le_const houter).trans_eq
      (by rw [hstep_sub]; ring)
  rw [dist_eq_norm, hsample, hpart, ← Finset.sum_sub_distrib]
  calc ‖∑ p : Fin (2 * L), ((∑ s : Fin (2 * L), ∫ θ in pt p.1..pt (p.1 + 1),
          ∫ ψ in pt s.1..pt (s.1 + 1), G (pt p.1, pt s.1)) -
        (∑ s : Fin (2 * L), ∫ θ in pt p.1..pt (p.1 + 1),
          ∫ ψ in pt s.1..pt (s.1 + 1), G (θ, ψ)))‖
      ≤ ∑ p : Fin (2 * L), ∑ s : Fin (2 * L), ε₀ * h ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ hcell p s)
    _ = 4 * Real.pi ^ 2 * ε₀ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        push_cast; field_simp [hL0]; ring
    _ < (4 * Real.pi ^ 2 + 1) * ε₀ := by
        nlinarith [div_pos hε (by positivity : 0 < 4 * Real.pi ^ 2 + 1)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### 2. Analytical Born Far-Field Series for Discoidal Inclusions -/

private theorem memLp_discIndicator {Ω : Set E2} (hΩ : volume Ω ≠ ⊤) (c₀ : E2) (r₀ : ℝ) :
    MemLp ((Metric.ball c₀ r₀).indicator (fun _ ↦ (1 : ℂ))) 2 (volume.restrict Ω) :=
  MeasureTheory.memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1 : ℂ)
    (Or.inr (((measure_mono (subset_univ _)).trans_lt
      (Measure.restrict_apply_univ Ω ▸ hΩ.lt_top)).ne))

/-- Characteristic contrast $\chi_{B_{r_0}(c_0)}$ as an element of $L^2(\Omega)$ for any
finite-measure region $\Omega \subseteq \mathbb{R}^2$. -/
def discContrastLp (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ) : Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_discIndicator hΩ c₀ r₀).toLp ((Metric.ball c₀ r₀).indicator (fun _ ↦ (1 : ℂ)))

/-- Almost-everywhere evaluation of `discContrastLp Ω hΩ c₀ r₀` on $\Omega$. -/
theorem coeFn_discContrastLp (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω ≠ ⊤)
    (c₀ : EuclideanSpace ℝ (Fin 2)) (r₀ : ℝ) :
    discContrastLp Ω hΩ c₀ r₀ =ᵐ[volume.restrict Ω]
      (Metric.ball c₀ r₀).indicator (fun _ ↦ (1 : ℂ)) :=
  (memLp_discIndicator hΩ c₀ r₀).coeFn_toLp

/-- Integral representation of `bornFarFieldPattern` for a discoidal inclusion
$B_{r_0}(c_0) \subseteq \Omega$. -/
theorem bornFarFieldPattern_discContrastLp_eq {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume Ω ≠ ⊤) {c₀ : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ}
    (hsub : Metric.ball c₀ r₀ ⊆ Ω) (κ : ℝ)
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern Ω κ (discContrastLp Ω hΩ c₀ r₀) xhat d =
      (κ : ℂ) ^ 2 * ∫ y in Metric.ball c₀ r₀,
        Complex.exp (-Complex.I * (κ : ℂ) *
          (⟪(xhat : EuclideanSpace ℝ (Fin 2)) - (d : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ : ℂ)) := by
  rw [bornFarFieldPattern_def]; congr 1
  have hae : (fun y ↦ discContrastLp Ω hΩ c₀ r₀ y *
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ))) =ᵐ[
      volume.restrict Ω] (Metric.ball c₀ r₀).indicator (fun y ↦
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ))) := by
    filter_upwards [coeFn_discContrastLp Ω hΩ c₀ r₀] with y hy
    rw [hy]; by_cases hmem : y ∈ Metric.ball c₀ r₀ <;> simp [hmem]
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, inter_eq_self_of_subset_left hsub]

private theorem setIntegral_ball_eq_unitDiskMeasure {r₀ : ℝ} (hr₀ : 0 < r₀) (c₀ : E2)
    {f : E2 → ℂ} (hf : Continuous f) :
    (∫ z in Metric.ball c₀ r₀, f z) =
      ((r₀ ^ 2 : ℝ) : ℂ) * ∫ y, f (r₀ • y + c₀) ∂MeasureTheory.unitDiskMeasure := by
  let Φ : E2 → E2 := fun y ↦ r₀ • y + c₀
  have hmeas : Measurable Φ := by fun_prop
  have hinj : Function.Injective Φ := fun y₁ y₂ h ↦ by
    simpa [Φ, smul_smul, inv_mul_cancel₀ hr₀.ne'] using congrArg (r₀⁻¹ • ·) (add_right_cancel h)
  have himg : Φ '' Metric.ball (0 : E2) 1 = Metric.ball c₀ r₀ := by
    ext z; simp only [mem_image, mem_ball, dist_zero_right, Φ]
    refine ⟨?_, fun hz ↦ ⟨r₀⁻¹ • (z - c₀), ?_, by simp [smul_smul, mul_inv_cancel₀ hr₀.ne']⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr₀.le]
      exact mul_lt_of_lt_one_right hr₀ hy
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), ← dist_eq_norm]
      exact (inv_mul_lt_iff₀ hr₀).mpr (by simpa [mul_comm] using hz)
  have hvol : Measure.map Φ (volume : Measure E2) = ENNReal.ofReal (r₀⁻¹ ^ 2) • volume := by
    rw [show Φ = (· + c₀) ∘ (r₀ • ·) from rfl,
      ← Measure.map_map (measurable_add_const c₀) (measurable_const_smul r₀),
      Measure.map_addHaar_smul volume hr₀.ne',
      Measure.map_smul _ (measurable_add_const c₀).aemeasurable,
      (measurePreserving_add_right volume c₀).map_eq, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr₀)), inv_pow]
  have hmap : Measure.map Φ (ENNReal.ofReal (r₀ ^ 2) • MeasureTheory.unitDiskMeasure) =
      volume.restrict (Metric.ball c₀ r₀) := by
    rw [Measure.map_smul _ hmeas.aemeasurable, MeasureTheory.unitDiskMeasure_def]
    have hsub : Measure.map Φ (volume.restrict (Metric.ball (0 : E2) 1)) =
        ENNReal.ofReal (r₀⁻¹ ^ 2) • volume.restrict (Metric.ball c₀ r₀) := by
      ext t ht
      rw [Measure.map_apply hmeas ht, Measure.restrict_apply (hmeas ht), smul_apply,
        Measure.restrict_apply ht, ← himg, ← smul_apply, ← hvol,
        Measure.map_apply hmeas (ht.inter (by rw [himg]; exact measurableSet_ball)),
        preimage_inter, preimage_image_eq _ hinj]
    rw [hsub, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg r₀), inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hr₀.ne'), ENNReal.ofReal_one, one_smul]
  rw [← hmap, integral_map hmeas.aemeasurable hf.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg r₀), Complex.real_smul]

private theorem integral_conj_circleFourierFun_mul (a b : ℤ) :
    ∫ u, conj (MeasureTheory.circleFourierFun a u) * MeasureTheory.circleFourierFun b u
      ∂MeasureTheory.unitCircleMeasure = if a = b then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp MeasureTheory.circleFourierBasis.orthonormal a b, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.coeFn_circleFourierBasis a,
    MeasureTheory.coeFn_circleFourierBasis b] with u ha hb
  rw [RCLike.inner_apply, ha, hb, mul_comm]

/-- Convergent analytical Lommel–Bessel Fourier series for the Born far-field pattern of a
shifted discoidal inclusion $\chi_{B_{r_0}(c_0)} \in L^2(\Omega)$ when $r_0 \ge 0$ and
$B_{r_0}(c_0) \subseteq \Omega$. -/
theorem hasSum_bornFarFieldPattern_discContrastLp {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume Ω ≠ ⊤) {c₀ : EuclideanSpace ℝ (Fin 2)} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hsub : Metric.ball c₀ r₀ ⊆ Ω) (κ : ℝ)
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasSum (fun m : ℤ ↦
      ((2 * Real.pi ^ 2 * (κ * r₀) ^ 2 *
        ((Real.besselJ (m : ℝ) (κ * r₀)) ^ 2 -
          Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * r₀) *
            Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * r₀)) : ℝ) : ℂ) *
        MeasureTheory.modulatedCircleFourierFun κ c₀ m xhat *
        conj (MeasureTheory.modulatedCircleFourierFun κ c₀ m d))
      (bornFarFieldPattern Ω κ (discContrastLp Ω hΩ c₀ r₀) xhat d) := by
  rw [bornFarFieldPattern_discContrastLp_eq hΩ hsub κ xhat d]
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · simp only [mul_zero, sq, zero_mul, Complex.ofReal_zero, Metric.ball_zero, setIntegral_empty]
    exact hasSum_zero
  · rw [setIntegral_ball_eq_unitDiskMeasure hr₀_pos c₀ (by fun_prop)]
    have hsplit (y : E2) :
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), r₀ • y + c₀⟫_ℝ : ℂ)) =
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), c₀⟫_ℝ : ℂ)) *
            Complex.exp (-Complex.I * ((κ * r₀ : ℝ) : ℂ) *
              (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add, inner_add_right, inner_smul_right]; congr 1; push_cast; ring
    simp_rw [hsplit, integral_const_mul]
    let zx : ℂ := ((xhat : E2) 0 : ℂ) + Complex.I * ((xhat : E2) 1 : ℂ)
    let zd : ℂ := ((d : E2) 0 : ℂ) + Complex.I * ((d : E2) 1 : ℂ)
    let F (p : ℤ × ℤ) (y : E2) : ℂ :=
      Complex.I ^ (p.2 - p.1) *
        Complex.exp (Complex.I * ((p.2 - p.1 : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
        (Real.besselJ (p.1 : ℝ) (κ * r₀ * ‖y‖) : ℂ) *
        (Real.besselJ (p.2 : ℝ) (κ * r₀ * ‖y‖) : ℂ) * zx ^ p.1 * (star zd) ^ p.2
    have hzx_norm : ‖zx‖ = 1 := by
      simpa [zx, InnerProductSpace.planarToComplex_def] using
        (InnerProductSpace.norm_planarToComplex (xhat : E2)).trans
          (mem_sphere_zero_iff_norm.mp xhat.2)
    have hzd_norm : ‖zd‖ = 1 := by
      simpa [zd, InnerProductSpace.planarToComplex_def] using
        (InnerProductSpace.norm_planarToComplex (d : E2)).trans (mem_sphere_zero_iff_norm.mp d.2)
    let R₀ : ℝ := |κ * r₀|
    have hF_meas (p : ℤ × ℤ) : Measurable (F p) :=
      (((((measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp InnerProductSpace.measurable_planarArg)))).mul
        (Complex.continuous_ofReal.measurable.comp ((Real.continuous_besselJ_int p.1
          ).measurable.comp (continuous_const.mul continuous_norm).measurable))).mul
        (Complex.continuous_ofReal.measurable.comp ((Real.continuous_besselJ_int p.2
          ).measurable.comp (continuous_const.mul continuous_norm).measurable))).mul
        measurable_const).mul measurable_const)
    have hF_le_ae (p : ℤ × ℤ) : ∀ᵐ y ∂MeasureTheory.unitDiskMeasure,
        ‖F p y‖ ≤ Real.besselJUpperBound R₀ p.1 * Real.besselJUpperBound R₀ p.2 := by
      rw [MeasureTheory.unitDiskMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [mem_ball, dist_zero_right] at hy
      have hexp_norm : ‖Complex.exp (Complex.I * ((p.2 - p.1 : ℤ) : ℂ) *
          (InnerProductSpace.planarArg y : ℂ))‖ = 1 := by
        rw [show Complex.I * ((p.2 - p.1 : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ) =
          ((((p.2 - p.1 : ℤ) : ℝ) * InnerProductSpace.planarArg y : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have harg_le : |κ * r₀ * ‖y‖| ≤ R₀ := by
        rw [abs_mul, abs_norm]; exact mul_le_of_le_one_right (abs_nonneg _) hy.le
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow,
        hexp_norm, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        norm_zpow, hzx_norm, one_zpow, norm_zpow, norm_star, hzd_norm, one_zpow]
      simpa using mul_le_mul (Real.abs_besselJ_int_le_besselJUpperBound harg_le p.1)
        (Real.abs_besselJ_int_le_besselJUpperBound harg_le p.2) (abs_nonneg _)
        (Real.besselJUpperBound_nonneg (abs_nonneg _) p.1)
    have hF_int (p : ℤ × ℤ) : Integrable (F p) MeasureTheory.unitDiskMeasure :=
      (integrable_const (Real.besselJUpperBound R₀ p.1 * Real.besselJUpperBound R₀ p.2)).mono'
        (hF_meas p).aestronglyMeasurable (hF_le_ae p)
    have hF_sum : Summable fun p : ℤ × ℤ ↦ ∫ y, ‖F p y‖ ∂MeasureTheory.unitDiskMeasure := by
      refine ((Real.summable_besselJUpperBound_mul R₀ R₀).mul_left Real.pi).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
      exact (integral_mono_ae (hF_int p).norm (integrable_const _) (hF_le_ae p)).trans_eq
        (by rw [integral_const, MeasureTheory.unitDiskMeasure_real_univ, smul_eq_mul])
    have hpt (y : E2) : HasSum (fun p : ℤ × ℤ ↦ F p y)
        (Complex.exp (-Complex.I * ((κ * r₀ : ℝ) : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ))) :=
      (Complex.hasSum_planeWave_diff_jacobiAnger (κ * r₀)
        (mem_sphere_zero_iff_norm.mp xhat.2) (mem_sphere_zero_iff_norm.mp d.2) y).congr_fun
        fun p ↦ by
          dsimp only [F, zx, zd]
          rw [InnerProductSpace.planarArg_def, InnerProductSpace.planarToComplex_def]
    have hsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    rw [show (∫ y, (∑' p : ℤ × ℤ, F p y) ∂MeasureTheory.unitDiskMeasure) =
        ∫ y, Complex.exp (-Complex.I * ((κ * r₀ : ℝ) : ℂ) *
          (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) ∂MeasureTheory.unitDiskMeasure by
      congr 1 with y; exact (hpt y).tsum_eq] at hsum_int
    have hsqrt2 : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) = 2 * Real.pi :=
      by exact_mod_cast Real.mul_self_sqrt Real.two_pi_pos.le
    let diag : ℤ → ℤ × ℤ := fun m ↦ (m, m)
    have hdiag_inj : Function.Injective diag := fun _ _ h ↦ (Prod.mk.inj h).1
    have hoff : ∀ p : ℤ × ℤ, p ∉ range diag →
        (∫ y, F p y ∂MeasureTheory.unitDiskMeasure) = 0 := by
      rintro ⟨m, n⟩ hmn
      have hne : m ≠ n := fun h ↦ hmn ⟨m, Prod.ext rfl h⟩
      rw [MeasureTheory.integral_unitDiskMeasure_eq_radial_circle (hF_int (m, n))]
      have hslice : ∀ r ∈ Ioo (0 : ℝ) 1,
          (∫ u, F (m, n) (r • (u : E2)) ∂MeasureTheory.unitCircleMeasure) = 0 := by
        intro r hr
        have hu_eq (u : S1) : F (m, n) (r • (u : E2)) =
            (Complex.I ^ (n - m) * (2 * Real.pi) * (Real.besselJ (m : ℝ) (κ * r₀ * r) : ℂ) *
              (Real.besselJ (n : ℝ) (κ * r₀ * r) : ℂ) * zx ^ m * (star zd) ^ n) *
            (conj (MeasureTheory.circleFourierFun m u) * MeasureTheory.circleFourierFun n u) := by
          have hu_norm : ‖r • (u : E2)‖ = r := by
            rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hr.1.le]
          dsimp only [F]
          rw [InnerProductSpace.planarArg_smul_of_pos hr.1, hu_norm,
            MeasureTheory.circleFourierFun_def, MeasureTheory.circleFourierFun_def,
            MeasureTheory.planarAngularMode_def, MeasureTheory.planarAngularMode_def,
            map_div₀, ← Complex.exp_conj, Complex.conj_ofReal,
            show Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) *
                (InnerProductSpace.planarArg (u : E2) : ℂ)) =
              Complex.exp (conj (Complex.I * (m : ℂ) *
                  (InnerProductSpace.planarArg (u : E2) : ℂ))) *
                Complex.exp (Complex.I * (n : ℂ) *
                  (InnerProductSpace.planarArg (u : E2) : ℂ)) by
              rw [← Complex.exp_add]; congr 1; simp; ring,
            ← hsqrt2]
          field_simp [Real.sqrt_ne_zero'.mpr Real.two_pi_pos]
        simp_rw [hu_eq, integral_const_mul, integral_conj_circleFourierFun_mul,
          ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hslice r hr, smul_zero]]
      simp
    have hdiag_sum := (hdiag_inj.hasSum_iff hoff).mpr hsum_int
    have hscale := ((hdiag_sum.mul_left
      (Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), c₀⟫_ℝ : ℂ)))).mul_left
      ((r₀ ^ 2 : ℝ) : ℂ)).mul_left ((κ : ℂ) ^ 2)
    refine hscale.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def, diag]
    have hF_diag (y : E2) : F (m, m) y =
        (((Real.besselJ (m : ℝ) (κ * r₀ * ‖y‖)) ^ 2 : ℝ) : ℂ) * (zx ^ m * (star zd) ^ m) := by
      dsimp only [F]; simp [sq]; ring
    have hint_diag : (∫ y, F (m, m) y ∂MeasureTheory.unitDiskMeasure) =
        ((Real.pi * ((Real.besselJ (m : ℝ) (κ * r₀)) ^ 2 -
          Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * r₀) *
            Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * r₀)) : ℝ) : ℂ) *
          (zx ^ m * (star zd) ^ m) := by
      simp_rw [hF_diag, integral_mul_const]; congr 1
      rw [MeasureTheory.unitDiskMeasure_def]
      have hc : (∫ y in Metric.ball (0 : E2) 1,
          (((Real.besselJ (m : ℝ) (κ * r₀ * ‖y‖)) ^ 2 : ℝ) : ℂ)) =
          ((∫ y in Metric.ball (0 : E2) 1,
            (Real.besselJ (m : ℝ) (κ * r₀ * ‖y‖)) ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealLI.integral_comp_comm _
      rw [hc, Real.setIntegral_ball_besselJ_int_sq m (κ * r₀) zero_le_one]; simp
    have hzx_pow : zx ^ m = (Real.sqrt (2 * Real.pi) : ℂ) *
        MeasureTheory.circleFourierFun m xhat := by
      rw [MeasureTheory.circleFourierFun_eq_zpow, InnerProductSpace.planarToComplex_def,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))]
    have hzd_pow : (star zd) ^ m = (Real.sqrt (2 * Real.pi) : ℂ) *
        conj (MeasureTheory.circleFourierFun m d) := by
      simpa [star_zpow₀, star_mul', RCLike.star_def] using congrArg star (by
        rw [MeasureTheory.circleFourierFun_eq_zpow, InnerProductSpace.planarToComplex_def,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))] :
        zd ^ m = (Real.sqrt (2 * Real.pi) : ℂ) * MeasureTheory.circleFourierFun m d)
    have hmod : Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), c₀⟫_ℝ : ℂ)) *
          (zx ^ m * (star zd) ^ m) =
        (2 * (Real.pi : ℂ)) * MeasureTheory.modulatedCircleFourierFun κ c₀ m xhat *
          conj (MeasureTheory.modulatedCircleFourierFun κ c₀ m d) := by
      rw [hzx_pow, hzd_pow, MeasureTheory.modulatedCircleFourierFun_def,
        MeasureTheory.modulatedCircleFourierFun_def, map_mul, ← Complex.exp_conj,
        show -Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), c₀⟫_ℝ : ℂ) =
          (-Complex.I * (κ : ℂ) * (⟪c₀, (xhat : E2)⟫_ℝ : ℂ)) +
            conj (-Complex.I * (κ : ℂ) * (⟪c₀, (d : E2)⟫_ℝ : ℂ)) by
          rw [inner_sub_left, real_inner_comm (xhat : E2) c₀, real_inner_comm (d : E2) c₀]
          simp; ring,
        Complex.exp_add]
      linear_combination Complex.exp (-Complex.I * (κ : ℂ) * (⟪c₀, (xhat : E2)⟫_ℝ : ℂ)) *
        Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c₀, (d : E2)⟫_ℝ : ℂ))) *
        MeasureTheory.circleFourierFun m xhat * conj (MeasureTheory.circleFourierFun m d) * hsqrt2
    rw [hint_diag]
    exact (calc (κ : ℂ) ^ 2 * (((r₀ ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), c₀⟫_ℝ : ℂ)) *
              (((Real.pi * ((Real.besselJ (m : ℝ) (κ * r₀)) ^ 2 -
                  Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * r₀) *
                    Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * r₀)) : ℝ) : ℂ) *
                (zx ^ m * (star zd) ^ m))))
        = (κ : ℂ) ^ 2 * ((r₀ ^ 2 : ℝ) : ℂ) *
            ((Real.pi * ((Real.besselJ (m : ℝ) (κ * r₀)) ^ 2 -
              Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * r₀) *
                Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * r₀)) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), c₀⟫_ℝ : ℂ)) *
              (zx ^ m * (star zd) ^ m)) := by ring
      _ = ((2 * Real.pi ^ 2 * (κ * r₀) ^ 2 *
            ((Real.besselJ (m : ℝ) (κ * r₀)) ^ 2 -
              Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * r₀) *
                Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * r₀)) : ℝ) : ℂ) *
            MeasureTheory.modulatedCircleFourierFun κ c₀ m xhat *
            conj (MeasureTheory.modulatedCircleFourierFun κ c₀ m d) := by
          rw [hmod]; push_cast; ring).symm

/-! ### 3. Three-Disc Contrast Benchmark, Repaired Formula, and Source Formula Comparison -/

/-- Centers $c_1 = (-0.35, 0.4)$, $c_2 = (-0.1, -0.45)$, $c_3 = (0.45, 0.1)$ of the three-disc
contrast benchmark. -/
def threeDiscsCenter : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(-0.35 : ℝ), 0.4],
    WithLp.toLp 2 ![(-0.1 : ℝ), -0.45],
    WithLp.toLp 2 ![(0.45 : ℝ), 0.1]]

/-- Radii $r_1 = 0.3$, $r_2 = 0.3$, $r_3 = 0.2$ of the three-disc contrast benchmark. -/
def threeDiscsRadius : Fin 3 → ℝ := ![(0.3 : ℝ), 0.3, 0.2]

/-- Complex inclusion weights $(1, -0.25, 0.5)$ of the three-disc contrast benchmark. -/
def threeDiscsWeight : Fin 3 → ℂ := ![(1 : ℂ), -0.25, 0.5]

/-- Piecewise constant three-disc contrast
$q = \chi_{B_{r_1}(c_1)} - 0.25 \chi_{B_{r_2}(c_2)} + 0.5 \chi_{B_{r_3}(c_3)}$ in
$L^2(B_1(0))$. -/
def threeDiscsContrast :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ∑ i : Fin 3, threeDiscsWeight i •
    discContrastLp (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isBounded_ball.measure_lt_top.ne (threeDiscsCenter i) (threeDiscsRadius i)

/-- Positivity of each inclusion radius `threeDiscsRadius i`. -/
theorem threeDiscsRadius_pos (i : Fin 3) : 0 < threeDiscsRadius i := by
  fin_cases i <;> simp [threeDiscsRadius] <;> norm_num

/-- Every disc $B_{r_i}(c_i)$ of the three-disc benchmark is strictly enclosed in the unit ball
$B_1(0)$. -/
theorem threeDiscs_subset_unitBall (i : Fin 3) :
    Metric.ball (threeDiscsCenter i) (threeDiscsRadius i) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hcenter_le : ‖threeDiscsCenter i‖ ≤ 1 - threeDiscsRadius i := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_iff]; fin_cases i <;> simp [threeDiscsCenter, threeDiscsRadius] <;> norm_num
  intro y hy; rw [mem_ball, dist_eq_norm] at hy; rw [mem_ball, dist_zero_right]
  linarith [norm_le_norm_sub_add y (threeDiscsCenter i)]

/-- Pairwise disjointness of the three open discs $B_{r_i}(c_i)$ ($i \in \{0, 1, 2\}$). -/
theorem threeDiscs_pairwise_disjoint :
    Pairwise fun i j : Fin 3 ↦
      Disjoint (Metric.ball (threeDiscsCenter i) (threeDiscsRadius i))
        (Metric.ball (threeDiscsCenter j) (threeDiscsRadius j)) := by
  intro i j hij; refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.le_sqrt (by linarith [threeDiscsRadius_pos i, threeDiscsRadius_pos j]) (by positivity)]
  fin_cases i <;> fin_cases j <;> simp_all [threeDiscsCenter, threeDiscsRadius] <;> norm_num

/-- Exact analytical series representation for `bornFarFieldPattern` of `threeDiscsContrast` on
$B_1(0)$, incorporating all three inclusion weights $(1, -0.25, 0.5)$, all integer angular modes
$m \in \mathbb{Z}$, and the phase-modulated outer-product harmonics. -/
theorem threeDiscs_bornFarFieldPattern_eq (κ : ℝ)
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    bornFarFieldPattern (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) κ
        threeDiscsContrast xhat d =
      ∑ i : Fin 3, threeDiscsWeight i * ∑' m : ℤ,
        ((2 * Real.pi ^ 2 * (κ * threeDiscsRadius i) ^ 2 *
          ((Real.besselJ (m : ℝ) (κ * threeDiscsRadius i)) ^ 2 -
            Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * threeDiscsRadius i) *
              Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * threeDiscsRadius i)) : ℝ) : ℂ) *
          MeasureTheory.modulatedCircleFourierFun κ (threeDiscsCenter i) m xhat *
          conj (MeasureTheory.modulatedCircleFourierFun κ (threeDiscsCenter i) m d) := by
  let Ω := Metric.ball (0 : E2) 1
  let hΩ : volume Ω ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  rw [threeDiscsContrast, Fin.sum_univ_three, Fin.sum_univ_three, bornFarFieldPattern_add hΩ,
    bornFarFieldPattern_add hΩ, bornFarFieldPattern_smul, bornFarFieldPattern_smul,
    bornFarFieldPattern_smul]
  have hdisc (i : Fin 3) := (hasSum_bornFarFieldPattern_discContrastLp hΩ
    (threeDiscsRadius_pos i).le (threeDiscs_subset_unitBall i) κ xhat d).tsum_eq.symm
  rw [hdisc 0, hdisc 1, hdisc 2]

/-- Natural planar extension $z \mapsto e^{-i \kappa \langle c, z \rangle_{\mathbb{R}}}
\mathbf{e}_l(z)$ of `MeasureTheory.modulatedCircleFourierFun` from $S^1$ to $\mathbb{R}^2$. -/
def modulatedPlanarAngularMode (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (l : ℤ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, z⟫_ℝ : ℂ)) * MeasureTheory.planarAngularMode l z

/-- Definitional formula for `modulatedPlanarAngularMode`. -/
theorem modulatedPlanarAngularMode_def (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (l : ℤ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    modulatedPlanarAngularMode κ c l z =
      Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, z⟫_ℝ : ℂ)) *
        MeasureTheory.planarAngularMode l z := by rfl

/-- On unit vectors `u : S¹`, `modulatedPlanarAngularMode` agrees with
`MeasureTheory.modulatedCircleFourierFun`. -/
@[simp, grind =]
theorem modulatedPlanarAngularMode_coe_sphere (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (l : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedPlanarAngularMode κ c l (u : EuclideanSpace ℝ (Fin 2)) =
      MeasureTheory.modulatedCircleFourierFun κ c l u := by
  rw [modulatedPlanarAngularMode_def, MeasureTheory.modulatedCircleFourierFun_def,
    MeasureTheory.circleFourierFun_def]

/-- Literal displayed three-disc series expression
$\sum_{i = 1}^3 \sum_{l = 1}^\infty 2 \pi^2 (\kappa r_i)^2 (J_{l - 1}^2(\kappa r_i) -
J_{l - 2}(\kappa r_i) J_l(\kappa r_i)) \mathbf{e}_l^{c_i}(\widehat{x} - d)$ written with index
$l = k + 1$ for `k : ℕ`. -/
def threeDiscsSourceFormula (κ : ℝ)
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  ∑ i : Fin 3, ∑' k : ℕ,
    ((2 * Real.pi ^ 2 * (κ * threeDiscsRadius i) ^ 2 *
      ((Real.besselJ (k : ℝ) (κ * threeDiscsRadius i)) ^ 2 -
        Real.besselJ (((k : ℤ) - 1 : ℤ) : ℝ) (κ * threeDiscsRadius i) *
          Real.besselJ (((k : ℤ) + 1 : ℤ) : ℝ) (κ * threeDiscsRadius i)) : ℝ) : ℂ) *
      modulatedPlanarAngularMode κ (threeDiscsCenter i) ((k : ℤ) + 1)
        ((xhat : EuclideanSpace ℝ (Fin 2)) - (d : EuclideanSpace ℝ (Fin 2)))

/-- Absolute summability of each `ℕ`-indexed inclusion series appearing in
`threeDiscsSourceFormula`. -/
theorem summable_threeDiscsSourceFormula_term (κ : ℝ)
    (xhat d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin 3) :
    Summable fun k : ℕ ↦
      ((2 * Real.pi ^ 2 * (κ * threeDiscsRadius i) ^ 2 *
        ((Real.besselJ (k : ℝ) (κ * threeDiscsRadius i)) ^ 2 -
          Real.besselJ (((k : ℤ) - 1 : ℤ) : ℝ) (κ * threeDiscsRadius i) *
            Real.besselJ (((k : ℤ) + 1 : ℤ) : ℝ) (κ * threeDiscsRadius i)) : ℝ) : ℂ) *
        modulatedPlanarAngularMode κ (threeDiscsCenter i) ((k : ℤ) + 1)
          ((xhat : EuclideanSpace ℝ (Fin 2)) - (d : EuclideanSpace ℝ (Fin 2))) := by
  let x : ℝ := κ * threeDiscsRadius i
  let C : ℝ := 2 * Real.pi ^ 2 * x ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹
  have hdom1 : Summable fun k : ℕ ↦ Real.besselJUpperBound |x| (k : ℤ) :=
    (Real.summable_besselJUpperBound |x|).comp_injective Nat.cast_injective
  have hdom2 : Summable fun k : ℕ ↦ Real.besselJUpperBound |x| ((k : ℤ) + 1) :=
    (Real.summable_besselJUpperBound |x|).comp_injective fun _ _ h ↦ by omega
  refine Summable.of_norm <|
    ((hdom1.add hdom2).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, modulatedPlanarAngularMode_def, norm_mul,
    norm_bornPhase_eq_one, one_mul, MeasureTheory.norm_planarAngularMode, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2 * x ^ 2), mul_right_comm]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · rw [abs_pow, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_besselJ_int_le_one (k : ℤ) x)).trans
      (Real.abs_besselJ_int_le_besselJUpperBound le_rfl (k : ℤ))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.abs_besselJ_int_le_one ((k : ℤ) - 1) x)).trans
      (Real.abs_besselJ_int_le_besselJUpperBound le_rfl ((k : ℤ) + 1))

/-- At angular grid parameter $L = 125$, the adjacent equiangular directions at indices `62` and
`63` have a nonzero difference vector, avoiding the origin convention of `planarArg`. -/
theorem equiangularDir_62_sub_63_ne_zero :
    (equiangularDir 125 ⟨62, by decide⟩ : EuclideanSpace ℝ (Fin 2)) -
      (equiangularDir 125 ⟨63, by decide⟩ : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro hzero
  have h0 : ((equiangularDir 125 ⟨62, by decide⟩ : E2) -
      (equiangularDir 125 ⟨63, by decide⟩ : E2)) 0 = 0 := by rw [hzero]; simp
  rw [PiLp.sub_apply, equiangularDir_apply_zero, equiangularDir_apply_zero,
    equiangularAngle_apply, equiangularAngle_apply] at h0
  have hcos : Real.cos (Real.pi * ((63 : ℕ) : ℝ) / (125 : ℕ)) =
      -Real.cos (Real.pi * ((62 : ℕ) : ℝ) / (125 : ℕ)) := by
    rw [show Real.pi * ((63 : ℕ) : ℝ) / (125 : ℕ) =
      Real.pi - Real.pi * ((62 : ℕ) : ℝ) / (125 : ℕ) by push_cast; ring, Real.cos_pi_sub]
  have hsin : Real.cos (Real.pi * ((62 : ℕ) : ℝ) / (125 : ℕ)) = Real.sin (Real.pi / 250) := by
    rw [show Real.pi * ((62 : ℕ) : ℝ) / (125 : ℕ) = Real.pi / 2 - Real.pi / 250 by
      push_cast; ring, Real.cos_pi_div_two_sub]
  linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi / 250)
    (by linarith [Real.pi_pos])]

/-- At the benchmark parameters $\kappa = 30$, $L = 125$, and equiangular indices `62` and `63`,
`threeDiscsSourceFormula` differs from the exact `bornFarFieldPattern` of `threeDiscsContrast`. -/
theorem threeDiscs_sourceFormula_ne_bornFarFieldPattern :
    threeDiscsSourceFormula 30 (equiangularDir 125 ⟨62, by decide⟩)
        (equiangularDir 125 ⟨63, by decide⟩) ≠
      bornFarFieldPattern (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 30
        threeDiscsContrast (equiangularDir 125 ⟨62, by decide⟩)
        (equiangularDir 125 ⟨63, by decide⟩) := by
  let m₀ : Fin (2 * 125) := ⟨62, by decide⟩
  let n₀ : Fin (2 * 125) := ⟨63, by decide⟩
  let diff : E2 := (equiangularDir 125 m₀ : E2) - (equiangularDir 125 n₀ : E2)
  have hφ_sub : equiangularAngle 125 n₀ = Real.pi - equiangularAngle 125 m₀ := by
    rw [equiangularAngle_apply, equiangularAngle_apply]; dsimp only [m₀, n₀]; push_cast; ring
  have hφ_sin : Real.cos (equiangularAngle 125 m₀) = Real.sin (Real.pi / 250) := by
    rw [equiangularAngle_apply, show Real.pi * (m₀.1 : ℝ) / (125 : ℕ) =
      Real.pi / 2 - Real.pi / 250 by dsimp only [m₀]; push_cast; ring, Real.cos_pi_div_two_sub]
  have hdiff0 : diff 0 = 2 * Real.sin (Real.pi / 250) := by
    dsimp only [diff]
    rw [PiLp.sub_apply, equiangularDir_apply_zero, equiangularDir_apply_zero, hφ_sub,
      Real.cos_pi_sub, hφ_sin]; ring
  have hdiff1 : diff 1 = 0 := by
    dsimp only [diff]
    rw [PiLp.sub_apply, equiangularDir_apply_one, equiangularDir_apply_one, hφ_sub,
      Real.sin_pi_sub, sub_self]
  have hdiff0_pos : 0 < diff 0 := by
    rw [hdiff0]
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hdiff0_lt : diff 0 < 3.15 / 125 := by
    linarith [hdiff0, Real.sin_le (by positivity : 0 ≤ Real.pi / 250), Real.pi_lt_d2]
  have harg_diff : InnerProductSpace.planarArg diff = 0 := by
    rw [InnerProductSpace.planarArg_def, InnerProductSpace.planarToComplex_def, hdiff1]
    simp [Complex.arg_ofReal_of_nonneg hdiff0_pos.le]
  have hmode_diff (i : Fin 3) (k : ℕ) :
      modulatedPlanarAngularMode 30 (threeDiscsCenter i) ((k : ℤ) + 1) diff =
        Complex.exp (((-30 * ⟪threeDiscsCenter i, diff⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
    rw [modulatedPlanarAngularMode_def, MeasureTheory.planarAngularMode_def, harg_diff]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div, Complex.ofReal_inv]
    congr 2; push_cast; ring
  have hre_lower : (450 : ℝ) <
      (threeDiscsSourceFormula 30 (equiangularDir 125 m₀) (equiangularDir 125 n₀)).re := by
    have hterm_re (i : Fin 3) :
        Real.pi ^ 2 * (30 * threeDiscsRadius i) ^ 2 * (4 / 5) * (5 / 13) ≤
          (∑' k : ℕ,
            ((2 * Real.pi ^ 2 * (30 * threeDiscsRadius i) ^ 2 *
              ((Real.besselJ (k : ℝ) (30 * threeDiscsRadius i)) ^ 2 -
                Real.besselJ (((k : ℤ) - 1 : ℤ) : ℝ) (30 * threeDiscsRadius i) *
                  Real.besselJ (((k : ℤ) + 1 : ℤ) : ℝ) (30 * threeDiscsRadius i)) : ℝ) : ℂ) *
              modulatedPlanarAngularMode 30 (threeDiscsCenter i) ((k : ℤ) + 1) diff).re := by
      let x : ℝ := 30 * threeDiscsRadius i
      let θ : ℝ := -30 * ⟪threeDiscsCenter i, diff⟫_ℝ
      simp_rw [hmode_diff i, tsum_mul_right]
      have hsum_x : (∑' k : ℕ, ((2 * Real.pi ^ 2 * x ^ 2 * ((Real.besselJ (k : ℝ) x) ^ 2 -
            Real.besselJ (((k : ℤ) - 1 : ℤ) : ℝ) x *
              Real.besselJ (((k : ℤ) + 1 : ℤ) : ℝ) x) : ℝ) : ℂ)) =
          ((2 * Real.pi ^ 2 * x ^ 2 *
            ((1 + (Real.besselJ 0 x) ^ 2 + (Real.besselJ 1 x) ^ 2) / 2) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.hasSum
          ((Real.hasSum_nat_besselJ_sq_sub_mul x).mul_left (2 * Real.pi ^ 2 * x ^ 2))).tsum_eq
      change _ ≤ ((∑' k : ℕ, ((2 * Real.pi ^ 2 * x ^ 2 * ((Real.besselJ (k : ℝ) x) ^ 2 -
        Real.besselJ (((k : ℤ) - 1 : ℤ) : ℝ) x *
          Real.besselJ (((k : ℤ) + 1 : ℤ) : ℝ) x) : ℝ) : ℂ)) *
        (Complex.exp ((θ : ℂ) * Complex.I) * (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ))).re
      rw [hsum_x, Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
        ← mul_assoc]
      have hθ_abs : |θ| ≤ Real.pi / 6 := by
        have hinner : ⟪threeDiscsCenter i, diff⟫_ℝ = threeDiscsCenter i 0 * diff 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two, hdiff1]; simp; ring
        have hc0 : |threeDiscsCenter i 0| ≤ 0.45 := by
          fin_cases i <;> simp [threeDiscsCenter] <;> norm_num
        have h1 : |θ| ≤ 30 * 0.45 * (3.15 / 125) := by
          dsimp only [θ]
          rw [hinner, abs_mul, abs_mul, show |(-30 : ℝ)| = 30 by norm_num,
            abs_of_pos hdiff0_pos, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hc0 hdiff0_lt.le hdiff0_pos.le (by positivity)) (by positivity)
        linarith [Real.pi_gt_three]
      have hcos_ge : (4 / 5 : ℝ) ≤ Real.cos θ := by
        have habs_cos : Real.cos |θ| = Real.cos θ := by
          rcases le_total 0 θ with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0, Real.cos_neg]
        have hcos6 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
          (by linarith [Real.pi_pos]) hθ_abs
        have h45 : (4 / 5 : ℝ) ≤ Real.cos (Real.pi / 6) := by
          rw [Real.cos_pi_div_six, le_div_iff₀ two_pos,
            Real.le_sqrt (by positivity) (by positivity)]
          norm_num
        linarith
      have hsqrt_inv : (5 / 13 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [show (5 / 13 : ℝ) = (13 / 5 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (Real.sqrt_pos.mpr Real.two_pi_pos)
          (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩)
      have hA_ge : Real.pi ^ 2 * x ^ 2 ≤
          2 * Real.pi ^ 2 * x ^ 2 * ((1 + (Real.besselJ 0 x) ^ 2 + (Real.besselJ 1 x) ^ 2) / 2) :=
        by nlinarith [sq_nonneg (Real.pi * x), sq_nonneg (Real.besselJ 0 x),
            sq_nonneg (Real.besselJ 1 x)]
      exact mul_le_mul (mul_le_mul hA_ge hcos_ge (by positivity) (by positivity))
        hsqrt_inv (by positivity) (mul_nonneg (by positivity) (le_trans (by positivity) hcos_ge))
    rw [threeDiscsSourceFormula, Complex.re_sum, Fin.sum_univ_three]
    have h0 := hterm_re 0; have h1 := hterm_re 1; have h2 := hterm_re 2
    dsimp only [diff] at h0 h1 h2
    have hr0 : threeDiscsRadius 0 = 0.3 := rfl
    have hr1 : threeDiscsRadius 1 = 0.3 := rfl
    have hr2 : threeDiscsRadius 2 = 0.2 := rfl
    have hlhs : (450 : ℝ) <
        Real.pi ^ 2 * (30 * threeDiscsRadius 0) ^ 2 * (4 / 5) * (5 / 13) +
          Real.pi ^ 2 * (30 * threeDiscsRadius 1) ^ 2 * (4 / 5) * (5 / 13) +
          Real.pi ^ 2 * (30 * threeDiscsRadius 2) ^ 2 * (4 / 5) * (5 / 13) := by
      rw [hr0, hr1, hr2]
      have hpi_sq : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
      linarith
    exact hlhs.trans_le (add_le_add (add_le_add h0 h1) h2)
  have hnorm_upper : ‖bornFarFieldPattern (Metric.ball (0 : E2) 1) 30 threeDiscsContrast
      (equiangularDir 125 m₀) (equiangularDir 125 n₀)‖ < 380 := by
    let Ω := Metric.ball (0 : E2) 1
    let hΩ : volume Ω ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hdisc_bound (i : Fin 3) :
        ‖bornFarFieldPattern Ω 30
            (discContrastLp Ω hΩ (threeDiscsCenter i) (threeDiscsRadius i))
            (equiangularDir 125 m₀) (equiangularDir 125 n₀)‖ ≤
          900 * Real.pi * (threeDiscsRadius i) ^ 2 := by
      rw [bornFarFieldPattern_discContrastLp_eq hΩ (threeDiscs_subset_unitBall i), norm_mul,
        norm_pow, show ‖((30 : ℝ) : ℂ)‖ = 30 by rw [Complex.norm_real]; norm_num]
      have hint_le : ‖∫ y in Metric.ball (threeDiscsCenter i) (threeDiscsRadius i),
            Complex.exp (-Complex.I * ((30 : ℝ) : ℂ) * (⟪diff, y⟫_ℝ : ℂ))‖ ≤
          Real.pi * (threeDiscsRadius i) ^ 2 := by
        calc ‖∫ y in Metric.ball (threeDiscsCenter i) (threeDiscsRadius i),
              Complex.exp (-Complex.I * ((30 : ℝ) : ℂ) * (⟪diff, y⟫_ℝ : ℂ))‖
            ≤ ∫ y in Metric.ball (threeDiscsCenter i) (threeDiscsRadius i),
                ‖Complex.exp (-Complex.I * ((30 : ℝ) : ℂ) * (⟪diff, y⟫_ℝ : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = Real.pi * (threeDiscsRadius i) ^ 2 := by
              simp_rw [norm_bornPhase_eq_one 30, setIntegral_const, smul_eq_mul, mul_one,
                Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
                ENNReal.toReal_pow, ENNReal.toReal_ofReal (threeDiscsRadius_pos i).le,
                ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
      dsimp only [diff] at hint_le
      nlinarith
    rw [threeDiscsContrast, Fin.sum_univ_three, bornFarFieldPattern_add hΩ,
      bornFarFieldPattern_add hΩ, bornFarFieldPattern_smul, bornFarFieldPattern_smul,
      bornFarFieldPattern_smul]
    have htri :
        ‖threeDiscsWeight 0 * bornFarFieldPattern Ω 30
              (discContrastLp Ω hΩ (threeDiscsCenter 0) (threeDiscsRadius 0))
              (equiangularDir 125 m₀) (equiangularDir 125 n₀) +
            threeDiscsWeight 1 * bornFarFieldPattern Ω 30
              (discContrastLp Ω hΩ (threeDiscsCenter 1) (threeDiscsRadius 1))
              (equiangularDir 125 m₀) (equiangularDir 125 n₀) +
            threeDiscsWeight 2 * bornFarFieldPattern Ω 30
              (discContrastLp Ω hΩ (threeDiscsCenter 2) (threeDiscsRadius 2))
              (equiangularDir 125 m₀) (equiangularDir 125 n₀)‖ ≤
          ‖threeDiscsWeight 0‖ * (900 * Real.pi * (threeDiscsRadius 0) ^ 2) +
            ‖threeDiscsWeight 1‖ * (900 * Real.pi * (threeDiscsRadius 1) ^ 2) +
            ‖threeDiscsWeight 2‖ * (900 * Real.pi * (threeDiscsRadius 2) ^ 2) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      all_goals rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hdisc_bound _) (norm_nonneg _)
    have hw0 : ‖threeDiscsWeight 0‖ = 1 := by simp [threeDiscsWeight]
    have hw1 : ‖threeDiscsWeight 1‖ = 0.25 := by
      rw [show threeDiscsWeight 1 = ((-0.25 : ℝ) : ℂ) by simp [threeDiscsWeight],
        Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hw2 : ‖threeDiscsWeight 2‖ = 0.5 := by
      rw [show threeDiscsWeight 2 = ((0.5 : ℝ) : ℂ) by simp [threeDiscsWeight],
        Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hr0 : threeDiscsRadius 0 = 0.3 := rfl
    have hr1 : threeDiscsRadius 1 = 0.3 := rfl
    have hr2 : threeDiscsRadius 2 = 0.2 := rfl
    have hrhs : ‖threeDiscsWeight 0‖ * (900 * Real.pi * (threeDiscsRadius 0) ^ 2) +
        ‖threeDiscsWeight 1‖ * (900 * Real.pi * (threeDiscsRadius 1) ^ 2) +
        ‖threeDiscsWeight 2‖ * (900 * Real.pi * (threeDiscsRadius 2) ^ 2) < 380 := by
      rw [hw0, hw1, hw2, hr0, hr1, hr2]
      linarith [Real.pi_lt_d2]
    exact htri.trans_lt hrhs
  intro heq
  have hle : (threeDiscsSourceFormula 30 (equiangularDir 125 m₀) (equiangularDir 125 n₀)).re ≤
      ‖bornFarFieldPattern (Metric.ball (0 : E2) 1) 30 threeDiscsContrast
        (equiangularDir 125 m₀) (equiangularDir 125 n₀)‖ := by
    rw [← heq]; exact Complex.re_le_norm _
  linarith

end Papers.arxiv_2606_05977

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10575.LinearFractionalClassification
public import PaperLib.Dynamics.LinearDynamics.HilbertShadowing
public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Positive Shadowing for Hyperbolic Disk Automorphisms (HA Case)

This module formalizes Subsection 3.3 (`HA case`) of `arXiv:2603.10575` under standard Lean
axioms, proving that the composition operator `lftCompOp φ` on `TauCeti.HardySpace` induced by
any hyperbolic disk automorphism `φ` satisfies `HasPositiveShadowing`.

Specifically, we prove directly from first principles:
1. Operator norm bounds for `hyperbolicAutForm r` and its inverse, giving the upper spectral
   inclusion `σ(C_{φ_r}) ⊆ {λ ∈ ℂ | √κ ≤ |λ| ≤ 1/√κ}` (`κ = (1 - r)/(1 + r)`).
2. Explicit half-plane Hardy eigenfunctions `(1 - z)/(1 + z) ^ α` for `-1/2 < Re(α) < 1/2`,
   yielding the full annulus spectrum of `C_{φ_r}` and of `C_φ` for every hyperbolic disk
   automorphism `φ` (Martínez-Avendaño–Rosenthal, Theorem 5.4.10).
3. Cayley conjugation to `Complex.HalfPlaneHardySpace` and an explicit convergent Neumann-type
   right inverse of `C_{φ_r} - λ I` on the open annulus `{λ ∈ ℂ | √κ < |λ| < 1/√κ}`,
   showing surjectivity and `λ ∉ σ_r(C_{φ_r})`.
4. Positive shadowing for every hyperbolic disk automorphism `φ` via
   `Dynamics.hasLinearShadowing_of_disjoint_rightSpectrum`.

## Main declarations

- `norm_lftCompOp_hyperbolicAutForm_le`, `spectrum_lftCompOp_hyperbolicAutForm_subset`,
  `spectrum_lftCompOp_hyperbolicAutForm`, `spectrum_lftCompOp_of_isHA`: spectral description of
  hyperbolic automorphism composition operators on `TauCeti.HardySpace`.
- `cayleyConj`, `isRightInvertible_lftCompOp_hyperbolicAutForm_sub`,
  `surjective_lftCompOp_hyperbolicAutForm_sub`, `not_mem_rightSpectrum_hyperbolicAutForm`:
  explicit right inverse and surjectivity on the interior of the spectral annulus.
- `LinearFractionalSelfMap.IsHA.hasPositiveShadowing`: every hyperbolic disk automorphism induces
  a composition operator with the positive shadowing property.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`, Subsection 3.3,
lines 517–533):
- Theorem A (`\label{Pituk}`, `Arquivo_corrigido.tex:519-520`): formalized in full in
  `ShadowingDefs.lean` (`hasTwoSidedShadowing_iff_disjoint_rightSpectrum`).
- Equation `\eqref{spectrum}` (`Arquivo_corrigido.tex:523-526`, Martínez-Avendaño–Rosenthal
  Theorem 5.4.10 / Cowen–MacCluer Theorem 7.4): `spectrum_lftCompOp_of_isHA`.
- Proposition 3.5 (`\label{hyperbolic automorphism}`, `Arquivo_corrigido.tex:529-530`):
  `LinearFractionalSelfMap.IsHA.hasPositiveShadowing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Metric Set Filter MeasureTheory Topology
open scoped ComplexConjugate OnePoint

/-! ### Part 1: Operator norm bounds and spectral containment -/

private lemma norm_lftCompOp_le_of_apply_zero (φ : LinearFractionalSelfMap) :
    ‖lftCompOp φ‖ ≤ Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
  have hden0 : 0 ≤ 1 - ‖φ 0‖ :=
    sub_nonneg.mpr (mem_ball_zero_iff.mp (φ.apply_mem_disk (mem_ball_self zero_lt_one))).le
  have hsq : 0 ≤ Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hsq fun f ↦ ?_
  have hcomm : lftCompOp φ f =
      diskHardySpaceTwoEquiv (lftDiskHardyCompOp 2 φ (diskHardySpaceTwoEquiv.symm f)) := by
    rw [diskHardySpaceTwoEquiv_lftDiskHardyCompOp, diskHardySpaceTwoEquiv.apply_symm_apply]
  have hnorm_eq : ‖lftCompOp φ f‖ = ‖lftDiskHardyCompOp 2 φ (diskHardySpaceTwoEquiv.symm f)‖ := by
    rw [hcomm, diskHardySpaceTwoEquiv.norm_map]
  have hcomp_le : ‖lftDiskHardyCompOp 2 φ‖ ≤ Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
    rw [lftDiskHardyCompOp_def]
    refine (Complex.DiskHardySpace.norm_compOp_le 2 φ.differentiableOn_disk
      (fun _ hz ↦ φ.apply_mem_disk hz)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, one_div]
  calc
    ‖lftCompOp φ f‖ = ‖lftDiskHardyCompOp 2 φ (diskHardySpaceTwoEquiv.symm f)‖ := hnorm_eq
    _ ≤ ‖lftDiskHardyCompOp 2 φ‖ * ‖diskHardySpaceTwoEquiv.symm f‖ :=
      (lftDiskHardyCompOp 2 φ).le_opNorm _
    _ = ‖lftDiskHardyCompOp 2 φ‖ * ‖f‖ := by rw [diskHardySpaceTwoEquiv.symm.norm_map]
    _ ≤ Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) * ‖f‖ := by gcongr

/-- Operator-norm upper bound for the canonical hyperbolic automorphism composition operator
`lftCompOp (hyperbolicAutForm r hr0 hr1)`. -/
theorem norm_lftCompOp_hyperbolicAutForm_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ‖lftCompOp (hyperbolicAutForm r hr0 hr1)‖ ≤
      (Real.sqrt ((1 - r) / (1 + r)))⁻¹ := by
  have h0 : (hyperbolicAutForm r hr0 hr1) 0 = (r : ℂ) := by
    simp [hyperbolicAutForm_apply]
  have hn : ‖(hyperbolicAutForm r hr0 hr1) 0‖ = r := by
    rw [h0, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hκ : ((1 + r) / (1 - r)) = ((1 - r) / (1 + r))⁻¹ := by
    rw [inv_div]
  refine (norm_lftCompOp_le_of_apply_zero _).trans_eq ?_
  rw [hn, hκ, Real.sqrt_inv]

private lemma hyperbolicAutForm_inv_apply_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ((hyperbolicAutForm r hr0 hr1).invOfAut (hyperbolicAutForm_isDiskAutomorphism r hr0 hr1)) 0 =
      (-r : ℂ) := by
  let φ := hyperbolicAutForm r hr0 hr1
  let hφ := hyperbolicAutForm_isDiskAutomorphism r hr0 hr1
  have hmr : (-r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hval : φ (-r : ℂ) = 0 := by
    rw [hyperbolicAutForm_apply]
    simp
  have hinv := φ.invOfAut_comp_apply hφ hmr
  dsimp only [Function.comp_apply, id_eq] at hinv
  rwa [hval] at hinv

private lemma norm_lftCompOp_hyperbolicAutForm_inv_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ‖(lftCompOpEquiv (hyperbolicAutForm r hr0 hr1)
        (hyperbolicAutForm_isDiskAutomorphism r hr0 hr1)).symm.toContinuousLinearMap‖ ≤
      (Real.sqrt ((1 - r) / (1 + r)))⁻¹ := by
  rw [symm_toContinuousLinearMap_lftCompOpEquiv]
  refine (norm_lftCompOp_le_of_apply_zero _).trans_eq ?_
  rw [hyperbolicAutForm_inv_apply_zero r hr0 hr1, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hr0.le,
    show (1 + r) / (1 - r) = ((1 - r) / (1 + r))⁻¹ from by rw [inv_div], Real.sqrt_inv]

/-- Upper spectral containment for `lftCompOp (hyperbolicAutForm r hr0 hr1)`: the spectrum lies in
the closed annulus `{ζ : ℂ | √κ ≤ ‖ζ‖ ≤ (√κ)⁻¹}` where `κ = (1 - r) / (1 + r)`. -/
theorem spectrum_lftCompOp_hyperbolicAutForm_subset (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    spectrum ℂ (lftCompOp (hyperbolicAutForm r hr0 hr1)) ⊆
      {ζ : ℂ | Real.sqrt ((1 - r) / (1 + r)) ≤ ‖ζ‖ ∧
        ‖ζ‖ ≤ (Real.sqrt ((1 - r) / (1 + r)))⁻¹} := by
  let φ := hyperbolicAutForm r hr0 hr1
  let hφ := hyperbolicAutForm_isDiskAutomorphism r hr0 hr1
  let U := lftCompOpEquiv φ hφ
  let T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := lftCompOp φ
  let S : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := U.symm.toContinuousLinearMap
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hTS : T * S = 1 := by
    ext f : 1
    change lftCompOp φ (U.symm f) = f
    rw [← lftCompOpEquiv_apply φ hφ]
    exact U.apply_symm_apply f
  have hST : S * T = 1 := by
    ext f : 1
    change U.symm (lftCompOp φ f) = f
    rw [← lftCompOpEquiv_apply φ hφ]
    exact U.symm_apply_apply f
  have hT_unit : IsUnit T := ⟨⟨T, S, hTS, hST⟩, rfl⟩
  have : Nontrivial TauCeti.HardySpace :=
    ⟨⟨TauCeti.hardyBasis 0, 0, TauCeti.hardyBasis.orthonormal.ne_zero 0⟩⟩
  intro ζ hζ
  have hζ_upper : ‖ζ‖ ≤ (Real.sqrt κ)⁻¹ :=
    (spectrum.norm_le_norm_of_mem hζ).trans (norm_lftCompOp_hyperbolicAutForm_le r hr0 hr1)
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    subst h0
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hζ
    exact hζ hT_unit
  have hinv_mem : ζ⁻¹ ∈ spectrum ℂ S := by
    rw [spectrum.mem_iff]
    intro hunit
    apply (spectrum.mem_iff.mp hζ)
    have hneg_unit : IsUnit ((-ζ) • T) := by
      refine ⟨⟨(-ζ) • T, (-ζ)⁻¹ • S, ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hζ_ne), hTS, one_smul]
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hζ_ne), hST, one_smul]
    have hfac : algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ζ - T =
        ((-ζ) • T) * (algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ζ⁻¹ - S) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_sub,
        smul_mul_smul_comm, mul_one, smul_mul_assoc, hTS, neg_mul,
        mul_inv_cancel₀ hζ_ne, neg_one_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    rw [hfac]
    exact hneg_unit.mul hunit
  have hinv_le : ‖ζ‖⁻¹ ≤ (Real.sqrt κ)⁻¹ := by
    have h1 := (spectrum.norm_le_norm_of_mem hinv_mem).trans
      (norm_lftCompOp_hyperbolicAutForm_inv_le r hr0 hr1)
    simpa only [norm_inv] using h1
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
  have hζ_lower : Real.sqrt κ ≤ ‖ζ‖ := by
    rw [inv_le_inv₀ hζ_pos hsqrt_pos] at hinv_le
    exact hinv_le
  exact ⟨hζ_lower, hζ_upper⟩

/-! ### Part 2: Eigenfunctions and full annulus spectrum -/

private lemma cayleyPt_mem_openRightHalfPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - z) / (1 + z) ∈ Complex.openRightHalfPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 + z ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hz1
    exact lt_irrefl (1 : ℝ) hz1
  rw [Complex.mem_openRightHalfPlane_iff]
  have hmul : ((1 - z) * starRingEnd ℂ (1 + z)).re = 1 - Complex.normSq z := by
    simp [Complex.normSq_apply]
    ring
  have hsq : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hmul]
  exact mul_pos (sub_pos.mpr hsq) (inv_pos.mpr (Complex.normSq_pos.mpr h1z))

private lemma cayleyPt_mem_ball_of_rightHalfPlane {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) :
    (1 - w) / (1 + w) ∈ Metric.ball (0 : ℂ) 1 := by
  have hw0 : 0 < w.re := Complex.mem_openRightHalfPlane_iff.mp hw
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr h1w),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have hdiff : Complex.normSq (1 + w) - Complex.normSq (1 - w) = 4 * w.re := by
    simp [Complex.normSq_apply]
    ring
  linarith

private lemma cayleyPt_involutive {u : ℂ} (hu : 1 + u ≠ 0) :
    (1 - (1 - u) / (1 + u)) / (1 + (1 - u) / (1 + u)) = u := by
  have h2 : 1 + (1 - u) / (1 + u) ≠ 0 := by
    rw [one_add_div hu]
    simp [hu]
  field_simp [hu, h2]
  ring

private def halfPlaneEigenFn (α w : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) * w ^ α / (1 + w)

private lemma differentiableOn_halfPlaneEigenFn (α : ℂ) :
    DifferentiableOn ℂ (halfPlaneEigenFn α) Complex.openRightHalfPlane := by
  intro w hw
  have hw0 : 0 < w.re := Complex.mem_openRightHalfPlane_iff.mp hw
  have hw_slit : w ∈ Complex.slitPlane := Or.inl hw0
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  exact (((differentiableAt_const (Real.sqrt 2 : ℂ)).mul
    (differentiableAt_id.cpow_const hw_slit)).div
    (differentiableAt_id.const_add 1) h1w).differentiableWithinAt

private lemma integrableOn_abs_rpow_Icc_neg_one_one {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ s) (Set.Icc (-1) 1) volume := by
  have hpos : IntegrableOn (fun y : ℝ ↦ y ^ s) (Set.Icc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hs)
  have hpos' : IntegrableOn (fun y : ℝ ↦ |y| ^ s) (Set.Icc 0 1) volume :=
    hpos.congr_fun (fun y hy ↦ by rw [abs_of_nonneg hy.1]) measurableSet_Icc
  have hneg : IntegrableOn (fun y : ℝ ↦ |y| ^ s) (Set.Icc (-1) 0) volume := by
    have hcomp :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun y : ℝ ↦ |y| ^ s)
        (s := Set.Icc (0 : ℝ) 1)).mpr hpos'
    have hpre : Neg.neg ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1) 0 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by simp [abs_neg]) measurableSet_Icc
  exact (hneg.union hpos').mono_set fun y hy ↦ by
    rcases le_total y 0 with h | h
    · exact Or.inl ⟨hy.1, h⟩
    · exact Or.inr ⟨h, hy.2⟩

private lemma integrableOn_abs_rpow_compl_Icc {s : ℝ} (hs : s < -1) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ s) (Set.Icc (-1) 1)ᶜ volume := by
  have hpos : IntegrableOn (fun y : ℝ ↦ y ^ s) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt hs zero_lt_one
  have hpos' : IntegrableOn (fun y : ℝ ↦ |y| ^ s) (Set.Ioi 1) volume :=
    hpos.congr_fun (fun y hy ↦ by rw [abs_of_pos (zero_lt_one.trans hy)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ ↦ |y| ^ s) (Set.Iio (-1)) volume := by
    have hcomp :=
      ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun y : ℝ ↦ |y| ^ s)
        (s := Set.Ioi (1 : ℝ))).mpr hpos'
    have hpre : Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by simp [abs_neg]) measurableSet_Iio
  have hsub : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  rw [hsub]
  exact hneg.union hpos'

private lemma halfPlaneEigenFn_vertical_bound (α : ℂ) (hα1 : -(1 / 2 : ℝ) < α.re)
    (hα2 : α.re < 1 / 2) :
    ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦ ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ M := by
  let C₀ : ℝ := (Real.sqrt 2 * Real.exp (|α.im| * (Real.pi / 2))) ^ 2
  have hC₀ : 0 ≤ C₀ := sq_nonneg _
  have hpt : ∀ {x y : ℝ}, 0 < x →
      ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
        C₀ * (‖(x : ℂ) + I * (y : ℂ)‖ ^ (2 * α.re) /
          ‖1 + ((x : ℂ) + I * (y : ℂ))‖ ^ 2) := fun {x y} hx ↦ by
    set w : ℂ := (x : ℂ) + I * (y : ℂ)
    have hw_re : w.re = x := by simp [w]
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp [w] at this
      linarith
    have harg : |Complex.arg w| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [hw_re] using hx))
    have hexp_le : -α.im * Complex.arg w ≤ |α.im| * (Real.pi / 2) := by
      calc
        -α.im * Complex.arg w ≤ |-α.im * Complex.arg w| := le_abs_self _
        _ = |α.im| * |Complex.arg w| := by rw [abs_mul, abs_neg]
        _ ≤ |α.im| * (Real.pi / 2) := by gcongr
    have hcpow : ‖w ^ α‖ ≤ Real.exp (|α.im| * (Real.pi / 2)) * ‖w‖ ^ α.re := by
      rw [Complex.norm_cpow_of_ne_zero hw0, div_eq_mul_inv, ← Real.exp_neg,
        mul_comm (‖w‖ ^ α.re)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg (norm_nonneg w) _)
      simpa only [neg_mul, mul_comm (Complex.arg w)] using hexp_le
    have hnum : ‖(Real.sqrt 2 : ℂ) * w ^ α‖ ≤
        (Real.sqrt 2 * Real.exp (|α.im| * (Real.pi / 2))) * ‖w‖ ^ α.re := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc
        Real.sqrt 2 * ‖w ^ α‖ ≤
            Real.sqrt 2 * (Real.exp (|α.im| * (Real.pi / 2)) * ‖w‖ ^ α.re) := by gcongr
        _ = (Real.sqrt 2 * Real.exp (|α.im| * (Real.pi / 2))) * ‖w‖ ^ α.re := by ring
    have hsq_rpow : (‖w‖ ^ α.re) ^ 2 = ‖w‖ ^ (2 * α.re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
      ring_nf
    rw [halfPlaneEigenFn, norm_div, div_pow]
    refine (div_le_div_of_nonneg_right ?_ (sq_nonneg _)).trans_eq (mul_div_assoc' _ _ _).symm
    calc
      ‖(Real.sqrt 2 : ℂ) * w ^ α‖ ^ 2
          ≤ ((Real.sqrt 2 * Real.exp (|α.im| * (Real.pi / 2))) * ‖w‖ ^ α.re) ^ 2 := by
        gcongr
      _ = C₀ * ‖w‖ ^ (2 * α.re) := by rw [mul_pow, hsq_rpow]
  have hcont : ∀ {x : ℝ}, 0 < x →
      Continuous (fun y : ℝ ↦ ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2) :=
    fun {x} hx ↦ by
      have hdiff : Continuous (fun y : ℝ ↦ halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))) :=
        (differentiableOn_halfPlaneEigenFn α).continuousOn.comp_continuous
          (continuous_const.add (continuous_const.mul continuous_ofReal))
          fun y ↦ by simp [Complex.mem_openRightHalfPlane_iff, hx]
      exact hdiff.norm.pow 2
  have hnorm_w : ∀ {x y : ℝ}, ‖(x : ℂ) + I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun {x y} ↦ by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  have hnorm_1w : ∀ {x y : ℝ}, ‖1 + ((x : ℂ) + I * (y : ℂ))‖ ^ 2 = (1 + x) ^ 2 + y ^ 2 :=
    fun {x y} ↦ by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, sq]
  have hle_1w : ∀ {x y : ℝ}, 0 < x → ‖(x : ℂ) + I * (y : ℂ)‖ ≤ ‖1 + ((x : ℂ) + I * (y : ℂ))‖ :=
    fun {x y} hx ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_w, hnorm_1w]
      nlinarith
  have hy_le_w : ∀ {x y : ℝ}, |y| ≤ ‖(x : ℂ) + I * (y : ℂ)‖ := fun {x y} ↦ by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hnorm_w]
    nlinarith [sq_nonneg x]
  by_cases hα_neg : α.re < 0
  · let g : ℝ → ℝ := fun y ↦
      Set.indicator (Set.Icc (-1) 1) (fun y ↦ |y| ^ (2 * α.re)) y + (1 + y ^ 2)⁻¹
    have hg_int : Integrable g volume :=
      ((integrableOn_abs_rpow_Icc_neg_one_one (by linarith)).integrable_indicator
        measurableSet_Icc).add integrable_inv_one_add_sq
    refine ⟨C₀ * ∫ y : ℝ, g y, fun x hx ↦ ?_⟩
    have hae : ∀ᵐ y : ℝ, ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ C₀ * g y := by
      have hne0 : ∀ᵐ y : ℝ, y ≠ (0 : ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hne0] with y hy0
      refine (hpt hx).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      set w : ℂ := (x : ℂ) + I * (y : ℂ)
      have h1w_ge : 1 + y ^ 2 ≤ ‖1 + w‖ ^ 2 := by
        rw [hnorm_1w]
        nlinarith
      have h1w_pos : 0 < ‖1 + w‖ ^ 2 := by linarith [sq_nonneg y]
      by_cases hy1 : |y| ≤ 1
      · have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy1
        have hrpow : ‖w‖ ^ (2 * α.re) ≤ |y| ^ (2 * α.re) :=
          Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hy0) hy_le_w (by linarith)
        have hdiv : ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ |y| ^ (2 * α.re) := by
          have h1le : 1 ≤ ‖1 + w‖ ^ 2 := by nlinarith [sq_nonneg y]
          exact (div_le_self (Real.rpow_nonneg (norm_nonneg w) _) h1le).trans hrpow
        calc
          ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ |y| ^ (2 * α.re) := hdiv
          _ ≤ Set.indicator (Set.Icc (-1) 1) (fun y ↦ |y| ^ (2 * α.re)) y + (1 + y ^ 2)⁻¹ := by
            rw [Set.indicator_of_mem hy_mem]
            exact le_add_of_nonneg_right (by positivity)
      · have hw_ge1 : 1 ≤ ‖w‖ := (lt_of_not_ge hy1).le.trans hy_le_w
        have hrpow : ‖w‖ ^ (2 * α.re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hw_ge1 (by linarith)
        have hdiv : ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ (1 + y ^ 2)⁻¹ := by
          calc
            ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ 1 / ‖1 + w‖ ^ 2 :=
              div_le_div_of_nonneg_right hrpow h1w_pos.le
            _ ≤ (1 + y ^ 2)⁻¹ := by
              rw [one_div]
              exact inv_anti₀ (by positivity) h1w_ge
        calc
          ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ (1 + y ^ 2)⁻¹ := hdiv
          _ ≤ g y := le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    have hint : Integrable (fun y : ℝ ↦ ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume :=
      (hg_int.const_mul C₀).mono' (hcont hx).aestronglyMeasurable
        (hae.mono fun y hy ↦ by
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hy)
    exact ⟨hint, (integral_mono_ae hint (hg_int.const_mul C₀) hae).trans_eq
      (integral_const_mul C₀ g)⟩
  · have hα_nn : 0 ≤ α.re := le_of_not_gt hα_neg
    let g : ℝ → ℝ := fun y ↦
      Set.indicator (Set.Icc (-1) 1) (fun _ ↦ (1 : ℝ)) y +
        Set.indicator (Set.Icc (-1) 1)ᶜ (fun y ↦ |y| ^ (2 * α.re - 2)) y
    have hg_int : Integrable g volume :=
      ((integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc).add
        ((integrableOn_abs_rpow_compl_Icc (by linarith)).integrable_indicator
          measurableSet_Icc.compl)
    refine ⟨C₀ * ∫ y : ℝ, g y, fun x hx ↦ ?_⟩
    have hbound : ∀ y : ℝ, ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2 ≤ C₀ * g y := by
      intro y
      refine (hpt hx).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      set w : ℂ := (x : ℂ) + I * (y : ℂ)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp [w] at hre
        linarith
      have h1w_ge1 : 1 ≤ ‖1 + w‖ := by
        rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, hnorm_1w]
        nlinarith [sq_nonneg y]
      have h1w_pos : 0 < ‖1 + w‖ ^ 2 := by positivity
      by_cases hy1 : |y| ≤ 1
      · have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy1
        have hw_le : ‖w‖ ^ (2 * α.re) ≤ ‖1 + w‖ ^ (2 * α.re) :=
          Real.rpow_le_rpow (norm_nonneg w) (hle_1w hx) (by linarith)
        have h1w_le : ‖1 + w‖ ^ (2 * α.re) ≤ ‖1 + w‖ ^ 2 := by
          calc
            ‖1 + w‖ ^ (2 * α.re) ≤ ‖1 + w‖ ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1w_ge1 (by linarith)
            _ = ‖1 + w‖ ^ 2 := Real.rpow_two _
        have hdiv : ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ 1 :=
          (div_le_one h1w_pos).mpr (hw_le.trans h1w_le)
        calc
          ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ 1 := hdiv
          _ ≤ g y := by
            dsimp only [g]
            rw [Set.indicator_of_mem hy_mem]
            exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      · have hy_nmem : y ∉ Set.Icc (-1) 1 := fun hm ↦ hy1 (abs_le.mpr hm)
        have hy_gt1 : 1 < |y| := lt_of_not_ge hy1
        have hy_pos : 0 < |y| := zero_lt_one.trans hy_gt1
        have hw_le_1w : ‖w‖ ^ 2 ≤ ‖1 + w‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg w) (norm_nonneg (1 + w))).mpr (hle_1w hx)
        have hrpow_div : ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ ‖w‖ ^ (2 * α.re - 2) := by
          calc
            ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ ‖w‖ ^ (2 * α.re) / ‖w‖ ^ 2 :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (norm_nonneg w) _)
                (sq_pos_of_pos hw_pos) hw_le_1w
            _ = ‖w‖ ^ (2 * α.re) / ‖w‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
            _ = ‖w‖ ^ (2 * α.re - 2) := (Real.rpow_sub hw_pos _ _).symm
        have hrpow_y : ‖w‖ ^ (2 * α.re - 2) ≤ |y| ^ (2 * α.re - 2) :=
          Real.rpow_le_rpow_of_nonpos hy_pos hy_le_w (by linarith)
        calc
          ‖w‖ ^ (2 * α.re) / ‖1 + w‖ ^ 2 ≤ |y| ^ (2 * α.re - 2) := hrpow_div.trans hrpow_y
          _ ≤ g y := by
            dsimp only [g]
            rw [Set.indicator_of_mem (show y ∈ (Set.Icc (-1 : ℝ) 1)ᶜ from hy_nmem)]
            exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    have hint : Integrable (fun y : ℝ ↦ ‖halfPlaneEigenFn α ((x : ℂ) + I * (y : ℂ))‖ ^ 2) volume :=
      (hg_int.const_mul C₀).mono' (hcont hx).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound y)
    exact ⟨hint, (integral_mono hint (hg_int.const_mul C₀) hbound).trans_eq
      (integral_const_mul C₀ g)⟩

private def eigenVec (α : ℂ) (hα1 : -(1 / 2 : ℝ) < α.re) (hα2 : α.re < 1 / 2) :
    TauCeti.HardySpace :=
  Complex.HalfPlaneHardySpace.cayleyEquiv.symm
    (Complex.HalfPlaneHardySpace.ofHolomorphicBound
      (differentiableOn_halfPlaneEigenFn α)
      (halfPlaneEigenFn_vertical_bound α hα1 hα2))

private lemma diskFunction_eigenVec (α : ℂ) (hα1 : -(1 / 2 : ℝ) < α.re) (hα2 : α.re < 1 / 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (eigenVec α hα1 hα2).diskFunction z = ((1 - z) / (1 + z)) ^ α := by
  have hw : (1 - z) / (1 + z) ∈ Complex.openRightHalfPlane := cayleyPt_mem_openRightHalfPlane hz
  have h1z : 1 + z ≠ 0 := fun h0 ↦ by
    have hz1 := mem_ball_zero_iff.mp hz
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hz1
    exact lt_irrefl (1 : ℝ) hz1
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp [Real.sqrt_eq_zero (zero_le_two)]
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [eigenVec, Complex.HalfPlaneHardySpace.diskFunction_cayleyEquiv_symm _ hz,
    Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw, halfPlaneEigenFn]
  have h1w_eq : 1 + (1 - z) / (1 + z) = 2 / (1 + z) := by
    field_simp [h1z]
    ring
  rw [h1w_eq]
  field_simp [h1z, hsqrt2]
  rw [mul_comm, h2]

private lemma eigenVec_ne_zero (α : ℂ) (hα1 : -(1 / 2 : ℝ) < α.re) (hα2 : α.re < 1 / 2) :
    eigenVec α hα1 hα2 ≠ 0 := by
  intro h0
  have hval := diskFunction_eigenVec α hα1 hα2 (mem_ball_self zero_lt_one)
  rw [h0, TauCeti.HardySpace.diskFunction_zero] at hval
  simp only [sub_zero, add_zero, div_one, Complex.one_cpow] at hval
  exact zero_ne_one hval

private lemma cpow_ofReal_pos_mul (κ : ℝ) (hκ : 0 < κ) {w α : ℂ} (hw : w ≠ 0) :
    ((κ : ℂ) * w) ^ α = (κ : ℂ) ^ α * w ^ α := by
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hκc hw),
    Complex.cpow_def_of_ne_zero hκc, Complex.cpow_def_of_ne_zero hw,
    Complex.log_ofReal_mul hκ hw, ← Complex.ofReal_log hκ.le, add_mul, Complex.exp_add]

private lemma cayley_hyperbolicAutForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - hyperbolicAutForm r hr0 hr1 z) / (1 + hyperbolicAutForm r hr0 hr1 z) =
      (((1 - r) / (1 + r) : ℝ) : ℂ) * ((1 - z) / (1 + z)) := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 + z ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hz_norm
    exact lt_irrefl (1 : ℝ) hz_norm
  have hden : (r : ℂ) * z + 1 ≠ 0 := fun h0 ↦ by
    have h1 : ‖(r : ℂ) * z‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one]
    have h2 : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg z]
    exact h2.ne h1
  have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + r ≠ 0)
  have hden' : z * (r : ℂ) + 1 ≠ 0 := fun h ↦ hden (by linear_combination h)
  rw [hyperbolicAutForm_apply]
  have hnum : 1 - (z + (r : ℂ)) / ((r : ℂ) * z + 1) =
      (1 - (r : ℂ)) * (1 - z) / ((r : ℂ) * z + 1) := by
    field_simp [hden']
    ring
  have hden_eq : 1 + (z + (r : ℂ)) / ((r : ℂ) * z + 1) =
      (1 + (r : ℂ)) * (1 + z) / ((r : ℂ) * z + 1) := by
    field_simp [hden']
    ring
  rw [hnum, hden_eq]
  push_cast
  field_simp [hden, h1z, h1r]

private lemma lftCompOp_hyperbolicAutForm_eigenVec (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℂ) (hα1 : -(1 / 2 : ℝ) < α.re) (hα2 : α.re < 1 / 2) :
    lftCompOp (hyperbolicAutForm r hr0 hr1) (eigenVec α hα1 hα2) =
      ((((1 - r) / (1 + r) : ℝ) : ℂ) ^ α) • eigenVec α hα1 hα2 := by
  let φ := hyperbolicAutForm r hr0 hr1
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  let e := eigenVec α hα1 hα2
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  dsimp only [Pi.zero_apply]
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_mem : (1 - z) / (1 + z) ∈ Complex.openRightHalfPlane :=
    cayleyPt_mem_openRightHalfPlane hz
  have hw0 : (1 - z) / (1 + z) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [zero_re] at hre
    linarith [Complex.mem_openRightHalfPlane_iff.mp hw_mem]
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm,
    ← neg_one_smul ℂ (((κ : ℂ) ^ α) • e), TauCeti.HardySpace.diskFunction_smul, neg_one_mul,
    TauCeti.HardySpace.diskFunction_smul, diskFunction_lftCompOp φ e hz,
    diskFunction_eigenVec α hα1 hα2 (φ.apply_mem_disk hz),
    diskFunction_eigenVec α hα1 hα2 hz, cayley_hyperbolicAutForm r hr0 hr1 hz,
    cpow_ofReal_pos_mul κ hκ0 hw0]
  ring

/-- Full annulus spectrum of `lftCompOp (hyperbolicAutForm r hr0 hr1)` (Martínez-Avendaño–
Rosenthal, Theorem 5.4.10). -/
theorem spectrum_lftCompOp_hyperbolicAutForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    spectrum ℂ (lftCompOp (hyperbolicAutForm r hr0 hr1)) =
      {ζ : ℂ | Real.sqrt ((1 - r) / (1 + r)) ≤ ‖ζ‖ ∧
        ‖ζ‖ ≤ (Real.sqrt ((1 - r) / (1 + r)))⁻¹} := by
  let φ := hyperbolicAutForm r hr0 hr1
  let T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := lftCompOp φ
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlogκ_neg : Real.log κ < 0 := Real.log_neg hκ0 hκ1
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hopen : ∀ ζ : ℂ, Real.sqrt κ < ‖ζ‖ → ‖ζ‖ < (Real.sqrt κ)⁻¹ →
      ζ ∈ spectrum ℂ T := fun ζ hζ1 hζ2 ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (hsqrt_pos.trans hζ1)
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hlog_sqrt : Real.log (Real.sqrt κ) = (1 / 2 : ℝ) * Real.log κ := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hκ0, mul_comm]
    have hlog_lo : (1 / 2 : ℝ) * Real.log κ < Real.log ‖ζ‖ := by
      rw [← hlog_sqrt]
      exact Real.log_lt_log hsqrt_pos hζ1
    have hlog_hi : Real.log ‖ζ‖ < -(1 / 2 : ℝ) * Real.log κ := by
      have h1 := Real.log_lt_log hζ_pos hζ2
      rwa [Real.log_inv, hlog_sqrt, ← neg_mul] at h1
    let u : ℝ := Real.log ‖ζ‖ / Real.log κ
    let v : ℝ := Complex.arg ζ / Real.log κ
    have hu1 : -(1 / 2 : ℝ) < u := by
      dsimp only [u]
      rw [lt_div_iff_of_neg hlogκ_neg]
      linarith
    have hu2 : u < 1 / 2 := by
      dsimp only [u]
      rw [div_lt_iff_of_neg hlogκ_neg]
      linarith
    let α : ℂ := (u : ℂ) + I * (v : ℂ)
    have hα_re : α.re = u := by simp [α]
    have hκ_cpow : (κ : ℂ) ^ α = ζ := by
      have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
      rw [Complex.cpow_def_of_ne_zero hκc, ← Complex.ofReal_log hκ0.le]
      have hmul : (Real.log κ : ℂ) * α = (Real.log ‖ζ‖ : ℂ) + (Complex.arg ζ : ℂ) * I := by
        dsimp only [α, u, v]
        push_cast
        have hl : (Real.log κ : ℂ) ≠ 0 := by exact_mod_cast hlogκ_neg.ne
        field_simp [hl]
      rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hζ_pos,
        Complex.norm_mul_exp_arg_mul_I]
    have heig := lftCompOp_hyperbolicAutForm_eigenVec r hr0 hr1 α (hα_re ▸ hu1) (hα_re ▸ hu2)
    change T (eigenVec α _ _) = ((κ : ℂ) ^ α) • eigenVec α _ _ at heig
    rw [hκ_cpow] at heig
    rw [spectrum.mem_iff]
    intro ⟨w, hw⟩
    have hzero : (algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) ζ - T)
        (eigenVec α (hα_re ▸ hu1) (hα_re ▸ hu2)) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self, heig, sub_self]
    have hw0 : (w : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
        (eigenVec α (hα_re ▸ hu1) (hα_re ▸ hu2)) = 0 := by
      rw [hw]
      exact hzero
    have hvec : eigenVec α (hα_re ▸ hu1) (hα_re ▸ hu2) = 0 := by
      calc
        eigenVec α (hα_re ▸ hu1) (hα_re ▸ hu2)
            = ((↑w⁻¹ * ↑w : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace))
                (eigenVec α (hα_re ▸ hu1) (hα_re ▸ hu2)) := by rw [Units.inv_mul]; rfl
        _ = (↑w⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
              ((w : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
                (eigenVec α (hα_re ▸ hu1) (hα_re ▸ hu2))) := rfl
        _ = 0 := by rw [hw0, map_zero]
    exact eigenVec_ne_zero α (hα_re ▸ hu1) (hα_re ▸ hu2) hvec
  refine Set.Subset.antisymm (spectrum_lftCompOp_hyperbolicAutForm_subset r hr0 hr1) ?_
  intro ζ ⟨hζ1, hζ2⟩
  have hζ_pos : 0 < ‖ζ‖ := hsqrt_pos.trans_le hζ1
  have hsqrt_lt1 : Real.sqrt κ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)
  have hinv_gt1 : 1 < (Real.sqrt κ)⁻¹ := (one_lt_inv₀ hsqrt_pos).mpr hsqrt_lt1
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let s : ℕ → ℝ := fun n ↦ 1 - t n + t n / ‖ζ‖
  let μ : ℕ → ℂ := fun n ↦ (s n : ℂ) * ζ
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp only [t]
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by
    have h1 : 0 < 1 - t n := sub_pos.mpr (ht_lt1 n)
    have h2 : 0 < t n / ‖ζ‖ := div_pos (ht_pos n) hζ_pos
    dsimp only [s]
    linarith
  have hμ_mem : ∀ n : ℕ, μ n ∈ spectrum ℂ T := fun n ↦ by
    have hsn : ‖μ n‖ = (1 - t n) * ‖ζ‖ + t n := by
      dsimp only [μ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos n).le]
      dsimp only [s]
      field_simp [hζ_pos.ne']
    refine hopen (μ n) ?_ ?_
    · rw [hsn]
      have h1 : Real.sqrt κ * (1 - t n) ≤ ‖ζ‖ * (1 - t n) :=
        mul_le_mul_of_nonneg_right hζ1 (sub_pos.mpr (ht_lt1 n)).le
      nlinarith [ht_pos n, hsqrt_lt1]
    · rw [hsn]
      have h2 : ‖ζ‖ * (1 - t n) ≤ (Real.sqrt κ)⁻¹ * (1 - t n) :=
        mul_le_mul_of_nonneg_right hζ2 (sub_pos.mpr (ht_lt1 n)).le
      nlinarith [ht_pos n, hinv_gt1]
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs_tend : Tendsto s atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ t n / ‖ζ‖) atTop (𝓝 0) := by
      simpa using ht_tend.div_const ‖ζ‖
    simpa [s] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).add hdiv
  have hμ_tend : Tendsto μ atTop (𝓝 ζ) := by
    have hc : Tendsto (fun n : ℕ ↦ (s n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hs_tend
    simpa [μ] using hc.mul tendsto_const_nhds
  exact (spectrum.isClosed T).mem_of_tendsto hμ_tend (Eventually.of_forall hμ_mem)

private lemma linearFractional_comp_eval_of_denom_ne_zero (α β : LinearFractionalSelfMap)
    {z : ℂ} (hz : β.c * z + β.d ≠ 0) : (α.comp β) z = α (β z) := by
  have ha : (α.comp β).a = α.a * β.a + α.b * β.c := rfl
  have hb : (α.comp β).b = α.a * β.b + α.b * β.d := rfl
  have hc : (α.comp β).c = α.c * β.a + α.d * β.c := rfl
  have hd : (α.comp β).d = α.c * β.b + α.d * β.d := rfl
  rw [LinearFractionalSelfMap.apply_eq, LinearFractionalSelfMap.apply_eq,
    LinearFractionalSelfMap.apply_eq, ha, hb, hc, hd]
  field_simp [hz]
  ring

/-- Spectral description (Martínez-Avendaño–Rosenthal, Theorem 5.4.10) for every hyperbolic disk
automorphism `φ`: `φ` has an attracting boundary fixed point `α ∈ 𝕋` with `0 < κ = φ'(α) < 1`
and `σ(C_φ) = {ζ ∈ ℂ | √κ ≤ |ζ| ≤ 1/√κ}`. -/
theorem spectrum_lftCompOp_of_isHA {φ : LinearFractionalSelfMap} (hφ : φ.IsHA) :
    ∃ α ∈ Metric.sphere (0 : ℂ) 1, φ α = α ∧
      (∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ deriv φ α = (κ : ℂ) ∧
        spectrum ℂ (lftCompOp φ) =
          {ζ : ℂ | Real.sqrt κ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ (Real.sqrt κ)⁻¹}) := by
  obtain ⟨σ, hσ, r, hr0, hr1, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_hyperbolicAutForm hφ
  let ψ := hyperbolicAutForm r hr0 hr1
  let τ := σ.invOfAut hσ
  have heq_comp_disk : Set.EqOn (φ.comp σ) (σ.comp ψ) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    have h1 : (σ.comp (τ.comp (φ.comp σ))) z = (σ.comp ψ) z := by
      rw [LinearFractionalSelfMap.comp_apply_of_mem σ (τ.comp (φ.comp σ)) hz, hconj hz,
        LinearFractionalSelfMap.comp_apply_of_mem σ ψ hz]
    have h2 : (σ.comp (τ.comp (φ.comp σ))) z = (φ.comp σ) z := by
      rw [LinearFractionalSelfMap.comp_apply_of_mem σ (τ.comp (φ.comp σ)) hz,
        LinearFractionalSelfMap.comp_apply_of_mem τ (φ.comp σ) hz]
      have hid := σ.comp_invOfAut_apply hσ ((φ.comp σ).apply_mem_disk hz)
      simpa [τ] using hid
    exact h2.symm.trans h1
  obtain ⟨μ, hμ, ha, hb, hc, hd⟩ :=
    LinearFractionalSelfMap.exists_proportional_of_eqOn heq_comp_disk
  have heq_comp_all : ∀ z : ℂ, (φ.comp σ) z = (σ.comp ψ) z := fun z ↦ by
    rw [LinearFractionalSelfMap.apply_eq, LinearFractionalSelfMap.apply_eq, ha, hb, hc, hd,
      show μ * (φ.comp σ).a * z + μ * (φ.comp σ).b =
        μ * ((φ.comp σ).a * z + (φ.comp σ).b) by ring,
      show μ * (φ.comp σ).c * z + μ * (φ.comp σ).d =
        μ * ((φ.comp σ).c * z + (φ.comp σ).d) by ring, mul_div_mul_left _ _ hμ]
  have h1_clo : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hσ_den : σ.c * 1 + σ.d ≠ 0 := σ.denom_ne_zero_closedBall 1 h1_clo
  have hψ_den : ψ.c * 1 + ψ.d ≠ 0 := ψ.denom_ne_zero_closedBall 1 h1_clo
  have hσ1_clo : σ 1 ∈ Metric.closedBall (0 : ℂ) 1 := σ.mapsTo_closedBall h1_clo
  have hφ_den : φ.c * σ 1 + φ.d ≠ 0 := φ.denom_ne_zero_closedBall (σ 1) hσ1_clo
  have hψ1 : ψ 1 = 1 := by
    rw [hyperbolicAutForm_apply]
    have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + r ≠ 0)
    rw [mul_one, add_comm (r : ℂ) 1, div_self h1r]
  have hφ_fix : φ (σ 1) = σ 1 := by
    rw [← linearFractional_comp_eval_of_denom_ne_zero φ σ hσ_den, heq_comp_all 1,
      linearFractional_comp_eval_of_denom_ne_zero σ ψ hψ_den, hψ1]
  have hσ1_norm : ‖σ 1‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.mp hσ1_clo) ?_
    by_contra hlt
    push Not at hlt
    have hσ1_disk : σ 1 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
    have hid_eq : Set.EqOn (τ.comp σ) idLFT (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [LinearFractionalSelfMap.comp_apply_of_mem _ _ hz, idLFT_apply]
      exact σ.invOfAut_comp_apply hσ hz
    obtain ⟨ν, hν, ha', hb', hc', hd'⟩ :=
      LinearFractionalSelfMap.exists_proportional_of_eqOn hid_eq
    have hid_all : ∀ z : ℂ, (τ.comp σ) z = idLFT z := fun z ↦ by
      rw [LinearFractionalSelfMap.apply_eq, LinearFractionalSelfMap.apply_eq, ha', hb', hc', hd',
        show ν * (τ.comp σ).a * z + ν * (τ.comp σ).b =
          ν * ((τ.comp σ).a * z + (τ.comp σ).b) by ring,
        show ν * (τ.comp σ).c * z + ν * (τ.comp σ).d =
          ν * ((τ.comp σ).c * z + (τ.comp σ).d) by ring, mul_div_mul_left _ _ hν]
    have h1eq : τ (σ 1) = 1 := by
      rw [← linearFractional_comp_eval_of_denom_ne_zero τ σ hσ_den, hid_all 1, idLFT_apply]
    have hball := τ.apply_mem_disk hσ1_disk
    rw [h1eq, mem_ball_zero_iff, norm_one] at hball
    exact lt_irrefl (1 : ℝ) hball
  have hev_eq : (fun z : ℂ ↦ φ (σ z)) =ᶠ[nhds 1] (fun z : ℂ ↦ σ (ψ z)) := by
    have hev_σ : ∀ᶠ z in nhds (1 : ℂ), σ.c * z + σ.d ≠ 0 :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne
        hσ_den
    have hev_ψ : ∀ᶠ z in nhds (1 : ℂ), ψ.c * z + ψ.d ≠ 0 :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne
        hψ_den
    filter_upwards [hev_σ, hev_ψ] with z hzσ hzψ
    rw [← linearFractional_comp_eval_of_denom_ne_zero φ σ hzσ, heq_comp_all z,
      linearFractional_comp_eval_of_denom_ne_zero σ ψ hzψ]
  have hdiff_at : ∀ (α : LinearFractionalSelfMap) (w : ℂ),
      α.c * w + α.d ≠ 0 → DifferentiableAt ℂ α w := fun α w hw ↦ by
    rw [α.coe_def]
    exact (((hasDerivAt_id w).const_mul α.a).add_const α.b).div
      (((hasDerivAt_id w).const_mul α.c).add_const α.d) hw |>.differentiableAt
  have hσ_deriv_ne : deriv σ 1 ≠ 0 := by
    have hdiv := (((hasDerivAt_id (1 : ℂ)).const_mul σ.a).add_const σ.b).div
      (((hasDerivAt_id (1 : ℂ)).const_mul σ.c).add_const σ.d) hσ_den
    have hfn : (σ : ℂ → ℂ) = ((fun x : ℂ ↦ σ.a * id x + σ.b) /
        fun x : ℂ ↦ σ.c * id x + σ.d) := by
      rw [σ.coe_def]
      rfl
    rw [hfn, hdiv.deriv]
    have hnum : σ.a * 1 * (σ.c * id 1 + σ.d) - (σ.a * id 1 + σ.b) * (σ.c * 1) =
        σ.a * σ.d - σ.b * σ.c := by
      simp
      ring
    rw [hnum, id_eq]
    exact div_ne_zero σ.det_ne_zero (pow_ne_zero 2 hσ_den)
  have hderiv_eq : deriv φ (σ 1) = deriv ψ 1 := by
    have h1 := ((hdiff_at φ (σ 1) hφ_den).hasDerivAt.comp 1
      (hdiff_at σ 1 hσ_den).hasDerivAt).deriv
    have h2 := ((hψ1 ▸ hdiff_at σ 1 hσ_den).hasDerivAt.comp 1
      (hdiff_at ψ 1 hψ_den).hasDerivAt).deriv
    have h3 : deriv (fun z : ℂ ↦ φ (σ z)) 1 = deriv (fun z : ℂ ↦ σ (ψ z)) 1 := hev_eq.deriv_eq
    change deriv (φ ∘ σ) 1 = deriv (σ ∘ ψ) 1 at h3
    change deriv (φ ∘ σ) 1 = _ at h1
    change deriv (σ ∘ ψ) 1 = _ at h2
    rw [h1, h2, hψ1] at h3
    exact mul_right_cancel₀ hσ_deriv_ne (h3.trans (mul_comm (deriv σ 1) (deriv ψ 1)))
  have hspec_eq : spectrum ℂ (lftCompOp φ) = spectrum ℂ (lftCompOp ψ) := by
    have hsim := areSimilar_lftCompOp_conj φ σ hσ
    rw [lftCompOp_congr hconj] at hsim
    exact hsim.spectrum_eq
  refine ⟨σ 1, mem_sphere_zero_iff_norm.mpr hσ1_norm, hφ_fix, (1 - r) / (1 + r),
    div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_, ?_⟩
  · rw [hderiv_eq]
    exact (deriv_hyperbolicAutForm_one r hr0 hr1).trans (by push_cast; rfl)
  · rw [hspec_eq]
    exact spectrum_lftCompOp_hyperbolicAutForm r hr0 hr1

/-! ### Part 3: Cayley conjugation, explicit right inverse, and right-spectrum exclusion -/

/-- Cayley-conjugation transport of a continuous linear operator on `TauCeti.HardySpace` to
`Complex.HalfPlaneHardySpace`. -/
def cayleyConj (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
  (Complex.HalfPlaneHardySpace.cayleyEquiv.toContinuousLinearEquiv :
      TauCeti.HardySpace →L[ℂ] Complex.HalfPlaneHardySpace) ∘L
    T ∘L
    (Complex.HalfPlaneHardySpace.cayleyEquiv.symm.toContinuousLinearEquiv :
      Complex.HalfPlaneHardySpace →L[ℂ] TauCeti.HardySpace)

theorem cayleyConj_def (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    cayleyConj T =
      (Complex.HalfPlaneHardySpace.cayleyEquiv.toContinuousLinearEquiv :
          TauCeti.HardySpace →L[ℂ] Complex.HalfPlaneHardySpace) ∘L
        T ∘L
        (Complex.HalfPlaneHardySpace.cayleyEquiv.symm.toContinuousLinearEquiv :
          Complex.HalfPlaneHardySpace →L[ℂ] TauCeti.HardySpace) := by
  rfl

@[simp] theorem cayleyConj_apply (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (G : Complex.HalfPlaneHardySpace) :
    cayleyConj T G =
      Complex.HalfPlaneHardySpace.cayleyEquiv
        (T (Complex.HalfPlaneHardySpace.cayleyEquiv.symm G)) := by
  rw [cayleyConj_def]
  rfl

theorem cayleyConj_sub_smul_one (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (ζ : ℂ) :
    cayleyConj (T - ζ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) =
      cayleyConj T -
        ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace) := by
  ext G
  simp [map_sub, map_smul]

private theorem areSimilar_cayleyConj (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    AreSimilar T (cayleyConj T) := by
  refine ⟨Complex.HalfPlaneHardySpace.cayleyEquiv.toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun f ↦ ?_⟩
  simp

/-- Exact formula for the Cayley conjugate of `lftCompOp (hyperbolicAutForm r hr0 hr1)` on
`Complex.HalfPlaneHardySpace`. -/
theorem halfPlaneFunction_cayleyConj_hyperbolicAutForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (G : Complex.HalfPlaneHardySpace) {w : ℂ} (hw : w ∈ Complex.openRightHalfPlane) :
    (cayleyConj (lftCompOp (hyperbolicAutForm r hr0 hr1)) G).halfPlaneFunction w =
      ((1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w) / (1 + w)) *
        G.halfPlaneFunction ((((1 - r) / (1 + r) : ℝ) : ℂ) * w) := by
  let φ := hyperbolicAutForm r hr0 hr1
  let z : ℂ := (1 - w) / (1 + w)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := cayleyPt_mem_ball_of_rightHalfPlane hw
  have hw0 : 0 < w.re := Complex.mem_openRightHalfPlane_iff.mp hw
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  have h1φ : 1 + φ z ≠ 0 := fun h0 ↦ by
    have h := mem_ball_zero_iff.mp (φ.apply_mem_disk hz)
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h
    exact lt_irrefl (1 : ℝ) h
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [cayleyConj_apply, Complex.HalfPlaneHardySpace.halfPlaneFunction_cayleyEquiv _ hw,
    diskFunction_lftCompOp φ _ hz,
    Complex.HalfPlaneHardySpace.diskFunction_cayleyEquiv_symm G (φ.apply_mem_disk hz)]
  have hcw : (1 - φ z) / (1 + φ z) = (((1 - r) / (1 + r) : ℝ) : ℂ) * w := by
    rw [cayley_hyperbolicAutForm r hr0 hr1 hz]
    congr 1
    exact cayleyPt_involutive h1w
  rw [hcw]
  have h1κw : 1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hκ_pos : 0 < (1 - r) / (1 + r) := div_pos (by linarith) (by linarith)
    rw [add_re, one_re, Complex.re_ofReal_mul, zero_re] at hre
    nlinarith
  have h1φ_val : 1 + φ z = 2 / (1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w) := by
    have h2' : 1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w = 2 / (1 + φ z) := by
      rw [← hcw, one_add_div h1φ]
      ring_nf
    rw [h2']
    field_simp [h1φ]
  rw [h1φ_val]
  calc
    (Real.sqrt 2 : ℂ) / (1 + w) *
        ((Real.sqrt 2 : ℂ) / (2 / (1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w)) *
          G.halfPlaneFunction ((((1 - r) / (1 + r) : ℝ) : ℂ) * w))
        = (((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2) *
            ((1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w) / (1 + w)) *
            G.halfPlaneFunction ((((1 - r) / (1 + r) : ℝ) : ℂ) * w) := by
          rw [div_div_eq_mul_div]
          ring
    _ = ((1 + (((1 - r) / (1 + r) : ℝ) : ℂ) * w) / (1 + w)) *
          G.halfPlaneFunction ((((1 - r) / (1 + r) : ℝ) : ℂ) * w) := by
      rw [h2, div_self two_ne_zero, one_mul]

private lemma halfPlaneFunction_vertical_l2 (F : Complex.HalfPlaneHardySpace) {u : ℝ}
    (hu : 0 < u) :
    Integrable (fun y : ℝ ↦ ‖F.halfPlaneFunction ((u : ℂ) + I * (y : ℂ))‖ ^ 2) volume ∧
      ∫ y : ℝ, ‖F.halfPlaneFunction ((u : ℂ) + I * (y : ℂ))‖ ^ 2 ≤
        2 * Real.pi * ‖F‖ ^ 2 := by
  let σ : ℝ → ℂ := (Complex.paleyWienerEquiv.symm F : ℝ → ℂ)
  have hσ : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := Lp.memLp _
  have hIHP := Complex.HalfPlaneHardySpace.isInHalfPlaneHardy_halfPlaneLaplaceExt_symm F
  have hmem : ∀ y : ℝ, (u : ℂ) + I * (y : ℂ) ∈ Complex.openRightHalfPlane := fun y ↦ by
    simp [Complex.mem_openRightHalfPlane_iff, hu]
  have heq : ∀ y : ℝ, F.halfPlaneFunction ((u : ℂ) + I * (y : ℂ)) =
      Complex.halfPlaneLaplaceExt σ ((u : ℂ) + I * (y : ℂ)) := fun y ↦ by
    rw [Complex.halfPlaneLaplaceExt_of_mem_openRightHalfPlane σ (hmem y),
      Complex.HalfPlaneHardySpace.halfPlaneFunction_of_mem F (hmem y)]
  have hint : Integrable (fun y : ℝ ↦ ‖F.halfPlaneFunction ((u : ℂ) + I * (y : ℂ))‖ ^ 2)
      volume := by
    simp_rw [heq]
    exact hIHP.integrable_sq_vertical hu
  have hle := Complex.integral_norm_halfPlaneLaplace_sq_le hσ hu
  have hnorm : ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [← Complex.halfPlaneHardyNormSq_halfPlaneLaplaceExt hσ]
    exact Complex.HalfPlaneHardySpace.halfPlaneHardyNormSq_halfPlaneLaplaceExt_symm F
  rw [hnorm] at hle
  have heq2 : ∀ y : ℝ, F.halfPlaneFunction ((u : ℂ) + I * (y : ℂ)) =
      Complex.halfPlaneLaplace σ ((u : ℂ) + I * (y : ℂ)) := fun y ↦
    Complex.HalfPlaneHardySpace.halfPlaneFunction_of_mem F (hmem y)
  simp_rw [heq2] at hint ⊢
  refine ⟨hint, ?_⟩
  calc
    ∫ y : ℝ, ‖Complex.halfPlaneLaplace σ ((u : ℂ) + I * (y : ℂ))‖ ^ 2
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ y : ℝ, ‖Complex.halfPlaneLaplace σ ((u : ℂ) + I * (y : ℂ))‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    _ ≤ 2 * Real.pi * ‖F‖ ^ 2 := mul_le_mul_of_nonneg_left hle Real.two_pi_pos.le

private lemma invWeightScale_diff {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) :
    DifferentiableOn ℂ (fun w : ℂ ↦ F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * w) / (1 + w))
      Complex.openRightHalfPlane := by
  intro w hw
  have hw0 : 0 < w.re := Complex.mem_openRightHalfPlane_iff.mp hw
  have hκn : 0 < κ⁻¹ ^ n := pow_pos (inv_pos.mpr hκ0) n
  have hw' : ((κ : ℂ)⁻¹ ^ n) * w ∈ Complex.openRightHalfPlane := by
    have hre : (((κ : ℂ)⁻¹ ^ n) * w).re = κ⁻¹ ^ n * w.re := by
      have : (κ : ℂ)⁻¹ ^ n = ((κ⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [Complex.mem_openRightHalfPlane_iff, hre]
    exact mul_pos hκn hw0
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  have hF_at : DifferentiableAt ℂ F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * w) :=
    F.differentiableOn_halfPlaneFunction.differentiableAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds hw')
  exact ((hF_at.comp w (differentiableAt_id.const_mul _)).div
    (differentiableAt_id.const_add 1) h1w).differentiableWithinAt

private lemma invWeightScale_l2 {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) :
    ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦
        ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
          (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume ∧
      ∫ y : ℝ,
        ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
          (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 ≤ κ ^ n * (2 * Real.pi * ‖F‖ ^ 2) := by
  intro x hx
  let a : ℝ := κ⁻¹ ^ n
  have ha : 0 < a := pow_pos (inv_pos.mpr hκ0) n
  have ha_inv : a⁻¹ = κ ^ n := by simp [a]
  obtain ⟨hint_u, hle_u⟩ := halfPlaneFunction_vertical_l2 F (mul_pos ha hx)
  have hint_scale : Integrable (fun y : ℝ ↦
      ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume := by
    have h1 := hint_u.comp_mul_left' ha.ne'
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    have harg : ((a * x : ℝ) : ℂ) + I * ((a * y : ℝ) : ℂ) =
        ((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ)) := by
      dsimp only [a]
      push_cast
      ring
    dsimp only
    rw [harg]
  have hcont : Continuous (fun y : ℝ ↦
      ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
        (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) := by
    have hc : Continuous (fun y : ℝ ↦
        F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
          (1 + ((x : ℂ) + I * (y : ℂ)))) :=
      (invWeightScale_diff hκ0 n F).continuousOn.comp_continuous
        (continuous_const.add (continuous_const.mul continuous_ofReal))
        fun y ↦ by simp [Complex.mem_openRightHalfPlane_iff, hx]
    exact hc.norm.pow 2
  have hle_pt : ∀ y : ℝ,
      ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
        (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 ≤
        ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 := fun y ↦ by
    have h1w : 1 ≤ ‖1 + ((x : ℂ) + I * (y : ℂ))‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, add_re, one_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_self, add_zero, add_im, one_im, zero_add]
      nlinarith [sq_nonneg x, sq_nonneg y]
    rw [norm_div, div_pow]
    exact div_le_self (sq_nonneg _) h1w
  have hint : Integrable (fun y : ℝ ↦
      ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
        (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume :=
    hint_scale.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle_pt y)
  have hint_eq : ∫ y : ℝ, ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 =
      κ ^ n * ∫ z : ℝ, ‖F.halfPlaneFunction (((a * x : ℝ) : ℂ) + I * (z : ℂ))‖ ^ 2 := by
    have hcomp := Measure.integral_comp_mul_left
      (fun z : ℝ ↦ ‖F.halfPlaneFunction (((a * x : ℝ) : ℂ) + I * (z : ℂ))‖ ^ 2) a
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr ha), ha_inv] at hcomp
    refine Eq.trans ?_ hcomp
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have harg : ((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ)) =
        ((a * x : ℝ) : ℂ) + I * ((a * y : ℝ) : ℂ) := by
      dsimp only [a]
      push_cast
      ring
    dsimp only
    rw [harg]
  refine ⟨hint, (integral_mono hint hint_scale hle_pt).trans ?_⟩
  rw [hint_eq]
  exact mul_le_mul_of_nonneg_left hle_u (pow_nonneg hκ0.le n)

private lemma invWeightScale_bound {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) :
    ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦
        ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
          (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume ∧
      ∫ y : ℝ,
        ‖F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * ((x : ℂ) + I * (y : ℂ))) /
          (1 + ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 ≤ M :=
  ⟨_, invWeightScale_l2 hκ0 n F⟩

private def invWeightScaleOp (κ : ℝ) (hκ0 : 0 < κ) (n : ℕ) :
    Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ Complex.HalfPlaneHardySpace.ofHolomorphicBound
        (invWeightScale_diff hκ0 n F) (invWeightScale_bound hκ0 n F)
      map_add' := fun F₁ F₂ ↦ Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ by
        simp only [Complex.HalfPlaneHardySpace.halfPlaneFunction_add,
          Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw]
        ring
      map_smul' := fun c F ↦ Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ by
        simp only [RingHom.id_apply, Complex.HalfPlaneHardySpace.halfPlaneFunction_smul,
          Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw]
        ring }
    (Real.sqrt κ ^ n)
    (fun F ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg κ) n)
        (norm_nonneg F))]
      have hns := Complex.HalfPlaneHardySpace.norm_sq_ofHolomorphicBound_le
        (invWeightScale_diff hκ0 n F) (invWeightScale_bound hκ0 n F)
        fun x hx ↦ (invWeightScale_l2 hκ0 n F x hx).2
      refine hns.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hκ0.le]
      field_simp [Real.two_pi_pos.ne'])

private lemma halfPlaneFunction_invWeightScaleOp {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) {w : ℂ} (hw : w ∈ Complex.openRightHalfPlane) :
    (invWeightScaleOp κ hκ0 n F).halfPlaneFunction w =
      F.halfPlaneFunction (((κ : ℂ)⁻¹ ^ n) * w) / (1 + w) := by
  change (Complex.HalfPlaneHardySpace.ofHolomorphicBound _ _).halfPlaneFunction w = _
  rw [Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw]

private lemma norm_invWeightScaleOp_le {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ) :
    ‖invWeightScaleOp κ hκ0 n‖ ≤ Real.sqrt κ ^ n :=
  LinearMap.mkContinuous_norm_le _ (pow_nonneg (Real.sqrt_nonneg κ) n) _

private lemma fwdWeightScale_diff {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) :
    DifferentiableOn ℂ (fun w : ℂ ↦
        ((((κ : ℂ) ^ n) * w) / (1 + w)) * F.halfPlaneFunction (((κ : ℂ) ^ n) * w))
      Complex.openRightHalfPlane := by
  intro w hw
  have hw0 : 0 < w.re := Complex.mem_openRightHalfPlane_iff.mp hw
  have hw' : ((κ : ℂ) ^ n) * w ∈ Complex.openRightHalfPlane := by
    have : (κ : ℂ) ^ n = ((κ ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.mem_openRightHalfPlane_iff, this, Complex.re_ofReal_mul]
    exact mul_pos (pow_pos hκ0 n) hw0
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  have hF_at : DifferentiableAt ℂ F.halfPlaneFunction (((κ : ℂ) ^ n) * w) :=
    F.differentiableOn_halfPlaneFunction.differentiableAt
      (Complex.isOpen_openRightHalfPlane.mem_nhds hw')
  exact (((((differentiableAt_id.const_mul ((κ : ℂ) ^ n)).div
    (differentiableAt_id.const_add 1) h1w)).mul
    (hF_at.comp w (differentiableAt_id.const_mul _)))).differentiableWithinAt

private lemma fwdWeightScale_l2 {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) :
    ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦
        ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
          F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume ∧
      ∫ y : ℝ,
        ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
          F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 ≤
        κ ^ n * (2 * Real.pi * ‖F‖ ^ 2) := by
  intro x hx
  let a : ℝ := κ ^ n
  have ha : 0 < a := pow_pos hκ0 n
  obtain ⟨hint_u, hle_u⟩ := halfPlaneFunction_vertical_l2 F (mul_pos ha hx)
  have hint_scale : Integrable (fun y : ℝ ↦
      a ^ 2 * ‖F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume := by
    have h1 := (hint_u.comp_mul_left' ha.ne').const_mul (a ^ 2)
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    have harg : ((a * x : ℝ) : ℂ) + I * ((a * y : ℝ) : ℂ) =
        ((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)) := by
      dsimp only [a]
      push_cast
      ring
    dsimp only
    rw [harg]
  have hcont : Continuous (fun y : ℝ ↦
      ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
        F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) := by
    have hc : Continuous (fun y : ℝ ↦
        ((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
          F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))) :=
      (fwdWeightScale_diff hκ0 n F).continuousOn.comp_continuous
        (continuous_const.add (continuous_const.mul continuous_ofReal))
        fun y ↦ by simp [Complex.mem_openRightHalfPlane_iff, hx]
    exact hc.norm.pow 2
  have hle_pt : ∀ y : ℝ,
      ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
        F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 ≤
        a ^ 2 * ‖F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 := fun y ↦ by
    set w : ℂ := (x : ℂ) + I * (y : ℂ)
    have hle1 : ‖w‖ ^ 2 ≤ ‖1 + w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [w, Complex.normSq_apply, add_re, one_re, ofReal_re, mul_re, I_re, zero_mul,
        I_im, ofReal_im, mul_zero, sub_self, add_zero, add_im, one_im, zero_add]
      nlinarith
    have hdiv : ‖w / (1 + w)‖ ^ 2 ≤ 1 := by
      rw [norm_div, div_pow]
      exact div_le_one_of_le₀ hle1 (sq_nonneg _)
    have hcoeff : ‖(((κ : ℂ) ^ n * w) / (1 + w))‖ ^ 2 ≤ a ^ 2 := by
      rw [mul_div_assoc, norm_mul, mul_pow, Complex.norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hκ0.le]
      change a ^ 2 * ‖w / (1 + w)‖ ^ 2 ≤ a ^ 2
      exact mul_le_of_le_one_right (sq_nonneg _) hdiv
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hint : Integrable (fun y : ℝ ↦
      ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
        F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume :=
    hint_scale.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle_pt y)
  have hint_eq : ∫ y : ℝ, a ^ 2 *
        ‖F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 =
      κ ^ n * ∫ z : ℝ, ‖F.halfPlaneFunction (((a * x : ℝ) : ℂ) + I * (z : ℂ))‖ ^ 2 := by
    rw [integral_const_mul]
    have hcomp := Measure.integral_comp_mul_left
      (fun z : ℝ ↦ ‖F.halfPlaneFunction (((a * x : ℝ) : ℂ) + I * (z : ℂ))‖ ^ 2) a
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr ha)] at hcomp
    have harg : (fun y : ℝ ↦
        ‖F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) =
        fun y : ℝ ↦ ‖F.halfPlaneFunction (((a * x : ℝ) : ℂ) + I * ((a * y : ℝ) : ℂ))‖ ^ 2 := by
      ext y
      congr 2
      dsimp only [a]
      push_cast
      ring
    rw [harg, hcomp, sq, mul_assoc, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul]
  refine ⟨hint, (integral_mono hint hint_scale hle_pt).trans ?_⟩
  rw [hint_eq]
  exact mul_le_mul_of_nonneg_left hle_u (pow_nonneg hκ0.le n)

private lemma fwdWeightScale_bound {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) :
    ∃ M : ℝ, ∀ x : ℝ, 0 < x →
      Integrable (fun y : ℝ ↦
        ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
          F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2) volume ∧
      ∫ y : ℝ,
        ‖((((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ))) / (1 + ((x : ℂ) + I * (y : ℂ)))) *
          F.halfPlaneFunction (((κ : ℂ) ^ n) * ((x : ℂ) + I * (y : ℂ)))‖ ^ 2 ≤ M :=
  ⟨_, fwdWeightScale_l2 hκ0 n F⟩

private def fwdWeightScaleOp (κ : ℝ) (hκ0 : 0 < κ) (n : ℕ) :
    Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ Complex.HalfPlaneHardySpace.ofHolomorphicBound
        (fwdWeightScale_diff hκ0 n F) (fwdWeightScale_bound hκ0 n F)
      map_add' := fun F₁ F₂ ↦ Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ by
        simp only [Complex.HalfPlaneHardySpace.halfPlaneFunction_add,
          Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw]
        ring
      map_smul' := fun c F ↦ Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ by
        simp only [RingHom.id_apply, Complex.HalfPlaneHardySpace.halfPlaneFunction_smul,
          Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw]
        ring }
    (Real.sqrt κ ^ n)
    (fun F ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg κ) n)
        (norm_nonneg F))]
      have hns := Complex.HalfPlaneHardySpace.norm_sq_ofHolomorphicBound_le
        (fwdWeightScale_diff hκ0 n F) (fwdWeightScale_bound hκ0 n F)
        fun x hx ↦ (fwdWeightScale_l2 hκ0 n F x hx).2
      refine hns.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hκ0.le]
      field_simp [Real.two_pi_pos.ne'])

private lemma halfPlaneFunction_fwdWeightScaleOp {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ)
    (F : Complex.HalfPlaneHardySpace) {w : ℂ} (hw : w ∈ Complex.openRightHalfPlane) :
    (fwdWeightScaleOp κ hκ0 n F).halfPlaneFunction w =
      ((((κ : ℂ) ^ n) * w) / (1 + w)) * F.halfPlaneFunction (((κ : ℂ) ^ n) * w) := by
  change (Complex.HalfPlaneHardySpace.ofHolomorphicBound _ _).halfPlaneFunction w = _
  rw [Complex.HalfPlaneHardySpace.halfPlaneFunction_ofHolomorphicBound _ _ hw]

private lemma norm_fwdWeightScaleOp_le {κ : ℝ} (hκ0 : 0 < κ) (n : ℕ) :
    ‖fwdWeightScaleOp κ hκ0 n‖ ≤ Real.sqrt κ ^ n :=
  LinearMap.mkContinuous_norm_le _ (pow_nonneg (Real.sqrt_nonneg κ) n) _

private lemma cayley_comp_invWeightScaleOp (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (cayleyConj (lftCompOp (hyperbolicAutForm r hr0 hr1))).comp
        (invWeightScaleOp ((1 - r) / (1 + r)) (div_pos (by linarith) (by linarith)) (n + 1)) =
      invWeightScaleOp ((1 - r) / (1 + r)) (div_pos (by linarith) (by linarith)) n := by
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
  ext F : 1
  refine Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ ?_
  have hwκ : (κ : ℂ) * w ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff, Complex.re_ofReal_mul]
    exact mul_pos hκ0 (Complex.mem_openRightHalfPlane_iff.mp hw)
  have h1κw : 1 + (κ : ℂ) * w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith [Complex.mem_openRightHalfPlane_iff.mp hwκ]
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith [Complex.mem_openRightHalfPlane_iff.mp hw]
  rw [ContinuousLinearMap.comp_apply, halfPlaneFunction_cayleyConj_hyperbolicAutForm r hr0 hr1 _ hw,
    halfPlaneFunction_invWeightScaleOp hκ0 (n + 1) F hwκ,
    halfPlaneFunction_invWeightScaleOp hκ0 n F hw]
  have harg : (κ : ℂ)⁻¹ ^ (n + 1) * ((κ : ℂ) * w) = (κ : ℂ)⁻¹ ^ n * w := by
    rw [pow_succ, mul_assoc, ← mul_assoc (κ : ℂ)⁻¹, inv_mul_cancel₀ hκc, one_mul]
  have hκ_eq : (((1 - r) / (1 + r) : ℝ) : ℂ) = (κ : ℂ) := rfl
  rw [harg, hκ_eq]
  set val := F.halfPlaneFunction ((κ : ℂ)⁻¹ ^ n * w)
  field_simp [h1κw, h1w]

private lemma cayley_comp_fwdWeightScaleOp (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (cayleyConj (lftCompOp (hyperbolicAutForm r hr0 hr1))).comp
        (fwdWeightScaleOp ((1 - r) / (1 + r)) (div_pos (by linarith) (by linarith)) n) =
      fwdWeightScaleOp ((1 - r) / (1 + r)) (div_pos (by linarith) (by linarith)) (n + 1) := by
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  ext F : 1
  refine Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ ?_
  have hwκ : (κ : ℂ) * w ∈ Complex.openRightHalfPlane := by
    rw [Complex.mem_openRightHalfPlane_iff, Complex.re_ofReal_mul]
    exact mul_pos hκ0 (Complex.mem_openRightHalfPlane_iff.mp hw)
  have h1κw : 1 + (κ : ℂ) * w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith [Complex.mem_openRightHalfPlane_iff.mp hwκ]
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith [Complex.mem_openRightHalfPlane_iff.mp hw]
  rw [ContinuousLinearMap.comp_apply, halfPlaneFunction_cayleyConj_hyperbolicAutForm r hr0 hr1 _ hw,
    halfPlaneFunction_fwdWeightScaleOp hκ0 n F hwκ,
    halfPlaneFunction_fwdWeightScaleOp hκ0 (n + 1) F hw]
  have harg : (κ : ℂ) ^ n * ((κ : ℂ) * w) = (κ : ℂ) ^ (n + 1) * w := by
    rw [pow_succ, mul_assoc]
  have hκ_eq : (((1 - r) / (1 + r) : ℝ) : ℂ) = (κ : ℂ) := rfl
  rw [harg, hκ_eq]
  set val := F.halfPlaneFunction ((κ : ℂ) ^ (n + 1) * w)
  field_simp [h1κw, h1w]

private lemma invWeightScaleOp_zero_add_fwdWeightScaleOp_zero {κ : ℝ} (hκ0 : 0 < κ) :
    invWeightScaleOp κ hκ0 0 + fwdWeightScaleOp κ hκ0 0 =
      (1 : Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace) := by
  ext F : 1
  refine Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ ?_
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith [Complex.mem_openRightHalfPlane_iff.mp hw]
  rw [add_apply, Complex.HalfPlaneHardySpace.halfPlaneFunction_add,
    halfPlaneFunction_invWeightScaleOp hκ0 0 F hw,
    halfPlaneFunction_fwdWeightScaleOp hκ0 0 F hw, pow_zero, pow_zero, one_mul,
    one_apply_eq_self]
  field_simp [h1w]

/-- Right invertibility of `lftCompOp (hyperbolicAutForm r hr0 hr1) - ζ • 1` on the interior of
the spectral annulus `{ζ : ℂ | √κ < ‖ζ‖ < (√κ)⁻¹}`. -/
theorem isRightInvertible_lftCompOp_hyperbolicAutForm_sub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {ζ : ℂ} (hζ1 : Real.sqrt ((1 - r) / (1 + r)) < ‖ζ‖)
    (hζ2 : ‖ζ‖ < (Real.sqrt ((1 - r) / (1 + r)))⁻¹) :
    (lftCompOp (hyperbolicAutForm r hr0 hr1) -
      ζ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)).IsRightInvertible := by
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (hsqrt_pos.trans hζ1)
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  let Tκ := cayleyConj (lftCompOp (hyperbolicAutForm r hr0 hr1))
  let Iop : ℕ → Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
    invWeightScaleOp κ hκ0
  let Fop : ℕ → Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
    fwdWeightScaleOp κ hκ0
  let u1 : ℕ → Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
    fun n ↦ ζ ^ n • Iop (n + 1)
  let u2 : ℕ → Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
    fun n ↦ (ζ ^ (n + 1))⁻¹ • Fop n
  have hsum1 : Summable u1 := by
    have hr1_lt : ‖ζ‖ * Real.sqrt κ < 1 := by
      have h := mul_lt_mul_of_pos_right hζ2 hsqrt_pos
      rwa [inv_mul_cancel₀ hsqrt_pos.ne'] at h
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr1_lt).mul_left
      (Real.sqrt κ)) fun n ↦ ?_
    dsimp only [u1]
    rw [norm_smul, norm_pow]
    calc
      ‖ζ‖ ^ n * ‖Iop (n + 1)‖ ≤ ‖ζ‖ ^ n * Real.sqrt κ ^ (n + 1) := by
        gcongr
        exact norm_invWeightScaleOp_le hκ0 (n + 1)
      _ = Real.sqrt κ * (‖ζ‖ * Real.sqrt κ) ^ n := by
        rw [pow_succ', mul_pow]
        ring
  have hsum2 : Summable u2 := by
    have hr2_lt : Real.sqrt κ / ‖ζ‖ < 1 := (div_lt_one hζ_pos).mpr hζ1
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr2_lt).mul_left
      ‖ζ‖⁻¹) fun n ↦ ?_
    dsimp only [u2]
    rw [norm_smul, norm_inv, norm_pow, pow_succ']
    calc
      (‖ζ‖ * ‖ζ‖ ^ n)⁻¹ * ‖Fop n‖ ≤ (‖ζ‖ * ‖ζ‖ ^ n)⁻¹ * Real.sqrt κ ^ n := by
        gcongr
        exact norm_fwdWeightScaleOp_le hκ0 n
      _ = ‖ζ‖⁻¹ * (Real.sqrt κ / ‖ζ‖) ^ n := by
        rw [mul_inv, ← inv_pow, div_eq_mul_inv, mul_pow]
        ring
  let A := ∑' n : ℕ, u1 n
  let B := ∑' n : ℕ, u2 n
  have hcomp_cont : Continuous (fun S : Complex.HalfPlaneHardySpace →L[ℂ]
      Complex.HalfPlaneHardySpace ↦ Tκ.comp S) :=
    (ContinuousLinearMap.compL ℂ Complex.HalfPlaneHardySpace
      Complex.HalfPlaneHardySpace Complex.HalfPlaneHardySpace Tκ).continuous
  have hTA : Tκ.comp A = ∑' n : ℕ, ζ ^ n • Iop n := by
    have hhas : HasSum (fun n : ℕ ↦ Tκ.comp (u1 n)) (Tκ.comp A) := by
      simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using hsum1.hasSum.map
        (ContinuousLinearMap.compL ℂ Complex.HalfPlaneHardySpace
          Complex.HalfPlaneHardySpace Complex.HalfPlaneHardySpace Tκ) hcomp_cont
    rw [← hhas.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [u1]
    rw [ContinuousLinearMap.comp_smul, cayley_comp_invWeightScaleOp r hr0 hr1 n]
  have hζA : (ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace)).comp A =
      ∑' n : ℕ, ζ ^ (n + 1) • Iop (n + 1) := by
    have hsm : (ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace)).comp A =
        ζ • A := by ext; simp
    rw [hsm, ← hsum1.tsum_const_smul ζ]
    refine tsum_congr fun n ↦ ?_
    dsimp only [u1]
    rw [smul_smul, ← pow_succ']
  have hA_eq : (Tκ - ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ]
      Complex.HalfPlaneHardySpace)).comp A = Iop 0 := by
    have hsum1' : Summable (fun n : ℕ ↦ ζ ^ n • Iop n) := by
      have hhas := (hsum1.hasSum.map (ContinuousLinearMap.compL ℂ Complex.HalfPlaneHardySpace
        Complex.HalfPlaneHardySpace Complex.HalfPlaneHardySpace Tκ) hcomp_cont)
      refine ⟨Tκ.comp A, hhas.congr_fun fun n ↦ ?_⟩
      dsimp only [Function.comp_apply, u1]
      rw [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_smul,
        cayley_comp_invWeightScaleOp r hr0 hr1 n]
    rw [ContinuousLinearMap.sub_comp, hTA, hζA, hsum1'.tsum_eq_zero_add, pow_zero, one_smul,
      add_sub_cancel_right]
  have hTB : Tκ.comp B = ∑' n : ℕ, (ζ ^ (n + 1))⁻¹ • Fop (n + 1) := by
    have hhas : HasSum (fun n : ℕ ↦ Tκ.comp (u2 n)) (Tκ.comp B) := by
      simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using hsum2.hasSum.map
        (ContinuousLinearMap.compL ℂ Complex.HalfPlaneHardySpace
          Complex.HalfPlaneHardySpace Complex.HalfPlaneHardySpace Tκ) hcomp_cont
    rw [← hhas.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [u2]
    rw [ContinuousLinearMap.comp_smul, cayley_comp_fwdWeightScaleOp r hr0 hr1 n]
  have hζB : (ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace)).comp B =
      ∑' n : ℕ, (ζ ^ n)⁻¹ • Fop n := by
    have hsm : (ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace)).comp B =
        ζ • B := by ext; simp
    rw [hsm, ← hsum2.tsum_const_smul ζ]
    refine tsum_congr fun n ↦ ?_
    dsimp only [u2]
    rw [smul_smul, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  have hB_eq : (Tκ - ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ]
      Complex.HalfPlaneHardySpace)).comp (-B) = Fop 0 := by
    have hsum2' : Summable (fun n : ℕ ↦ (ζ ^ n)⁻¹ • Fop n) := by
      refine (hsum2.const_smul ζ).congr fun n ↦ ?_
      dsimp only [u2]
      rw [smul_smul, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.sub_comp, neg_sub, hζB, hTB,
      hsum2'.tsum_eq_zero_add, pow_zero, inv_one, one_smul, add_sub_cancel_right]
  have hright_conj : (Tκ - ζ • (1 : Complex.HalfPlaneHardySpace →L[ℂ]
      Complex.HalfPlaneHardySpace)).IsRightInvertible := by
    refine ⟨A - B, ?_⟩
    have hsub : A - B = A + -B := sub_eq_add_neg A B
    rw [hsub, ContinuousLinearMap.comp_add, hA_eq, hB_eq,
      invWeightScaleOp_zero_add_fwdWeightScaleOp_zero hκ0]
    rfl
  have hnot_mem : ζ ∉ ContinuousLinearMap.rightSpectrum ℂ Tκ := by
    rw [ContinuousLinearMap.mem_rightSpectrum_iff, not_not]
    exact hright_conj
  rw [← (areSimilar_cayleyConj
    (lftCompOp (hyperbolicAutForm r hr0 hr1))).rightSpectrum_eq] at hnot_mem
  by_contra hnot
  exact hnot_mem (ContinuousLinearMap.mem_rightSpectrum_iff.mpr hnot)

/-- Surjectivity of `lftCompOp (hyperbolicAutForm r hr0 hr1) - ζ • 1` on the interior of the
spectral annulus `{ζ : ℂ | √κ < ‖ζ‖ < (√κ)⁻¹}`. -/
theorem surjective_lftCompOp_hyperbolicAutForm_sub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {ζ : ℂ} (hζ1 : Real.sqrt ((1 - r) / (1 + r)) < ‖ζ‖)
    (hζ2 : ‖ζ‖ < (Real.sqrt ((1 - r) / (1 + r)))⁻¹) :
    Function.Surjective (lftCompOp (hyperbolicAutForm r hr0 hr1) -
      ζ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)) :=
  (isRightInvertible_lftCompOp_hyperbolicAutForm_sub r hr0 hr1 hζ1 hζ2).surjective

/-- Exclusion of the open spectral annulus `{ζ : ℂ | √κ < ‖ζ‖ < (√κ)⁻¹}` from the right
spectrum of `lftCompOp (hyperbolicAutForm r hr0 hr1)`. -/
theorem not_mem_rightSpectrum_hyperbolicAutForm (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    {ζ : ℂ} (hζ1 : Real.sqrt ((1 - r) / (1 + r)) < ‖ζ‖)
    (hζ2 : ‖ζ‖ < (Real.sqrt ((1 - r) / (1 + r)))⁻¹) :
    ζ ∉ ContinuousLinearMap.rightSpectrum ℂ (lftCompOp (hyperbolicAutForm r hr0 hr1)) := by
  rw [ContinuousLinearMap.mem_rightSpectrum_iff, not_not]
  exact isRightInvertible_lftCompOp_hyperbolicAutForm_sub r hr0 hr1 hζ1 hζ2

/-! ### Part 4: Positive shadowing for hyperbolic disk automorphisms (Proposition 3.5) -/

/-- Every hyperbolic automorphism `φ` of the open unit disk induces a composition operator
`lftCompOp φ` with the positive shadowing property on `TauCeti.HardySpace`. -/
theorem LinearFractionalSelfMap.IsHA.hasPositiveShadowing
    {φ : LinearFractionalSelfMap} (hφ : φ.IsHA) :
    HasPositiveShadowing (lftCompOp φ) := by
  obtain ⟨σ, hσ, r, hr0, hr1, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_hyperbolicAutForm hφ
  let U : TauCeti.HardySpace ≃L[ℂ] TauCeti.HardySpace := lftCompOpEquiv φ hφ.isDiskAutomorphism
  have hsim : AreSimilar U.toContinuousLinearMap (lftCompOp (hyperbolicAutForm r hr0 hr1)) := by
    rw [toContinuousLinearMap_lftCompOpEquiv, ← lftCompOp_congr hconj]
    exact areSimilar_lftCompOp_conj φ σ hσ
  let κ : ℝ := (1 - r) / (1 + r)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt_lt1 : Real.sqrt κ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hinv_gt1 : 1 < (Real.sqrt κ)⁻¹ := one_lt_inv₀ (Real.sqrt_pos.mpr hκ0) |>.mpr hsqrt_lt1
  have hdisj : Disjoint (ContinuousLinearMap.rightSpectrum ℂ U.toContinuousLinearMap)
      (Metric.sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left, hsim.rightSpectrum_eq]
    intro ζ hζ hζ_sph
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_sph
    exact not_mem_rightSpectrum_hyperbolicAutForm r hr0 hr1
      (by rw [hζ_norm]; exact hsqrt_lt1) (by rw [hζ_norm]; exact hinv_gt1) hζ
  have hlin : Dynamics.HasLinearShadowing U :=
    Dynamics.hasLinearShadowing_of_disjoint_rightSpectrum U hdisj
  have htwo : HasTwoSidedShadowing U :=
    (hasTwoSidedShadowing_iff_hasLinearShadowing U).mpr hlin
  simpa only [U, toContinuousLinearMap_lftCompOpEquiv] using htwo.hasPositiveShadowing

end Papers.arxiv_2603_10575

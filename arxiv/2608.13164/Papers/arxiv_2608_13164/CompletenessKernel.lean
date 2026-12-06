module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_13164.Biorthogonality

/-!
# Completeness Kernel, Line 967 Erratum, and Initial-Condition Coefficients

This module formalizes the `2 × 2` completeness kernel (`eq:dirac-mx`) and initial-condition
biorthogonal projection formulas of Mátyás Szücs and Tamás Fülöp, *Exact analytical solution for
the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer
boundary condition* (`arXiv:2608.13164v1`, Subsections II.C, II.D, and II.E Step 3), verified
under standard Lean axioms:

* Single-mode matrix `completenessModeMatrix` and finite-sum kernel `completenessKernel` with
  `(1, 2)` and `(2, 2)` entries weighted by `\hat{τ}`, together with the finite-sum reproducing
  identity `completenessKernel_reproducing`.
* Exact `τ / \hat{τ}` scaling discrepancy `completenessKernelBuggy_eq_scaled` and explicit
  counterexamples `line967_tau_mismatch_counterexample` / `line967_tau_mismatch_explicit` for the
  `(2, 2)` entry typo on line 967 (`eq:dirac-mx`), where dimensional `τ` was written instead of
  dimensionless `\hat{τ}`.
* Initial-condition expansion coefficient `initialCoeff` (`eq:c_n(0)`), its explicit integral
  representation `initialCoeff_eq_integral`, and uniqueness of coefficients for both finite
  linear combinations (`coeff_eq_initialCoeff_of_finset_sum`) and `MCVHilbert`-convergent series
  (`coeff_eq_initialCoeff_of_tsum_MCVHilbert`).

## Source correspondence

* `mcv-dual.tex`, Subsection II.C, eqs. `fts`–`eq:dirac-mx` (lines 930–973)
* `mcv-dual.tex`, Subsection II.D, eqs. (lines 996–1037)
* `mcv-dual.tex`, Subsection II.E, Step 3, eq. `eq:c_n(0)` (lines 1069–1074)

## Formalization Notes

* **Line 967 (`eq:dirac-mx`, `(2,2)` entry)**: Writes dimensional `τ` instead of dimensionless
  `\hat{τ}` in `\tau \Phi_n^\chi(\hat{x}) (\tilde{\Phi}_n^\chi(\hat{x}'))^*`. We prove the exact
  scaling discrepancy `completenessKernelBuggy_eq_scaled` and concrete counterexamples
  `line967_tau_mismatch_counterexample` and `line967_tau_mismatch_explicit`.
-/

public section

namespace Papers.arxiv_2608_13164

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### Internal finite-sum interval integral helper -/

private theorem intervalIntegrable_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp [intervalIntegrable_const]
  | @insert k s hk ih =>
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hk] using hfk.add hfs

private theorem intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    have hfk := hf k (Finset.mem_insert_self k s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum := intervalIntegrable_finset_sum hfs
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add hfk hsum, ih hfs]

/-! ### Completeness kernel (`eq:dirac-mx`) and reproducing identity -/

/-- Single-mode `2 × 2` completeness kernel matrix `M_{n}(x, x')` whose `(1, 2)` and `(2, 2)`
entries are weighted by `\hat{τ}` (`eq:dirac-mx` corrected at `(2, 2)`). -/
@[nolint defsWithUnderscore]
noncomputable def completenessModeMatrix (τHat Bi : ℝ) (ν : ℂ) (x x' : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    (if i = 0 then (rightEigenfn Bi ν x).1 else (rightEigenfn Bi ν x).2) *
      (if j = 0 then star (leftEigenfn τHat Bi (star ν) x').1
        else (τHat : ℂ) * star (leftEigenfn τHat Bi (star ν) x').2)

@[simp]
theorem completenessModeMatrix_apply (τHat Bi : ℝ) (ν : ℂ) (x x' : ℝ) (i j : Fin 2) :
    completenessModeMatrix τHat Bi ν x x' i j =
      (if i = 0 then (rightEigenfn Bi ν x).1 else (rightEigenfn Bi ν x).2) *
        (if j = 0 then star (leftEigenfn τHat Bi (star ν) x').1
          else (τHat : ℂ) * star (leftEigenfn τHat Bi (star ν) x').2) := by
  rfl

/-- Finite-sum `2 × 2` completeness kernel matrix over a finite index set `s`. -/
@[nolint defsWithUnderscore]
noncomputable def completenessKernel {ι : Type*} (s : Finset ι) (τHat Bi : ℝ) (ν : ι → ℂ)
    (x x' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ n ∈ s, completenessModeMatrix τHat Bi (ν n) x x'

@[simp]
theorem completenessKernel_apply {ι : Type*} (s : Finset ι) (τHat Bi : ℝ) (ν : ι → ℂ)
    (x x' : ℝ) (i j : Fin 2) :
    completenessKernel s τHat Bi ν x x' i j =
      ∑ n ∈ s, completenessModeMatrix τHat Bi (ν n) x x' i j := by
  simp [completenessKernel, Matrix.sum_apply]

/-- Finite-sum completeness kernel reproducing identity: for any continuous `Φ` on `[0, 1]`, the
`i`-th component of the finite spectral projection equals the interval integral against
`completenessKernel s τHat Bi ν x x'`. -/
theorem completenessKernel_reproducing {ι : Type*} (s : Finset ι) (τHat Bi : ℝ) (ν : ι → ℂ)
    (x : ℝ) {Φ : ℝ → ℂ × ℂ} (hΦ : ContinuousOn Φ (Icc 0 1)) (i : Fin 2) :
    (if i = 0 then
      (∑ n ∈ s, mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ •
        rightEigenfn Bi (ν n) x).1
    else
      (∑ n ∈ s, mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ •
        rightEigenfn Bi (ν n) x).2) =
      ∫ x' in (0 : ℝ)..1, ∑ j : Fin 2,
        completenessKernel s τHat Bi ν x x' i j *
          (if j = 0 then (Φ x').1 else (Φ x').2) := by
  have hc1 : ContinuousOn (fun y ↦ (Φ y).1) (Icc 0 1) := continuous_fst.comp_continuousOn hΦ
  have hc2 : ContinuousOn (fun y ↦ (Φ y).2) (Icc 0 1) := continuous_snd.comp_continuousOn hΦ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hi_mode : ∀ n ∈ s, IntervalIntegrable
      (fun x' : ℝ ↦ ∑ j : Fin 2,
        completenessModeMatrix τHat Bi (ν n) x x' i j *
          (if j = 0 then (Φ x').1 else (Φ x').2)) volume 0 1 := by
    intro n _
    have hcont : ContinuousOn
        (fun x' : ℝ ↦ ∑ j : Fin 2,
          completenessModeMatrix τHat Bi (ν n) x x' i j *
            (if j = 0 then (Φ x').1 else (Φ x').2)) (Icc 0 1) := by
      simp only [Fin.sum_univ_two, Fin.isValue, completenessModeMatrix_apply,
        eq_false h10, ite_true, ite_false]
      have hl1 : ContinuousOn (fun y ↦ (leftEigenfn τHat Bi (star (ν n)) y).1) (Icc 0 1) :=
        (continuous_fst.comp (continuous_leftEigenfn τHat Bi (star (ν n)))).continuousOn
      have hl2 : ContinuousOn (fun y ↦ (leftEigenfn τHat Bi (star (ν n)) y).2) (Icc 0 1) :=
        (continuous_snd.comp (continuous_leftEigenfn τHat Bi (star (ν n)))).continuousOn
      exact ((continuous_const.continuousOn.mul
          (continuous_star.comp_continuousOn hl1)).mul hc1).add
        ((continuous_const.continuousOn.mul
          (continuous_const.continuousOn.mul (continuous_star.comp_continuousOn hl2))).mul hc2)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hsingle : ∀ n : ι,
      (if i = 0 then
        (mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ • rightEigenfn Bi (ν n) x).1
      else
        (mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ • rightEigenfn Bi (ν n) x).2) =
      ∫ x' in (0 : ℝ)..1, ∑ j : Fin 2,
        completenessModeMatrix τHat Bi (ν n) x x' i j *
          (if j = 0 then (Φ x').1 else (Φ x').2) := by
    intro n
    by_cases hi : i = 0
    · subst hi
      simp only [Fin.isValue, eq_false h10, ite_true, ite_false, Prod.smul_fst, smul_eq_mul,
        mcvInner_def, Fin.sum_univ_two, completenessModeMatrix_apply]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      ring
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [Fin.isValue, eq_false h10, ite_true, ite_false, Prod.smul_snd, smul_eq_mul,
        mcvInner_def, Fin.sum_univ_two, completenessModeMatrix_apply]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      ring
  have hsum_lhs :
      (if i = 0 then
        (∑ n ∈ s, mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ •
          rightEigenfn Bi (ν n) x).1
      else
        (∑ n ∈ s, mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ •
          rightEigenfn Bi (ν n) x).2) =
      ∑ n ∈ s,
        (if i = 0 then
          (mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ • rightEigenfn Bi (ν n) x).1
        else
          (mcvInner τHat (leftEigenfn τHat Bi (star (ν n))) Φ • rightEigenfn Bi (ν n) x).2) := by
    by_cases hi : i = 0
    · subst hi; simp [Prod.fst_sum]
    · have hi1 : i = 1 := by omega
      subst hi1; simp [Prod.snd_sum]
  rw [hsum_lhs]
  simp_rw [hsingle]
  rw [← intervalIntegral_finset_sum hi_mode]
  refine intervalIntegral.integral_congr fun x' _ ↦ ?_
  simp only [completenessKernel_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ### Line 967 (`eq:dirac-mx` `(2, 2)` entry) erratum -/

/-- Buggy single-mode matrix from line 967 (`eq:dirac-mx`) with dimensional `τ` replacing `\hat{τ}`
in the `(2, 2)` entry (`i = 1, j = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def completenessModeMatrixBuggy (τ τHat Bi : ℝ) (ν : ℂ) (x x' : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then
      (τ : ℂ) * (rightEigenfn Bi ν x).2 * star (leftEigenfn τHat Bi (star ν) x').2
    else
      completenessModeMatrix τHat Bi ν x x' i j

@[simp]
theorem completenessModeMatrixBuggy_apply (τ τHat Bi : ℝ) (ν : ℂ) (x x' : ℝ) (i j : Fin 2) :
    completenessModeMatrixBuggy τ τHat Bi ν x x' i j =
      if i = 1 ∧ j = 1 then
        (τ : ℂ) * (rightEigenfn Bi ν x).2 * star (leftEigenfn τHat Bi (star ν) x').2
      else
        completenessModeMatrix τHat Bi ν x x' i j := by
  rfl

/-- Exact discrepancy of the `(2)`-component integral when `\hat{τ}` in the `(2, 2)` entry of
`eq:dirac-mx` is replaced by dimensional `τ`: it scales the `χ`-component by `τ / \hat{τ}`. -/
theorem completenessKernelBuggy_eq_scaled {ι : Type*} (s : Finset ι) (τ τHat Bi : ℝ)
    (hτ : τHat ≠ 0) (ν : ι → ℂ) (x : ℝ) {Φ : ℝ → ℂ × ℂ} (hΦ : ContinuousOn Φ (Icc 0 1)) :
    (∫ x' in (0 : ℝ)..1, ∑ j : Fin 2,
      (∑ n ∈ s, completenessModeMatrixBuggy τ τHat Bi (ν n) x x') 1 j *
        (if j = 0 then (Φ x').1 else (Φ x').2)) =
      (∑ n ∈ s, mcvInner τHat (leftEigenfn τHat Bi (star (ν n)))
        (fun y ↦ ((Φ y).1, ((τ / τHat : ℝ) : ℂ) * (Φ y).2)) •
        rightEigenfn Bi (ν n) x).2 := by
  have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hΦ_scaled : ContinuousOn (fun y ↦ ((Φ y).1, ((τ / τHat : ℝ) : ℂ) * (Φ y).2)) (Icc 0 1) :=
    (continuous_fst.comp_continuousOn hΦ).prodMk
      (continuous_const.continuousOn.mul (continuous_snd.comp_continuousOn hΦ))
  have hrep := completenessKernel_reproducing s τHat Bi ν x hΦ_scaled 1
  simp only [eq_false h10, ite_false] at hrep
  rw [hrep]
  refine intervalIntegral.integral_congr fun x' _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sum_apply, completenessModeMatrixBuggy_apply,
    completenessModeMatrix_apply, completenessKernel_apply, eq_false h10, eq_false h01,
    ite_true, ite_false, and_false, and_self]
  push_cast
  have h2 : ∑ n ∈ s, (τ : ℂ) * (rightEigenfn Bi (ν n) x).2 *
      star (leftEigenfn τHat Bi (star (ν n)) x').2 * (Φ x').2 =
      ∑ n ∈ s, (rightEigenfn Bi (ν n) x).2 *
        ((τHat : ℂ) * star (leftEigenfn τHat Bi (star (ν n)) x').2) *
        (((τ : ℂ) / (τHat : ℂ)) * (Φ x').2) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    field_simp
  simp only [Finset.sum_mul]
  rw [h2]

/-- Line 967 erratum witness: whenever `τ ≠ \hat{τ}`, for every positive `(\hat{τ}, Bi)` and valid
eigenmode `ν`, replacing `\hat{τ}` by `τ` in the `(2, 2)` entry of `eq:dirac-mx` breaks the kernel
identity for a smooth test field `Φ` with `Φ^ϑ = 0` and `Φ^χ ≠ 0`. -/
theorem line967_tau_mismatch_counterexample {τ τHat Bi : ℝ} (hneq : τ ≠ τHat)
    (hτ : 0 < τHat) (hBi : 0 < Bi) {ν : ℂ} (hν : InRootHalfPlane ν)
    (htr : transcendentalEq τHat Bi ν = 0) (hden : leftNormDenom τHat Bi (star ν) ≠ 0) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ Φ : ℝ → ℂ × ℂ,
      Continuous Φ ∧ (∀ y, (Φ y).1 = 0) ∧ (∃ y ∈ Icc (0 : ℝ) 1, (Φ y).2 ≠ 0) ∧
      (∫ x' in (0 : ℝ)..1, ∑ j : Fin 2,
        completenessModeMatrixBuggy τ τHat Bi ν x x' 1 j *
          (if j = 0 then (Φ x').1 else (Φ x').2)) ≠
        (mcvInner τHat (leftEigenfn τHat Bi (star ν)) Φ • rightEigenfn Bi ν x).2 := by
  let Φ : ℝ → ℂ × ℂ := fun x' ↦ (0, (leftEigenfn τHat Bi (star ν) x').2)
  have hcont : Continuous Φ :=
    continuous_const.prodMk (continuous_snd.comp (continuous_leftEigenfn τHat Bi (star ν)))
  have hsin : Complex.sin ν ≠ 0 := sin_ne_zero_of_transcendentalEq hτ hBi hν.ne_zero htr
  have hsin_star : Complex.sin (star ν) ≠ 0 := by
    rw [RCLike.star_def, Complex.sin_conj, ← RCLike.star_def, star_ne_zero]
    exact hsin
  have hfac_ne : leftNormFactor τHat Bi (star ν) ≠ 0 :=
    (leftNormFactor_ne_zero_iff hBi.ne' (star ν)).mpr hden
  have hΦ1_ne : (Φ 1).2 ≠ 0 := by
    simp only [Φ, leftEigenfn_snd, Complex.ofReal_one, mul_one]
    exact mul_ne_zero hfac_ne hsin_star
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, Φ, hcont, fun _ ↦ rfl, ⟨1, ⟨zero_le_one, le_rfl⟩, hΦ1_ne⟩,
    ?_⟩
  have hbug := completenessKernelBuggy_eq_scaled ({()} : Finset Unit) τ τHat Bi hτ.ne'
    (fun _ ↦ ν) 1 hcont.continuousOn
  simp only [Finset.sum_singleton] at hbug
  rw [hbug]
  have hdiff : ((mcvInner τHat (leftEigenfn τHat Bi (star ν))
      (fun y ↦ ((Φ y).1, ((τ / τHat : ℝ) : ℂ) * (Φ y).2)) • rightEigenfn Bi ν 1).2) -
      ((mcvInner τHat (leftEigenfn τHat Bi (star ν)) Φ • rightEigenfn Bi ν 1).2) =
      ((τ : ℂ) - (τHat : ℂ)) * Complex.sin ν *
        ((∫ x' in (0 : ℝ)..1, ‖(Φ x').2‖ ^ 2 : ℝ) : ℂ) := by
    have hτc : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have h1 : mcvInner τHat (leftEigenfn τHat Bi (star ν))
        (fun y ↦ ((Φ y).1, ((τ / τHat : ℝ) : ℂ) * (Φ y).2)) =
        (τ : ℂ) * ((∫ x' in (0 : ℝ)..1, ‖(Φ x').2‖ ^ 2 : ℝ) : ℂ) := by
      rw [mcvInner_def, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      have hnorm : star (leftEigenfn τHat Bi (star ν) x').2 * (leftEigenfn τHat Bi (star ν) x').2 =
          (‖(leftEigenfn τHat Bi (star ν) x').2‖ : ℂ) ^ 2 := by
        rw [RCLike.star_def, Complex.conj_mul']
      simp only [Φ, mul_zero, zero_add, Complex.ofReal_div, Complex.ofReal_pow]
      rw [← hnorm]
      field_simp
    have h2 : mcvInner τHat (leftEigenfn τHat Bi (star ν)) Φ =
        (τHat : ℂ) * ((∫ x' in (0 : ℝ)..1, ‖(Φ x').2‖ ^ 2 : ℝ) : ℂ) := by
      rw [mcvInner_def, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x' _ ↦ ?_
      have hnorm : star (leftEigenfn τHat Bi (star ν) x').2 * (leftEigenfn τHat Bi (star ν) x').2 =
          (‖(leftEigenfn τHat Bi (star ν) x').2‖ : ℂ) ^ 2 := by
        rw [RCLike.star_def, Complex.conj_mul']
      simp only [Φ, mul_zero, zero_add, Complex.ofReal_pow]
      rw [← hnorm]
      ring
    simp only [Prod.smul_snd, smul_eq_mul, rightEigenfn_snd, Complex.ofReal_one, mul_one, h1, h2]
    ring
  intro heq
  rw [sub_eq_zero.mpr heq] at hdiff
  have hint_pos : 0 < ∫ x' in (0 : ℝ)..1, ‖(Φ x').2‖ ^ 2 := by
    have hc : ContinuousOn (fun x' : ℝ ↦ ‖(Φ x').2‖ ^ 2) (Icc 0 1) :=
      ((continuous_snd.comp hcont).continuousOn.norm).pow 2
    exact intervalIntegral.integral_pos zero_lt_one hc (fun x _ ↦ sq_nonneg _)
      ⟨1, ⟨zero_le_one, le_rfl⟩, sq_pos_of_pos (norm_pos_iff.mpr hΦ1_ne)⟩
  have h1 : (τ : ℂ) - (τHat : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hneq)
  have h3 : (((∫ x' in (0 : ℝ)..1, ‖(Φ x').2‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hint_pos.ne'
  exact mul_ne_zero (mul_ne_zero h1 hsin) h3 hdiff.symm

/-- Explicit parameter-free specialization of the line 967 erratum for any `τ ≠ \hat{τ}`. -/
theorem line967_tau_mismatch_explicit {τ : ℝ}
    (hτ : τ ≠ (Real.sinh 1 ^ 2 + 10 * Real.sinh 1 * Real.cosh 1) / (100 * Real.cosh 1 ^ 2)) :
    let Bi : ℝ := 10
    let τHat : ℝ :=
      (Real.sinh 1 ^ 2 + 10 * Real.sinh 1 * Real.cosh 1) / (100 * Real.cosh 1 ^ 2)
    let ν : ℂ := Complex.I
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ Φ : ℝ → ℂ × ℂ,
      Continuous Φ ∧ (∀ y, (Φ y).1 = 0) ∧ (∃ y ∈ Icc (0 : ℝ) 1, (Φ y).2 ≠ 0) ∧
      (∫ x' in (0 : ℝ)..1, ∑ j : Fin 2,
        completenessModeMatrixBuggy τ τHat Bi ν x x' 1 j *
          (if j = 0 then (Φ x').1 else (Φ x').2)) ≠
        (mcvInner τHat (leftEigenfn τHat Bi (star ν)) Φ • rightEigenfn Bi ν x).2 := by
  have hc := line910_real_eigenvalue_branch_counterexample
  rcases hc with ⟨hBi, hτpos, hhp, htr, -, hden, -⟩
  have hden_star : leftNormDenom
      ((Real.sinh 1 ^ 2 + 10 * Real.sinh 1 * Real.cosh 1) / (100 * Real.cosh 1 ^ 2))
      10 (star Complex.I) ≠ 0 := by
    rwa [leftNormDenom_star, star_ne_zero]
  exact line967_tau_mismatch_counterexample hτ hτpos hBi hhp htr hden_star

/-! ### Initial condition coefficients (`eq:c_n(0)`) and uniqueness -/

/-- Initial-condition expansion coefficient `c_n(0) = \langle \tilde{\Phi}_n, (ϑ_0, χ_0) \rangle`
(`eq:c_n(0)`). -/
@[nolint defsWithUnderscore]
noncomputable def initialCoeff (τHat Bi : ℝ) (νtilde : ℂ) (ϑ₀ χ₀ : ℝ → ℂ) : ℂ :=
  mcvInner τHat (leftEigenfn τHat Bi νtilde) (fun x ↦ (ϑ₀ x, χ₀ x))

theorem initialCoeff_def (τHat Bi : ℝ) (νtilde : ℂ) (ϑ₀ χ₀ : ℝ → ℂ) :
    initialCoeff τHat Bi νtilde ϑ₀ χ₀ =
      mcvInner τHat (leftEigenfn τHat Bi νtilde) (fun x ↦ (ϑ₀ x, χ₀ x)) := by
  rfl

/-- Explicit integral representation of `initialCoeff` matching eq. `eq:c_n(0)`. -/
theorem initialCoeff_eq_integral (τHat Bi : ℝ) (νtilde : ℂ) (ϑ₀ χ₀ : ℝ → ℂ) :
    initialCoeff τHat Bi νtilde ϑ₀ χ₀ =
      -star (leftNormFactor τHat Bi νtilde) *
        ∫ x in (0 : ℝ)..1,
          (Complex.tan (star νtilde) / (Bi : ℂ) * Complex.cos (star νtilde * x) * ϑ₀ x -
            (τHat : ℂ) * Complex.sin (star νtilde * x) * χ₀ x) := by
  rw [initialCoeff_def, mcvInner_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [leftEigenfn_fst, leftEigenfn_snd, star_mul', star_div₀, star_neg,
    RCLike.star_def, Complex.conj_ofReal, ← Complex.tan_conj, ← Complex.cos_conj,
    ← Complex.sin_conj, map_mul]
  ring

/-- Uniqueness of expansion coefficients for finite linear combinations of right eigenfunctions on
`[0, 1]`. -/
theorem coeff_eq_initialCoeff_of_finset_sum {ι : Type*} {τHat Bi : ℝ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) {s : Finset ι} {ν : ι → ℂ} (hinj : Set.InjOn ν s)
    (hhp : ∀ i ∈ s, InRootHalfPlane (ν i))
    (htr : ∀ i ∈ s, transcendentalEq τHat Bi (ν i) = 0)
    (hden : ∀ i ∈ s, leftNormDenom τHat Bi (star (ν i)) ≠ 0)
    {c : ι → ℂ} {ϑ₀ χ₀ : ℝ → ℂ}
    (hexp : ∀ x ∈ Icc (0 : ℝ) 1,
      (ϑ₀ x, χ₀ x) = ∑ n ∈ s, c n • rightEigenfn Bi (ν n) x)
    {m : ι} (hm : m ∈ s) :
    c m = initialCoeff τHat Bi (star (ν m)) ϑ₀ χ₀ := by
  classical
  have hi : ∀ n ∈ s, IntervalIntegrable
      (fun x ↦ c n * (star (leftEigenfn τHat Bi (star (ν m)) x).1 * (rightEigenfn Bi (ν n) x).1 +
        (τHat : ℂ) * star (leftEigenfn τHat Bi (star (ν m)) x).2 * (rightEigenfn Bi (ν n) x).2))
      volume 0 1 := fun n _ ↦
    (mcvInner_integrable_of_continuousOn τHat
      (continuous_leftEigenfn τHat Bi (star (ν m))).continuousOn
      (continuous_rightEigenfn Bi (ν n)).continuousOn).const_mul (c n)
  have h0 : initialCoeff τHat Bi (star (ν m)) ϑ₀ χ₀ =
      ∑ n ∈ s, c n * mcvInner τHat (leftEigenfn τHat Bi (star (ν m))) (rightEigenfn Bi (ν n)) := by
    rw [initialCoeff_def, mcvInner_def]
    have hcongr : ∫ x in (0 : ℝ)..1,
        (star (leftEigenfn τHat Bi (star (ν m)) x).1 * ϑ₀ x +
          (τHat : ℂ) * star (leftEigenfn τHat Bi (star (ν m)) x).2 * χ₀ x) =
        ∫ x in (0 : ℝ)..1, ∑ n ∈ s,
          c n * (star (leftEigenfn τHat Bi (star (ν m)) x).1 * (rightEigenfn Bi (ν n) x).1 +
            (τHat : ℂ) * star (leftEigenfn τHat Bi (star (ν m)) x).2 *
              (rightEigenfn Bi (ν n) x).2) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      have h1 := congrArg Prod.fst (hexp x hx)
      have h2 := congrArg Prod.snd (hexp x hx)
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      rw [h1, h2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hcongr, intervalIntegral_finset_sum hi]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mcvInner_def]
  rw [h0, Finset.sum_eq_single (f := fun n ↦
      c n * mcvInner τHat (leftEigenfn τHat Bi (star (ν m))) (rightEigenfn Bi (ν n))) m
    (fun n hn hne ↦ ?_) (fun hnot ↦ False.elim (hnot hm)),
    mcvInner_leftEigenfn_rightEigenfn_eq_one hBi.ne' (hhp m hm).ne_zero (hden m hm), mul_one]
  rw [mcvInner_leftEigenfn_rightEigenfn_eq_zero hτ hBi (hhp m hm) (hhp n hn) (htr m hm)
    (htr n hn) (fun heq ↦ hne (hinj hn hm heq.symm)), mul_zero]

/-- Uniqueness of expansion coefficients for `MCVHilbert τHat`-convergent eigenfunction series
against arbitrary square-integrable initial data `(ϑ₀, χ₀)`. -/
theorem coeff_eq_initialCoeff_of_tsum_MCVHilbert {ι : Type*} {τHat Bi : ℝ}
    (hτ : 0 < τHat) (hBi : 0 < Bi) {ν : ι → ℂ} (hinj : Function.Injective ν)
    (hhp : ∀ i, InRootHalfPlane (ν i))
    (htr : ∀ i, transcendentalEq τHat Bi (ν i) = 0)
    (hden : ∀ i, leftNormDenom τHat Bi (star (ν i)) ≠ 0)
    {c : ι → ℂ} {ϑ₀ χ₀ : ℝ → ℂ}
    (h₁ : MemLp ϑ₀ 2 unitIntervalMeasure)
    (h₂ : MemLp χ₀ 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (hsummable : Summable (fun n ↦
      c n • toMCVHilbert τHat (rightEigenfn Bi (ν n))
        (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).1
        (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).2))
    (htsum : ∑' n,
      c n • toMCVHilbert τHat (rightEigenfn Bi (ν n))
        (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).1
        (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).2 =
      toMCVHilbert τHat (fun x ↦ (ϑ₀ x, χ₀ x)) h₁ h₂)
    (m : ι) :
    c m = initialCoeff τHat Bi (star (ν m)) ϑ₀ χ₀ := by
  classical
  let φ : ι → MCVHilbert τHat := fun n ↦
    toMCVHilbert τHat (rightEigenfn Bi (ν n))
      (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).1
      (memLp_of_continuousOn τHat (continuous_rightEigenfn Bi (ν n)).continuousOn).2
  let ψtilde : MCVHilbert τHat :=
    toMCVHilbert τHat (leftEigenfn τHat Bi (star (ν m)))
      (memLp_of_continuousOn τHat (continuous_leftEigenfn τHat Bi (star (ν m))).continuousOn).1
      (memLp_of_continuousOn τHat (continuous_leftEigenfn τHat Bi (star (ν m))).continuousOn).2
  have hhas : HasSum (fun n ↦ c n • φ n) (toMCVHilbert τHat (fun x ↦ (ϑ₀ x, χ₀ x)) h₁ h₂) := by
    rw [← htsum]
    exact hsummable.hasSum
  have hinner := (innerSL ℂ ψtilde).hasSum hhas
  have hleft : (fun n ↦ (innerSL ℂ ψtilde) (c n • φ n)) =
      fun n ↦ if n = m then c m else 0 := by
    ext n
    change ⟪ψtilde, c n • φ n⟫_ℂ = _
    rw [inner_smul_right, inner_toMCVHilbert_eq_mcvInner hτ.le,
      mcvInner_leftEigenfn_rightEigenfn_kronecker hτ hBi hinj hhp htr hden m n]
    by_cases hnm : n = m
    · subst hnm
      simp
    · simp [hnm, Ne.symm hnm]
  have hright : (innerSL ℂ ψtilde) (toMCVHilbert τHat (fun x ↦ (ϑ₀ x, χ₀ x)) h₁ h₂) =
      initialCoeff τHat Bi (star (ν m)) ϑ₀ χ₀ := by
    change ⟪ψtilde, toMCVHilbert τHat (fun x ↦ (ϑ₀ x, χ₀ x)) h₁ h₂⟫_ℂ = _
    rw [inner_toMCVHilbert_eq_mcvInner hτ.le, initialCoeff_def]
  rw [hleft, hright] at hinner
  exact HasSum.unique (hasSum_ite_eq m (c m)) hinner

end Papers.arxiv_2608_13164

end

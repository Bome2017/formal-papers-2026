module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis

import PaperLib.Order.Partition.Pairing
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Moments.Covariance

/-!
# The Wick–Isserlis Theorem and Vector Hermitian Gaussian Modes

This module formalizes the Wick–Isserlis theorem and the canonical vector Hermitian Gaussian mode
probability space for `arXiv:2610.23591` under standard Lean axioms:

1. **The Wick–Isserlis Theorem**: expectation formulas for products
   of centred, jointly Gaussian real and complex random variables summed over pair partitions,
   together with vanishing of odd-order moments.
2. **Vector Hermitian Gaussian Modes (`IsVecHermitianGaussianModes`)**: canonical probability space
   construction on `Fin d → (Fin d → ℤ) → Fin 2 → ℝ`, finite-dimensional Gaussian pushforwards,
   coordinate Wick calculus, and disjoint-frequency product factorization.

## Main declarations

* `wick_isserlis_real`, `wick_isserlis_real_odd`, `wick_isserlis_complex`,
  `wick_isserlis_complex_odd`, `wick_isserlis_complex_of_isGaussian`
* `GaussianModeSpace`, `vecHermitianGaussianMeasure`, `IsVecHermitianGaussianModes`,
  `exists_isVecHermitianGaussianModes`

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 2.3 (`\label{subsec:wick}`, Theorem `\label{thm:Wick-Isserlis}`) and Section 1.2.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Matrix WithLp
open scoped BigOperators Real ComplexInnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2610_23591

/-! ### 1. The Wick–Isserlis Theorem for Centred Jointly Gaussian Random Variables -/

private lemma hasLaw_multivariateGaussian_zero_of_isGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {Y : ι → Ω → ℝ}
    (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hgauss : ProbabilityTheory.IsGaussian (P.map fun ω ↦ toLp 2 fun i : ι ↦ Y i ω))
    (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      ProbabilityTheory.HasLaw (fun ω ↦ toLp 2 fun i : ι ↦ Y i ω)
        (ProbabilityTheory.multivariateGaussian 0 S) P := by
  let f : Ω → EuclideanSpace ℝ ι := fun ω ↦ toLp 2 fun i : ι ↦ Y i ω
  have hpi : AEMeasurable (fun ω (i : ι) ↦ Y i ω) P := aemeasurable_pi_iff.mpr hmeas
  have hf : AEMeasurable f P := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hpi
  let μ : Measure (EuclideanSpace ℝ ι) := P.map f
  have : ProbabilityTheory.IsGaussian μ := hgauss
  have hmean : ∫ x, x ∂μ = 0 := by
    ext i
    rw [eval_integral_piLp
        (fun j ↦ ProbabilityTheory.IsGaussian.integrable_dual μ (EuclideanSpace.proj j)),
      PiLp.zero_apply, integral_map hf (by fun_prop)]
    exact hzero i
  let S : Matrix ι ι ℝ := TauCeti.covMatrix μ
  have hS : S.PosSemidef :=
    TauCeti.posSemidef_covMatrix μ ProbabilityTheory.IsGaussian.memLp_two_id
  have hmap_eq : μ = ProbabilityTheory.multivariateGaussian 0 S := by
    apply ProbabilityTheory.IsGaussian.ext (by simp [hmean])
    ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix μ ProbabilityTheory.IsGaussian.memLp_two_id x y,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hS x y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, S]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact ⟨S, hS, ⟨hf, hmap_eq⟩⟩

/-- **Wick–Isserlis Theorem (Real Case)**: for centred, jointly Gaussian real random variables
`Y₁, …, Y_N`, the expectation of `∏ i, Y i ω` equals the sum over all pairings of `Fin N` of the
product of pair expectations `∫ ω, Y a ω * Y b ω ∂P`. -/
theorem wick_isserlis_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Fin N → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hgauss : ProbabilityTheory.IsGaussian
      (P.map fun ω ↦ toLp 2 fun i : Fin N ↦ Y i ω))
    (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, (∏ i : Fin N, Y i ω) ∂P =
      ∑ p ∈ Finset.univ.filter
          (fun p : Finpartition (Finset.univ : Finset (Fin N)) ↦ p.IsPairing),
        ∏ B ∈ p.parts,
          ProbabilityTheory.pairBlockWeight (fun a b ↦ ∫ ω, Y a ω * Y b ω ∂P) B := by
  obtain ⟨S, hS, hLaw⟩ := hasLaw_multivariateGaussian_zero_of_isGaussian hmeas hgauss hzero
  simpa using ProbabilityTheory.integral_prod_of_hasLaw_multivariateGaussian_zero
    hLaw hS Finset.univ id

/-- Odd-order products of centred, jointly Gaussian real random variables have zero expectation. -/
theorem wick_isserlis_real_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Fin N → Ω → ℝ} (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hgauss : ProbabilityTheory.IsGaussian
      (P.map fun ω ↦ toLp 2 fun i : Fin N ↦ Y i ω))
    (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0) (hodd : Odd N) :
    ∫ ω, (∏ i : Fin N, Y i ω) ∂P = 0 := by
  obtain ⟨S, hS, hLaw⟩ := hasLaw_multivariateGaussian_zero_of_isGaussian hmeas hgauss hzero
  have hcard : Odd #(Finset.univ : Finset (Fin N)) := by simpa using hodd
  simpa using ProbabilityTheory.integral_prod_of_hasLaw_multivariateGaussian_zero_of_odd
    hLaw hS hcard id

private noncomputable def complexVecEquivReIm (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N × Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := toLp 2 fun p : Fin N × Fin 2 ↦ if p.2 = 0 then (z p.1).re else (z p.1).im
      invFun x := toLp 2 fun i : Fin N ↦ ⟨x (i, 0), x (i, 1)⟩
      map_add' z w := by ext p; by_cases hp : p.2 = 0 <;> simp [hp]
      map_smul' c z := by ext p; by_cases hp : p.2 = 0 <;> simp [hp]
      left_inv z := by ext i; apply Complex.ext <;> simp
      right_inv x := by
        ext ⟨i, b⟩; fin_cases b <;> simp }

/-- Equivalence between joint Gaussianity of `Y : Fin N → Ω → ℂ` in `EuclideanSpace ℂ (Fin N)` and
joint Gaussianity of its real and imaginary parts in `EuclideanSpace ℝ (Fin N × Fin 2)`. -/
theorem isGaussian_map_complex_iff_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Fin N → Ω → ℂ} (hmeas : ∀ i, AEMeasurable (Y i) P) :
    ProbabilityTheory.IsGaussian (P.map fun ω ↦ toLp 2 fun i : Fin N ↦ Y i ω) ↔
      ProbabilityTheory.IsGaussian
        (P.map fun ω ↦ toLp 2 fun p : Fin N × Fin 2 ↦
          if p.2 = 0 then (Y p.1 ω).re else (Y p.1 ω).im) := by
  let fC : Ω → EuclideanSpace ℂ (Fin N) := fun ω ↦ toLp 2 fun i : Fin N ↦ Y i ω
  have hfC : AEMeasurable fC P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr hmeas)
  have hcomp : (fun ω ↦ toLp 2 fun p : Fin N × Fin 2 ↦
      if p.2 = 0 then (Y p.1 ω).re else (Y p.1 ω).im) = (complexVecEquivReIm N) ∘ fC := by
    ext ω p; simp [fC, complexVecEquivReIm]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (complexVecEquivReIm N).continuous.measurable.aemeasurable hfC,
    ProbabilityTheory.isGaussian_map_equiv_iff (complexVecEquivReIm N)]

/-- **Wick–Isserlis Theorem (Complex Case)**: for centred, jointly Gaussian complex random
variables `Y₁, …, Y_N` (whose real and imaginary parts are jointly Gaussian in
`EuclideanSpace ℝ (Fin N × Fin 2)`), the expectation of `∏ i, Y i ω` equals the sum over all
pairings of `Fin N` of the product of pair expectations `∫ ω, Y a ω * Y b ω ∂P`. -/
theorem wick_isserlis_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Fin N → Ω → ℂ} (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hgauss : ProbabilityTheory.IsGaussian
      (P.map fun ω ↦ toLp 2 fun p : Fin N × Fin 2 ↦
        if p.2 = 0 then (Y p.1 ω).re else (Y p.1 ω).im))
    (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, (∏ i : Fin N, Y i ω) ∂P =
      ∑ p ∈ Finset.univ.filter
          (fun p : Finpartition (Finset.univ : Finset (Fin N)) ↦ p.IsPairing),
        ∏ B ∈ p.parts,
          ProbabilityTheory.pairBlockWeight (fun a b ↦ ∫ ω, Y a ω * Y b ω ∂P) B := by
  let X : Fin N × Fin 2 → Ω → ℝ := fun p ω ↦ if p.2 = 0 then (Y p.1 ω).re else (Y p.1 ω).im
  have hX_meas : ∀ p : Fin N × Fin 2, AEMeasurable (X p) P := fun ⟨i, b⟩ ↦ by
    fin_cases b
    · exact Complex.continuous_re.measurable.comp_aemeasurable (hmeas i)
    · exact Complex.continuous_im.measurable.comp_aemeasurable (hmeas i)
  let fR : Ω → EuclideanSpace ℝ (Fin N × Fin 2) := fun ω ↦ toLp 2 fun p ↦ X p ω
  have hfR : AEMeasurable fR P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_pi_iff.mpr hX_meas)
  have : ProbabilityTheory.IsGaussian (P.map fR) := hgauss
  have hX_int : ∀ p : Fin N × Fin 2, Integrable (X p) P := fun p ↦ by
    have hdual := ProbabilityTheory.IsGaussian.integrable_dual (P.map fR) (EuclideanSpace.proj p)
    exact (integrable_map_measure hdual.aestronglyMeasurable hfR).mp hdual
  have hY_int : ∀ i : Fin N, Integrable (Y i) P := fun i ↦ by
    have hre : Integrable (fun ω ↦ ((Y i ω).re : ℂ)) P := (hX_int (i, 0)).ofReal
    have him : Integrable (fun ω ↦ ((Y i ω).im : ℂ) * Complex.I) P :=
      (hX_int (i, 1)).ofReal.mul_const Complex.I
    refine (hre.add him).congr (ae_of_all _ fun ω ↦ ?_)
    exact Complex.re_add_im (Y i ω)
  have hX_zero : ∀ p : Fin N × Fin 2, ∫ ω, X p ω ∂P = 0 := fun ⟨i, b⟩ ↦ by
    fin_cases b
    · simpa [X, hzero i] using integral_re (hY_int i)
    · simpa [X, hzero i] using integral_im (hY_int i)
  obtain ⟨S, hS, hLaw⟩ := hasLaw_multivariateGaussian_zero_of_isGaussian hX_meas hgauss hX_zero
  let w : Fin N → Fin N × Fin 2 → ℂ :=
    fun i p ↦ if p.1 = i then (if p.2 = 0 then 1 else Complex.I) else 0
  have hw_lin (i : Fin N) (x : EuclideanSpace ℝ (Fin N × Fin 2)) :
      ∑ p : Fin N × Fin 2, w i p * (x p : ℂ) = (x (i, 0) : ℂ) + Complex.I * (x (i, 1) : ℂ) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [w, Fin.sum_univ_two]
    · intro j _ hj; simp [w, hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hw_eval (i : Fin N) (ω : Ω) : ∑ p : Fin N × Fin 2, w i p * (fR ω p : ℂ) = Y i ω := by
    rw [hw_lin]; dsimp only [fR, X]
    simp [mul_comm Complex.I]
  have hcomp : ∫ ω, (∏ i : Fin N, Y i ω) ∂P =
      ∫ x : EuclideanSpace ℝ (Fin N × Fin 2),
        (∏ i ∈ (Finset.univ : Finset (Fin N)), ∑ p, w i p * (x p : ℂ))
        ∂(ProbabilityTheory.multivariateGaussian 0 S) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N × Fin 2) ↦
        ∏ i ∈ (Finset.univ : Finset (Fin N)), ∑ p, w i p * (x p : ℂ)) := by fun_prop
    rw [← hLaw.integral_comp hcont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ Finset.prod_congr rfl fun i _ ↦ (hw_eval i ω).symm)
  rw [hcomp, ProbabilityTheory.integral_prod_linear_multivariateGaussian_zero hS Finset.univ w]
  refine Finset.sum_congr rfl fun p _ ↦
    ProbabilityTheory.prod_pairBlockWeight_congr fun a _ b _ _ ↦ ?_
  have hcov_pair (q r : Fin N × Fin 2) : (S q r : ℂ) = ∫ ω, (X q ω : ℂ) * (X r ω : ℂ) ∂P := by
    rw [← ProbabilityTheory.integral_mul_of_hasLaw_multivariateGaussian_zero hLaw hS q r,
      ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; rfl)
  have hint_pair (q r : Fin N × Fin 2) :
      Integrable (fun ω ↦ w a q * ((X q ω : ℂ) * (X r ω : ℂ)) * w b r) P := by
    have hqr := ProbabilityTheory.integrable_prod_of_hasLaw_multivariateGaussian_zero hLaw
      (Finset.univ : Finset (Fin 2)) ![q, r]
    have hqrC : Integrable (fun ω ↦ (X q ω : ℂ) * (X r ω : ℂ)) P := by
      refine hqr.ofReal.congr (ae_of_all _ fun ω ↦ ?_)
      simp [Fin.prod_univ_two]
    exact (hqrC.const_mul (w a q)).mul_const (w b r)
  calc ∑ q : Fin N × Fin 2, ∑ r : Fin N × Fin 2, w a q * (S q r : ℂ) * w b r
      = ∑ q : Fin N × Fin 2, ∑ r : Fin N × Fin 2,
          ∫ ω, w a q * ((X q ω : ℂ) * (X r ω : ℂ)) * w b r ∂P := by
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hcov_pair, ← integral_const_mul, ← integral_mul_const]
    _ = ∫ ω, (∑ q, ∑ r, w a q * ((X q ω : ℂ) * (X r ω : ℂ)) * w b r) ∂P := by
        rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun r _ ↦ hint_pair q r]
        exact Finset.sum_congr rfl fun q _ ↦ (integral_finsetSum _ fun r _ ↦ hint_pair q r).symm
    _ = ∫ ω, Y a ω * Y b ω ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [← hw_eval a ω, ← hw_eval b ω, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [fR]; ring

/-- Odd-order products of centred, jointly Gaussian complex random variables have zero
expectation. -/
theorem wick_isserlis_complex_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Fin N → Ω → ℂ} (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hgauss : ProbabilityTheory.IsGaussian
      (P.map fun ω ↦ toLp 2 fun p : Fin N × Fin 2 ↦
        if p.2 = 0 then (Y p.1 ω).re else (Y p.1 ω).im))
    (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0) (hodd : Odd N) :
    ∫ ω, (∏ i : Fin N, Y i ω) ∂P = 0 := by
  have hcard : ¬ Even #(Finset.univ : Finset (Fin N)) := by
    simpa [Nat.not_even_iff_odd] using hodd
  rw [wick_isserlis_complex hmeas hgauss hzero,
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Finpartition.not_isPairing_of_not_even hcard,
    Finset.sum_empty]

/-- Complex Wick–Isserlis theorem stated directly under `IsGaussian` of the complex vector law in
`EuclideanSpace ℂ (Fin N)`. -/
theorem wick_isserlis_complex_of_isGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {Y : Fin N → Ω → ℂ} (hmeas : ∀ i, AEMeasurable (Y i) P)
    (hgauss : ProbabilityTheory.IsGaussian (P.map fun ω ↦ toLp 2 fun i : Fin N ↦ Y i ω))
    (hzero : ∀ i, ∫ ω, Y i ω ∂P = 0) :
    ∫ ω, (∏ i : Fin N, Y i ω) ∂P =
      ∑ p ∈ Finset.univ.filter
          (fun p : Finpartition (Finset.univ : Finset (Fin N)) ↦ p.IsPairing),
        ∏ B ∈ p.parts,
          ProbabilityTheory.pairBlockWeight (fun a b ↦ ∫ ω, Y a ω * Y b ω ∂P) B :=
  wick_isserlis_complex hmeas ((isGaussian_map_complex_iff_re_im hmeas).mp hgauss) hzero

/-! ### 2. Vector Hermitian Gaussian Mode Space and Coordinate Wick Calculus -/

/-- Canonical sample space carrying `d` independent copies of the Hermitian Gaussian mode space
on `Fin d → ℤ`. -/
abbrev GaussianModeSpace (d : ℕ) : Type := Fin d → (Fin d → ℤ) → Fin 2 → ℝ

/-- Product probability measure on `GaussianModeSpace d` assigning independent Hermitian Gaussian
mode laws across the `d` vector components. -/
noncomputable def vecHermitianGaussianMeasure (d : ℕ) : Measure (GaussianModeSpace d) :=
  Measure.pi fun _ : Fin d ↦ ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)

theorem vecHermitianGaussianMeasure_def (d : ℕ) :
    vecHermitianGaussianMeasure d =
      Measure.pi fun _ : Fin d ↦ ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ) := by
  rfl

instance instIsProbabilityMeasureVecHermitianGaussianMeasure (d : ℕ) :
    IsProbabilityMeasure (vecHermitianGaussianMeasure d) := by
  rw [vecHermitianGaussianMeasure_def]; infer_instance

/-- Predicate characterizing a `d`-component Hermitian complex Gaussian mode family
`G : (Fin d → ℤ) → Ω → EuclideanSpace ℂ (Fin d)` under `P`: `P` is a probability measure, all
components are measurable, `overline(G_n(ω)_i) = G_{-n}(ω)_i`,
`𝔼[G_a(ω)_i G_b(ω)_j] = δ_{i,j} δ_{a+b,0}`, and every finite collection of mode coordinates is
`P`-a.e. a complex linear image of a standard real Gaussian vector `stdRealGaussianPi r`. -/
class IsVecHermitianGaussianModes {d : outParam ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : outParam ((Fin d → ℤ) → Ω → EuclideanSpace ℂ (Fin d))) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Every mode coordinate `ω ↦ G n ω i` is measurable. -/
  measurable_coord : ∀ (n : Fin d → ℤ) (i : Fin d), Measurable (fun ω ↦ G n ω i)
  /-- Pointwise Hermitian conjugate symmetry `overline(G_n(ω)_i) = G_{-n}(ω)_i`. -/
  conj_eq_neg : ∀ (n : Fin d → ℤ) (ω : Ω) (i : Fin d), starRingEnd ℂ (G n ω i) = G (-n) ω i
  /-- Bilinear covariance `𝔼[G_a(ω)_i G_b(ω)_j] = δ_{i,j} δ_{a+b,0}`. -/
  cov_eq : ∀ (a b : Fin d → ℤ) (i j : Fin d),
    ∫ ω, G a ω i * G b ω j ∂P = if i = j ∧ a + b = 0 then 1 else 0
  /-- Every finite tuple of mode coordinates is `P`-a.e. a complex linear functional of a
  standard real Gaussian vector `stdRealGaussianPi r`. -/
  exists_linForm_stdRealGaussianPi :
    ∀ {m : ℕ} (freq : Fin m → (Fin d → ℤ)) (comp : Fin m → Fin d),
      ∃ (r : ℕ) (g : Ω → Fin r → ℝ) (c : Fin m → Fin r → ℂ),
        ProbabilityTheory.HasLaw g (ProbabilityTheory.stdRealGaussianPi r) P ∧
          ∀ j : Fin m, (fun ω ↦ G (freq j) ω (comp j)) =ᵐ[P]
            fun ω ↦ ProbabilityTheory.linForm c j (g ω)

instance instIsProbabilityMeasureOfIsVecHermitianGaussianModes {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {G : (Fin d → ℤ) → Ω → EuclideanSpace ℂ (Fin d)} (P : Measure Ω)
    [h : IsVecHermitianGaussianModes G P] : IsProbabilityMeasure P :=
  h.isProbabilityMeasure

/-- Unfolding characterization of `IsVecHermitianGaussianModes`. -/
theorem isVecHermitianGaussianModes_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : (Fin d → ℤ) → Ω → EuclideanSpace ℂ (Fin d)) (P : Measure Ω) :
    IsVecHermitianGaussianModes G P ↔
      IsProbabilityMeasure P ∧
      (∀ (n : Fin d → ℤ) (i : Fin d), Measurable (fun ω ↦ G n ω i)) ∧
      (∀ (n : Fin d → ℤ) (ω : Ω) (i : Fin d), starRingEnd ℂ (G n ω i) = G (-n) ω i) ∧
      (∀ (a b : Fin d → ℤ) (i j : Fin d),
        ∫ ω, G a ω i * G b ω j ∂P = if i = j ∧ a + b = 0 then 1 else 0) ∧
      (∀ {m : ℕ} (freq : Fin m → (Fin d → ℤ)) (comp : Fin m → Fin d),
        ∃ (r : ℕ) (g : Ω → Fin r → ℝ) (c : Fin m → Fin r → ℂ),
          ProbabilityTheory.HasLaw g (ProbabilityTheory.stdRealGaussianPi r) P ∧
            ∀ j : Fin m, (fun ω ↦ G (freq j) ω (comp j)) =ᵐ[P]
              fun ω ↦ ProbabilityTheory.linForm c j (g ω)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

section VecModeAPI

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {G : (Fin d → ℤ) → Ω → EuclideanSpace ℂ (Fin d)}

/-- Each vector mode `G n : Ω → EuclideanSpace ℂ (Fin d)` is measurable. -/
theorem IsVecHermitianGaussianModes.measurable (P : Measure Ω) [IsVecHermitianGaussianModes G P]
    (n : Fin d → ℤ) : Measurable (G n) := by
  have hpi : Measurable (fun ω (i : Fin d) ↦ G n ω i) :=
    measurable_pi_iff.mpr (IsVecHermitianGaussianModes.measurable_coord (G := G) (P := P) n)
  exact (PiLp.continuous_toLp 2 _).measurable.comp hpi

/-- Pointwise Hermitian symmetry `starRingEnd ℂ (G n ω i) = G (-n) ω i`. -/
theorem IsVecHermitianGaussianModes.conj_apply (P : Measure Ω) [IsVecHermitianGaussianModes G P]
    (n : Fin d → ℤ) (ω : Ω) (i : Fin d) :
    starRingEnd ℂ (G n ω i) = G (-n) ω i :=
  IsVecHermitianGaussianModes.conj_eq_neg (P := P) n ω i

variable {P : Measure Ω} [IsVecHermitianGaussianModes G P]

/-- Bilinear covariance of mode coordinates. -/
@[simp] theorem IsVecHermitianGaussianModes.integral_mul_eq
    (a b : Fin d → ℤ) (i j : Fin d) :
    ∫ ω, G a ω i * G b ω j ∂P = if i = j ∧ a + b = 0 then 1 else 0 :=
  IsVecHermitianGaussianModes.cov_eq a b i j

/-- Sesquilinear covariance of mode coordinates. -/
@[simp] theorem IsVecHermitianGaussianModes.integral_mul_conj_eq
    (a b : Fin d → ℤ) (i j : Fin d) :
    ∫ ω, G a ω i * starRingEnd ℂ (G b ω j) ∂P = if i = j ∧ a = b then 1 else 0 := by
  rw [show (fun ω ↦ G a ω i * starRingEnd ℂ (G b ω j)) = fun ω ↦ G a ω i * G (-b) ω j by
    ext ω; rw [IsVecHermitianGaussianModes.conj_apply P],
    IsVecHermitianGaussianModes.integral_mul_eq]
  simp only [add_neg_eq_zero]

/-- Every finite product of mode coordinates is integrable under `P`. -/
theorem IsVecHermitianGaussianModes.integrable_prod {α : Type*} (s : Finset α)
    (freq : α → (Fin d → ℤ)) (comp : α → Fin d) :
    Integrable (fun ω ↦ ∏ u ∈ s, G (freq u) ω (comp u)) P := by
  classical
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  obtain ⟨r, g, c, hg, hc⟩ := IsVecHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (G := G) (fun j : Fin #s ↦ freq (e j).1) (fun j : Fin #s ↦ comp (e j).1)
  have hcomp : Integrable (fun ω ↦ ∏ j : Fin #s, ProbabilityTheory.linForm c j (g ω)) P := by
    simpa [Function.comp_def] using
      hg.integrable_comp (ProbabilityTheory.integrable_prod_linForm_stdRealGaussianPi c)
  refine hcomp.congr ?_
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  rw [← Finset.prod_attach s (fun u ↦ G (freq u) ω (comp u))]
  exact Fintype.prod_equiv e _ _ fun j ↦ (hω j).symm

/-- Every single mode coordinate `ω ↦ G n ω i` is integrable under `P`. -/
theorem IsVecHermitianGaussianModes.integrable_coord (n : Fin d → ℤ) (i : Fin d) :
    Integrable (fun ω ↦ G n ω i) P := by
  simpa using IsVecHermitianGaussianModes.integrable_prod (G := G) (P := P)
    ({()} : Finset Unit) (fun _ ↦ n) (fun _ ↦ i)

/-- Every mode coordinate has expectation zero. -/
@[simp] theorem IsVecHermitianGaussianModes.integral_eq_zero (n : Fin d → ℤ) (i : Fin d) :
    ∫ ω, G n ω i ∂P = 0 := by
  obtain ⟨r, g, c, hg, hc⟩ := IsVecHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (G := G) (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ i)
  have hcont : Continuous (fun x : Fin r → ℝ ↦ ProbabilityTheory.linForm c 0 x) := by
    simp only [ProbabilityTheory.linForm_def]; fun_prop
  rw [integral_congr_ae (hc 0)]
  change ∫ ω, ((fun x ↦ ProbabilityTheory.linForm c 0 x) ∘ g) ω ∂P = 0
  rw [hg.integral_comp hcont.aestronglyMeasurable]
  simpa using ProbabilityTheory.integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0) c

/-- **Wick's Theorem for Vector Hermitian Gaussian Modes**: the expectation of any finite product
`∏ u ∈ s, G (freq u) ω (comp u)` equals the sum over all pairings of `s` of the product of
Kronecker pair weights `if comp u = comp v ∧ freq u + freq v = 0 then 1 else 0`. -/
theorem IsVecHermitianGaussianModes.integral_prod_eq_sum_isPairing {α : Type*} [DecidableEq α]
    (s : Finset α) (freq : α → (Fin d → ℤ)) (comp : α → Fin d) :
    ∫ ω, (∏ u ∈ s, G (freq u) ω (comp u)) ∂P =
      ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition s ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, ProbabilityTheory.pairBlockWeight
          (fun u v ↦ if comp u = comp v ∧ freq u + freq v = 0 then (1 : ℂ) else 0) B := by
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  obtain ⟨r, g, c, hg, hc⟩ := IsVecHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (G := G) (fun j : Fin #s ↦ freq (e j).1) (fun j : Fin #s ↦ comp (e j).1)
  have hae : (fun ω ↦ ∏ u ∈ s, G (freq u) ω (comp u)) =ᵐ[P]
      fun ω ↦ ∏ j ∈ (Finset.univ : Finset (Fin #s)),
        ∑ a : Fin r, c j a * (g ω a : ℂ) := by
    filter_upwards [ae_all_iff.mpr hc] with ω hω
    rw [← Finset.prod_attach s (fun u ↦ G (freq u) ω (comp u))]
    exact Fintype.prod_equiv e.symm _ _ fun u ↦ by
      simpa [ProbabilityTheory.linForm_apply] using hω (e.symm u)
  have hcont : Continuous (fun x : Fin r → ℝ ↦
      ∏ j ∈ (Finset.univ : Finset (Fin #s)), ∑ a : Fin r, c j a * (x a : ℂ)) := by fun_prop
  rw [integral_congr_ae hae]
  change ∫ ω, ((fun x : Fin r → ℝ ↦
      ∏ j ∈ (Finset.univ : Finset (Fin #s)), ∑ a : Fin r, c j a * (x a : ℂ)) ∘ g) ω ∂P = _
  rw [hg.integral_comp hcont.aestronglyMeasurable,
    ProbabilityTheory.integral_prod_finset_linForm_stdRealGaussianPi]
  have hcov (i j : Fin #s) : ProbabilityTheory.pairCov c i j =
      if comp (e i).1 = comp (e j).1 ∧ freq (e i).1 + freq (e j).1 = 0 then (1 : ℂ) else 0 := by
    have hcont2 : Continuous (fun x : Fin r → ℝ ↦
        ProbabilityTheory.linForm c i x * ProbabilityTheory.linForm c j x) := by
      simp only [ProbabilityTheory.linForm_def]; fun_prop
    have hae2 : (fun ω ↦ G (freq (e i).1) ω (comp (e i).1) * G (freq (e j).1) ω (comp (e j).1))
        =ᵐ[P] ((fun x ↦ ProbabilityTheory.linForm c i x *
          ProbabilityTheory.linForm c j x) ∘ g) := by
      filter_upwards [hc i, hc j] with ω hi hj; dsimp only [Function.comp_apply]; rw [hi, hj]
    have hpai := integral_congr_ae hae2
    rw [IsVecHermitianGaussianModes.integral_mul_eq (G := G) (P := P),
      hg.integral_comp hcont2.aestronglyMeasurable,
      ProbabilityTheory.integral_mul_linForm_stdRealGaussianPi] at hpai
    exact hpai.symm
  let univEquiv : (Finset.univ : Finset (Fin #s)) ≃ Fin #s :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  exact ProbabilityTheory.sum_isPairing_pairBlockWeight_equiv (univEquiv.trans e)
    (ProbabilityTheory.pairCov_comm c)
    (fun u v ↦ by simp only [eq_comm (a := comp u), add_comm (freq u) (freq v)])
    fun u v _ ↦ hcov u.1 v.1

/-- Odd-order products of vector Hermitian Gaussian mode coordinates have zero expectation. -/
theorem IsVecHermitianGaussianModes.integral_prod_of_odd {α : Type*} {s : Finset α}
    (hs : Odd #s) (freq : α → (Fin d → ℤ)) (comp : α → Fin d) :
    ∫ ω, (∏ u ∈ s, G (freq u) ω (comp u)) ∂P = 0 := by
  classical
  rw [IsVecHermitianGaussianModes.integral_prod_eq_sum_isPairing s freq comp,
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦
      Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hs),
    Finset.sum_empty]

private lemma sum_isPairing_union_eq_mul {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (s t : Finset α), #s = m → Disjoint s t →
      ∀ (K : α → α → ℂ), (∀ u v, K u v = K v u) → (∀ u ∈ s, ∀ v ∈ t, K u v = 0) →
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition (s ∪ t) ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, ProbabilityTheory.pairBlockWeight K B) =
        (∑ Q₁ ∈ Finset.univ.filter (fun Q₁ : Finpartition s ↦ Q₁.IsPairing),
          ∏ B ∈ Q₁.parts, ProbabilityTheory.pairBlockWeight K B) *
        (∑ Q₂ ∈ Finset.univ.filter (fun Q₂ : Finpartition t ↦ Q₂.IsPairing),
          ∏ B ∈ Q₂.parts, ProbabilityTheory.pairBlockWeight K B)
  | 0, s, t, hs, _, K, _, _ => by
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
    rw [Finset.empty_union]
    have hemp : (Finset.univ.filter fun Q : Finpartition (∅ : Finset α) ↦ Q.IsPairing) =
        {Finpartition.empty (Finset α)} := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      obtain rfl : Q = Finpartition.empty (Finset α) := by
        ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      simp [Finpartition.isPairing_iff]
    simp [hemp]
  | 1, s, t, hs, hdisj, K, hsym, hzero => by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    have hxt : x ∉ t := Finset.disjoint_singleton_left.mp hdisj
    have hx_mem : x ∈ ({x} : Finset α) ∪ t := Finset.mem_union_left t (Finset.mem_singleton_self x)
    rw [Finpartition.sum_filter_isPairing_eq_sum_erase hx_mem (ProbabilityTheory.pairBlockWeight K),
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦
        Finpartition.not_isPairing_of_not_even (by simp),
      Finset.sum_empty, zero_mul]
    have herase : (({x} : Finset α) ∪ t).erase x = t := by
      ext y; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hy ↦ ⟨fun hEq ↦ hxt (hEq ▸ hy), Or.inr hy⟩⟩
    rw [herase]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hxy : x ≠ y := fun hEq ↦ hxt (hEq ▸ hy)
    rw [ProbabilityTheory.pairBlockWeight_pair hxy (hsym x y),
      hzero x (Finset.mem_singleton_self x) y hy, zero_mul]
  | m + 2, s, t, hs, hdisj, K, hsym, hzero => by
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let x : α := hne.choose
    have hx : x ∈ s := hne.choose_spec
    have hxt : x ∉ t := Finset.disjoint_left.mp hdisj hx
    have hx_ut : x ∈ s ∪ t := Finset.mem_union_left t hx
    rw [Finpartition.sum_filter_isPairing_eq_sum_erase hx_ut (ProbabilityTheory.pairBlockWeight K),
      Finpartition.sum_filter_isPairing_eq_sum_erase hx (ProbabilityTheory.pairBlockWeight K),
      Finset.sum_mul]
    have herase_x : (s ∪ t).erase x = s.erase x ∪ t := by
      ext y; simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨fun ⟨hne, h⟩ ↦ h.imp_left fun ys ↦ ⟨hne, ys⟩,
        fun h ↦ h.elim (fun ⟨hne, ys⟩ ↦ ⟨hne, Or.inl ys⟩)
          (fun yt ↦ ⟨fun hEq ↦ hxt (hEq ▸ yt), Or.inr yt⟩)⟩
    rw [herase_x, Finset.sum_union (hdisj.mono_left (Finset.erase_subset x s))]
    have hsum_t : (∑ y ∈ t, ProbabilityTheory.pairBlockWeight K {x, y} *
        ∑ Q ∈ Finset.univ.filter
            (fun Q : Finpartition ((s.erase x ∪ t).erase y) ↦ Q.IsPairing),
          ∏ B ∈ Q.parts, ProbabilityTheory.pairBlockWeight K B) = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hxy : x ≠ y := fun hEq ↦ hxt (hEq ▸ hy)
      rw [ProbabilityTheory.pairBlockWeight_pair hxy (hsym x y), hzero x hx y hy, zero_mul]
    rw [hsum_t, add_zero]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyt : y ∉ t := Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hy)
    have herase_y : (s.erase x ∪ t).erase y = (s.erase x).erase y ∪ t := by
      ext z; simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨fun ⟨hzy, h⟩ ↦ h.imp_left fun hzx ↦ ⟨hzy, hzx⟩,
        fun h ↦ h.elim (fun ⟨hzy, hzx⟩ ↦ ⟨hzy, Or.inl hzx⟩)
          (fun zt ↦ ⟨fun hEq ↦ hyt (hEq ▸ zt), Or.inr zt⟩)⟩
    rw [herase_y, sum_isPairing_union_eq_mul m ((s.erase x).erase y) t
      (by rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hs]; omega)
      (hdisj.mono_left ((Finset.erase_subset y _).trans (Finset.erase_subset x s))) K hsym
      (fun u hu v hv ↦ hzero u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)) v hv),
      mul_assoc]

/-- Disjoint-frequency product factorization: if no frequency in `s` cancels any frequency in `t`
(`freq₁ u + freq₂ v ≠ 0`), then the expectation of the product of the two coordinate monomials
factors as the product of their expectations. -/
theorem IsVecHermitianGaussianModes.integral_mul_prod_eq_of_add_ne_zero {α β : Type*}
    (s : Finset α) (t : Finset β) (freq₁ : α → (Fin d → ℤ)) (comp₁ : α → Fin d)
    (freq₂ : β → (Fin d → ℤ)) (comp₂ : β → Fin d)
    (hne : ∀ u ∈ s, ∀ v ∈ t, freq₁ u + freq₂ v ≠ 0) :
    ∫ ω, (∏ u ∈ s, G (freq₁ u) ω (comp₁ u)) * (∏ v ∈ t, G (freq₂ v) ω (comp₂ v)) ∂P =
      (∫ ω, (∏ u ∈ s, G (freq₁ u) ω (comp₁ u)) ∂P) *
        (∫ ω, (∏ v ∈ t, G (freq₂ v) ω (comp₂ v)) ∂P) := by
  classical
  let s' : Finset (α ⊕ β) := s.map ⟨Sum.inl, Sum.inl_injective⟩
  let t' : Finset (α ⊕ β) := t.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint s' t' := by
    rw [Finset.disjoint_left]; intro x hx ht
    simp only [s', t', Finset.mem_map, Function.Embedding.coeFn_mk] at hx ht
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, hEq⟩ := ht; cases hEq
  let freq : α ⊕ β → (Fin d → ℤ) := Sum.elim freq₁ freq₂
  let comp : α ⊕ β → Fin d := Sum.elim comp₁ comp₂
  have hlhs : (fun ω ↦ (∏ u ∈ s, G (freq₁ u) ω (comp₁ u)) *
      (∏ v ∈ t, G (freq₂ v) ω (comp₂ v))) =
      fun ω ↦ ∏ w ∈ s' ∪ t', G (freq w) ω (comp w) := by
    ext ω; rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
  have hs' : (fun ω ↦ ∏ u ∈ s, G (freq₁ u) ω (comp₁ u)) =
      fun ω ↦ ∏ w ∈ s', G (freq w) ω (comp w) := by ext ω; rw [Finset.prod_map]; rfl
  have ht' : (fun ω ↦ ∏ v ∈ t, G (freq₂ v) ω (comp₂ v)) =
      fun ω ↦ ∏ w ∈ t', G (freq w) ω (comp w) := by ext ω; rw [Finset.prod_map]; rfl
  rw [hlhs, hs', ht', IsVecHermitianGaussianModes.integral_prod_eq_sum_isPairing,
    IsVecHermitianGaussianModes.integral_prod_eq_sum_isPairing,
    IsVecHermitianGaussianModes.integral_prod_eq_sum_isPairing]
  refine sum_isPairing_union_eq_mul #s' s' t' rfl hdisj _
    (fun u v ↦ by simp only [eq_comm (a := comp u), add_comm (freq u) (freq v)]) ?_
  intro u hu v hv
  simp only [s', t', Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
  obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv
  simp [freq, hne a ha b hb]

/-- Any finite real-linear combination of the real and imaginary parts of mode coordinates valued
in a real normed Borel space `E` pushes `P` forward to a Gaussian measure `IsGaussian`. -/
theorem IsVecHermitianGaussianModes.isGaussian_map_sum_re_im {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset α) (freq : α → (Fin d → ℤ)) (comp : α → Fin d) (v w : α → E) :
    ProbabilityTheory.IsGaussian
      (P.map fun ω ↦ ∑ u ∈ s,
        ((G (freq u) ω (comp u)).re • v u + (G (freq u) ω (comp u)).im • w u)) := by
  classical
  let e : Fin #s ≃ s := (Finset.equivFin s).symm
  obtain ⟨r, g, c, hg, hc⟩ := IsVecHermitianGaussianModes.exists_linForm_stdRealGaussianPi
    (P := P) (G := G) (fun j : Fin #s ↦ freq (e j).1) (fun j : Fin #s ↦ comp (e j).1)
  let T : EuclideanSpace ℝ (Fin r) →L[ℝ] E :=
    ∑ j : Fin #s, ∑ a : Fin r,
      ((c j a).re • (EuclideanSpace.proj a).smulRight (v (e j).1) +
       (c j a).im • (EuclideanSpace.proj a).smulRight (w (e j).1))
  have hae : (fun ω ↦ ∑ u ∈ s,
        ((G (freq u) ω (comp u)).re • v u + (G (freq u) ω (comp u)).im • w u)) =ᵐ[P]
      fun ω ↦ T (toLp 2 (g ω)) := by
    filter_upwards [ae_all_iff.mpr hc] with ω hω
    rw [← Finset.sum_attach s, ← Finset.univ_eq_attach,
      ← Fintype.sum_equiv e
        (fun j : Fin #s ↦
          ((G (freq (e j).1) ω (comp (e j).1)).re • v (e j).1 +
           (G (freq (e j).1) ω (comp (e j).1)).im • w (e j).1))
        _ (fun _ ↦ rfl)]
    simp only [T, sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.proj, PiLp.proj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω j, ProbabilityTheory.linForm_apply]
    have hre : (∑ a : Fin r, c j a * (g ω a : ℂ)).re = ∑ a : Fin r, (c j a).re * g ω a := by
      simp [Complex.re_sum]
    have him : (∑ a : Fin r, c j a * (g ω a : ℂ)).im = ∑ a : Fin r, (c j a).im * g ω a := by
      simp [Complex.im_sum]
    rw [hre, him, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_smul]
  rw [Measure.map_congr hae]
  have hg_lp : P.map (fun ω ↦ toLp 2 (g ω)) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)) := by
    change P.map ((toLp 2) ∘ g) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable hg.aemeasurable, hg.map_eq,
      ProbabilityTheory.stdRealGaussianPi_def, ProbabilityTheory.map_pi_eq_stdGaussian]
  have hg_lp_aem : AEMeasurable (fun ω ↦ toLp 2 (g ω)) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hg.aemeasurable
  change ProbabilityTheory.IsGaussian (P.map (T ∘ fun ω ↦ toLp 2 (g ω)))
  rw [← AEMeasurable.map_map_of_aemeasurable T.continuous.measurable.aemeasurable hg_lp_aem, hg_lp]
  infer_instance

end VecModeAPI

private lemma hasLaw_flat_pi_stdRealGaussianPi (d r : ℕ) :
    ProbabilityTheory.HasLaw
      (fun (x : Fin d → Fin r → ℝ) (p : Fin (d * r)) ↦
        x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (ProbabilityTheory.stdRealGaussianPi (d * r))
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.stdRealGaussianPi r) := by
  let flat : (Fin d → Fin r → ℝ) → (Fin (d * r) → ℝ) :=
    fun x p ↦ x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hflat_meas : Measurable flat := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply (finProdFinEquiv.symm p).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm p).1)
  refine ⟨hflat_meas.aemeasurable, ?_⟩
  simp_rw [ProbabilityTheory.stdRealGaussianPi_def]
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hflat_meas (MeasurableSet.univ_pi ht)]
  have hpre : flat ⁻¹' Set.univ.pi t = Set.univ.pi (fun i : Fin d ↦
      Set.univ.pi (fun b : Fin r ↦ t (finProdFinEquiv (i, b)))) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
    refine ⟨fun hh i b ↦ by simpa using hh (finProdFinEquiv (i, b)), fun hh p ↦ ?_⟩
    have hp := hh (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hp
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type (fun p : Fin d × Fin r ↦
    ProbabilityTheory.gaussianReal 0 1 (t (finProdFinEquiv p)))]
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ ↦ rfl

/-- **Existence of `d`-Component Vector Hermitian Gaussian Modes**: on `(GaussianModeSpace d,
vecHermitianGaussianMeasure d)`, there exists a family `G : (Fin d → ℤ) → GaussianModeSpace d →
EuclideanSpace ℂ (Fin d)` satisfying `IsVecHermitianGaussianModes`. -/
theorem exists_isVecHermitianGaussianModes (d : ℕ) :
    ∃ G : (Fin d → ℤ) → GaussianModeSpace d → EuclideanSpace ℂ (Fin d),
      IsVecHermitianGaussianModes G (vecHermitianGaussianMeasure d) := by
  obtain ⟨η, hη_meas, hη⟩ := ProbabilityTheory.exists_isHermitianGaussianModes (Fin d → ℤ)
  let G : (Fin d → ℤ) → GaussianModeSpace d → EuclideanSpace ℂ (Fin d) :=
    fun n ω ↦ toLp 2 fun i : Fin d ↦ η n (ω i)
  have hmeas_coord (n : Fin d → ℤ) (i : Fin d) : Measurable (fun ω ↦ G n ω i) :=
    (hη_meas n).comp (measurable_pi_apply i)
  have hconj (n : Fin d → ℤ) (ω : GaussianModeSpace d) (i : Fin d) :
      starRingEnd ℂ (G n ω i) = G (-n) ω i :=
    ProbabilityTheory.IsHermitianGaussianModes.conj_apply
      (ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)) n (ω i)
  have hlin : ∀ {m : ℕ} (freq : Fin m → (Fin d → ℤ)) (comp : Fin m → Fin d),
      ∃ (r : ℕ) (g : GaussianModeSpace d → Fin r → ℝ) (c : Fin m → Fin r → ℂ),
        ProbabilityTheory.HasLaw g (ProbabilityTheory.stdRealGaussianPi r)
          (vecHermitianGaussianMeasure d) ∧
        ∀ j : Fin m, (fun ω ↦ G (freq j) ω (comp j)) =ᵐ[vecHermitianGaussianMeasure d]
          fun ω ↦ ProbabilityTheory.linForm c j (g ω) := by
    intro m freq comp
    obtain ⟨r₀, g₀, c₀, hg₀, hc₀⟩ :=
      ProbabilityTheory.IsHermitianGaussianModes.exists_linForm_stdRealGaussianPi
        (η := η) (P := ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)) freq
    let gPi : GaussianModeSpace d → Fin d → Fin r₀ → ℝ := fun ω i ↦ g₀ (ω i)
    have hgPi_aem : AEMeasurable gPi (vecHermitianGaussianMeasure d) := by
      rw [aemeasurable_pi_iff]
      intro i
      rw [vecHermitianGaussianMeasure_def]
      exact hg₀.aemeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.measurePreserving_eval _ i).quasiMeasurePreserving
    have hgPi_map : (vecHermitianGaussianMeasure d).map gPi =
        Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.stdRealGaussianPi r₀) := by
      rw [vecHermitianGaussianMeasure_def]
      have hmap_i : (fun _ : Fin d ↦ ProbabilityTheory.stdRealGaussianPi r₀) =
          fun _ : Fin d ↦ (ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)).map g₀ :=
        funext fun _ ↦ hg₀.map_eq.symm
      rw [hmap_i]
      exact Measure.pi_map_pi fun _ ↦ hg₀.aemeasurable
    let flat : (Fin d → Fin r₀ → ℝ) → (Fin (d * r₀) → ℝ) :=
      fun x p ↦ x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    have hflat_law := hasLaw_flat_pi_stdRealGaussianPi d r₀
    let g : GaussianModeSpace d → Fin (d * r₀) → ℝ := flat ∘ gPi
    have hflat_meas : Measurable flat := measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply (finProdFinEquiv.symm p).2).comp
        (measurable_pi_apply (finProdFinEquiv.symm p).1)
    have hg_law : ProbabilityTheory.HasLaw g (ProbabilityTheory.stdRealGaussianPi (d * r₀))
        (vecHermitianGaussianMeasure d) :=
      ⟨hflat_meas.comp_aemeasurable hgPi_aem, by
        rw [← AEMeasurable.map_map_of_aemeasurable hflat_meas.aemeasurable hgPi_aem, hgPi_map]
        exact hflat_law.map_eq⟩
    let c : Fin m → Fin (d * r₀) → ℂ := fun j p ↦
      if (finProdFinEquiv.symm p).1 = comp j then c₀ j (finProdFinEquiv.symm p).2 else 0
    refine ⟨d * r₀, g, c, hg_law, fun j ↦ ?_⟩
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin d ↦ ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)) (comp j)
    have hae_j : (fun ω : GaussianModeSpace d ↦ η (freq j) (ω (comp j)))
        =ᵐ[vecHermitianGaussianMeasure d]
        fun ω ↦ ProbabilityTheory.linForm c₀ j (g₀ (ω (comp j))) := by
      rw [vecHermitianGaussianMeasure_def]
      exact hmp.quasiMeasurePreserving.ae_eq_comp (hc₀ j)
    filter_upwards [hae_j] with ω hω
    dsimp only [G]
    rw [hω, ProbabilityTheory.linForm_apply, ProbabilityTheory.linForm_apply]
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun q : Fin d × Fin r₀ ↦
        (if q.1 = comp j then c₀ j q.2 else 0) * (g₀ (ω q.1) q.2 : ℂ))
      (fun p ↦ c j p * (g ω p : ℂ)) (fun q ↦ by
        dsimp only [c, g, flat, gPi, Function.comp_apply]
        rw [finProdFinEquiv.symm_apply_apply]),
      Fintype.sum_prod_type, Finset.sum_eq_single (comp j)]
    · simp
    · intro i _ hne; simp [hne]
    · intro hi; exact (hi (Finset.mem_univ (comp j))).elim
  have hcov (a b : Fin d → ℤ) (i j : Fin d) :
      ∫ ω, G a ω i * G b ω j ∂(vecHermitianGaussianMeasure d) =
        if i = j ∧ a + b = 0 then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      have hmp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin d ↦ ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)) i
      have hcont : Measurable (fun x : (Fin d → ℤ) → Fin 2 → ℝ ↦ η a x * η b x) :=
        (hη_meas a).mul (hη_meas b)
      rw [vecHermitianGaussianMeasure_def,
        show (fun ω : GaussianModeSpace d ↦ G a ω i * G b ω i) =
          (fun x ↦ η a x * η b x) ∘ Function.eval i from rfl,
        hmp.hasLaw.integral_comp hcont.aestronglyMeasurable,
        ProbabilityTheory.IsHermitianGaussianModes.integral_mul_eq (η := η)]
      simp
    · simp only [hij, false_and, ↓reduceIte]
      have hind := ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin d ↦ ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ))
        (X := fun (k : Fin d) x ↦ if k = i then η a x else η b x)
        (fun k ↦ by split_ifs <;> exact (hη_meas _).aemeasurable)
      have hij_ind : ProbabilityTheory.IndepFun
          (fun ω : GaussianModeSpace d ↦ G a ω i)
          (fun ω : GaussianModeSpace d ↦ G b ω j)
          (vecHermitianGaussianMeasure d) := by
        rw [vecHermitianGaussianMeasure_def]
        simpa [G, Ne.symm hij] using hind.indepFun hij
      rw [hij_ind.integral_fun_mul_eq_mul_integral
        ((hmeas_coord a i).aestronglyMeasurable) ((hmeas_coord b j).aestronglyMeasurable)]
      have hmp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin d ↦ ProbabilityTheory.hermitianGaussianSpaceMeasure (Fin d → ℤ)) i
      have hzero_i : ∫ ω, G a ω i ∂(vecHermitianGaussianMeasure d) = 0 := by
        rw [vecHermitianGaussianMeasure_def,
          show (fun ω : GaussianModeSpace d ↦ G a ω i) = η a ∘ Function.eval i from rfl,
          hmp.hasLaw.integral_comp (hη_meas a).aestronglyMeasurable,
          ProbabilityTheory.IsHermitianGaussianModes.integral_eq_zero (η := η)]
      rw [hzero_i, zero_mul]
  exact ⟨G, ⟨inferInstance, hmeas_coord, hconj, hcov, hlin⟩⟩

end Papers.arxiv_2610_23591

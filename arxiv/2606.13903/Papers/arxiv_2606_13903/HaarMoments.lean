module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyhaan Sarkar, "Degree-Four
   Vector-Coordinate SoS Cannot Detect the MUB Upper Bound", arXiv:2606.13903,
   https://arxiv.org/abs/2606.13903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2606_13903.PseudoExpectation
public import Papers.arxiv_2606_13903.VectorSystem
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# The Haar Pseudoexpectation and Column Phase-Rotation Invariance

This module constructs the independent Haar-random unitary product measure on `m` orthonormal bases
in `ℂ^d`, defines the real and complex Haar expectations and the degree-four Haar
pseudoexpectation, evaluates second moments of unitary entries and cross-basis overlaps, and
establishes column phase-rotation invariance together with integer-moment orthogonality on `Circle`.

1. **Product Haar measure and orthonormal basis columns**: `unitaryProdMeasure m d` on
   `Fin m → Matrix.unitaryGroup (Fin d) ℂ`, its probability measure instance, the column extraction
   `unitaryCols`, pointwise orthonormality (`unitaryCols_isOrthonormalBasisSystem`), and
   continuity and integrability of polynomial evaluations.
2. **Haar expectation and degree-four pseudoexpectation**: `haarExpectation`, `haarExpectationℂ`,
   their compatibility with `ofRealPoly`, `rePoly`, and `imPoly`, `haarPseudoExpectation`,
   degree-four pseudoexpectation positivity, and vanishing on all same-basis constraint multiples.
3. **Second moments and quartic MUB constraints**: `integral_unitaryGroup_entry_mul_conj`,
   `integral_unitaryGroup_conj_mul_entry`, `haarExpectation_normSqInnerPoly`,
   `haarPseudoExpectation_satisfies_quarticCrossPoly`, and
   `haarPseudoExpectation_satisfies_quarticMUBEqSet`.
4. **Column phase-rotation invariance**: `diagPhaseUnitary`, `phaseRotate`,
   `unitaryCols_phaseRotate`, `integral_phaseRotate_eq`, and `integral_circle_zpow`.

## Main declarations

- `Papers.arxiv_2606_13903.unitaryProdMeasure`,
  `Papers.arxiv_2606_13903.instIsProbabilityMeasure_unitaryProdMeasure`,
  `Papers.arxiv_2606_13903.unitaryCols`,
  `Papers.arxiv_2606_13903.unitaryCols_isOrthonormalBasisSystem`,
  `Papers.arxiv_2606_13903.continuous_eval_unitaryCols`,
  `Papers.arxiv_2606_13903.continuous_eval_unitaryColsℂ`,
  `Papers.arxiv_2606_13903.integrable_eval_unitaryCols`,
  `Papers.arxiv_2606_13903.integrable_eval_unitaryColsℂ`.
- `Papers.arxiv_2606_13903.haarExpectation`,
  `Papers.arxiv_2606_13903.haarExpectationℂ`,
  `Papers.arxiv_2606_13903.haarExpectationℂ_ofRealPoly`,
  `Papers.arxiv_2606_13903.haarExpectationℂ_rePoly`,
  `Papers.arxiv_2606_13903.haarExpectationℂ_imPoly`,
  `Papers.arxiv_2606_13903.haarPseudoExpectation`,
  `Papers.arxiv_2606_13903.peApply_haarPseudoExpectation`,
  `Papers.arxiv_2606_13903.haarPseudoExpectation_isDegreeFourPseudoExpectation`,
  `Papers.arxiv_2606_13903.haarPseudoExpectation_satisfies_sameBasis`.
- `Papers.arxiv_2606_13903.integral_unitaryGroup_entry_mul_conj`,
  `Papers.arxiv_2606_13903.integral_unitaryGroup_conj_mul_entry`,
  `Papers.arxiv_2606_13903.haarExpectation_normSqInnerPoly`,
  `Papers.arxiv_2606_13903.haarPseudoExpectation_satisfies_quarticCrossPoly`,
  `Papers.arxiv_2606_13903.haarPseudoExpectation_satisfies_quarticMUBEqSet`.
- `Papers.arxiv_2606_13903.diagPhaseUnitary`,
  `Papers.arxiv_2606_13903.phaseRotate`,
  `Papers.arxiv_2606_13903.unitaryCols_phaseRotate`,
  `Papers.arxiv_2606_13903.integral_phaseRotate_eq`,
  `Papers.arxiv_2606_13903.integral_circle_zpow`.

## Source correspondence

Formalizes Section 5 ("The Haar pseudoexpectation") and the phase-invariance preliminaries of
Section 6 ("An affine Haar multiplier theorem") of Shreyhaan Sarkar, "Degree-Four
Vector-Coordinate SoS Cannot Detect the MUB Upper Bound" (`arXiv:2606.13903`),
`mub_degree4_sos_lower_bound_arxiv_final.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13903

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Product Haar measure and polynomial evaluation -/

/-- Product Haar probability measure on `m` independent `d × d` unitary matrices. -/
def unitaryProdMeasure (m d : ℕ) : Measure (Fin m → Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.pi (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ))

/-- Definitional unfolding of `unitaryProdMeasure`. -/
theorem unitaryProdMeasure_def (m d : ℕ) :
    unitaryProdMeasure m d =
      Measure.pi (fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) :=
  rfl

/-- `unitaryProdMeasure m d` is a probability measure. -/
instance instIsProbabilityMeasure_unitaryProdMeasure (m d : ℕ) :
    IsProbabilityMeasure (unitaryProdMeasure m d) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Extract the column vectors `v_i^(k) = U_k e_i` from a tuple of `d × d` unitary matrices. -/
def unitaryCols {m d : ℕ} (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    Fin m → Fin d → Fin d → ℂ :=
  fun k i r ↦ (U k : Matrix (Fin d) (Fin d) ℂ) r i

/-- Entrywise evaluation of `unitaryCols`. -/
theorem unitaryCols_apply {m d : ℕ} (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ)
    (k : Fin m) (i r : Fin d) :
    unitaryCols U k i r = (U k : Matrix (Fin d) (Fin d) ℂ) r i :=
  rfl

/-- Columns of unitary matrices form an orthonormal basis system pointwise. -/
theorem unitaryCols_isOrthonormalBasisSystem {m d : ℕ}
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    IsOrthonormalBasisSystem (unitaryCols U) := by
  intro k i j
  have hunit : (U k : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U k : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem (U k).2
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) hunit
  simpa [unitaryCols_apply, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using hentry

private lemma continuous_unitaryEntry {m d : ℕ} (k : Fin m) (i r : Fin d) :
    Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      (U k : Matrix (Fin d) (Fin d) ℂ) r i) :=
  (continuous_subtype_val.comp (continuous_apply k)).matrix_elem r i

private lemma continuous_vecCoords_unitaryCols {m d : ℕ} (idx : CoordIdx m d) :
    Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      vecCoords (unitaryCols U) idx) := by
  rcases idx with ⟨k, i, r, c⟩
  fin_cases c
  · exact (Complex.continuous_re.comp (continuous_unitaryEntry k i r)).congr fun _ ↦ rfl
  · exact (Complex.continuous_im.comp (continuous_unitaryEntry k i r)).congr fun _ ↦ rfl

/-- Evaluation of any real coordinate polynomial on `unitaryCols U` is continuous in `U`. -/
theorem continuous_eval_unitaryCols {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ) :
    Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      MvPolynomial.eval (vecCoords (unitaryCols U)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact continuous_const.congr fun _ ↦ (MvPolynomial.eval_C a).symm
  | add p q hp hq =>
    exact (hp.add hq).congr fun _ ↦ by rw [Pi.add_apply, map_add]
  | mul_X p idx hp =>
    exact (hp.mul (continuous_vecCoords_unitaryCols idx)).congr fun _ ↦ by
      rw [Pi.mul_apply, map_mul, MvPolynomial.eval_X]

/-- Evaluation of any complex coordinate polynomial on `unitaryCols U` is continuous in `U`. -/
theorem continuous_eval_unitaryColsℂ {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact continuous_const.congr fun _ ↦ (MvPolynomial.eval_C a).symm
  | add p q hp hq =>
    exact (hp.add hq).congr fun _ ↦ by rw [Pi.add_apply, map_add]
  | mul_X p idx hp =>
    exact (hp.mul (Complex.continuous_ofReal.comp
        (continuous_vecCoords_unitaryCols idx))).congr fun _ ↦ by
      rw [Pi.mul_apply, map_mul, MvPolynomial.eval_X]
      rfl

/-- Evaluation of any real coordinate polynomial on `unitaryCols U` is integrable against
`unitaryProdMeasure m d`. -/
theorem integrable_eval_unitaryCols {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ) :
    Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      MvPolynomial.eval (vecCoords (unitaryCols U)) p) (unitaryProdMeasure m d) :=
  (continuous_eval_unitaryCols p).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Evaluation of any complex coordinate polynomial on `unitaryCols U` is integrable against
`unitaryProdMeasure m d`. -/
theorem integrable_eval_unitaryColsℂ {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
      MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p) (unitaryProdMeasure m d) :=
  (continuous_eval_unitaryColsℂ p).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ### Haar expectation and degree-four pseudoexpectation -/

/-- Expectation of a real coordinate polynomial over `m` independent Haar-random unitary matrices
of size `d × d`. -/
def haarExpectation {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ) : ℝ :=
  ∫ U, MvPolynomial.eval (vecCoords (unitaryCols U)) p ∂unitaryProdMeasure m d

/-- Definitional unfolding of `haarExpectation`. -/
theorem haarExpectation_def {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ) :
    haarExpectation p =
      ∫ U, MvPolynomial.eval (vecCoords (unitaryCols U)) p ∂unitaryProdMeasure m d :=
  rfl

/-- Expectation of a complex coordinate polynomial over `m` independent Haar-random unitary
matrices of size `d × d`. -/
def haarExpectationℂ {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) : ℂ :=
  ∫ U, MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p ∂unitaryProdMeasure m d

/-- Definitional unfolding of `haarExpectationℂ`. -/
theorem haarExpectationℂ_def {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    haarExpectationℂ p =
      ∫ U, MvPolynomial.eval (Complex.ofReal ∘ vecCoords (unitaryCols U)) p
        ∂unitaryProdMeasure m d :=
  rfl

/-- `haarExpectation` of `0` is `0`. -/
@[simp]
theorem haarExpectation_zero {m d : ℕ} :
    haarExpectation (0 : MvPolynomial (CoordIdx m d) ℝ) = 0 := by
  simp [haarExpectation_def]

/-- `haarExpectation` of `1` is `1`. -/
@[simp]
theorem haarExpectation_one {m d : ℕ} :
    haarExpectation (1 : MvPolynomial (CoordIdx m d) ℝ) = 1 := by
  simp [haarExpectation_def]

/-- `haarExpectation` of a constant polynomial `C c` is `c`. -/
@[simp]
theorem haarExpectation_C {m d : ℕ} (c : ℝ) :
    haarExpectation (MvPolynomial.C c : MvPolynomial (CoordIdx m d) ℝ) = c := by
  simp [haarExpectation_def]

/-- `haarExpectation` is additive. -/
theorem haarExpectation_add {m d : ℕ} (p q : MvPolynomial (CoordIdx m d) ℝ) :
    haarExpectation (p + q) = haarExpectation p + haarExpectation q := by
  simp only [haarExpectation_def, map_add]
  exact integral_add (integrable_eval_unitaryCols p) (integrable_eval_unitaryCols q)

/-- `haarExpectation` commutes with subtraction. -/
theorem haarExpectation_sub {m d : ℕ} (p q : MvPolynomial (CoordIdx m d) ℝ) :
    haarExpectation (p - q) = haarExpectation p - haarExpectation q := by
  simp only [haarExpectation_def, map_sub]
  exact integral_sub (integrable_eval_unitaryCols p) (integrable_eval_unitaryCols q)

/-- `haarExpectation` commutes with negation. -/
theorem haarExpectation_neg {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ) :
    haarExpectation (-p) = -haarExpectation p := by
  simp [haarExpectation_def, integral_neg]

/-- `haarExpectation` is `ℝ`-homogeneous. -/
theorem haarExpectation_smul {m d : ℕ} (c : ℝ) (p : MvPolynomial (CoordIdx m d) ℝ) :
    haarExpectation (c • p) = c * haarExpectation p := by
  simp [haarExpectation_def, MvPolynomial.smul_eq_C_mul, integral_const_mul]

/-- `haarExpectationℂ` of `0` is `0`. -/
@[simp]
theorem haarExpectationℂ_zero {m d : ℕ} :
    haarExpectationℂ (0 : MvPolynomial (CoordIdx m d) ℂ) = 0 := by
  simp [haarExpectationℂ_def]

/-- `haarExpectationℂ` of `1` is `1`. -/
@[simp]
theorem haarExpectationℂ_one {m d : ℕ} :
    haarExpectationℂ (1 : MvPolynomial (CoordIdx m d) ℂ) = 1 := by
  simp [haarExpectationℂ_def]

/-- `haarExpectationℂ` of a constant polynomial `C c` is `c`. -/
@[simp]
theorem haarExpectationℂ_C {m d : ℕ} (c : ℂ) :
    haarExpectationℂ (MvPolynomial.C c : MvPolynomial (CoordIdx m d) ℂ) = c := by
  simp [haarExpectationℂ_def]

/-- `haarExpectationℂ` is additive. -/
theorem haarExpectationℂ_add {m d : ℕ} (p q : MvPolynomial (CoordIdx m d) ℂ) :
    haarExpectationℂ (p + q) = haarExpectationℂ p + haarExpectationℂ q := by
  simp only [haarExpectationℂ_def, map_add]
  exact integral_add (integrable_eval_unitaryColsℂ p) (integrable_eval_unitaryColsℂ q)

/-- `haarExpectationℂ` commutes with subtraction. -/
theorem haarExpectationℂ_sub {m d : ℕ} (p q : MvPolynomial (CoordIdx m d) ℂ) :
    haarExpectationℂ (p - q) = haarExpectationℂ p - haarExpectationℂ q := by
  simp only [haarExpectationℂ_def, map_sub]
  exact integral_sub (integrable_eval_unitaryColsℂ p) (integrable_eval_unitaryColsℂ q)

/-- `haarExpectationℂ` commutes with negation. -/
theorem haarExpectationℂ_neg {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    haarExpectationℂ (-p) = -haarExpectationℂ p := by
  simp [haarExpectationℂ_def, integral_neg]

/-- `haarExpectationℂ` is `ℂ`-homogeneous. -/
theorem haarExpectationℂ_smul {m d : ℕ} (c : ℂ) (p : MvPolynomial (CoordIdx m d) ℂ) :
    haarExpectationℂ (c • p) = c * haarExpectationℂ p := by
  simp [haarExpectationℂ_def, MvPolynomial.smul_eq_C_mul, integral_const_mul]

/-- Real part of the complex Haar expectation equals the Haar expectation of `rePoly`. -/
theorem haarExpectationℂ_rePoly {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    (haarExpectationℂ p).re = haarExpectation (rePoly p) := by
  rw [haarExpectationℂ_def, haarExpectation_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_eval_unitaryColsℂ p)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact (eval_rePoly_of_real p (vecCoords (unitaryCols U))).symm

/-- Imaginary part of the complex Haar expectation equals the Haar expectation of `imPoly`. -/
theorem haarExpectationℂ_imPoly {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℂ) :
    (haarExpectationℂ p).im = haarExpectation (imPoly p) := by
  rw [haarExpectationℂ_def, haarExpectation_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (integrable_eval_unitaryColsℂ p)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact (eval_imPoly_of_real p (vecCoords (unitaryCols U))).symm

/-- Complex Haar expectation of an embedded real polynomial equals the real Haar expectation cast
to `ℂ`. -/
theorem haarExpectationℂ_ofRealPoly {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ) :
    haarExpectationℂ (ofRealPoly p) = (haarExpectation p : ℂ) := by
  apply Complex.ext
  · rw [haarExpectationℂ_rePoly, rePoly_ofRealPoly, Complex.ofReal_re]
  · rw [haarExpectationℂ_imPoly, imPoly_ofRealPoly, haarExpectation_zero, Complex.ofReal_im]

/-- Degree-four Haar pseudoexpectation defined by restricting `haarExpectation` to polynomials of
total degree at most `4`. -/
def haarPseudoExpectation (m d : ℕ) :
    MvPolynomial.restrictTotalDegree (CoordIdx m d) ℝ 4 →ₗ[ℝ] ℝ where
  toFun p := haarExpectation p.1
  map_add' p q := haarExpectation_add p.1 q.1
  map_smul' c p := by
    change haarExpectation (c • p.1) = c * haarExpectation p.1
    exact haarExpectation_smul c p.1

/-- Evaluation of `haarPseudoExpectation` coincides with `haarExpectation`. -/
@[simp]
theorem peApply_haarPseudoExpectation {m d : ℕ} (p : MvPolynomial (CoordIdx m d) ℝ)
    (hp : p.totalDegree ≤ 4) :
    peApply (haarPseudoExpectation m d) p hp = haarExpectation p :=
  rfl

/-- `haarPseudoExpectation m d` is a valid degree-four pseudoexpectation. -/
theorem haarPseudoExpectation_isDegreeFourPseudoExpectation (m d : ℕ) :
    IsDegreeFourPseudoExpectation (haarPseudoExpectation m d) := by
  refine ⟨?_, fun f hf ↦ ?_⟩
  · simp
  · rw [peApply_haarPseudoExpectation, haarExpectation_def]
    refine integral_nonneg fun U ↦ ?_
    simp [sq_nonneg]

/-- `haarPseudoExpectation m d` satisfies every same-basis orthonormality constraint to degree
four, because the columns of each unitary matrix are orthonormal pointwise. -/
theorem haarPseudoExpectation_satisfies_sameBasis (m d : ℕ) :
    SatisfiesDegreeFourEq (haarPseudoExpectation m d) (sameBasisEqSet m d) := by
  intro q hq h hhq
  rw [peApply_haarPseudoExpectation, haarExpectation_def]
  have hzero (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
      MvPolynomial.eval (vecCoords (unitaryCols U)) (h * q) = 0 := by
    have hq0 :=
      (isOrthonormalBasisSystem_iff_eval_sameBasisEqSet (unitaryCols U)).mp
        (unitaryCols_isOrthonormalBasisSystem U) q hq
    simp [hq0]
  simp_rw [hzero, integral_zero]

/-! ### Second moments of Haar unitary entries and cross-basis overlaps -/

private def matrixApplyCLM {d : Type*} [Fintype d] [DecidableEq d] (i j : d) :
    Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

/-- Second-moment identity for entries of a Haar-random `d × d` unitary matrix:
`∫ U, U s i * conj (U r j) = δ_{ij} δ_{sr} / d`. -/
theorem integral_unitaryGroup_entry_mul_conj {d : ℕ} (i j s r : Fin d) :
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (U : Matrix (Fin d) (Fin d) ℂ) s i * star ((U : Matrix (Fin d) (Fin d) ℂ) r j)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) =
      if i = j ∧ s = r then 1 / (d : ℂ) else 0 := by
  have : Nonempty (Fin d) := ⟨i⟩
  let O : Matrix (Fin d) (Fin d) ℂ := Matrix.single i j (1 : ℂ)
  have htwirl : Matrix.haarTwirl O =
      (O.trace / (Fintype.card (Fin d) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    Matrix.haarTwirl_eq_trace_smul_one O
  have hsr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M s r) htwirl
  have hcomm : (Matrix.haarTwirl O) s r =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * O * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) s r
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) := by
    rw [Matrix.haarTwirl_def]
    exact ((matrixApplyCLM s r).integral_comp_comm (Matrix.integrable_unitaryGroup_conj O)).symm
  have hmul (U : Matrix (Fin d) (Fin d) ℂ) :
      (U * O * Uᴴ) s r = U s i * star (U r j) := by
    simp only [O, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai
        simp [hai.symm]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · intro b _ hbj
      have h0 : ∑ a : Fin d, U s a * (if i = a ∧ j = b then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [hbj.symm]
      rw [h0, zero_mul]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have htr : O.trace = if i = j then (1 : ℂ) else 0 := by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · simp [O, Matrix.single_apply, eq_comm]
    · intro x _ hxi
      simp [O, hxi.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hmul] at hcomm
  rw [← hcomm, hsr, htr]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j <;> by_cases hsr' : s = r <;> simp [hij, hsr']

/-- Conjugate-first second-moment identity for entries of a Haar-random `d × d` unitary matrix:
`∫ U, conj (U r i) * U s i = δ_{rs} / d`. -/
theorem integral_unitaryGroup_conj_mul_entry {d : ℕ} (r s i : Fin d) :
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      star ((U : Matrix (Fin d) (Fin d) ℂ) r i) * (U : Matrix (Fin d) (Fin d) ℂ) s i
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) =
      if r = s then 1 / (d : ℂ) else 0 := by
  have hfun : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      star ((U : Matrix (Fin d) (Fin d) ℂ) r i) * (U : Matrix (Fin d) (Fin d) ℂ) s i) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        (U : Matrix (Fin d) (Fin d) ℂ) s i * star ((U : Matrix (Fin d) (Fin d) ℂ) r i) := by
    funext U
    exact mul_comm _ _
  rw [hfun, integral_unitaryGroup_entry_mul_conj i i s r]
  by_cases hrs : r = s <;> simp [hrs, eq_comm]

/-- Expected squared overlap between columns of distinct independent Haar-random unitary bases is
`1 / d`. -/
theorem haarExpectation_normSqInnerPoly {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ) (i j : Fin d) :
    haarExpectation (normSqInnerPoly k i ℓ j) = 1 / (d : ℝ) := by
  let F : Fin d → Fin d → Fin m → Matrix.unitaryGroup (Fin d) ℂ → ℂ :=
    fun r s m' V ↦
      if m' = k then star ((V : Matrix (Fin d) (Fin d) ℂ) r i) * (V : Matrix (Fin d) (Fin d) ℂ) s i
      else if m' = ℓ then
        (V : Matrix (Fin d) (Fin d) ℂ) r j * star ((V : Matrix (Fin d) (Fin d) ℂ) s j)
      else 1
  have hprod (r s : Fin d) (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
      (∏ m' : Fin m, F r s m' (U m')) =
        (star ((U k : Matrix (Fin d) (Fin d) ℂ) r i) * (U k : Matrix (Fin d) (Fin d) ℂ) s i) *
          ((U ℓ : Matrix (Fin d) (Fin d) ℂ) r j *
            star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun m' ↦ F r s m' (U m')) (Finset.mem_univ k)]
    have hℓ_mem : ℓ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkℓ.symm, Finset.mem_univ ℓ⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) (fun m' ↦ F r s m' (U m')) hℓ_mem]
    have hrest : ∏ m' ∈ (Finset.univ.erase k).erase ℓ, F r s m' (U m') = 1 := by
      refine Finset.prod_eq_one fun m' hm' ↦ ?_
      have hm'ℓ : m' ≠ ℓ := (Finset.mem_erase.mp hm').1
      have hm'k : m' ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
      simp [F, hm'k, hm'ℓ]
    rw [hrest, mul_one]
    simp [F, hkℓ.symm]
  have heval (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
      ((MvPolynomial.eval (vecCoords (unitaryCols U)) (normSqInnerPoly k i ℓ j) : ℝ) : ℂ) =
        ∑ r : Fin d, ∑ s : Fin d, ∏ m' : Fin m, F r s m' (U m') := by
    rw [eval_normSqInnerPoly, Complex.normSq_eq_conj_mul_self]
    have hz : star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j =
        ∑ r : Fin d, star ((U k : Matrix (Fin d) (Fin d) ℂ) r i) *
          (U ℓ : Matrix (Fin d) (Fin d) ℂ) r j := by
      simp [dotProduct, unitaryCols_apply]
    have hstarz : starRingEnd ℂ (star (unitaryCols U k i) ⬝ᵥ unitaryCols U ℓ j) =
        ∑ s : Fin d, (U k : Matrix (Fin d) (Fin d) ℂ) s i *
          star ((U ℓ : Matrix (Fin d) (Fin d) ℂ) s j) := by
      rw [hz, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [mul_comm]
    rw [hstarz, hz, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hprod]
    ring
  have hcont (r s : Fin d) :
      Continuous (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∏ m' : Fin m, F r s m' (U m')) := by
    refine continuous_finsetProd _ fun m' _ ↦ ?_
    dsimp [F]
    split_ifs
    · exact (continuous_star.comp (continuous_unitaryEntry m' i r)).mul
        (continuous_unitaryEntry m' i s)
    · exact (continuous_unitaryEntry m' j r).mul
        (continuous_star.comp (continuous_unitaryEntry m' j s))
    · exact continuous_const
  have hint (r s : Fin d) :
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∏ m' : Fin m, F r s m' (U m')) (unitaryProdMeasure m d) :=
    (hcont r s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_inner (r : Fin d) :
      Integrable (fun U : Fin m → Matrix.unitaryGroup (Fin d) ℂ ↦
        ∑ s : Fin d, ∏ m' : Fin m, F r s m' (U m')) (unitaryProdMeasure m d) :=
    integrable_finsetSum _ fun s _ ↦ hint r s
  have hC : ((haarExpectation (normSqInnerPoly k i ℓ j) : ℝ) : ℂ) = 1 / (d : ℂ) := by
    rw [haarExpectation_def, ← integral_complex_ofReal]
    simp_rw [heval]
    rw [integral_finsetSum _ fun r _ ↦ hint_inner r]
    have hswap :
        (∑ r : Fin d, ∫ U, ∑ s : Fin d, ∏ m' : Fin m, F r s m' (U m') ∂unitaryProdMeasure m d) =
          ∑ r : Fin d, ∑ s : Fin d,
            ∫ U, ∏ m' : Fin m, F r s m' (U m') ∂unitaryProdMeasure m d := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact integral_finsetSum _ fun s _ ↦ hint r s
    rw [hswap]
    have hterm (r s : Fin d) :
        (∫ U, ∏ m' : Fin m, F r s m' (U m') ∂unitaryProdMeasure m d) =
          (if r = s then 1 / (d : ℂ) else 0) * (if r = s then 1 / (d : ℂ) else 0) := by
      rw [unitaryProdMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun m' ↦ ∫ V, F r s m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ))
        (Finset.mem_univ k)]
      have hℓ_mem : ℓ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkℓ.symm, Finset.mem_univ ℓ⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase k)
        (fun m' ↦ ∫ V, F r s m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) hℓ_mem]
      have hrest :
          ∏ m' ∈ (Finset.univ.erase k).erase ℓ,
            ∫ V, F r s m' V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ) = 1 := by
        refine Finset.prod_eq_one fun m' hm' ↦ ?_
        have hm'ℓ : m' ≠ ℓ := (Finset.mem_erase.mp hm').1
        have hm'k : m' ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).1
        have hF1 : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F r s m' V) = fun _ ↦ 1 := by
          funext V
          simp [F, hm'k, hm'ℓ]
        rw [hF1, integral_const, probReal_univ, one_smul]
      rw [hrest, mul_one]
      have hk_int :
          (∫ V, F r s k V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) =
            if r = s then 1 / (d : ℂ) else 0 := by
        have hFk : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F r s k V) =
            fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
              star ((V : Matrix (Fin d) (Fin d) ℂ) r i) * (V : Matrix (Fin d) (Fin d) ℂ) s i := by
          funext V
          simp [F]
        rw [hFk, integral_unitaryGroup_conj_mul_entry]
      have hℓ_int :
          (∫ V, F r s ℓ V ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) =
            if r = s then 1 / (d : ℂ) else 0 := by
        have hFℓ : (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦ F r s ℓ V) =
            fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
              (V : Matrix (Fin d) (Fin d) ℂ) r j * star ((V : Matrix (Fin d) (Fin d) ℂ) s j) := by
          funext V
          simp [F, hkℓ.symm]
        rw [hFℓ, integral_unitaryGroup_entry_mul_conj j j r s]
        simp
      rw [hk_int, hℓ_int]
    simp_rw [hterm]
    have hdiag (r : Fin d) :
        (∑ s : Fin d, (if r = s then (1 / (d : ℂ)) else 0) *
          (if r = s then (1 / (d : ℂ)) else 0)) = (1 / (d : ℂ)) * (1 / (d : ℂ)) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hrs
        simp [hrs.symm]
      · intro hr
        exact (hr (Finset.mem_univ r)).elim
    simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    field_simp [hd_ne]
  exact Complex.ofReal_injective (by simpa using hC)

/-- `haarPseudoExpectation` annihilates every quartic cross-basis unbiasedness polynomial
`quarticCrossPoly d k i ℓ j` for `k ≠ ℓ`. -/
theorem haarPseudoExpectation_satisfies_quarticCrossPoly {m d : ℕ} {k ℓ : Fin m} (hkℓ : k ≠ ℓ)
    (i j : Fin d) :
    peApply (haarPseudoExpectation m d) (quarticCrossPoly d k i ℓ j)
      (totalDegree_quarticCrossPoly_le d k i ℓ j) = 0 := by
  rw [peApply_haarPseudoExpectation, haarExpectation_def]
  have hfun (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
      MvPolynomial.eval (vecCoords (unitaryCols U)) (quarticCrossPoly d k i ℓ j) =
        MvPolynomial.eval (vecCoords (unitaryCols U))
          (normSqInnerPoly k i ℓ j - MvPolynomial.C (1 / (d : ℝ))) := by
    rw [quarticCrossPoly_def]
  simp_rw [hfun]
  rw [← haarExpectation_def, haarExpectation_sub, haarExpectation_C,
    haarExpectation_normSqInnerPoly hkℓ i j, sub_self]

/-- `haarPseudoExpectation m d` satisfies the full quartic MUB equality constraint set
`quarticMUBEqSet m d` to degree four. -/
theorem haarPseudoExpectation_satisfies_quarticMUBEqSet (m d : ℕ) :
    SatisfiesDegreeFourEq (haarPseudoExpectation m d) (quarticMUBEqSet m d) := by
  intro q hq h hhq
  rcases mem_quarticMUBEqSet.mp hq with hsame | ⟨k, ℓ, hkℓ, i, j, rfl⟩
  · exact haarPseudoExpectation_satisfies_sameBasis m d q hsame h hhq
  · exact satisfiesDegreeFourEq_of_totalDegree_four (haarPseudoExpectation m d)
      (totalDegree_quarticCrossPoly_eq_four k i ℓ j)
      (totalDegree_quarticCrossPoly_le d k i ℓ j)
      (haarPseudoExpectation_satisfies_quarticCrossPoly hkℓ i j) h hhq

/-! ### Column phase-rotation invariance -/

/-- Diagonal unitary matrix with phase entries `(θ r : ℂ)` on the diagonal. -/
def diagPhaseUnitary {d : ℕ} (θ : Fin d → Circle) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal (fun r ↦ (θ r : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.mul_conj,
        Circle.normSq_coe, Complex.ofReal_one, Matrix.one_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]⟩

/-- Entry coercion of `diagPhaseUnitary`. -/
@[simp]
theorem coe_diagPhaseUnitary {d : ℕ} (θ : Fin d → Circle) :
    ((diagPhaseUnitary θ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun r ↦ (θ r : ℂ)) :=
  rfl

/-- Right-multiply each unitary matrix `U k` by the diagonal phase matrix `diagPhaseUnitary (θ k)`,
rotating each column `v_i^(k)` by the circle phase `θ k i`. -/
def phaseRotate {m d : ℕ} (θ : Fin m → Fin d → Circle)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) :
    Fin m → Matrix.unitaryGroup (Fin d) ℂ :=
  fun k ↦ U k * diagPhaseUnitary (θ k)

/-- Componentwise evaluation of `phaseRotate`. -/
@[simp]
theorem phaseRotate_apply {m d : ℕ} (θ : Fin m → Fin d → Circle)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) (k : Fin m) :
    phaseRotate θ U k = U k * diagPhaseUnitary (θ k) :=
  rfl

/-- Effect of `phaseRotate θ` on the extracted column vectors `unitaryCols`. -/
@[simp]
theorem unitaryCols_phaseRotate {m d : ℕ} (θ : Fin m → Fin d → Circle)
    (U : Fin m → Matrix.unitaryGroup (Fin d) ℂ) (k : Fin m) (i r : Fin d) :
    unitaryCols (phaseRotate θ U) k i r = (θ k i : ℂ) * unitaryCols U k i r := by
  simp only [unitaryCols_apply, phaseRotate_apply, Submonoid.coe_mul, coe_diagPhaseUnitary,
    Matrix.mul_diagonal]
  exact mul_comm _ _

/-- Invariance of integrals against `unitaryProdMeasure m d` under independent column phase
rotations `phaseRotate θ`. -/
theorem integral_phaseRotate_eq {m d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : Fin m → Fin d → Circle) (f : (Fin m → Matrix.unitaryGroup (Fin d) ℂ) → E) :
    ∫ U, f (phaseRotate θ U) ∂unitaryProdMeasure m d = ∫ U, f U ∂unitaryProdMeasure m d := by
  let e : (Fin m → Matrix.unitaryGroup (Fin d) ℂ) ≃ᵐ
      (Fin m → Matrix.unitaryGroup (Fin d) ℂ) :=
    MeasurableEquiv.piCongrRight fun k ↦ MeasurableEquiv.mulRight (diagPhaseUnitary (θ k))
  have hmp : MeasurePreserving e (unitaryProdMeasure m d) (unitaryProdMeasure m d) :=
    MeasureTheory.measurePreserving_pi _ _ fun k ↦
      MeasureTheory.measurePreserving_mul_right
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) (diagPhaseUnitary (θ k))
  exact hmp.integral_comp' f

/-- Orthogonality of integer characters on `Circle`: `∫ z, z^n = 1` for `n = 0` and `0`
otherwise. -/
theorem integral_circle_zpow (n : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.haarProb Circle = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · let w : Circle := Circle.exp (Real.pi / (n : ℝ))
    have hwn : (w : ℂ) ^ n = -1 := by
      have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hmul : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hn_real
      have hpow : w ^ n = Circle.exp Real.pi := by
        dsimp [w]
        rw [← Circle.exp_intCast_mul, hmul]
      rw [← Circle.coe_zpow, hpow, Circle.coe_exp]
      exact Complex.exp_pi_mul_I
    have hshift :
        ∫ z : Circle, ((w * z : Circle) : ℂ) ^ n ∂TauCeti.haarProb Circle =
          ∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.haarProb Circle :=
      integral_mul_left_eq_self (fun z : Circle ↦ (z : ℂ) ^ n) w
    have hfactor :
        ∫ z : Circle, ((w * z : Circle) : ℂ) ^ n ∂TauCeti.haarProb Circle =
          (w : ℂ) ^ n * ∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.haarProb Circle := by
      have hfun : (fun z : Circle ↦ ((w * z : Circle) : ℂ) ^ n) =
          fun z : Circle ↦ (w : ℂ) ^ n * (z : ℂ) ^ n := by
        funext z
        rw [Circle.coe_mul, mul_zpow]
      rw [hfun, integral_const_mul]
    have heq :
        -∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.haarProb Circle =
          ∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.haarProb Circle := by
      rw [← neg_one_mul, ← hwn, ← hfactor, hshift]
    have h2 : (2 : ℂ) * ∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.haarProb Circle = 0 := by
      linear_combination -heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end Papers.arxiv_2606_13903

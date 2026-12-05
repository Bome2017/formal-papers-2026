module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2609_12006.Defs
public import Papers.arxiv_2609_12006.PainleveThreshold
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
public import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Algebraic Curve Genus Threshold and Painlevé Coincidence

Smooth projective hyperelliptic curve model `Y^2 = R_{m+2}(U)` for traveling waves of the
polynomial generalized Korteweg--de Vries (pgKdV) equation, its genus formula
`g = ⌊(m + 1) / 2⌋`, the coincidence between integer WTC pole order (`m ∈ {1, 2}`) and
genus-one traveling-wave geometry, and repeated-root genus degeneration for `m ≥ 3`.

## Main declarations

* **Hyperelliptic curve model and genus threshold**:
  * `Papers.arxiv_2609_12006.hyperellipticCurvePoly`, `hyperellipticCurvePoly_def`,
    `irreducible_hyperellipticCurvePoly_of_sq_mul`, `irreducible_hyperellipticCurvePoly`,
    `HyperellipticCurveField`, `hyperellipticCurveY`, `hyperellipticCurveX`,
    `hyperellipticCurveY_sq`, `travelingWaveCurve`: canonical quadratic function field and smooth
    proper projective two-chart curve of `Y^2 = R(U)`.
  * `Papers.arxiv_2609_12006.travelingWaveCurve_isCurveOver`, `travelingWaveCurve_smooth`,
    `travelingWaveCurve_genus_eq`, `travelingWave_pgkdv_curve_genus`,
    `travelingWave_pgkdv_elliptic_of_isAlgClosed`: genus formula `g = ⌊(m + 1) / 2⌋` for
    squarefree `R_{m+2}` of degree `m + 2`, elliptic characterization for `m = 1, 2`, and
    hyperelliptic characterization for `m ≥ 3`.
* **Coincidence of Painlevé and elliptic thresholds**:
  * `Papers.arxiv_2609_12006.painleve_elliptic_threshold_coincidence`,
    `painleve_elliptic_geometric_correspondence`: equivalence
    `m ∈ {1, 2} ↔ p = -2 / m ∈ ℤ_{<0} ↔ g = 1` and simultaneous failure `p = -2 / 3`, `g = 2` at
    `m = 3`.
* **Repeated-root genus degeneration**:
  * `Papers.arxiv_2609_12006.hyperellipticCurveFieldEquivOfSqMul`, `genus_eq_of_sq_mul`,
    `genus_drop_of_repeated_root`, `cubic_pgkdv_elliptic_degeneration_witness`: birational genus
    reduction under repeated roots `R = Q^2 R₀` and explicit degree-3 pgKdV witness with genus-one
    traveling-wave curve.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 5 (`\label{eq:hypercurve}`, Theorem 5.1):
    `HyperellipticCurveField`, `travelingWaveCurve`, `travelingWaveCurve_genus_eq`,
    `travelingWave_pgkdv_curve_genus`, `travelingWave_pgkdv_elliptic_of_isAlgClosed`.
  * Section 5 (Corollary 5.2): `painleve_elliptic_threshold_coincidence`,
    `painleve_elliptic_geometric_correspondence`.
  * Section 5 (Remark 5.3) and Section 9: `hyperellipticCurveFieldEquivOfSqMul`,
    `genus_eq_of_sq_mul`, `genus_drop_of_repeated_root`,
    `cubic_pgkdv_elliptic_degeneration_witness`.
-/

public section

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_12006

/-! ### 1. Hyperelliptic Curve Model and Genus Threshold -/

section AlgebraicCurveGenus

section FieldSetup

variable {k : Type*} [Field k]

/-- Defining quadratic polynomial `Y^2 - R(U)` over `k(U)` for the traveling-wave curve
`Y^2 = R(U)`. -/
@[expose] def hyperellipticCurvePoly (R : Polynomial k) : Polynomial (RatFunc k) :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] (RatFunc k) R)

/-- Definitional expansion of `hyperellipticCurvePoly`. -/
theorem hyperellipticCurvePoly_def (R : Polynomial k) :
    hyperellipticCurvePoly R =
      Polynomial.X ^ 2 - Polynomial.C (algebraMap k[X] (RatFunc k) R) := by rfl

private theorem monic_hyperellipticCurvePoly (R : Polynomial k) :
    (hyperellipticCurvePoly R).Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem natDegree_hyperellipticCurvePoly (R : Polynomial k) :
    (hyperellipticCurvePoly R).natDegree = 2 := by
  rw [hyperellipticCurvePoly_def]
  compute_degree!

/-- If `R = Q^2 * R₀` with `Q ≠ 0`, `R₀` squarefree, and `1 ≤ R₀.natDegree`, then `Y^2 - R(U)` is
irreducible over `k(U)`. -/
theorem irreducible_hyperellipticCurvePoly_of_sq_mul {Q R₀ : Polynomial k}
    (hQ : Q ≠ 0) (hR₀ : Squarefree R₀) (hdeg : 1 ≤ R₀.natDegree) :
    Irreducible (hyperellipticCurvePoly (Q ^ 2 * R₀)) := by
  rw [hyperellipticCurvePoly_def]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hR₀_ne : R₀ ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hR₀_nu : ¬IsUnit R₀ := fun h ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hR₀_nu hR₀_ne
  let P : Place k (RatFunc k) := Place.adicOfIrreducible hq_irr
  let qrat : RatFunc k := algebraMap k[X] (RatFunc k) Q
  have hqrat0 : qrat ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  let c : RatFunc k := b / qrat
  have hc2 : c ^ 2 = algebraMap k[X] (RatFunc k) R₀ := by
    have hmap : algebraMap k[X] (RatFunc k) (Q ^ 2 * R₀) =
        qrat ^ 2 * algebraMap k[X] (RatFunc k) R₀ := by
      simp [qrat]
    rw [div_pow, hb, hmap, mul_div_cancel_left₀ _ (pow_ne_zero 2 hqrat0)]
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hc2
    exact RatFunc.algebraMap_ne_zero hR₀_ne hc2.symm
  have hord_lhs : P.ord (c ^ 2) = 2 * P.ord c := by
    rw [Place.ord_pow]; push_cast; ring
  have hord_rhs : P.ord (algebraMap k[X] (RatFunc k) R₀) = 1 := by
    rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq_irr hR₀]
    simp [hq_dvd]
  rw [hc2, hord_rhs] at hord_lhs
  omega

/-- If `R` is squarefree and `1 ≤ R.natDegree`, then `Y^2 - R(U)` is irreducible over `k(U)`. -/
theorem irreducible_hyperellipticCurvePoly {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    Irreducible (hyperellipticCurvePoly R) := by
  simpa only [one_pow, one_mul] using
    irreducible_hyperellipticCurvePoly_of_sq_mul (one_ne_zero : (1 : k[X]) ≠ 0) hR hdeg

/-- Function field `k(U)[Y] / (Y^2 - R(U))` of the hyperelliptic curve `Y^2 = R(U)`. -/
abbrev HyperellipticCurveField (R : Polynomial k) : Type _ :=
  AdjoinRoot (hyperellipticCurvePoly R)

/-- Field structure on `HyperellipticCurveField R` when `hyperellipticCurvePoly R` is
irreducible. -/
@[expose, instance_reducible]
def instFieldHyperellipticCurveField {R : Polynomial k}
    (hIrr : Irreducible (hyperellipticCurvePoly R)) : Field (HyperellipticCurveField R) :=
  @AdjoinRoot.instField (RatFunc k) _ (hyperellipticCurvePoly R) ⟨hIrr⟩

/-- Coordinate generator `Y` in `HyperellipticCurveField R`. -/
def hyperellipticCurveY (R : Polynomial k) : HyperellipticCurveField R :=
  AdjoinRoot.root (hyperellipticCurvePoly R)

/-- Definitional expansion of `hyperellipticCurveY`. -/
theorem hyperellipticCurveY_def (R : Polynomial k) :
    hyperellipticCurveY R = AdjoinRoot.root (hyperellipticCurvePoly R) := by rfl

/-- Rational function generator `U` in `HyperellipticCurveField R`. -/
def hyperellipticCurveX (R : Polynomial k) : HyperellipticCurveField R :=
  algebraMap (RatFunc k) (HyperellipticCurveField R) RatFunc.X

/-- Definitional expansion of `hyperellipticCurveX`. -/
theorem hyperellipticCurveX_def (R : Polynomial k) :
    hyperellipticCurveX R = algebraMap (RatFunc k) (HyperellipticCurveField R) RatFunc.X := by rfl

/-- Defining relation `Y^2 = R(U)` in `HyperellipticCurveField R`. -/
theorem hyperellipticCurveY_sq (R : Polynomial k) :
    hyperellipticCurveY R ^ 2 = algebraMap (RatFunc k) (HyperellipticCurveField R)
      (algebraMap k[X] (RatFunc k) R) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap k[X] (RatFunc k) R)
  rw [← hyperellipticCurvePoly_def] at hroot
  simpa only [hyperellipticCurveY_def, AdjoinRoot.algebraMap_eq] using hroot

/-- `HyperellipticCurveField R` is generated over `k(U)` by `Y`. -/
theorem adjoin_hyperellipticCurveY_eq_top {R : Polynomial k}
    (hIrr : Irreducible (hyperellipticCurvePoly R)) :
    let _ := instFieldHyperellipticCurveField hIrr
    (RatFunc k)⟮hyperellipticCurveY R⟯ = ⊤ := by
  let _ := instFieldHyperellipticCurveField hIrr
  have _ : Fact (Irreducible (hyperellipticCurvePoly R)) := ⟨hIrr⟩
  rw [hyperellipticCurveY_def]
  exact IntermediateField.adjoin_root_eq_top (hyperellipticCurvePoly R)

/-- The generator `U` is transcendental over `k` in `HyperellipticCurveField R`. -/
theorem transcendental_hyperellipticCurveX {R : Polynomial k}
    (hIrr : Irreducible (hyperellipticCurvePoly R)) :
    let _ := instFieldHyperellipticCurveField hIrr
    Transcendental k (hyperellipticCurveX R) := by
  let _ := instFieldHyperellipticCurveField hIrr
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) (HyperellipticCurveField R))).mpr
    RatFunc.transcendental_X

/-- The generator `U` is nonzero in `HyperellipticCurveField R`. -/
theorem hyperellipticCurveX_ne_zero {R : Polynomial k}
    (hIrr : Irreducible (hyperellipticCurvePoly R)) :
    let _ := instFieldHyperellipticCurveField hIrr
    hyperellipticCurveX R ≠ 0 := by
  let _ := instFieldHyperellipticCurveField hIrr
  exact fun h ↦ transcendental_hyperellipticCurveX hIrr (h ▸ isAlgebraic_zero)

/-- `HyperellipticCurveField R` is an algebraic function field over `k`. -/
theorem isFunctionField_hyperellipticCurveField {R : Polynomial k}
    (hIrr : Irreducible (hyperellipticCurvePoly R)) :
    let _ := instFieldHyperellipticCurveField hIrr
    IsFunctionField k (HyperellipticCurveField R) := by
  let _ := instFieldHyperellipticCurveField hIrr
  have _ : FiniteDimensional (RatFunc k) (HyperellipticCurveField R) :=
    (AdjoinRoot.powerBasis (monic_hyperellipticCurvePoly R).ne_zero).finite
  exact isFunctionField_iff_functionField.mpr inferInstance

/-- Over `char k ≠ 2`, the constant field `k` is algebraically closed in
`HyperellipticCurveField R` whenever `R` is squarefree and `1 ≤ R.natDegree`. -/
theorem isIntegrallyClosedIn_hyperellipticCurveField (h2 : (2 : k) ≠ 0) {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    let _ := instFieldHyperellipticCurveField (irreducible_hyperellipticCurvePoly hR hdeg)
    IsIntegrallyClosedIn k (HyperellipticCurveField R) := by
  have hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let _ := instFieldHyperellipticCurveField hIrr
  exact isIntegrallyClosedIn_of_sq_eq h2 hR (Nat.zero_lt_of_lt hdeg)
    (adjoin_hyperellipticCurveY_eq_top hIrr) (hyperellipticCurveY_sq R)

/-- Smooth proper projective two-chart curve model of `Y^2 = R(U)` over `Spec k`. -/
def travelingWaveCurve {R : Polynomial k} (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    Scheme :=
  let hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  twoChartModel (isFunctionField_hyperellipticCurveField hIrr)
    (hyperellipticCurveX_ne_zero hIrr)

/-- `travelingWaveCurve R hR hdeg` is an integral scheme. -/
scoped instance instIsIntegralTravelingWaveCurve {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    IsIntegral (travelingWaveCurve hR hdeg) :=
  let hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  inferInstanceAs (IsIntegral (twoChartModel (isFunctionField_hyperellipticCurveField hIrr)
    (hyperellipticCurveX_ne_zero hIrr)))

/-- Structure morphism of `travelingWaveCurve R hR hdeg` to `Spec k`. -/
scoped instance instOverTravelingWaveCurve {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    (travelingWaveCurve hR hdeg).Over (Spec (.of k)) :=
  let hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  inferInstanceAs ((twoChartModel (isFunctionField_hyperellipticCurveField hIrr)
    (hyperellipticCurveX_ne_zero hIrr)).Over (Spec (.of k)))

/-- Stalk DVR property for the two-chart hyperelliptic curve model. -/
theorem hyperellipticStalkDVR {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    ∀ p : CodimensionOnePoint (travelingWaveCurve hR hdeg),
      IsDiscreteValuationRing ((travelingWaveCurve hR hdeg).presheaf.stalk
        (p : travelingWaveCurve hR hdeg)) := by
  have hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  intro p
  dsimp only [travelingWaveCurve] at p ⊢
  exact CodimensionOnePoint.isDiscreteValuationRing_stalk p

/-- Properness of the two-chart hyperelliptic curve model over `Spec k`. -/
theorem hyperellipticIsProper {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    IsProper (travelingWaveCurve hR hdeg ↘ Spec (.of k)) := by
  have hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  dsimp only [travelingWaveCurve]
  exact twoChartModel.isProper

/-- Finite-dimensionality of `H^1(X, 𝒪_X)` for the two-chart hyperelliptic curve model. -/
theorem hyperellipticCohomologyFD {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    FiniteDimensional k (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (travelingWaveCurve hR hdeg)).obj 1) :=
  let hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  have := hyperellipticStalkDVR hR hdeg
  have := hyperellipticIsProper hR hdeg
  finiteDimensional_cohomology_one_trivial_of_isProper k
    (X := travelingWaveCurve hR hdeg)
    (twoChartModel.topologicalKrullDim_eq_one (transcendental_hyperellipticCurveX hIrr))

/-- `travelingWaveCurve R hR hdeg` is a proper integral curve over `Spec k`. -/
theorem travelingWaveCurve_isCurveOver {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    (travelingWaveCurve hR hdeg).IsCurveOver k := by
  have hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  exact twoChartModel.isCurveOver (transcendental_hyperellipticCurveX hIrr)

/-- Over a perfect field `k` (such as `ℝ` or `ℂ`), `travelingWaveCurve R hR hdeg` is smooth of
relative dimension one over `Spec k`. -/
theorem travelingWaveCurve_smooth [PerfectField k] {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    SmoothOfRelativeDimension 1 (travelingWaveCurve hR hdeg ↘ Spec (.of k)) := by
  have hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  exact twoChartModel.smoothOfRelativeDimension_one_of_perfectField
    (transcendental_hyperellipticCurveX hIrr)

/-- Genus of the smooth projective model `travelingWaveCurve R hR hdeg` and of its function field:
`g = (R.natDegree - 1) / 2`. -/
theorem travelingWaveCurve_genus_eq (h2 : (2 : k) ≠ 0) {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) :
    let hIrr := irreducible_hyperellipticCurvePoly hR hdeg
    let := instFieldHyperellipticCurveField hIrr
    have := hyperellipticStalkDVR hR hdeg
    have := hyperellipticIsProper hR hdeg
    have := hyperellipticCohomologyFD hR hdeg
    (travelingWaveCurve hR hdeg).genus k = (R.natDegree - 1) / 2 ∧
      genus k (HyperellipticCurveField R) = (R.natDegree - 1) / 2 := by
  intro hIrr _ _ _ _
  have hgF : genus k (HyperellipticCurveField R) = (R.natDegree - 1) / 2 :=
    genus_eq_of_sq_eq h2 hR (Nat.zero_lt_of_lt hdeg)
      (adjoin_hyperellipticCurveY_eq_top hIrr) (hyperellipticCurveY_sq R)
  have hgm : (travelingWaveCurve hR hdeg).genus k = genus k (HyperellipticCurveField R) := by
    dsimp only [travelingWaveCurve]
    exact twoChartModel.genus_eq_genus (transcendental_hyperellipticCurveX hIrr)
      (isIntegrallyClosedIn_hyperellipticCurveField h2 hR hdeg)
  exact ⟨hgm.trans hgF, hgF⟩

private lemma exists_degree_one_place_of_root (h2 : (2 : k) ≠ 0) {R : Polynomial k}
    (hR : Squarefree R) (hdeg : 1 ≤ R.natDegree) {U₀ : k} (hroot : R.eval U₀ = 0) :
    let hIrr := irreducible_hyperellipticCurvePoly hR hdeg
    let := instFieldHyperellipticCurveField hIrr
    ∃ P : Place k (HyperellipticCurveField R), P.degree = 1 := by
  have hIrr := irreducible_hyperellipticCurvePoly hR hdeg
  let := instFieldHyperellipticCurveField hIrr
  let F := HyperellipticCurveField R
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hR (Nat.zero_lt_of_lt hdeg)
    (adjoin_hyperellipticCurveY_eq_top hIrr) (hyperellipticCurveY_sq R)
  have hF := isFunctionField_hyperellipticCurveField hIrr
  let q : k[X] := X - C U₀
  have hq : Irreducible q := irreducible_X_sub_C U₀
  let p : Place k (RatFunc k) := Place.adicOfIrreducible hq
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k) hF p
  have hP' : P.restrict k (RatFunc k) = p := hP
  have hqdvd : q ∣ R := dvd_iff_isRoot.mpr hroot
  have hram : 1 < Place.ramificationIdx (RatFunc k) P :=
    (Place.one_lt_ramificationIdx_iff_of_sq_eq h2 hR (adjoin_hyperellipticCurveY_eq_top hIrr)
      (hyperellipticCurveY_sq R) P).mpr (Or.inr ⟨q, hq, hqdvd, hP'⟩)
  have hfin : Module.finrank (RatFunc k) F = 2 :=
    finrank_ratFunc_eq_two_of_sq_eq hR (Nat.zero_lt_of_lt hdeg)
      (adjoin_hyperellipticCurveY_eq_top hIrr) (hyperellipticCurveY_sq R)
  have hef := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) p {P}
    (fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; exact hP')
  rw [Finset.sum_singleton] at hef
  have hrel_pos : 1 ≤ Place.relativeDegree k (RatFunc k) P :=
    Place.one_le_relativeDegree k (RatFunc k) P
  have hrel : Place.relativeDegree k (RatFunc k) P = 1 := by
    rw [hfin] at hef
    nlinarith
  have hpdeg : p.degree = 1 := by
    simp [p, Place.degree_adicOfIrreducible hq, q]
  refine ⟨P, ?_⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P, hP', hpdeg, hrel,
    one_mul]

/-- **Genus threshold for pgKdV traveling-wave curves**: for `P_m(u) = ∑_{j=0}^m a_j u^j` with
`m ≥ 1`, `a_m ≠ 0`, `κ ≠ 0`, and `R_{m+2} = travelingCurvePoly P_m κ s C_const E` squarefree:
1. `R_{m+2}` has degree `m + 2`.
2. Both the smooth projective model `travelingWaveCurve` and the function field
   `HyperellipticCurveField R_{m+2}` have genus `g = ⌊(m + 1) / 2⌋ = (m + 1) / 2`.
3. For `m = 1` (and for `m = 2` whenever `R_4` has a `k`-rational root), `g = 1` and the curve
   is elliptic (`IsEllipticFunctionField`).
4. For every `m ≥ 3`, `g ≥ 2` and the curve is hyperelliptic (`IsHyperellipticFunctionField`). -/
theorem travelingWave_pgkdv_curve_genus [CharZero k] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin (m + 1) → k) (ha : a ⟨m, Nat.lt_succ_self m⟩ ≠ 0)
    {κ : k} (hκ : κ ≠ 0) (s C_const E : k)
    (hR : Squarefree (travelingCurvePoly (charPoly a) κ s C_const E)) :
    let R := travelingCurvePoly (charPoly a) κ s C_const E
    have hdegP : (charPoly a).natDegree = m := charPoly_natDegree_eq ha
    have hdegR : R.natDegree = m + 2 :=
      (travelingCurvePoly_natDegree_eq (by omega) hκ s C_const E).trans (by omega)
    have hdeg1 : 1 ≤ R.natDegree := by omega
    let hIrr := irreducible_hyperellipticCurvePoly hR hdeg1
    let := instFieldHyperellipticCurveField hIrr
    have := hyperellipticStalkDVR hR hdeg1
    have := hyperellipticIsProper hR hdeg1
    have := hyperellipticCohomologyFD hR hdeg1
    R.natDegree = m + 2 ∧
      (travelingWaveCurve hR hdeg1).genus k = (m + 1) / 2 ∧
      genus k (HyperellipticCurveField R) = (m + 1) / 2 ∧
      ((m = 1 ∨ m = 2) →
        (travelingWaveCurve hR hdeg1).genus k = 1 ∧ genus k (HyperellipticCurveField R) = 1) ∧
      (m = 1 → IsEllipticFunctionField k (HyperellipticCurveField R)) ∧
      ((m = 2 ∧ ∃ U₀ : k, R.eval U₀ = 0) →
        IsEllipticFunctionField k (HyperellipticCurveField R)) ∧
      (3 ≤ m →
        2 ≤ (travelingWaveCurve hR hdeg1).genus k ∧
        2 ≤ genus k (HyperellipticCurveField R) ∧
        IsHyperellipticFunctionField k (HyperellipticCurveField R)) := by
  intro R hdegP hdegR hdeg1 hIrr _ _ _ _
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  obtain ⟨hgm, hgF⟩ := travelingWaveCurve_genus_eq h2 hR hdeg1
  have hsub : (R.natDegree - 1) / 2 = (m + 1) / 2 := by rw [hdegR]; omega
  rw [hsub] at hgm hgF
  refine ⟨hdegR, hgm, hgF, ?_, ?_, ?_, ?_⟩
  · intro hm12
    have h1 : (m + 1) / 2 = 1 := by rcases hm12 with rfl | rfl <;> rfl
    exact ⟨hgm.trans h1, hgF.trans h1⟩
  · intro hm1
    have h1 : (m + 1) / 2 = 1 := by rw [hm1]
    have hg1 : genus k (HyperellipticCurveField R) = 1 := hgF.trans h1
    have hodd : Odd R.natDegree := by rw [hdegR, hm1]; decide
    obtain ⟨P, -, hPdeg, -⟩ := Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd
      hodd (adjoin_hyperellipticCurveY_eq_top hIrr) (hyperellipticCurveY_sq R)
    exact ⟨hg1, ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint]; exact_mod_cast hPdeg⟩⟩
  · rintro ⟨hm2, U₀, hroot⟩
    have h1 : (m + 1) / 2 = 1 := by rw [hm2]
    have hg1 : genus k (HyperellipticCurveField R) = 1 := hgF.trans h1
    obtain ⟨P, hPdeg⟩ := exists_degree_one_place_of_root h2 hR hdeg1 hroot
    exact ⟨hg1, ⟨WeilDivisor.ofPoint P, by rw [Divisor.degree_ofPoint]; exact_mod_cast hPdeg⟩⟩
  · intro hm3
    have hge2 : 2 ≤ (m + 1) / 2 := by omega
    have hdeg5 : 5 ≤ R.natDegree := by omega
    exact ⟨by rw [hgm]; exact hge2, by rw [hgF]; exact hge2,
      isHyperellipticFunctionField_of_sq_eq h2 hR hdeg5
        (adjoin_hyperellipticCurveY_eq_top hIrr) (hyperellipticCurveY_sq R)⟩

/-- Over an algebraically closed field of characteristic zero (such as `ℂ`), both integrable
degrees `m = 1` and `m = 2` unconditionally produce elliptic function fields. -/
theorem travelingWave_pgkdv_elliptic_of_isAlgClosed [CharZero k] [IsAlgClosed k]
    {m : ℕ} (hm : m = 1 ∨ m = 2) (a : Fin (m + 1) → k) (ha : a ⟨m, Nat.lt_succ_self m⟩ ≠ 0)
    {κ : k} (hκ : κ ≠ 0) (s C_const E : k)
    (hR : Squarefree (travelingCurvePoly (charPoly a) κ s C_const E)) :
    let R := travelingCurvePoly (charPoly a) κ s C_const E
    have hdegP : (charPoly a).natDegree = m := charPoly_natDegree_eq ha
    have hdegR : (travelingCurvePoly (charPoly a) κ s C_const E).natDegree = m + 2 :=
      (travelingCurvePoly_natDegree_eq (by omega) hκ s C_const E).trans (by omega)
    let hIrr := irreducible_hyperellipticCurvePoly hR (by omega)
    let := instFieldHyperellipticCurveField hIrr
    IsEllipticFunctionField k (HyperellipticCurveField R) := by
  intro R hdegP hdegR hIrr _
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, -, -, -, hm1_ell, hm2_ell, -⟩ :=
    travelingWave_pgkdv_curve_genus hm1 a ha hκ s C_const E hR
  rcases hm with rfl | rfl
  · exact hm1_ell rfl
  · obtain ⟨U₀, hroot⟩ := IsAlgClosed.exists_root R
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by dsimp [R]; omega)))
    exact hm2_ell ⟨rfl, U₀, hroot⟩

end FieldSetup

end AlgebraicCurveGenus

/-! ### 2. Coincidence of Painlevé and Elliptic Thresholds -/

section ThresholdCoincidence

/-- **Coincidence of Painlevé and elliptic thresholds**: for nonlinear polynomial degree `m ≥ 1`,
the following are equivalent:
1. `m = 1` or `m = 2`;
2. the WTC dominant exponent `wtcDominantExponent m = -2 / m` is a negative integer;
3. the generic traveling-wave curve genus `⌊(m + 1) / 2⌋ = (m + 1) / 2` equals `1`.
Moreover, at `m = 3`, `wtcDominantExponent 3 = -2 / 3` and `(3 + 1) / 2 = 2`. -/
theorem painleve_elliptic_threshold_coincidence {m : ℕ} (hm : 1 ≤ m) :
    ((m = 1 ∨ m = 2) ↔ (∃ n : ℤ, n < 0 ∧ wtcDominantExponent m = (n : ℚ))) ∧
    ((∃ n : ℤ, n < 0 ∧ wtcDominantExponent m = (n : ℚ)) ↔ (m + 1) / 2 = 1) ∧
    ((m = 1 ∨ m = 2) ↔ (m + 1) / 2 = 1) ∧
    (wtcDominantExponent 3 = (-2 / 3 : ℚ) ∧ (3 + 1) / 2 = 2) := by
  have hint : (m = 1 ∨ m = 2) ↔ ∃ n : ℤ, n < 0 ∧ wtcDominantExponent m = (n : ℚ) :=
    (wtc_neg_integer_pole_order_iff hm).symm
  have hgen : (m = 1 ∨ m = 2) ↔ (m + 1) / 2 = 1 := by omega
  refine ⟨hint, hint.symm.trans hgen, hgen, ?_, by decide⟩
  rw [wtcDominantExponent_def]; norm_num

/-- Geometric realization of the Painlevé--elliptic coincidence on the smooth projective
traveling-wave curve `travelingWaveCurve` over `k` (`CharZero k`) and at `m = 3`. -/
theorem painleve_elliptic_geometric_correspondence {k : Type*} [Field k] [CharZero k]
    {m : ℕ} (hm : 1 ≤ m) (a : Fin (m + 1) → k) (ha : a ⟨m, Nat.lt_succ_self m⟩ ≠ 0)
    {κ : k} (hκ : κ ≠ 0) (s C_const E : k)
    (hR : Squarefree (travelingCurvePoly (charPoly a) κ s C_const E)) :
    let R := travelingCurvePoly (charPoly a) κ s C_const E
    have hdegP : (charPoly a).natDegree = m := charPoly_natDegree_eq ha
    have hdegR : R.natDegree = m + 2 :=
      (travelingCurvePoly_natDegree_eq (by omega) hκ s C_const E).trans (by omega)
    have hdeg1 : 1 ≤ R.natDegree := by omega
    let hIrr := irreducible_hyperellipticCurvePoly hR hdeg1
    let := instFieldHyperellipticCurveField hIrr
    have := hyperellipticStalkDVR hR hdeg1
    have := hyperellipticIsProper hR hdeg1
    have := hyperellipticCohomologyFD hR hdeg1
    ((m = 1 ∨ m = 2) ↔ (∃ n : ℤ, n < 0 ∧ wtcDominantExponent m = (n : ℚ))) ∧
      ((∃ n : ℤ, n < 0 ∧ wtcDominantExponent m = (n : ℚ)) ↔
        (travelingWaveCurve hR hdeg1).genus k = 1) ∧
      ((m = 1 ∨ m = 2) ↔ (travelingWaveCurve hR hdeg1).genus k = 1) ∧
      (m = 3 →
        wtcDominantExponent m = (-2 / 3 : ℚ) ∧ (travelingWaveCurve hR hdeg1).genus k = 2) := by
  intro R hdegP hdegR hdeg1 hIrr _ _ _ _
  obtain ⟨hgm, -⟩ := travelingWaveCurve_genus_eq (two_ne_zero : (2 : k) ≠ 0) hR hdeg1
  have hgm' : (travelingWaveCurve hR hdeg1).genus k = (m + 1) / 2 := by
    rw [hgm, hdegR]; omega
  obtain ⟨h1, h2, h3, h4⟩ := painleve_elliptic_threshold_coincidence hm
  refine ⟨h1, ?_, ?_, ?_⟩
  · simpa only [hgm'] using h2
  · simpa only [hgm'] using h3
  · intro hm3
    refine ⟨?_, ?_⟩
    · rw [hm3]; exact h4.1
    · rw [hgm', hm3]

end ThresholdCoincidence

/-! ### 3. Repeated-Root Genus Degeneration -/

section RepeatedRootDegeneration

section FieldDegeneration

variable {k : Type*} [Field k]

/-- Birational `RatFunc k`-algebra isomorphism between the function fields of `Y^2 = Q(U)^2 R₀(U)`
and `Y₀^2 = R₀(U)` for `Q ≠ 0`, given by `Y ↦ Q(U) Y₀`. -/
def hyperellipticCurveFieldEquivOfSqMul (Q R₀ : Polynomial k) (hQ : Q ≠ 0) :
    HyperellipticCurveField (Q ^ 2 * R₀) ≃ₐ[RatFunc k] HyperellipticCurveField R₀ := by
  let q : RatFunc k := algebraMap k[X] (RatFunc k) Q
  have hq : q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  let f := hyperellipticCurvePoly (Q ^ 2 * R₀)
  let f₀ := hyperellipticCurvePoly R₀
  let y₀ : HyperellipticCurveField R₀ := hyperellipticCurveY R₀
  let y : HyperellipticCurveField (Q ^ 2 * R₀) := hyperellipticCurveY (Q ^ 2 * R₀)
  let ι : RatFunc k →ₐ[RatFunc k] HyperellipticCurveField R₀ :=
    Algebra.ofId (RatFunc k) (HyperellipticCurveField R₀)
  let ι₀ : RatFunc k →ₐ[RatFunc k] HyperellipticCurveField (Q ^ 2 * R₀) :=
    Algebra.ofId (RatFunc k) (HyperellipticCurveField (Q ^ 2 * R₀))
  have heval1 : Polynomial.eval₂ ι (q • y₀) f = 0 := by
    simp only [f, hyperellipticCurvePoly_def, eval₂_sub, eval₂_X_pow, eval₂_C]
    change (q • y₀) ^ 2 - algebraMap (RatFunc k) (HyperellipticCurveField R₀)
      (algebraMap k[X] (RatFunc k) (Q ^ 2 * R₀)) = 0
    rw [Algebra.smul_def, mul_pow, ← map_pow, hyperellipticCurveY_sq]
    have hmap : algebraMap k[X] (RatFunc k) (Q ^ 2 * R₀) =
        q ^ 2 * algebraMap k[X] (RatFunc k) R₀ := by simp [q]
    rw [hmap, map_mul, map_pow, sub_self]
  have heval2 : Polynomial.eval₂ ι₀ (q⁻¹ • y) f₀ = 0 := by
    simp only [f₀, hyperellipticCurvePoly_def, eval₂_sub, eval₂_X_pow, eval₂_C]
    change (q⁻¹ • y) ^ 2 - algebraMap (RatFunc k) (HyperellipticCurveField (Q ^ 2 * R₀))
      (algebraMap k[X] (RatFunc k) R₀) = 0
    rw [Algebra.smul_def, mul_pow, ← map_pow, hyperellipticCurveY_sq]
    have hmap : algebraMap (RatFunc k) (HyperellipticCurveField (Q ^ 2 * R₀))
        (algebraMap k[X] (RatFunc k) (Q ^ 2 * R₀)) =
        algebraMap (RatFunc k) (HyperellipticCurveField (Q ^ 2 * R₀)) q ^ 2 *
          algebraMap (RatFunc k) (HyperellipticCurveField (Q ^ 2 * R₀))
            (algebraMap k[X] (RatFunc k) R₀) := by
      simp only [map_mul, map_pow, q]
    rw [hmap, ← mul_assoc, ← map_pow, ← map_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hq), map_one, one_mul, sub_self]
  refine AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom f ι (q • y₀) heval1)
    (AdjoinRoot.liftAlgHom f₀ ι₀ (q⁻¹ • y) heval2) ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    change AdjoinRoot.liftAlgHom f ι (q • y₀) heval1
      (AdjoinRoot.liftAlgHom f₀ ι₀ (q⁻¹ • y) heval2 (AdjoinRoot.root f₀)) = AdjoinRoot.root f₀
    rw [AdjoinRoot.liftAlgHom_root, map_smul]
    dsimp only [y]
    rw [hyperellipticCurveY_def, AdjoinRoot.liftAlgHom_root, smul_smul,
      inv_mul_cancel₀ hq, one_smul]
    rfl
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    change AdjoinRoot.liftAlgHom f₀ ι₀ (q⁻¹ • y) heval2
      (AdjoinRoot.liftAlgHom f ι (q • y₀) heval1 (AdjoinRoot.root f)) = AdjoinRoot.root f
    rw [AdjoinRoot.liftAlgHom_root, map_smul]
    dsimp only [y₀]
    rw [hyperellipticCurveY_def, AdjoinRoot.liftAlgHom_root, smul_smul,
      mul_inv_cancel₀ hq, one_smul]
    rfl

/-- **Repeated-root genus reduction**: if `R = Q^2 * R₀` (`Q ≠ 0`, `R₀` squarefree,
`1 ≤ R₀.natDegree`) away from characteristic two, then both `HyperellipticCurveField R` and its
smooth projective two-chart curve model have genus `(R₀.natDegree - 1) / 2`. -/
theorem genus_eq_of_sq_mul (h2 : (2 : k) ≠ 0) {Q R₀ : Polynomial k}
    (hQ : Q ≠ 0) (hR₀ : Squarefree R₀) (hdeg₀ : 1 ≤ R₀.natDegree) :
    let R := Q ^ 2 * R₀
    let hIrr := irreducible_hyperellipticCurvePoly_of_sq_mul hQ hR₀ hdeg₀
    let := instFieldHyperellipticCurveField hIrr
    have hF : IsFunctionField k (HyperellipticCurveField R) :=
      isFunctionField_hyperellipticCurveField hIrr
    have hx : hyperellipticCurveX R ≠ 0 := hyperellipticCurveX_ne_zero hIrr
    have hxt : Transcendental k (hyperellipticCurveX R) := transcendental_hyperellipticCurveX hIrr
    have : ∀ p : CodimensionOnePoint (twoChartModel hF hx),
        IsDiscreteValuationRing ((twoChartModel hF hx).presheaf.stalk (p : twoChartModel hF hx)) :=
      fun p ↦ CodimensionOnePoint.isDiscreteValuationRing_stalk p
    have := twoChartModel.isProper (hF := hF) (hx := hx)
    have := finiteDimensional_cohomology_one_trivial_of_isProper k
      (X := twoChartModel hF hx) (twoChartModel.topologicalKrullDim_eq_one hxt)
    (twoChartModel hF hx).genus k = (R₀.natDegree - 1) / 2 ∧
      genus k (HyperellipticCurveField R) = (R₀.natDegree - 1) / 2 := by
  intro R hIrr _ hF hx hxt _ _ _
  have hIrr₀ := irreducible_hyperellipticCurvePoly hR₀ hdeg₀
  let := instFieldHyperellipticCurveField hIrr₀
  let e : HyperellipticCurveField R ≃ₐ[k] HyperellipticCurveField R₀ :=
    (hyperellipticCurveFieldEquivOfSqMul Q R₀ hQ).restrictScalars k
  have hgF₀ : genus k (HyperellipticCurveField R₀) = (R₀.natDegree - 1) / 2 :=
    genus_eq_of_sq_eq h2 hR₀ (Nat.zero_lt_of_lt hdeg₀)
      (adjoin_hyperellipticCurveY_eq_top hIrr₀) (hyperellipticCurveY_sq R₀)
  have hgF : genus k (HyperellipticCurveField R) = (R₀.natDegree - 1) / 2 :=
    (genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes).symm.trans hgF₀
  have hex₀ := isIntegrallyClosedIn_hyperellipticCurveField h2 hR₀ hdeg₀
  have hex : IsIntegrallyClosedIn k (HyperellipticCurveField R) := by
    rw [isIntegrallyClosedIn_iff] at hex₀ ⊢
    refine ⟨FaithfulSMul.algebraMap_injective k (HyperellipticCurveField R), fun {x} hxint ↦ ?_⟩
    have hxe : IsIntegral k (e x) := hxint.map e.toAlgHom
    obtain ⟨c, hc⟩ := hex₀.2 hxe
    refine ⟨c, e.injective ?_⟩
    rw [AlgEquiv.commutes, hc]
  have hgm : (twoChartModel hF hx).genus k = genus k (HyperellipticCurveField R) :=
    twoChartModel.genus_eq_genus hxt hex
  exact ⟨hgm.trans hgF, hgF⟩

/-- When `R = Q^2 * R₀` has degree `m + 2` (`1 ≤ m`) with a repeated factor `Q`
(`1 ≤ Q.natDegree`), the geometric genus satisfies `(R₀.natDegree - 1) / 2 < (m + 1) / 2`
unconditionally for `1 ≤ m` and `1 ≤ Q.natDegree`. -/
theorem genus_drop_of_repeated_root {m : ℕ} (hm : 1 ≤ m) {Q R₀ : Polynomial k}
    (hQdeg : 1 ≤ Q.natDegree) (hdeg : (Q ^ 2 * R₀).natDegree = m + 2) :
    (R₀.natDegree - 1) / 2 < (m + 1) / 2 := by
  have hQ : Q ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hQdeg; omega
  have hR₀ : R₀ ≠ 0 := fun h ↦ by rw [h, mul_zero, natDegree_zero] at hdeg; omega
  have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
  rw [natDegree_mul hQ2 hR₀, natDegree_pow] at hdeg
  omega

example : ((X ^ 3 + X : Polynomial ℝ).natDegree - 1) / 2 < (3 + 1) / 2 := by
  have hdeg₀ : (X ^ 3 + X : Polynomial ℝ).natDegree = 3 := by compute_degree!
  have hR₀ : (X ^ 3 + X : Polynomial ℝ) ≠ 0 := fun h ↦ by
    rw [h, natDegree_zero] at hdeg₀
    omega
  refine genus_drop_of_repeated_root (m := 3) (by decide)
    (Q := (X : Polynomial ℝ)) (R₀ := (X ^ 3 + X : Polynomial ℝ))
    (by rw [natDegree_X]) ?_
  rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hR₀, natDegree_pow, natDegree_X, hdeg₀]

end FieldDegeneration

private noncomputable def hyperellipticCurveFieldEquivOfEq {k : Type*} [Field k]
    {R₁ R₂ : Polynomial k} (h : R₁ = R₂)
    (hIrr₁ : Irreducible (hyperellipticCurvePoly R₁))
    (hIrr₂ : Irreducible (hyperellipticCurvePoly R₂)) :
    let _ := instFieldHyperellipticCurveField hIrr₁
    let _ := instFieldHyperellipticCurveField hIrr₂
    HyperellipticCurveField R₁ ≃ₐ[k] HyperellipticCurveField R₂ := by
  subst h
  exact AlgEquiv.refl

/-- **Explicit degree-3 pgKdV witness with genus-one traveling-wave curve**: for the cubic
characteristic speed `P(u) = -6 u - 20 u^3` (`m = 3`, WTC exponent `p = -2 / 3`, generic genus
`2`), taking `κ = 2`, `s = 0`, `C = 0`, `E = 0` gives `R₅(U) = U^2 (U^3 + U)`, whose smooth
projective traveling-wave curve over `ℝ` has genus `1` (elliptic). -/
theorem cubic_pgkdv_elliptic_degeneration_witness :
    let P : Polynomial ℝ := C (-6) * X ^ 1 + C (-20) * X ^ 3
    let R := travelingCurvePoly P 2 0 0 0
    let Q : Polynomial ℝ := X
    let R₀ : Polynomial ℝ := X ^ 3 + X
    have hQ : Q ≠ 0 := X_ne_zero
    have hR₀ : Squarefree R₀ := by
      have hsep : Separable R₀ := by
        rw [separable_def']
        refine ⟨C (-9 / 2 : ℝ) * X, C (3 / 2 : ℝ) * X ^ 2 + 1, ?_⟩
        apply Polynomial.funext
        intro u
        simp only [R₀, derivative_add, derivative_X_pow, derivative_X, eval_add, eval_mul,
          eval_C, eval_X, eval_pow, eval_one, Nat.cast_ofNat]
        ring
      exact hsep.squarefree
    have hdeg₀ : 1 ≤ R₀.natDegree := by
      have h3 : R₀.natDegree = 3 := by dsimp only [R₀]; compute_degree!
      omega
    have hRfac : R = Q ^ 2 * R₀ := by
      dsimp only [R, P, Q, R₀]
      rw [travelingCurvePoly_def, travelingPotential_def]
      simp only [superPotentialPoly_add, superPotentialPoly_C_mul, superPotentialPoly_X_pow]
      apply Polynomial.funext
      intro u
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, Nat.cast_ofNat]
      ring
    let hIrr := hRfac ▸ irreducible_hyperellipticCurvePoly_of_sq_mul hQ hR₀ hdeg₀
    let := instFieldHyperellipticCurveField hIrr
    have hF : IsFunctionField ℝ (HyperellipticCurveField R) :=
      isFunctionField_hyperellipticCurveField hIrr
    have hx : hyperellipticCurveX R ≠ 0 := hyperellipticCurveX_ne_zero hIrr
    have hxt : Transcendental ℝ (hyperellipticCurveX R) := transcendental_hyperellipticCurveX hIrr
    have : ∀ p : CodimensionOnePoint (twoChartModel hF hx),
        IsDiscreteValuationRing ((twoChartModel hF hx).presheaf.stalk (p : twoChartModel hF hx)) :=
      fun p ↦ CodimensionOnePoint.isDiscreteValuationRing_stalk p
    have := twoChartModel.isProper (hF := hF) (hx := hx)
    have := finiteDimensional_cohomology_one_trivial_of_isProper ℝ
      (X := twoChartModel hF hx) (twoChartModel.topologicalKrullDim_eq_one hxt)
    P.natDegree = 3 ∧
      wtcDominantExponent 3 = (-2 / 3 : ℚ) ∧
      R.natDegree = 5 ∧
      (twoChartModel hF hx).genus ℝ = 1 ∧
      genus ℝ (HyperellipticCurveField R) = 1 := by
  intro P R Q R₀ hQ hR₀ hdeg₀ hRfac hIrr _ hF hx hxt _ _ _
  have hPdeg : P.natDegree = 3 := by dsimp only [P]; compute_degree!
  have hRdeg : R.natDegree = 5 := by
    have h := travelingCurvePoly_natDegree_eq (by omega : 1 ≤ P.natDegree)
      (by norm_num : (2 : ℝ) ≠ 0) 0 0 0
    change R.natDegree = P.natDegree + 2 at h
    omega
  have h3 : R₀.natDegree = 3 := by dsimp only [R₀]; compute_degree!
  have hIrr₁ := irreducible_hyperellipticCurvePoly_of_sq_mul hQ hR₀ hdeg₀
  have hIrr₀ := irreducible_hyperellipticCurvePoly hR₀ hdeg₀
  let := instFieldHyperellipticCurveField hIrr₁
  let := instFieldHyperellipticCurveField hIrr₀
  let e₁ : HyperellipticCurveField R ≃ₐ[ℝ] HyperellipticCurveField (Q ^ 2 * R₀) :=
    hyperellipticCurveFieldEquivOfEq hRfac hIrr hIrr₁
  let e₂ : HyperellipticCurveField (Q ^ 2 * R₀) ≃ₐ[ℝ] HyperellipticCurveField R₀ :=
    (hyperellipticCurveFieldEquivOfSqMul Q R₀ hQ).restrictScalars ℝ
  let e : HyperellipticCurveField R ≃ₐ[ℝ] HyperellipticCurveField R₀ := e₁.trans e₂
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hgF₀ : genus ℝ (HyperellipticCurveField R₀) = 1 := by
    have h := genus_eq_of_sq_eq h2 hR₀ (Nat.zero_lt_of_lt hdeg₀)
      (adjoin_hyperellipticCurveY_eq_top hIrr₀) (hyperellipticCurveY_sq R₀)
    rw [h3] at h
    exact h
  have hgF : genus ℝ (HyperellipticCurveField R) = 1 :=
    (genus_eq_of_ringEquiv (RingEquiv.refl ℝ) e.toRingEquiv e.commutes).symm.trans hgF₀
  have hex₀ := isIntegrallyClosedIn_hyperellipticCurveField h2 hR₀ hdeg₀
  have hex : IsIntegrallyClosedIn ℝ (HyperellipticCurveField R) := by
    rw [isIntegrallyClosedIn_iff] at hex₀ ⊢
    refine ⟨FaithfulSMul.algebraMap_injective ℝ (HyperellipticCurveField R), fun {x} hxint ↦ ?_⟩
    have hxe : IsIntegral ℝ (e x) := hxint.map e.toAlgHom
    obtain ⟨c, hc⟩ := hex₀.2 hxe
    refine ⟨c, e.injective ?_⟩
    rw [AlgEquiv.commutes, hc]
  have hgm : (twoChartModel hF hx).genus ℝ = genus ℝ (HyperellipticCurveField R) :=
    twoChartModel.genus_eq_genus hxt hex
  exact ⟨hPdeg, by rw [wtcDominantExponent_def]; norm_num, hRdeg, hgm.trans hgF, hgF⟩

end RepeatedRootDegeneration

end Papers.arxiv_2609_12006

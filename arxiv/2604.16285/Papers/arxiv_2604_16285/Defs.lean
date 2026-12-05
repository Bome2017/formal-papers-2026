module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter T. J. Bradshaw, Marcus Gouveia, Jonte
   R. Hance, "How to unitarily map between any two pure states with a single closed-form
   exponential", arXiv:2604.16285 (v1), https://arxiv.org/abs/2604.16285. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.TangentLieAlgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for Singly-Generated Unitary Exponentials

Recalls and instantiates the canonical `PaperLib` carriers and algebraic API for the unitary
generator `t(a; b)` on an arbitrary (not necessarily complete) complex inner product space, its
real quadratic invariants, annihilating polynomials, and spectral projection operators.

## Main declarations

- `Papers.«arxiv-2604.16285».IsAntiHermitian`: anti-Hermitian predicate on bounded linear
  endomorphisms (recalled from `InnerProductSpace.IsAntiHermitian`).
- `Papers.«arxiv-2604.16285».unitaryLieSubmodule`: the real submodule of anti-Hermitian operators.
- `Papers.«arxiv-2604.16285».unitaryLieSubalgebra`,
  `Papers.«arxiv-2604.16285».coe_unitaryLieSubalgebra_bracket`: the real Lie subalgebra of
  anti-Hermitian operators under operator commutator.
- `Papers.«arxiv-2604.16285».unitaryGenerator`: the rank-two anti-Hermitian generator
  `t(a; b) c = ⟪a, c⟫_ℂ • b - ⟪b, c⟫_ℂ • a`.
- `Papers.«arxiv-2604.16285».metricG`, `Papers.«arxiv-2604.16285».symplecticForm`,
  `Papers.«arxiv-2604.16285».bigInnerSq`, `Papers.«arxiv-2604.16285».bigInner`,
  `Papers.«arxiv-2604.16285».bigMetricSq`, `Papers.«arxiv-2604.16285».bigMetric`: the paper's
  real invariants `g`, `ω`, `H²`, `H`, `G²`, `G`.
- `Papers.«arxiv-2604.16285».eigOne`, `Papers.«arxiv-2604.16285».eigTwo`,
  `Papers.«arxiv-2604.16285».quadFactorPoly`, `Papers.«arxiv-2604.16285».annihilatingPoly`,
  `Papers.«arxiv-2604.16285».edgeLinearPoly`, `Papers.«arxiv-2604.16285».edgeAnnihilatingPoly`,
  `Papers.«arxiv-2604.16285».edgePrintedPoly`: characteristic eigenvalues and polynomials.
- `Papers.«arxiv-2604.16285».projZero`, `Papers.«arxiv-2604.16285».projOne`,
  `Papers.«arxiv-2604.16285».projTwo`, `Papers.«arxiv-2604.16285».edgeProjZero`,
  `Papers.«arxiv-2604.16285».edgeProjOne`: Lagrange spectral projectors in both regimes.

## Source correspondence

Formalizes the definitions in Sections 2–4 of Bradshaw, Gouveia, and Hance (`arXiv:2604.16285v1`,
`main.tex`, labels `sec:hilbert`, `sec:gen`, `sec:min-pol`).

## Formalization notes

None in this module; see `Papers/arxiv-2604.16285/README.md` (`## Formalization Notes`) and
downstream modules for source notes (`edgePrintedPoly` records the literal printed expression
from `main.tex:155`, eq. (16)).
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace Polynomial
open scoped ComplexConjugate

section LieAndGenerators

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `T : H →L[ℂ] H` is anti-Hermitian if `⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ` for all
`x, y : H` (recalled from `InnerProductSpace.IsAntiHermitian`). -/
abbrev IsAntiHermitian := @InnerProductSpace.IsAntiHermitian

theorem isAntiHermitian_def (T : H →L[ℂ] H) :
    IsAntiHermitian T ↔ ∀ x y : H, ⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ :=
  InnerProductSpace.isAntiHermitian_def T

theorem isAntiHermitian_zero : IsAntiHermitian (0 : H →L[ℂ] H) :=
  InnerProductSpace.isAntiHermitian_zero

theorem IsAntiHermitian.add {S T : H →L[ℂ] H}
    (hS : IsAntiHermitian S) (hT : IsAntiHermitian T) :
    IsAntiHermitian (S + T) :=
  InnerProductSpace.IsAntiHermitian.add hS hT

theorem IsAntiHermitian.smul_real {r : ℝ} {T : H →L[ℂ] H} (hT : IsAntiHermitian T) :
    IsAntiHermitian (r • T) :=
  InnerProductSpace.IsAntiHermitian.smul_real hT

theorem IsAntiHermitian.neg {T : H →L[ℂ] H} (hT : IsAntiHermitian T) :
    IsAntiHermitian (-T) :=
  InnerProductSpace.IsAntiHermitian.neg hT

theorem IsAntiHermitian.commutator {S T : H →L[ℂ] H}
    (hS : IsAntiHermitian S) (hT : IsAntiHermitian T) :
    IsAntiHermitian (S.comp T - T.comp S) :=
  InnerProductSpace.IsAntiHermitian.commutator hS hT

/-- Scoped Lie ring structure on `H →L[ℂ] H` from composition multiplication. -/
scoped instance instLieRingCLM : LieRing (H →L[ℂ] H) :=
  InnerProductSpace.instLieRingCLM

/-- Scoped real Lie algebra structure on `H →L[ℂ] H`. -/
noncomputable scoped instance instLieAlgebraCLM : LieAlgebra ℝ (H →L[ℂ] H) :=
  InnerProductSpace.instLieAlgebraCLM

end

/-- The real vector subspace of anti-Hermitian continuous linear endomorphisms of `H`. -/
abbrev unitaryLieSubmodule := @InnerProductSpace.unitaryLieSubmodule

/-- The real Lie subalgebra of anti-Hermitian operators on `H` under commutator. -/
noncomputable abbrev unitaryLieSubalgebra := @InnerProductSpace.unitaryLieSubalgebra

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mem_unitaryLieSubmodule_iff {T : H →L[ℂ] H} :
    T ∈ unitaryLieSubmodule H ↔ IsAntiHermitian T :=
  InnerProductSpace.mem_unitaryLieSubmodule_iff

theorem mem_unitaryLieSubalgebra_iff {T : H →L[ℂ] H} :
    T ∈ unitaryLieSubalgebra H ↔ IsAntiHermitian T :=
  InnerProductSpace.mem_unitaryLieSubalgebra_iff

theorem coe_unitaryLieSubalgebra_bracket (S T : H →L[ℂ] H) :
    ⁅S, T⁆ = S.comp T - T.comp S :=
  InnerProductSpace.coe_unitaryLieSubalgebra_bracket S T

/-- The elementary anti-Hermitian generator `t(a; b) : H →L[ℂ] H` given on `c : H` by
`⟪a, c⟫_ℂ • b - ⟪b, c⟫_ℂ • a`. -/
noncomputable abbrev unitaryGenerator := @InnerProductSpace.unitaryGenerator

theorem unitaryGenerator_def (a b : H) :
    unitaryGenerator a b = rankOne ℂ b a - rankOne ℂ a b :=
  InnerProductSpace.unitaryGenerator_def a b

theorem unitaryGenerator_apply (a b c : H) :
    unitaryGenerator a b c = ⟪a, c⟫_ℂ • b - ⟪b, c⟫_ℂ • a :=
  InnerProductSpace.unitaryGenerator_apply a b c

end

end LieAndGenerators

section Invariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real inner-product metric component `g(a, b) = (⟪b, a⟫_ℂ + ⟪a, b⟫_ℂ) / 2 = re ⟪a, b⟫_ℂ`. -/
abbrev metricG := @InnerProductSpace.metricG

theorem metricG_def (a b : H) : metricG a b = Complex.re ⟪a, b⟫_ℂ :=
  InnerProductSpace.metricG_def a b

theorem metricG_symm (a b : H) : metricG a b = metricG b a := by
  rw [metricG_def, metricG_def]
  simpa using inner_re_symm (𝕜 := ℂ) a b

theorem metricG_self (a : H) : metricG a a = ‖a‖ ^ 2 :=
  InnerProductSpace.metricG_self a

theorem metricG_eq_half_sum (a b : H) :
    (metricG a b : ℂ) = (⟪b, a⟫_ℂ + ⟪a, b⟫_ℂ) / 2 := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext
  · simp [metricG_def, hre]
  · simp [him]

/-- The real symplectic invariant `ω(a, b) = (⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ) / (2i) = im ⟪b, a⟫_ℂ`. -/
abbrev symplecticForm := @InnerProductSpace.symplecticForm

theorem symplecticForm_def (a b : H) : symplecticForm a b = Complex.im ⟪b, a⟫_ℂ :=
  InnerProductSpace.symplecticForm_def a b

theorem symplecticForm_antisymm (a b : H) : symplecticForm b a = -symplecticForm a b := by
  rw [symplecticForm_def, symplecticForm_def]
  simpa using inner_im_symm (𝕜 := ℂ) a b

theorem symplecticForm_self (a : H) : symplecticForm a a = 0 :=
  InnerProductSpace.symplecticForm_self a

theorem symplecticForm_eq_div_two_I (a b : H) :
    (symplecticForm a b : ℂ) = (⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ) / (2 * Complex.I) := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext
  · simp [symplecticForm_def, Complex.div_re, him]
    ring
  · simp [Complex.div_im, hre]

theorem inner_eq_metricG_sub_I_mul_symplecticForm (a b : H) :
    ⟪a, b⟫_ℂ = (metricG a b : ℂ) - Complex.I * (symplecticForm a b : ℂ) := by
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext
  · simp [metricG_def]
  · simp [symplecticForm_def, him]

theorem inner_eq_metricG_add_I_mul_symplecticForm (a b : H) :
    ⟪b, a⟫_ℂ = (metricG a b : ℂ) + Complex.I * (symplecticForm a b : ℂ) := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  apply Complex.ext
  · simp [metricG_def, hre]
  · simp [symplecticForm_def]

/-- The squared area-like invariant `H(a, b)² = ‖a‖² ‖b‖² - ‖⟪a, b⟫_ℂ‖²`. -/
noncomputable abbrev bigInnerSq := @InnerProductSpace.bigInnerSq

theorem bigInnerSq_def (a b : H) :
    bigInnerSq a b = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2 :=
  InnerProductSpace.bigInnerSq_def a b

theorem bigInnerSq_symm (a b : H) : bigInnerSq b a = bigInnerSq a b := by
  simp [bigInnerSq_def, norm_inner_symm, mul_comm]

theorem bigInnerSq_self (a : H) : bigInnerSq a a = 0 :=
  InnerProductSpace.bigInnerSq_self a

theorem bigInnerSq_eq_inner (a b : H) :
    (bigInnerSq a b : ℂ) = ⟪a, a⟫_ℂ * ⟪b, b⟫_ℂ - ⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ := by
  have ha : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp
  have hb : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [bigInnerSq_def, ha, hb, ← inner_conj_symm b a, Complex.mul_conj', norm_inner_symm]
  push_cast
  ring

theorem bigInnerSq_nonneg (a b : H) : 0 ≤ bigInnerSq a b :=
  InnerProductSpace.bigInnerSq_nonneg a b

/-- The nonnegative invariant `H(a, b) = √(‖a‖² ‖b‖² - ‖⟪a, b⟫_ℂ‖²)`. -/
noncomputable abbrev bigInner := @InnerProductSpace.bigInner

theorem bigInner_def (a b : H) : bigInner a b = Real.sqrt (bigInnerSq a b) :=
  InnerProductSpace.bigInner_def a b

theorem bigInner_nonneg (a b : H) : 0 ≤ bigInner a b :=
  InnerProductSpace.bigInner_nonneg a b

theorem bigInner_sq (a b : H) : bigInner a b ^ 2 = bigInnerSq a b :=
  InnerProductSpace.bigInner_sq a b

theorem bigInner_symm (a b : H) : bigInner b a = bigInner a b := by
  rw [bigInner_def, bigInner_def, bigInnerSq_symm]

theorem bigInner_self (a : H) : bigInner a a = 0 :=
  InnerProductSpace.bigInner_self a

/-- The squared normalization invariant `G(a, b)² = H(a, b)² + ω(a, b)²`. -/
noncomputable abbrev bigMetricSq := @InnerProductSpace.bigMetricSq

theorem bigMetricSq_def (a b : H) :
    bigMetricSq a b = bigInnerSq a b + symplecticForm a b ^ 2 :=
  InnerProductSpace.bigMetricSq_def a b

theorem bigMetricSq_symm (a b : H) : bigMetricSq b a = bigMetricSq a b := by
  rw [bigMetricSq_def, bigMetricSq_def, bigInnerSq_symm, symplecticForm_antisymm, neg_sq]

theorem bigMetricSq_nonneg (a b : H) : 0 ≤ bigMetricSq a b :=
  InnerProductSpace.bigMetricSq_nonneg a b

theorem bigMetricSq_eq_norm_sq_sub_metricG_sq (a b : H) :
    bigMetricSq a b = ‖a‖ ^ 2 * ‖b‖ ^ 2 - metricG a b ^ 2 := by
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  rw [bigMetricSq_def, bigInnerSq_def, metricG_def, symplecticForm_def]
  have hnorm : ‖⟪a, b⟫_ℂ‖ ^ 2 = (⟪a, b⟫_ℂ).re ^ 2 + (⟪a, b⟫_ℂ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm, him, neg_sq]
  ring

/-- The nonnegative normalization invariant `G(a, b) = √(H(a, b)² + ω(a, b)²)`. -/
noncomputable abbrev bigMetric := @InnerProductSpace.bigMetric

theorem bigMetric_def (a b : H) : bigMetric a b = Real.sqrt (bigMetricSq a b) :=
  InnerProductSpace.bigMetric_def a b

theorem bigMetric_nonneg (a b : H) : 0 ≤ bigMetric a b :=
  InnerProductSpace.bigMetric_nonneg a b

theorem bigMetric_sq (a b : H) : bigMetric a b ^ 2 = bigMetricSq a b :=
  InnerProductSpace.bigMetric_sq a b

theorem bigMetric_symm (a b : H) : bigMetric b a = bigMetric a b := by
  rw [bigMetric_def, bigMetric_def, bigMetricSq_symm]

end Invariants

section PolynomialsAndProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Nonzero eigenvalue `λ₁(a, b) = -i(G(a, b) + ω(a, b))` of `t(a; b)`. -/
noncomputable abbrev eigOne := @InnerProductSpace.eigOne

theorem eigOne_def (a b : H) :
    eigOne a b = -Complex.I * ((bigMetric a b : ℂ) + (symplecticForm a b : ℂ)) :=
  InnerProductSpace.eigOne_def a b

/-- Nonzero eigenvalue `λ₂(a, b) = i(G(a, b) - ω(a, b))` of `t(a; b)`. -/
noncomputable abbrev eigTwo := @InnerProductSpace.eigTwo

theorem eigTwo_def (a b : H) :
    eigTwo a b = Complex.I * ((bigMetric a b : ℂ) - (symplecticForm a b : ℂ)) :=
  InnerProductSpace.eigTwo_def a b

/-- Quadratic factor `x² + 2iωx + H²` of the annihilating cubic for `t(a; b)`. -/
noncomputable abbrev quadFactorPoly := @InnerProductSpace.quadFactorPoly

theorem quadFactorPoly_def (a b : H) :
    quadFactorPoly a b =
      X ^ 2 + C (2 * Complex.I * (symplecticForm a b : ℂ)) * X + C (bigInnerSq a b : ℂ) :=
  InnerProductSpace.quadFactorPoly_def a b

/-- Cubic annihilating polynomial `x(x² + 2iωx + H²)` for `t(a; b)`. -/
noncomputable abbrev annihilatingPoly := @InnerProductSpace.annihilatingPoly

theorem annihilatingPoly_def (a b : H) :
    annihilatingPoly a b = X * quadFactorPoly a b :=
  InnerProductSpace.annihilatingPoly_def a b

/-- Linear factor `x + 2iω` for `t(a; b)` in the collinear regime `H = 0`. -/
noncomputable abbrev edgeLinearPoly := @InnerProductSpace.edgeLinearPoly

theorem edgeLinearPoly_def (a b : H) :
    edgeLinearPoly a b = X + C (2 * Complex.I * (symplecticForm a b : ℂ)) :=
  InnerProductSpace.edgeLinearPoly_def a b

/-- Quadratic annihilating polynomial `x(x + 2iω)` for `t(a; b)` when `H = 0`. -/
noncomputable abbrev edgeAnnihilatingPoly := @InnerProductSpace.edgeAnnihilatingPoly

theorem edgeAnnihilatingPoly_def (a b : H) :
    edgeAnnihilatingPoly a b = X * edgeLinearPoly a b :=
  InnerProductSpace.edgeAnnihilatingPoly_def a b

/-- Literal polynomial `x(x + 2iωx)` printed in the source paper for the collinear regime. -/
noncomputable def edgePrintedPoly (a b : H) : ℂ[X] :=
  X * (X + C (2 * Complex.I * (symplecticForm a b : ℂ)) * X)

theorem edgePrintedPoly_def (a b : H) :
    edgePrintedPoly a b = X * (X + C (2 * Complex.I * (symplecticForm a b : ℂ)) * X) := by
  rw [edgePrintedPoly]

/-- Spectral projector `Π₀` onto the `0`-eigenspace in the non-collinear regime `H ≠ 0`. -/
noncomputable abbrev projZero := @InnerProductSpace.projZero

theorem projZero_def (a b : H) :
    projZero a b = (eigOne a b * eigTwo a b)⁻¹ •
      ((unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H).comp
        (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H)) :=
  InnerProductSpace.projZero_def a b

/-- Spectral projector `Π₁` onto the `λ₁`-eigenspace in the non-collinear regime `H ≠ 0`. -/
noncomputable abbrev projOne := @InnerProductSpace.projOne

theorem projOne_def (a b : H) :
    projOne a b = (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ •
      ((unitaryGenerator a b).comp
        (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H)) :=
  InnerProductSpace.projOne_def a b

/-- Spectral projector `Π₂` onto the `λ₂`-eigenspace in the non-collinear regime `H ≠ 0`. -/
noncomputable abbrev projTwo := @InnerProductSpace.projTwo

theorem projTwo_def (a b : H) :
    projTwo a b = (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ •
      ((unitaryGenerator a b).comp
        (unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H)) :=
  InnerProductSpace.projTwo_def a b

/-- Spectral projector `Π'₀` onto the `0`-eigenspace in the collinear regime
`H = 0, t(a; b) ≠ 0`. -/
noncomputable abbrev edgeProjZero := @InnerProductSpace.edgeProjZero

theorem edgeProjZero_def (a b : H) :
    edgeProjZero a b = (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ •
      (unitaryGenerator a b + (2 * Complex.I * (symplecticForm a b : ℂ)) •
        ContinuousLinearMap.id ℂ H) :=
  InnerProductSpace.edgeProjZero_def a b

/-- Spectral projector `Π'₁` onto the `-2iω`-eigenspace in the collinear regime. -/
noncomputable abbrev edgeProjOne := @InnerProductSpace.edgeProjOne

theorem edgeProjOne_def (a b : H) :
    edgeProjOne a b =
      (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ • unitaryGenerator a b :=
  InnerProductSpace.edgeProjOne_def a b

end PolynomialsAndProjectors

end Papers.arxiv_2604_16285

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

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Basis
public import PaperLib.LinearAlgebra.QuantumInformation.TangentLieAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2604_16285.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Hilbert Space Preliminaries and Unitary Generators

Formalizes the abstract Hilbert space properties, unitary and anti-Hermitian operator
characterizations, algebraic properties of the unitary generator `t(a; b)`, its vanishing
criterion, commutator identity, and the finite-dimensional `n ^ 2` real basis and Lie algebra
isomorphism with skew-Hermitian matrices under standard Lean axioms, recalling the canonical
`PaperLib` API.

## Main declarations

- `Papers.«arxiv-2604.16285».inner_sesquilinear`,
  `Papers.«arxiv-2604.16285».cauchy_schwarz_inner`,
  `Papers.«arxiv-2604.16285».cauchy_schwarz_inner_mul`,
  `Papers.«arxiv-2604.16285».bigInnerSq_eq_zero_iff`,
  `Papers.«arxiv-2604.16285».cauchy_schwarz_eq_counterexample_zero_left`: sesquilinearity,
  Cauchy-Schwarz inequality, equality characterization, and zero-left counterexample.
- `Papers.«arxiv-2604.16285».linearIsometryEquiv_iff_inner_preserving`,
  `Papers.«arxiv-2604.16285».unitaryCLM_equiv_linearIsometryEquiv`,
  `Papers.«arxiv-2604.16285».isAntiHermitian_iff_adjoint`: unitary and anti-Hermitian operator
  identifications.
- `Papers.«arxiv-2604.16285».unitaryGenerator_isAntiHermitian`,
  `Papers.«arxiv-2604.16285».unitaryGenerator_middle_conj_smul`,
  `Papers.«arxiv-2604.16285».unitaryGenerator_eq_zero_iff`,
  `Papers.«arxiv-2604.16285».unitaryGenerator_commutator`: properties and commutator of `t(a; b)`.
- `Papers.«arxiv-2604.16285».skewHermitianMatricesLieSubalgebra`,
  `Papers.«arxiv-2604.16285».unitaryLieSubalgebra_lieEquiv_skewHermitian`,
  `Papers.«arxiv-2604.16285».unitaryLieBasis`,
  `Papers.«arxiv-2604.16285».finrank_unitaryLieSubmodule`,
  `Papers.«arxiv-2604.16285».span_unitaryGenerator_eq_top`: finite-dimensional `n ^ 2` basis of
  elementary generators and Lie algebra isomorphism with skew-Hermitian matrices.

## Source correspondence

Formalizes Sections 2 and 3 (and the collinear-regime vanishing characterization in Section 4) of
Bradshaw, Gouveia, and Hance (`arXiv:2604.16285v1`, `main.tex`,
labels `sec:hilbert`, `sec:gen`, eqs. (1a)–(8)).

## Formalization notes

- `cauchy_schwarz_eq_counterexample_zero_left` and
  `unitaryGenerator_eq_zero_counterexample_zero_left` (Note 1) record that equality in
  Cauchy-Schwarz (`H(a, b)² = 0`) and vanishing of `t(a; b)` hold unconditionally when `a = 0`,
  whereas proportionality (`b = α • a` or `b = k • a`) requires `a ≠ 0`.
-/

public section

namespace Papers.arxiv_2604_16285

open InnerProductSpace Module
open scoped ComplexConjugate InnerProduct Matrix

section HilbertPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sesquilinearity of the complex inner product, conjugate-linear in the first argument and linear
in the second argument. -/
theorem inner_sesquilinear (α β : ℂ) (a b c d : H) :
    ⟪α • a + c, β • b + d⟫_ℂ =
      starRingEnd ℂ α * β * ⟪a, b⟫_ℂ + starRingEnd ℂ α * ⟪a, d⟫_ℂ +
        β * ⟪c, b⟫_ℂ + ⟪c, d⟫_ℂ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  ring

/-- Cauchy-Schwarz inequality for squared norms on a complex inner product space. -/
theorem cauchy_schwarz_inner (a b : H) :
    ‖⟪a, b⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 :=
  sub_nonneg.mp (by simpa only [bigInnerSq_def] using bigInnerSq_nonneg a b)

/-- Cauchy-Schwarz inequality in the inner-product multiplication form
`re (⟪a, a⟫_ℂ * ⟪b, b⟫_ℂ) ≥ re (⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ)`. -/
theorem cauchy_schwarz_inner_mul (a b : H) :
    (⟪a, a⟫_ℂ * ⟪b, b⟫_ℂ).re ≥ (⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ).re := by
  have h := bigInnerSq_nonneg a b
  have heq := congrArg Complex.re (bigInnerSq_eq_inner a b)
  simp only [Complex.ofReal_re, Complex.sub_re] at heq
  linarith

/-- Equality holds in the Cauchy-Schwarz inequality if and only if `a = 0` or `b` is a complex
scalar multiple of `a`. -/
theorem bigInnerSq_eq_zero_iff (a b : H) :
    bigInnerSq a b = 0 ↔ a = 0 ∨ ∃ α : ℂ, b = α • a := by
  have hsq : bigInnerSq a b = 0 ↔ ‖⟪a, b⟫_ℂ‖ = ‖a‖ * ‖b‖ := by
    rw [bigInnerSq_def, sub_eq_zero, eq_comm, ← mul_pow,
      sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact hsq.trans ((norm_inner_eq_norm_tfae ℂ a b).out 1 3)

/-- For a nonzero first vector `a`, equality holds in Cauchy-Schwarz if and only if `b` is a
complex scalar multiple of `a`. -/
theorem bigInnerSq_eq_zero_iff_of_ne_zero {a b : H} (ha : a ≠ 0) :
    bigInnerSq a b = 0 ↔ ∃ α : ℂ, b = α • a := by
  rw [bigInnerSq_eq_zero_iff, or_iff_right ha]

/-- Counterexample on `ℂ` with `a = 0` and `b = 1` showing that Cauchy-Schwarz equality holds
while `b` is not a complex scalar multiple of `a`. -/
theorem cauchy_schwarz_eq_counterexample_zero_left :
    bigInnerSq (0 : ℂ) (1 : ℂ) = 0 ∧
      ‖(0 : ℂ)‖ ^ 2 * ‖(1 : ℂ)‖ ^ 2 = ‖⟪(0 : ℂ), (1 : ℂ)⟫_ℂ‖ ^ 2 ∧
      ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ =
        ⟪(0 : ℂ), (1 : ℂ)⟫_ℂ * ⟪(1 : ℂ), (0 : ℂ)⟫_ℂ ∧
      ¬ ∃ α : ℂ, (1 : ℂ) = α • (0 : ℂ) := by
  simp [bigInnerSq_def]

/-- A linear isometric equivalence preserves the complex inner product. -/
theorem linearIsometryEquiv_inner_map_map (e : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ⟪e x, e y⟫_ℂ = ⟪x, y⟫_ℂ :=
  e.inner_map_map x y

/-- An invertible complex-linear map preserves the inner product if and only if it underlies a
linear isometric equivalence. -/
theorem linearIsometryEquiv_iff_inner_preserving (U : H ≃ₗ[ℂ] H) :
    (∀ x y : H, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) ↔
      ∃ e : H ≃ₗᵢ[ℂ] H, e.toLinearEquiv = U := by
  constructor
  · intro h
    exact ⟨U.isometryOfInner h, LinearEquiv.isometryOfInner_toLinearEquiv U h⟩
  · rintro ⟨e, rfl⟩ x y
    exact e.inner_map_map x y

/-- Group isomorphism between unitary continuous linear operators on a Hilbert space and linear
isometric equivalences. -/
noncomputable abbrev unitaryCLM_equiv_linearIsometryEquiv [CompleteSpace H] :
    unitary (H →L[ℂ] H) ≃* (H ≃ₗᵢ[ℂ] H) :=
  Unitary.linearIsometryEquiv

theorem unitaryCLM_equiv_linearIsometryEquiv_def [CompleteSpace H] :
    unitaryCLM_equiv_linearIsometryEquiv (H := H) = Unitary.linearIsometryEquiv :=
  rfl

@[simp]
theorem unitaryCLM_equiv_linearIsometryEquiv_apply [CompleteSpace H]
    (u : unitary (H →L[ℂ] H)) (x : H) :
    unitaryCLM_equiv_linearIsometryEquiv u x = (u : H →L[ℂ] H) x :=
  rfl

@[simp]
theorem unitaryCLM_equiv_linearIsometryEquiv_symm_apply [CompleteSpace H]
    (e : H ≃ₗᵢ[ℂ] H) (x : H) :
    ((unitaryCLM_equiv_linearIsometryEquiv.symm e : unitary (H →L[ℂ] H)) : H →L[ℂ] H) x =
      e x :=
  rfl

/-- Characterization of anti-Hermitian operators on a complete inner product space in terms of
the Hermitian adjoint: `IsAntiHermitian T ↔ T† = -T`. -/
theorem isAntiHermitian_iff_adjoint [CompleteSpace H] (T : H →L[ℂ] H) :
    IsAntiHermitian T ↔ T† = -T :=
  InnerProductSpace.isAntiHermitian_iff_adjoint T

end HilbertPreliminaries

section UnitaryGenerators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every unitary generator `t(a; b)` is anti-Hermitian, without requiring completeness of `H`. -/
theorem unitaryGenerator_isAntiHermitian (a b : H) :
    IsAntiHermitian (unitaryGenerator a b) :=
  InnerProductSpace.unitaryGenerator_isAntiHermitian a b

/-- Every unitary generator `t(a; b)` belongs to the real submodule of anti-Hermitian operators. -/
theorem unitaryGenerator_mem_unitaryLieSubmodule (a b : H) :
    unitaryGenerator a b ∈ unitaryLieSubmodule H :=
  mem_unitaryLieSubmodule_iff.mpr (unitaryGenerator_isAntiHermitian a b)

/-- Every unitary generator `t(a; b)` belongs to the real Lie subalgebra of anti-Hermitian
operators. -/
theorem unitaryGenerator_mem_unitaryLieSubalgebra (a b : H) :
    unitaryGenerator a b ∈ unitaryLieSubalgebra H :=
  mem_unitaryLieSubalgebra_iff.mpr (unitaryGenerator_isAntiHermitian a b)

/-- On a complete space, the Hermitian adjoint of `t(a; b)` equals `-t(a; b)`. -/
theorem unitaryGenerator_adjoint [CompleteSpace H] (a b : H) :
    (unitaryGenerator a b)† = -unitaryGenerator a b :=
  InnerProductSpace.unitaryGenerator_adjoint a b

/-- Additivity of `t(a; b)` in its first argument. -/
theorem unitaryGenerator_add_left (a₁ a₂ b : H) :
    unitaryGenerator (a₁ + a₂) b = unitaryGenerator a₁ b + unitaryGenerator a₂ b :=
  InnerProductSpace.unitaryGenerator_add_left a₁ a₂ b

/-- Additivity of `t(a; b)` in its second argument. -/
theorem unitaryGenerator_add_right (a b₁ b₂ : H) :
    unitaryGenerator a (b₁ + b₂) = unitaryGenerator a b₁ + unitaryGenerator a b₂ :=
  InnerProductSpace.unitaryGenerator_add_right a b₁ b₂

/-- Real scalar homogeneity of `t(a; b)` in its first argument. -/
theorem unitaryGenerator_smul_real_left (r : ℝ) (a b : H) :
    unitaryGenerator (r • a) b = r • unitaryGenerator a b :=
  InnerProductSpace.unitaryGenerator_smul_real_left r a b

/-- Real scalar homogeneity of `t(a; b)` in its second argument. -/
theorem unitaryGenerator_smul_real_right (r : ℝ) (a b : H) :
    unitaryGenerator a (r • b) = r • unitaryGenerator a b :=
  InnerProductSpace.unitaryGenerator_smul_real_right r a b

/-- Antisymmetry of `t(a; b)` under swapping its two arguments. -/
theorem unitaryGenerator_antisymm (a b : H) :
    unitaryGenerator b a = -unitaryGenerator a b :=
  InnerProductSpace.unitaryGenerator_antisymm a b

/-- Vanishing of `t(a; a)`. -/
theorem unitaryGenerator_self (a : H) : unitaryGenerator a a = 0 :=
  InnerProductSpace.unitaryGenerator_self a

/-- Vanishing of `t(0; b)`. -/
theorem unitaryGenerator_zero_left (b : H) : unitaryGenerator (0 : H) b = 0 :=
  InnerProductSpace.unitaryGenerator_zero_left b

/-- Vanishing of `t(a; 0)`. -/
theorem unitaryGenerator_zero_right (a : H) : unitaryGenerator a (0 : H) = 0 :=
  InnerProductSpace.unitaryGenerator_zero_right a

/-- Middle conjugate-linearity of the unitary generator: `t(α • a; b) = t(a; conj α • b)`. -/
theorem unitaryGenerator_middle_conj_smul (α : ℂ) (a b : H) :
    unitaryGenerator (α • a) b = unitaryGenerator a (starRingEnd ℂ α • b) :=
  InnerProductSpace.unitaryGenerator_middle_conj_smul α a b

/-- Vanishing criterion for the unitary generator: `t(a; b) = 0` if and only if `a = 0` or `b`
is a real scalar multiple of `a`. -/
theorem unitaryGenerator_eq_zero_iff (a b : H) :
    unitaryGenerator a b = 0 ↔ a = 0 ∨ ∃ k : ℝ, b = (k : ℂ) • a :=
  InnerProductSpace.unitaryGenerator_eq_zero_iff a b

/-- For a nonzero first vector `a`, `t(a; b) = 0` if and only if `b` is a real scalar multiple
of `a`. -/
theorem unitaryGenerator_eq_zero_iff_of_ne_zero {a b : H} (ha : a ≠ 0) :
    unitaryGenerator a b = 0 ↔ ∃ k : ℝ, b = (k : ℂ) • a := by
  rw [unitaryGenerator_eq_zero_iff, or_iff_right ha]

/-- Counterexample on `ℂ` with `a = 0` and `b = 1` showing that `t(a; b) = 0` holds while `b`
is not a real scalar multiple of `a`. -/
theorem unitaryGenerator_eq_zero_counterexample_zero_left :
    unitaryGenerator (0 : ℂ) (1 : ℂ) = 0 ∧ ¬ ∃ k : ℝ, (1 : ℂ) = (k : ℂ) • (0 : ℂ) := by
  simp

/-- Commutator identity for unitary generators:
`⁅t(a; b), t(c; d)⁆ = t(t(a; b) c; d) + t(c; t(a; b) d)`. -/
theorem unitaryGenerator_commutator (a b c d : H) :
    ⁅unitaryGenerator a b, unitaryGenerator c d⁆ =
      unitaryGenerator (unitaryGenerator a b c) d +
        unitaryGenerator c (unitaryGenerator a b d) :=
  InnerProductSpace.unitaryGenerator_commutator a b c d

end UnitaryGenerators

section FiniteDimensionalLieAlgebra

/-- Scoped Lie ring structure on square complex matrices via matrix commutator. -/
scoped instance instLieRingMatrix (m : Type*) [Fintype m] [DecidableEq m] :
    LieRing (Matrix m m ℂ) :=
  InnerProductSpace.instLieRingMatrix m

/-- Scoped real Lie algebra structure on square complex matrices. -/
noncomputable scoped instance instLieAlgebraMatrix (m : Type*) [Fintype m] [DecidableEq m] :
    LieAlgebra ℝ (Matrix m m ℂ) :=
  InnerProductSpace.instLieAlgebraMatrix m

/-- The real Lie subalgebra of `n × n` complex skew-Hermitian matrices `{A | Aᴴ = -A}` (recalled
from `QuantumInformation.skewHermitianLieSubalgebra`). -/
noncomputable abbrev skewHermitianMatricesLieSubalgebra :=
  @QuantumInformation.skewHermitianLieSubalgebra

theorem mem_skewHermitianMatricesLieSubalgebra_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ skewHermitianMatricesLieSubalgebra n ↔ Aᴴ = -A :=
  QuantumInformation.mem_skewHermitianLieSubalgebra_iff

theorem coe_skewHermitianMatricesLieSubalgebra_bracket {n : ℕ}
    (A B : skewHermitianMatricesLieSubalgebra n) :
    (⁅A, B⁆ : Matrix (Fin n) (Fin n) ℂ) = (A : Matrix (Fin n) (Fin n) ℂ) * B - B * A :=
  rfl

section BasisAndIso

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real Lie algebra isomorphism between anti-Hermitian operators on `H` and skew-Hermitian
`n × n` complex matrices induced by an orthonormal basis `e : OrthonormalBasis (Fin n) ℂ H`. -/
noncomputable abbrev unitaryLieSubalgebra_lieEquiv_skewHermitian {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) :
    unitaryLieSubalgebra H ≃ₗ⁅ℝ⁆ skewHermitianMatricesLieSubalgebra n :=
  InnerProductSpace.unitaryLieSubalgebraEquivSkewHermitian e

theorem unitaryLieSubalgebra_lieEquiv_skewHermitian_apply {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) (T : unitaryLieSubalgebra H) (i j : Fin n) :
    ((unitaryLieSubalgebra_lieEquiv_skewHermitian e T : Matrix (Fin n) (Fin n) ℂ) i j) =
      ⟪e i, (T : H →L[ℂ] H) (e j)⟫_ℂ :=
  InnerProductSpace.unitaryLieSubalgebraEquivSkewHermitian_apply e T i j

/-- Explicit `ℝ`-basis of `unitaryLieSubmodule H` indexed by `Fin n × Fin n`, where every basis
vector is an elementary unitary generator `t(a; b)`. -/
noncomputable abbrev unitaryLieBasis := @InnerProductSpace.unitaryLieBasis

theorem unitaryLieBasis_apply {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ H) (p : Fin n × Fin n) :
    (unitaryLieBasis e p : H →L[ℂ] H) =
      if p.1 < p.2 then unitaryGenerator (e p.2) (e p.1)
      else if p.2 < p.1 then unitaryGenerator (Complex.I • e p.1) (e p.2)
      else unitaryGenerator (Complex.I • e p.1) (e p.1) :=
  InnerProductSpace.unitaryLieBasis_apply e p

/-- Every basis vector of `unitaryLieBasis e` is literally an elementary unitary generator
`t(a; b)`. -/
theorem exists_unitaryGenerator_eq_unitaryLieBasis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) (p : Fin n × Fin n) :
    ∃ a b : H, (unitaryLieBasis e p : H →L[ℂ] H) = unitaryGenerator a b :=
  InnerProductSpace.exists_unitaryGenerator_eq_unitaryLieBasis e p

/-- The real dimension of the Lie algebra of anti-Hermitian operators on an `n`-dimensional
complex inner product space is `n ^ 2`. -/
theorem finrank_unitaryLieSubmodule_of_orthonormalBasis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) :
    Module.finrank ℝ (unitaryLieSubmodule H) = n ^ 2 :=
  InnerProductSpace.finrank_unitaryLieSubmodule_of_orthonormalBasis e

/-- On a finite-dimensional complex inner product space, the real dimension of the Lie algebra
of anti-Hermitian operators equals `(finrank ℂ H) ^ 2`. -/
theorem finrank_unitaryLieSubmodule [FiniteDimensional ℂ H] :
    Module.finrank ℝ (unitaryLieSubmodule H) = Module.finrank ℂ H ^ 2 :=
  InnerProductSpace.finrank_unitaryLieSubmodule

/-- In finite dimensions, the elementary unitary generators `t(a; b)` span the entire real Lie
algebra of anti-Hermitian operators. -/
theorem span_unitaryGenerator_eq_top [FiniteDimensional ℂ H] :
    Submodule.span ℝ
        { T : unitaryLieSubmodule H | ∃ a b : H, (T : H →L[ℂ] H) = unitaryGenerator a b } =
      ⊤ :=
  InnerProductSpace.span_unitaryGenerator_eq_top

end BasisAndIso

end FiniteDimensionalLieAlgebra

end Papers.arxiv_2604_16285

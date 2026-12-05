module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22903.TwoGridSymbolLFA

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Coarsening 192-Dimensional Harmonic Closure and Isometric FGMRES Equivariance

This module formalizes the two-coarsening Fourier symbol algebra, isotropic Jacobi symbol
intertwining, and isometric three-grid FGMRES reduction for Section 4.4 of Shubin Fu's paper
(`arXiv:2608.22903v1`) under standard
Lean axioms:

1. **192-dimensional two-coarsening harmonic space**: On a nested three-level periodic hierarchy
   $(4N_1, 4N_2, 4N_3) \leftarrow (2N_1, 2N_2, 2N_3) \leftarrow (N_1, N_2, N_3)$ with admissible
   bottom frequency $4\bm\theta$, the 64 fine aliases $(\bm\beta, \bm\alpha) \in \{0,1\}^3 \times
   \{0,1\}^3$ define the 192-dimensional fine index `TwoCoarseEdgeIdx`, fine block-diagonal
   Maxwell and Jacobi symbols `twoCoarseMaxwellSymbol` and `twoCoarseJacobiApproxInvSymbol`,
   middle shifted Jacobi symbol `harmonicShiftedJacobiApproxInvSymbol`, and unitarily scaled
   transfer symbols `twoCoarseUnitaryProlongation` ($192 \times 24$) and
   `middleUnitaryProlongation` ($24 \times 3$).
2. **Symbol-level three-grid preconditioner & isometric equivariance**: Using the paper's scalar
   isotropic Jacobi diagonal $d_\ell^{\sigma_\ell}$ (`jacobiApproxInvSymbol`) on each level, we
   define `gmresPrecondSmoother`, `symbolShiftedVCycle`, `symbolMiddleKrylovCorrection`, and
   `threeGridSymbolPreconditioner`, and prove `fgmresApprox_isometry_equivariant` and
   `threeGridPreconditioner_symbol_equivariant`.
3. **Unitary three-level Fourier bases & end-to-end periodic intertwining**: Construction and
   orthonormality ($U^* U = I$) of `unitaryFineBasisMat` ($192$ columns), `unitaryMidBasisMat`
   ($24$ columns), and `unitaryCoarseBasisMat` ($3$ columns), exact intertwining of all three
   periodic Maxwell operators, all three physical/shifted `dampedJacobiApproxInv` smoothers (for
   $N_1, N_2, N_3 \ge 2$), and both prolongation/restriction pairs, culminating in
   `threeGridPreconditioner_periodic_eq_symbol`.

## Main declarations

- `TwoCoarseEdgeIdx`, `card_twoCoarseEdgeIdx`, `twoCoarseFreq`, `halfAliasFreq`, `quadFreq`,
  `twoCoarseBlockDiag`, `twoCoarseMaxwellSymbol`, `twoCoarseJacobiApproxInvSymbol`,
  `harmonicShiftedJacobiApproxInvSymbol`, `unitaryHarmonicProlongation`,
  `twoCoarseUnitaryProlongation`, `middleUnitaryProlongation`
- `gmresPrecondSmoother`, `symbolShiftedVCycle`, `symbolMiddleKrylovCorrection`,
  `threeGridSymbolPreconditioner`, `fgmresApprox_isometry_equivariant`,
  `gmresPrecondSmoother_isometry_equivariant`, `threeGridPreconditioner_symbol_equivariant`
- `unitaryFineBasisMat`, `unitaryMidBasisMat`, `unitaryCoarseBasisMat`,
  `unitaryFineBasisMat_conjTranspose_mul`, `unitaryMidBasisMat_conjTranspose_mul`,
  `unitaryCoarseBasisMat_conjTranspose_mul`, `unitary_transfers_and_operators_intertwine`,
  `unitary_jacobi_intertwine`, `threeGridPreconditioner_periodic_eq_symbol`

## Source correspondence

- `maxwell3g.tex` (`arXiv:2608.22903v1`), Section 4.4
  (`\label{sec:lfa-parameter-guidance}`, lines 941--1014: levelwise isotropic Jacobi symbols
  `\label{eq:lfa-jacobi-map}`, 192-dimensional two-coarsening closure, and unitary reduction of
  `\widehat{\mathcal{M}}_h^{-1}(\bm\theta; \bm\vartheta)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped ComplexOrder Matrix InnerProductSpace

/-! ### 1. Two-Coarsening 192-Dimensional Harmonic Symbols and Unitary Transfers -/

section TwoCoarseSymbols

/-- Fine-grid two-coarsening harmonic index $(\bm\beta, \bm\alpha, s) \in \{0,1\}^3 \times
\{0,1\}^3 \times \{0,1,2\}$ of cardinality $8 \times 8 \times 3 = 192$. -/
abbrev TwoCoarseEdgeIdx : Type := AliasIdx × AliasIdx × Fin 3

lemma card_twoCoarseEdgeIdx : Fintype.card TwoCoarseEdgeIdx = 192 := by
  simp [TwoCoarseEdgeIdx]

/-- Fine-grid aliased frequency $\bm\theta^{\bm\beta,\bm\alpha} = \bm\theta + (\pi/2)\bm\beta +
\pi\bm\alpha$ whose doubled frequency is $(2\bm\theta)^{\bm\beta} \pmod{2\pi}$. -/
noncomputable def twoCoarseFreq (θ : Fin 3 → ℝ) (β α : AliasIdx) : Fin 3 → ℝ :=
  fun d ↦ θ d + (Real.pi / 2) * ((aliasBit β d).val : ℝ) + Real.pi * ((aliasBit α d).val : ℝ)

lemma twoCoarseFreq_def (θ : Fin 3 → ℝ) (β α : AliasIdx) (d : Fin 3) :
    twoCoarseFreq θ β α d =
      θ d + (Real.pi / 2) * ((aliasBit β d).val : ℝ) + Real.pi * ((aliasBit α d).val : ℝ) := by
  rfl

/-- Half-shifted intermediate frequency $\bm\theta^{(\bm\beta)} = \bm\theta + (\pi/2)\bm\beta$
satisfying $2 \bm\theta^{(\bm\beta)} = (2\bm\theta)^{\bm\beta}$. -/
noncomputable def halfAliasFreq (θ : Fin 3 → ℝ) (β : AliasIdx) : Fin 3 → ℝ :=
  fun d ↦ θ d + (Real.pi / 2) * ((aliasBit β d).val : ℝ)

lemma halfAliasFreq_def (θ : Fin 3 → ℝ) (β : AliasIdx) (d : Fin 3) :
    halfAliasFreq θ β d = θ d + (Real.pi / 2) * ((aliasBit β d).val : ℝ) := by rfl

lemma aliasFreq_halfAliasFreq (θ : Fin 3 → ℝ) (β α : AliasIdx) :
    aliasFreq (halfAliasFreq θ β) α = twoCoarseFreq θ β α := by
  ext d; simp [aliasFreq_def, halfAliasFreq_def, twoCoarseFreq_def]

lemma doubleFreq_halfAliasFreq (θ : Fin 3 → ℝ) (β : AliasIdx) :
    doubleFreq (halfAliasFreq θ β) = aliasFreq (doubleFreq θ) β := by
  ext d; simp only [doubleFreq_def, halfAliasFreq_def, aliasFreq_def]; ring

/-- Quadrupled bottom-level frequency $4\bm\theta = 2(2\bm\theta)$. -/
def quadFreq (θ : Fin 3 → ℝ) : Fin 3 → ℝ := doubleFreq (doubleFreq θ)

lemma quadFreq_def (θ : Fin 3 → ℝ) (d : Fin 3) : quadFreq θ d = 4 * θ d := by
  simp only [quadFreq, doubleFreq_def]; ring

lemma isPeriodicGridFreq_halfAliasFreq {N₁ N₂ N₃ : ℕ} {θ : Fin 3 → ℝ}
    (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (quadFreq θ)) (β : AliasIdx) :
    IsPeriodicGridFreq (2 * N₁) (2 * N₂) (2 * N₃) (doubleFreq (halfAliasFreq θ β)) := by
  rw [doubleFreq_halfAliasFreq]
  exact isPeriodicGridFreq_aliasFreq hθ β

lemma isPeriodicGridFreq_twoCoarseFreq {N₁ N₂ N₃ : ℕ} {θ : Fin 3 → ℝ}
    (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (quadFreq θ)) (β α : AliasIdx) :
    IsPeriodicGridFreq (4 * N₁) (4 * N₂) (4 * N₃) (twoCoarseFreq θ β α) := by
  rw [← aliasFreq_halfAliasFreq,
    show 4 * N₁ = 2 * (2 * N₁) by ring, show 4 * N₂ = 2 * (2 * N₂) by ring,
    show 4 * N₃ = 2 * (2 * N₃) by ring]
  exact isPeriodicGridFreq_aliasFreq (isPeriodicGridFreq_halfAliasFreq hθ β) α

/-- $192 \times 192$ block-diagonal matrix
$\mathrm{diag}_{\bm\beta,\bm\alpha} S(\bm\beta,\bm\alpha)$ on the two-coarsening fine harmonic
space. -/
def twoCoarseBlockDiag (S : AliasIdx → AliasIdx → Mat3C) :
    Matrix TwoCoarseEdgeIdx TwoCoarseEdgeIdx ℂ :=
  Matrix.of fun ⟨β, α, r⟩ ⟨β', α', s⟩ ↦ if β = β' ∧ α = α' then S β α r s else 0

lemma twoCoarseBlockDiag_apply (S : AliasIdx → AliasIdx → Mat3C) (β α β' α' : AliasIdx)
    (r s : Fin 3) :
    twoCoarseBlockDiag S (β, α, r) (β', α', s) =
      if β = β' ∧ α = α' then S β α r s else 0 := by
  rfl

/-- $192 \times 192$ fine-grid Maxwell symbol on the two-coarsening harmonic space. -/
noncomputable def twoCoarseMaxwellSymbol (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    Matrix TwoCoarseEdgeIdx TwoCoarseEdgeIdx ℂ :=
  twoCoarseBlockDiag fun β α ↦ edgeMaxwellSymbol τ h k₀ σ (twoCoarseFreq θ β α)

lemma twoCoarseMaxwellSymbol_def (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    twoCoarseMaxwellSymbol τ h k₀ σ θ =
      twoCoarseBlockDiag fun β α ↦ edgeMaxwellSymbol τ h k₀ σ (twoCoarseFreq θ β α) := by rfl

/-- Unitarily scaled $24 \times 3$ prolongation symbol $\widetilde{\bm P}(\bm\theta) =
\sqrt{8}\,\widehat{\bm P}_h(\bm\theta)$, satisfying
$P_h U_{2h} = U_h \widetilde{\bm P}(\bm\theta)$ and
$P_h^* U_h = U_{2h} \widetilde{\bm P}(\bm\theta)^*$. -/
noncomputable def unitaryHarmonicProlongation (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx (Fin 3) ℂ :=
  ((Real.sqrt 8 : ℝ) : ℂ) • harmonicProlongationSymbol θ

lemma unitaryHarmonicProlongation_def (θ : Fin 3 → ℝ) :
    unitaryHarmonicProlongation θ =
      ((Real.sqrt 8 : ℝ) : ℂ) • harmonicProlongationSymbol θ := by rfl

/-- Unitary $192 \times 24$ fine-to-middle prolongation symbol
$\widetilde{\bm P}_h^{(2)}(\bm\theta) =
\mathrm{diag}_{\bm\beta}\widetilde{\bm P}(\bm\theta^{(\bm\beta)})$. -/
noncomputable def twoCoarseUnitaryProlongation (θ : Fin 3 → ℝ) :
    Matrix TwoCoarseEdgeIdx HarmonicEdgeIdx ℂ :=
  Matrix.of fun ⟨β, α, r⟩ ⟨β', s⟩ ↦
    if β = β' then unitaryHarmonicProlongation (halfAliasFreq θ β) (α, r) s else 0

lemma twoCoarseUnitaryProlongation_apply (θ : Fin 3 → ℝ) (β α β' : AliasIdx) (r s : Fin 3) :
    twoCoarseUnitaryProlongation θ (β, α, r) (β', s) =
      if β = β' then unitaryHarmonicProlongation (halfAliasFreq θ β) (α, r) s else 0 := by rfl

/-- Unitary $24 \times 3$ middle-to-bottom prolongation symbol
$\widetilde{\bm P}_{2h}(\bm\theta) = \widetilde{\bm P}(2\bm\theta)$. -/
noncomputable def middleUnitaryProlongation (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx (Fin 3) ℂ :=
  unitaryHarmonicProlongation (doubleFreq θ)

lemma middleUnitaryProlongation_def (θ : Fin 3 → ℝ) :
    middleUnitaryProlongation θ = unitaryHarmonicProlongation (doubleFreq θ) := by rfl

private lemma sqrt_eight_mul_self_C :
    ((Real.sqrt 8 : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) = (8 : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

lemma sqrt_eight_smul_conjTranspose_unitaryHarmonicProlongation (θ : Fin 3 → ℝ) :
    ((Real.sqrt 8 : ℝ) : ℂ) • (unitaryHarmonicProlongation θ)ᴴ =
      harmonicRestrictionSymbol θ := by
  rw [unitaryHarmonicProlongation_def, Matrix.conjTranspose_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, sqrt_eight_mul_self_C, harmonicRestrictionSymbol_def]

/-- $192 \times 192$ fine-grid $\nu$-sweep Jacobi approximate inverse symbol using the scalar
isotropic physical diagonal $d_\ell^{\sigma_\ell}$. -/
noncomputable def twoCoarseJacobiApproxInvSymbol (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    Matrix TwoCoarseEdgeIdx TwoCoarseEdgeIdx ℂ :=
  twoCoarseBlockDiag fun β α ↦ jacobiApproxInvSymbol τ h k₀ σ ωJ ν (twoCoarseFreq θ β α)

lemma twoCoarseJacobiApproxInvSymbol_def (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    twoCoarseJacobiApproxInvSymbol τ h k₀ σ ωJ ν θ =
      twoCoarseBlockDiag fun β α ↦ jacobiApproxInvSymbol τ h k₀ σ ωJ ν (twoCoarseFreq θ β α) := by
  rfl

/-- $24 \times 24$ block-diagonal $\nu$-sweep Jacobi approximate inverse symbol with general
complex shift $\sigma_\ell$ on the 8 harmonic aliases. -/
noncomputable def harmonicShiftedJacobiApproxInvSymbol (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  harmonicBlockDiag fun α ↦ jacobiApproxInvSymbol τ h k₀ σ ωJ ν (aliasFreq θ α)

lemma harmonicShiftedJacobiApproxInvSymbol_def (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    harmonicShiftedJacobiApproxInvSymbol τ h k₀ σ ωJ ν θ =
      harmonicBlockDiag fun α ↦ jacobiApproxInvSymbol τ h k₀ σ ωJ ν (aliasFreq θ α) := by rfl

end TwoCoarseSymbols

/-! ### 2. Isometric Equivariance of `fgmresApprox` and Unitary Three-Grid Reduction -/

section IsometricEquivariance

private lemma toEuclideanLin_conjTranspose_mul_self {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {U : Matrix I J ℂ} (hU : Uᴴ * U = 1)
    (x : EuclideanSpace ℂ J) :
    Uᴴ.toEuclideanLin (U.toEuclideanLin x) = x := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

private lemma inner_toEuclideanLin_isometry {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {U : Matrix I J ℂ} (hU : Uᴴ * U = 1)
    (x y : EuclideanSpace ℂ J) :
    ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
  classical
  have hadj : ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫_ℂ =
      ⟪Uᴴ.toEuclideanLin (U.toEuclideanLin x), y⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.star_mulVec]
    rw [dotProduct_comm (U *ᵥ y.ofLp), dotProduct_comm y.ofLp,
      Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.conjTranspose_conjTranspose]
  rw [hadj, toEuclideanLin_conjTranspose_mul_self hU]

private lemma norm_toEuclideanLin_isometry {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {U : Matrix I J ℂ} (hU : Uᴴ * U = 1)
    (x : EuclideanSpace ℂ J) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := inner_toEuclideanLin_isometry hU x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

private lemma toEuclideanLin_isometry_injective {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] {U : Matrix I J ℂ} (hU : Uᴴ * U = 1) :
    Function.Injective U.toEuclideanLin := by
  classical
  exact Function.LeftInverse.injective (toEuclideanLin_conjTranspose_mul_self hU)

private lemma toEuclideanLin_mul_eq {X Y Z : Type*} [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z]
    (M₁ : Matrix X Y ℂ) (M₂ : Matrix Y Z ℂ) (N₁ : Matrix X Z ℂ)
    (hM : M₁ * M₂ = N₁) (v : EuclideanSpace ℂ Z) :
    M₁.toEuclideanLin (M₂.toEuclideanLin v) = N₁.toEuclideanLin v := by
  rw [← hM]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma fgmresBasisVec_isometry_equivariant {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℂ} {Ahat : Matrix J J ℂ} {U : Matrix I J ℂ}
    (hU : Uᴴ * U = 1) (hA : A * U = U * Ahat)
    {P : EuclideanSpace ℂ I → EuclideanSpace ℂ I}
    {Phat : EuclideanSpace ℂ J → EuclideanSpace ℂ J}
    (hP : ∀ x, P (U.toEuclideanLin x) = U.toEuclideanLin (Phat x))
    (r₀ : EuclideanSpace ℂ J) (j : ℕ) :
    fgmresBasisVec A (U.toEuclideanLin r₀) P j =
      U.toEuclideanLin (fgmresBasisVec Ahat r₀ Phat j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [fgmresBasisVec_zero, fgmresBasisVec_zero, norm_toEuclideanLin_isometry hU, map_smul]
    | succ k =>
      rw [fgmresBasisVec_succ, fgmresBasisVec_succ]
      have hvk : fgmresBasisVec A (U.toEuclideanLin r₀) P k =
          U.toEuclideanLin (fgmresBasisVec Ahat r₀ Phat k) := ih k (Nat.lt_succ_self k)
      have hz : (if fgmresBasisVec A (U.toEuclideanLin r₀) P k = 0 then 0
            else P (fgmresBasisVec A (U.toEuclideanLin r₀) P k)) =
          U.toEuclideanLin (if fgmresBasisVec Ahat r₀ Phat k = 0 then 0
            else Phat (fgmresBasisVec Ahat r₀ Phat k)) := by
        rw [hvk]
        by_cases h0 : fgmresBasisVec Ahat r₀ Phat k = 0
        · simp [h0]
        · have hU0 : U.toEuclideanLin (fgmresBasisVec Ahat r₀ Phat k) ≠ 0 := fun heq ↦
            h0 (toEuclideanLin_isometry_injective hU (by simpa using heq))
          simp [h0, hU0, hP]
      have hw : A.toEuclideanLin (if fgmresBasisVec A (U.toEuclideanLin r₀) P k = 0 then 0
            else P (fgmresBasisVec A (U.toEuclideanLin r₀) P k)) =
          U.toEuclideanLin (Ahat.toEuclideanLin (if fgmresBasisVec Ahat r₀ Phat k = 0 then 0
            else Phat (fgmresBasisVec Ahat r₀ Phat k))) := by
        rw [hz]
        have hAU := congrArg (fun M ↦ M.toEuclideanLin
          (if fgmresBasisVec Ahat r₀ Phat k = 0 then 0
            else Phat (fgmresBasisVec Ahat r₀ Phat k))) hA
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hAU
      have hsum : (∑ i ∈ Finset.range (k + 1),
            ⟪fgmresBasisVec A (U.toEuclideanLin r₀) P i,
              A.toEuclideanLin (if fgmresBasisVec A (U.toEuclideanLin r₀) P k = 0 then 0
                else P (fgmresBasisVec A (U.toEuclideanLin r₀) P k))⟫_ℂ •
            fgmresBasisVec A (U.toEuclideanLin r₀) P i) =
          U.toEuclideanLin (∑ i ∈ Finset.range (k + 1),
            ⟪fgmresBasisVec Ahat r₀ Phat i,
              Ahat.toEuclideanLin (if fgmresBasisVec Ahat r₀ Phat k = 0 then 0
                else Phat (fgmresBasisVec Ahat r₀ Phat k))⟫_ℂ •
            fgmresBasisVec Ahat r₀ Phat i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hvi := ih i (Finset.mem_range.mp hi)
        rw [hvi, hw, inner_toEuclideanLin_isometry hU, map_smul]
      rw [hsum, hw, ← map_sub, norm_toEuclideanLin_isometry hU, map_smul]

private lemma fgmresSearchMatrix_isometry_equivariant {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℂ} {Ahat : Matrix J J ℂ} {U : Matrix I J ℂ}
    (hU : Uᴴ * U = 1) (hA : A * U = U * Ahat)
    {P : EuclideanSpace ℂ I → EuclideanSpace ℂ I}
    {Phat : EuclideanSpace ℂ J → EuclideanSpace ℂ J}
    (hP : ∀ x, P (U.toEuclideanLin x) = U.toEuclideanLin (Phat x))
    (r₀ : EuclideanSpace ℂ J) (m : ℕ) :
    fgmresSearchMatrix A (U.toEuclideanLin r₀) P m =
      U * fgmresSearchMatrix Ahat r₀ Phat m := by
  ext i j
  rw [fgmresSearchMatrix_def, Matrix.of_apply, Matrix.mul_apply]
  have hv := fgmresBasisVec_isometry_equivariant hU hA hP r₀ j.val
  dsimp only
  rw [hv]
  by_cases h0 : fgmresBasisVec Ahat r₀ Phat j.val = 0
  · simp [h0, fgmresSearchMatrix_def]
  · have hU0 : U.toEuclideanLin (fgmresBasisVec Ahat r₀ Phat j.val) ≠ 0 := fun heq ↦
      h0 (toEuclideanLin_isometry_injective hU (by simpa using heq))
    rw [ite_eq_right_iff.mpr fun h ↦ (hU0 h).elim, hP]
    simp only [fgmresSearchMatrix_def, Matrix.of_apply, h0, ↓reduceIte, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]

private lemma pinv_isometry_mul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] {U : Matrix I J ℂ} (hU : Uᴴ * U = 1) (B : Matrix J K ℂ) :
    (U * B).pinv = B.pinv * Uᴴ := by
  classical
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (U * B) * (B.pinv * Uᴴ) * (U * B)
        = U * (B * B.pinv) * (Uᴴ * U) * B := by simp [Matrix.mul_assoc]
      _ = U * (B * B.pinv * B) := by rw [hU, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * B := by rw [Matrix.mul_pinv_mul_self]
  · calc (B.pinv * Uᴴ) * (U * B) * (B.pinv * Uᴴ)
        = B.pinv * (Uᴴ * U) * B * B.pinv * Uᴴ := by simp [Matrix.mul_assoc]
      _ = (B.pinv * B * B.pinv) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc]
      _ = B.pinv * Uᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.IsHermitian]
    have hH : (B * B.pinv)ᴴ = B * B.pinv := (Matrix.isHermitian_mul_pinv B).eq
    calc ((U * B) * (B.pinv * Uᴴ))ᴴ
        = (U * (B * B.pinv) * Uᴴ)ᴴ := by simp [Matrix.mul_assoc]
      _ = U * (B * B.pinv)ᴴ * Uᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U * B) * (B.pinv * Uᴴ) := by rw [hH]; simp [Matrix.mul_assoc]
  · rw [Matrix.IsHermitian]
    calc ((B.pinv * Uᴴ) * (U * B))ᴴ
        = (B.pinv * (Uᴴ * U) * B)ᴴ := by simp [Matrix.mul_assoc]
      _ = (B.pinv * B)ᴴ := by rw [hU, Matrix.mul_one]
      _ = B.pinv * B := (Matrix.isHermitian_pinv_mul B).eq
      _ = (B.pinv * Uᴴ) * (U * B) := by
          calc B.pinv * B = B.pinv * (Uᴴ * U) * B := by rw [hU, Matrix.mul_one]
            _ = (B.pinv * Uᴴ) * (U * B) := by simp [Matrix.mul_assoc]

/-- **Isometric equivariance of flexible GMRES (`fgmresApprox`)**: if $U^* U = I$, $A U =
U \widehat A$, and $P(U x) = U \widehat P(x)$ on the invariant subspace, then
`fgmresApprox A (U b) (U x₀) P m = U (fgmresApprox Ahat b x₀ Phat m)`. -/
theorem fgmresApprox_isometry_equivariant {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℂ} {Ahat : Matrix J J ℂ} {U : Matrix I J ℂ}
    (hU : Uᴴ * U = 1) (hA : A * U = U * Ahat)
    {P : EuclideanSpace ℂ I → EuclideanSpace ℂ I}
    {Phat : EuclideanSpace ℂ J → EuclideanSpace ℂ J}
    (hP : ∀ x, P (U.toEuclideanLin x) = U.toEuclideanLin (Phat x))
    (b x₀ : EuclideanSpace ℂ J) (m : ℕ) :
    fgmresApprox A (U.toEuclideanLin b) (U.toEuclideanLin x₀) P m =
      U.toEuclideanLin (fgmresApprox Ahat b x₀ Phat m) := by
  have hAU : A.toEuclideanLin (U.toEuclideanLin x₀) =
      U.toEuclideanLin (Ahat.toEuclideanLin x₀) := by
    have h := congrArg (fun M ↦ M.toEuclideanLin x₀) hA
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using h
  have hr₀ : U.toEuclideanLin b - A.toEuclideanLin (U.toEuclideanLin x₀) =
      U.toEuclideanLin (b - Ahat.toEuclideanLin x₀) := by
    rw [hAU, map_sub]
  set r := b - Ahat.toEuclideanLin x₀
  have hZ : fgmresSearchMatrix A (U.toEuclideanLin r) P m =
      U * fgmresSearchMatrix Ahat r Phat m :=
    fgmresSearchMatrix_isometry_equivariant hU hA hP r m
  have hAZ : A * (U * fgmresSearchMatrix Ahat r Phat m) =
      U * (Ahat * fgmresSearchMatrix Ahat r Phat m) := by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  rw [fgmresApprox_def, fgmresApprox_def]
  dsimp only
  rw [hr₀, hZ, hAZ, pinv_isometry_mul hU, map_add]
  congr 1
  rw [show ((Ahat * fgmresSearchMatrix Ahat r Phat m).pinv * Uᴴ).toEuclideanLin
        (U.toEuclideanLin r) =
      (Ahat * fgmresSearchMatrix Ahat r Phat m).pinv.toEuclideanLin r by
    rw [show ((Ahat * fgmresSearchMatrix Ahat r Phat m).pinv * Uᴴ).toEuclideanLin
          (U.toEuclideanLin r) =
        (Ahat * fgmresSearchMatrix Ahat r Phat m).pinv.toEuclideanLin
          (Uᴴ.toEuclideanLin (U.toEuclideanLin r)) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      toEuclideanLin_conjTranspose_mul_self hU]]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rfl

/-- Fixed-work right-preconditioned GMRES smoother with an explicit linear preconditioner matrix
`Jinv` (such as the scalar-diagonal Jacobi symbol $\widehat{\mathcal{J}}_{\ell,\nu_\ell}^{-1}$). -/
noncomputable def gmresPrecondSmoother {I : Type*} [Fintype I] [DecidableEq I]
    (L Jinv : Matrix I I ℂ) (m : ℕ) (g x₀ : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  fgmresApprox L g x₀ Jinv.toEuclideanLin m

lemma gmresPrecondSmoother_def {I : Type*} [Fintype I] [DecidableEq I]
    (L Jinv : Matrix I I ℂ) (m : ℕ) (g x₀ : EuclideanSpace ℂ I) :
    gmresPrecondSmoother L Jinv m g x₀ =
      fgmresApprox L g x₀ Jinv.toEuclideanLin m := by rfl

theorem norm_sub_gmresPrecondSmoother_le {I : Type*} [Fintype I] [DecidableEq I]
    (L Jinv : Matrix I I ℂ) (m : ℕ) (g x₀ : EuclideanSpace ℂ I) :
    ‖g - L.toEuclideanLin (gmresPrecondSmoother L Jinv m g x₀)‖ ≤ ‖g - L.toEuclideanLin x₀‖ :=
  norm_sub_fgmresApprox_le L g x₀ _ m

theorem gmresPrecondSmoother_eq_inv_of_card_le {I : Type*} [Fintype I] [DecidableEq I]
    {L Jinv : Matrix I I ℂ} {m : ℕ} (hL : IsUnit L) (hJ : IsUnit Jinv)
    (g x₀ : EuclideanSpace ℂ I) (hm : Fintype.card I ≤ m) :
    gmresPrecondSmoother L Jinv m g x₀ = L⁻¹.toEuclideanLin g :=
  (fgmresApprox_linear_eq_inv_of_card_le hL hJ g x₀ hm).2

/-- Shifted $2h$--$4h$ V-cycle map parameterized by explicit levelwise Jacobi approximate inverse
matrices `J2_s` and `J4_s`. -/
noncomputable def symbolShiftedVCycle {J_2h J_4h : Type*} [Fintype J_2h] [DecidableEq J_2h]
    [Fintype J_4h] [DecidableEq J_4h]
    (B2_s J2_s : Matrix J_2h J_2h ℂ) (B4_s J4_s : Matrix J_4h J_4h ℂ)
    (P2_s : Matrix J_2h J_4h ℂ) (m_2h m_4h : ℕ)
    (q_2h : EuclideanSpace ℂ J_2h) : EuclideanSpace ℂ J_2h :=
  let y_2h := gmresPrecondSmoother B2_s J2_s m_2h q_2h 0
  let q_4h := P2_sᴴ.toEuclideanLin (q_2h - B2_s.toEuclideanLin y_2h)
  gmresPrecondSmoother B2_s J2_s m_2h q_2h
    (y_2h + P2_s.toEuclideanLin (gmresPrecondSmoother B4_s J4_s m_4h q_4h 0))

lemma symbolShiftedVCycle_def {J_2h J_4h : Type*} [Fintype J_2h] [DecidableEq J_2h]
    [Fintype J_4h] [DecidableEq J_4h]
    (B2_s J2_s : Matrix J_2h J_2h ℂ) (B4_s J4_s : Matrix J_4h J_4h ℂ)
    (P2_s : Matrix J_2h J_4h ℂ) (m_2h m_4h : ℕ)
    (q_2h : EuclideanSpace ℂ J_2h) :
    symbolShiftedVCycle B2_s J2_s B4_s J4_s P2_s m_2h m_4h q_2h =
      let y_2h := gmresPrecondSmoother B2_s J2_s m_2h q_2h 0
      let q_4h := P2_sᴴ.toEuclideanLin (q_2h - B2_s.toEuclideanLin y_2h)
      gmresPrecondSmoother B2_s J2_s m_2h q_2h
        (y_2h + P2_s.toEuclideanLin (gmresPrecondSmoother B4_s J4_s m_4h q_4h 0)) := by rfl

/-- Inner FGMRES middle-level correction preconditioned by `symbolShiftedVCycle`. -/
noncomputable def symbolMiddleKrylovCorrection {J_2h J_4h : Type*} [Fintype J_2h] [DecidableEq J_2h]
    [Fintype J_4h] [DecidableEq J_4h]
    (A2_s B2_s J2_s : Matrix J_2h J_2h ℂ) (B4_s J4_s : Matrix J_4h J_4h ℂ)
    (P2_s : Matrix J_2h J_4h ℂ) (m_2h m_4h m_mid : ℕ)
    (r_2h : EuclideanSpace ℂ J_2h) : EuclideanSpace ℂ J_2h :=
  fgmresApprox A2_s r_2h 0 (symbolShiftedVCycle B2_s J2_s B4_s J4_s P2_s m_2h m_4h) m_mid

lemma symbolMiddleKrylovCorrection_def {J_2h J_4h : Type*} [Fintype J_2h] [DecidableEq J_2h]
    [Fintype J_4h] [DecidableEq J_4h]
    (A2_s B2_s J2_s : Matrix J_2h J_2h ℂ) (B4_s J4_s : Matrix J_4h J_4h ℂ)
    (P2_s : Matrix J_2h J_4h ℂ) (m_2h m_4h m_mid : ℕ)
    (r_2h : EuclideanSpace ℂ J_2h) :
    symbolMiddleKrylovCorrection A2_s B2_s J2_s B4_s J4_s P2_s m_2h m_4h m_mid r_2h =
      fgmresApprox A2_s r_2h 0 (symbolShiftedVCycle B2_s J2_s B4_s J4_s P2_s m_2h m_4h) m_mid := by
  rfl

/-- Complete 192-dimensional nonlinear three-grid symbol preconditioner
$\widehat{\mathcal{M}}_h^{-1}(\bm\theta; \bm\vartheta)[\bm w]$ using the isotropic levelwise Jacobi
approximate inverse symbols $\widehat{\mathcal{J}}_{\ell,\nu_\ell}^{-1}$ ($d_\ell^{\sigma_\ell}$
scalar on each homogeneous cubic grid level). -/
noncomputable def threeGridSymbolPreconditioner (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (w : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    EuclideanSpace ℂ TwoCoarseEdgeIdx :=
  let Ah := twoCoarseMaxwellSymbol τ h k₀ 0 θ
  let Jh := twoCoarseJacobiApproxInvSymbol τ h k₀ 0 p.ω_h p.ν_h θ
  let A2 := harmonicMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ)
  let B2 := harmonicMaxwellSymbol τ (2 * h) k₀ p.σ (doubleFreq θ)
  let J2 := harmonicShiftedJacobiApproxInvSymbol τ (2 * h) k₀ p.σ p.ω_2h p.ν_2h (doubleFreq θ)
  let B4 := edgeMaxwellSymbol τ (4 * h) k₀ p.σ (quadFreq θ)
  let J4 := jacobiApproxInvSymbol τ (4 * h) k₀ p.σ p.ω_4h p.ν_4h (quadFreq θ)
  let Ph := twoCoarseUnitaryProlongation θ
  let P2 := middleUnitaryProlongation θ
  let z_pre := gmresPrecondSmoother Ah Jh p.m_h w 0
  let r_2h := Phᴴ.toEuclideanLin (w - Ah.toEuclideanLin z_pre)
  let e_2h := symbolMiddleKrylovCorrection A2 B2 J2 B4 J4 P2 p.m_2h p.m_4h p.m_mid r_2h
  gmresPrecondSmoother Ah Jh p.m_h w (z_pre + Ph.toEuclideanLin e_2h)

lemma threeGridSymbolPreconditioner_def (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (w : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    threeGridSymbolPreconditioner τ h k₀ p θ w =
      let Ah := twoCoarseMaxwellSymbol τ h k₀ 0 θ
      let Jh := twoCoarseJacobiApproxInvSymbol τ h k₀ 0 p.ω_h p.ν_h θ
      let A2 := harmonicMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ)
      let B2 := harmonicMaxwellSymbol τ (2 * h) k₀ p.σ (doubleFreq θ)
      let J2 := harmonicShiftedJacobiApproxInvSymbol τ (2 * h) k₀ p.σ p.ω_2h p.ν_2h (doubleFreq θ)
      let B4 := edgeMaxwellSymbol τ (4 * h) k₀ p.σ (quadFreq θ)
      let J4 := jacobiApproxInvSymbol τ (4 * h) k₀ p.σ p.ω_4h p.ν_4h (quadFreq θ)
      let Ph := twoCoarseUnitaryProlongation θ
      let P2 := middleUnitaryProlongation θ
      let z_pre := gmresPrecondSmoother Ah Jh p.m_h w 0
      let r_2h := Phᴴ.toEuclideanLin (w - Ah.toEuclideanLin z_pre)
      let e_2h := symbolMiddleKrylovCorrection A2 B2 J2 B4 J4 P2 p.m_2h p.m_4h p.m_mid r_2h
      gmresPrecondSmoother Ah Jh p.m_h w (z_pre + Ph.toEuclideanLin e_2h) := by rfl

/-- **Isometric equivariance between physical `gmresJacobiSmoother` and symbol
`gmresPrecondSmoother`** when $U^* U = I$, $L U = U \widehat L$, and
`dampedJacobiApproxInv L ω ν * U = U * Jhat`. -/
theorem gmresPrecondSmoother_isometry_equivariant {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {L : Matrix I I ℂ} {Lhat Jhat : Matrix J J ℂ} {U : Matrix I J ℂ}
    (hU : Uᴴ * U = 1) (hL : L * U = U * Lhat) {ωJ : ℝ} {ν : ℕ}
    (hJ : dampedJacobiApproxInv L ωJ ν * U = U * Jhat)
    (m : ℕ) (g x₀ : EuclideanSpace ℂ J) :
    gmresJacobiSmoother L ωJ ν m (U.toEuclideanLin g) (U.toEuclideanLin x₀) =
      U.toEuclideanLin (gmresPrecondSmoother Lhat Jhat m g x₀) := by
  rw [gmresJacobiSmoother_def, gmresPrecondSmoother_def]
  refine fgmresApprox_isometry_equivariant hU hL (fun x ↦ ?_) g x₀ m
  have h := congrArg (fun M ↦ M.toEuclideanLin x) hJ
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using h

/-- **Unitary three-level symbol reduction**: if three isometric bases $U_h, U_{2h}, U_{4h}$
intertwine the physical/shifted three-grid operators, physical `dampedJacobiApproxInv` smoothers,
and prolongation/restriction operators with their symbol counterparts `(Ah_s, Jh_s)`,
`(A2_s, B2_s, J2_s)`, `(B4_s, J4_s)`, then `threeGridPreconditioner` satisfies
$\mathcal{M}_h^{-1}(U_h \bm w) = U_h \widehat{\mathcal{M}}_h^{-1}(\bm w)$ for every $\bm w$. -/
theorem threeGridPreconditioner_symbol_equivariant
    {I_h I_2h I_4h J_h J_2h J_4h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    [Fintype I_4h] [DecidableEq I_4h]
    [Fintype J_h] [DecidableEq J_h] [Fintype J_2h] [DecidableEq J_2h]
    [Fintype J_4h] [DecidableEq J_4h]
    {A_h : Matrix I_h I_h ℂ} {A_2h B_2h : Matrix I_2h I_2h ℂ} {B_4h : Matrix I_4h I_4h ℂ}
    {P_h : Matrix I_h I_2h ℂ} {P_2h : Matrix I_2h I_4h ℂ}
    {Ah_s Jh_s : Matrix J_h J_h ℂ} {A2_s B2_s J2_s : Matrix J_2h J_2h ℂ}
    {B4_s J4_s : Matrix J_4h J_4h ℂ}
    {Ph_s : Matrix J_h J_2h ℂ} {P2_s : Matrix J_2h J_4h ℂ}
    {U_h : Matrix I_h J_h ℂ} {U_2h : Matrix I_2h J_2h ℂ} {U_4h : Matrix I_4h J_4h ℂ}
    (p : ThreeGridSchedule)
    (hUh : U_hᴴ * U_h = 1) (hU2 : U_2hᴴ * U_2h = 1) (hU4 : U_4hᴴ * U_4h = 1)
    (hAh : A_h * U_h = U_h * Ah_s) (hA2 : A_2h * U_2h = U_2h * A2_s)
    (hB2 : B_2h * U_2h = U_2h * B2_s) (hB4 : B_4h * U_4h = U_4h * B4_s)
    (hJh : dampedJacobiApproxInv A_h p.ω_h p.ν_h * U_h = U_h * Jh_s)
    (hJ2 : dampedJacobiApproxInv B_2h p.ω_2h p.ν_2h * U_2h = U_2h * J2_s)
    (hJ4 : dampedJacobiApproxInv B_4h p.ω_4h p.ν_4h * U_4h = U_4h * J4_s)
    (hPh : P_h * U_2h = U_h * Ph_s) (hRh : P_hᴴ * U_h = U_2h * Ph_sᴴ)
    (hP2 : P_2h * U_4h = U_2h * P2_s) (hR2 : P_2hᴴ * U_2h = U_4h * P2_sᴴ)
    (w : EuclideanSpace ℂ J_h) :
    threeGridPreconditioner A_h A_2h B_2h B_4h P_h P_2h p (U_h.toEuclideanLin w) =
      U_h.toEuclideanLin (
        let z_pre := gmresPrecondSmoother Ah_s Jh_s p.m_h w 0
        let r_2h := Ph_sᴴ.toEuclideanLin (w - Ah_s.toEuclideanLin z_pre)
        let e_2h := symbolMiddleKrylovCorrection A2_s B2_s J2_s B4_s J4_s P2_s
          p.m_2h p.m_4h p.m_mid r_2h
        gmresPrecondSmoother Ah_s Jh_s p.m_h w (z_pre + Ph_s.toEuclideanLin e_2h)) := by
  have hV2 : ∀ q : EuclideanSpace ℂ J_2h,
      shiftedVCycle B_2h B_4h P_2h p.ω_2h p.ω_4h p.ν_2h p.m_2h p.ν_4h p.m_4h
          (U_2h.toEuclideanLin q) =
        U_2h.toEuclideanLin (symbolShiftedVCycle B2_s J2_s B4_s J4_s P2_s p.m_2h p.m_4h q) := by
    intro q
    rw [shiftedVCycle_def, symbolShiftedVCycle_def]; dsimp only
    have hy : gmresJacobiSmoother B_2h p.ω_2h p.ν_2h p.m_2h (U_2h.toEuclideanLin q) 0 =
        U_2h.toEuclideanLin (gmresPrecondSmoother B2_s J2_s p.m_2h q 0) := by
      simpa using gmresPrecondSmoother_isometry_equivariant hU2 hB2 hJ2 p.m_2h q 0
    rw [hy]
    set y2s := gmresPrecondSmoother B2_s J2_s p.m_2h q 0
    have hq4 : P_2hᴴ.toEuclideanLin (U_2h.toEuclideanLin q - B_2h.toEuclideanLin
          (U_2h.toEuclideanLin y2s)) =
        U_4h.toEuclideanLin (P2_sᴴ.toEuclideanLin (q - B2_s.toEuclideanLin y2s)) := by
      rw [toEuclideanLin_mul_eq B_2h U_2h (U_2h * B2_s) hB2,
        show (U_2h * B2_s).toEuclideanLin y2s = U_2h.toEuclideanLin (B2_s.toEuclideanLin y2s) by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
        ← map_sub, toEuclideanLin_mul_eq P_2hᴴ U_2h (U_4h * P2_sᴴ) hR2]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hq4]
    set q4s := P2_sᴴ.toEuclideanLin (q - B2_s.toEuclideanLin y2s)
    have he4 : gmresJacobiSmoother B_4h p.ω_4h p.ν_4h p.m_4h (U_4h.toEuclideanLin q4s) 0 =
        U_4h.toEuclideanLin (gmresPrecondSmoother B4_s J4_s p.m_4h q4s 0) := by
      simpa using gmresPrecondSmoother_isometry_equivariant hU4 hB4 hJ4 p.m_4h q4s 0
    rw [he4]
    set e4s := gmresPrecondSmoother B4_s J4_s p.m_4h q4s 0
    have hPe4 : P_2h.toEuclideanLin (U_4h.toEuclideanLin e4s) =
        U_2h.toEuclideanLin (P2_s.toEuclideanLin e4s) := by
      rw [toEuclideanLin_mul_eq P_2h U_4h (U_2h * P2_s) hP2]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hPe4, ← map_add]
    exact gmresPrecondSmoother_isometry_equivariant hU2 hB2 hJ2 p.m_2h q
      (y2s + P2_s.toEuclideanLin e4s)
  have hMid : ∀ r : EuclideanSpace ℂ J_2h,
      middleKrylovCorrection A_2h B_2h B_4h P_2h p.ω_2h p.ω_4h p.ν_2h p.m_2h p.ν_4h p.m_4h
          p.m_mid (U_2h.toEuclideanLin r) =
        U_2h.toEuclideanLin (symbolMiddleKrylovCorrection A2_s B2_s J2_s B4_s J4_s P2_s
          p.m_2h p.m_4h p.m_mid r) := fun r ↦ by
    rw [middleKrylovCorrection_def, symbolMiddleKrylovCorrection_def]
    simpa using fgmresApprox_isometry_equivariant hU2 hA2 hV2 r 0 p.m_mid
  rw [threeGridPreconditioner_def]; dsimp only
  have hzpre : gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h (U_h.toEuclideanLin w) 0 =
      U_h.toEuclideanLin (gmresPrecondSmoother Ah_s Jh_s p.m_h w 0) := by
    simpa using gmresPrecondSmoother_isometry_equivariant hUh hAh hJh p.m_h w 0
  rw [hzpre]
  set zps := gmresPrecondSmoother Ah_s Jh_s p.m_h w 0
  have hr2 : P_hᴴ.toEuclideanLin (U_h.toEuclideanLin w - A_h.toEuclideanLin
        (U_h.toEuclideanLin zps)) =
      U_2h.toEuclideanLin (Ph_sᴴ.toEuclideanLin (w - Ah_s.toEuclideanLin zps)) := by
    rw [toEuclideanLin_mul_eq A_h U_h (U_h * Ah_s) hAh,
      show (U_h * Ah_s).toEuclideanLin zps = U_h.toEuclideanLin (Ah_s.toEuclideanLin zps) by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      ← map_sub, toEuclideanLin_mul_eq P_hᴴ U_h (U_2h * Ph_sᴴ) hRh]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hr2, hMid]
  set e2s := symbolMiddleKrylovCorrection A2_s B2_s J2_s B4_s J4_s P2_s p.m_2h p.m_4h p.m_mid
    (Ph_sᴴ.toEuclideanLin (w - Ah_s.toEuclideanLin zps))
  have hPe2 : P_h.toEuclideanLin (U_2h.toEuclideanLin e2s) =
      U_h.toEuclideanLin (Ph_s.toEuclideanLin e2s) := by
    rw [toEuclideanLin_mul_eq P_h U_2h (U_h * Ph_s) hPh]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hPe2, ← map_add]
  exact gmresPrecondSmoother_isometry_equivariant hUh hAh hJh p.m_h w
    (zps + Ph_s.toEuclideanLin e2s)

end IsometricEquivariance

/-! ### 3. Unitary Three-Level Fourier Bases and Intertwining -/

section UnitaryFourierBases

/-- Unitary fine-grid 192-column Fourier basis $U_h(\bm\theta)$ on $(4N_1, 4N_2, 4N_3)$. -/
noncomputable def unitaryFineBasisMat (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    Matrix (PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) TwoCoarseEdgeIdx ℂ :=
  (((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) •
    Matrix.of fun p ⟨β, α, s⟩ ↦ edgeFourierMode (twoCoarseFreq θ β α) (Pi.single s 1) p

/-- Unitary middle-grid 24-column Fourier basis $U_{2h}(\bm\theta)$ on $(2N_1, 2N_2, 2N_3)$. -/
noncomputable def unitaryMidBasisMat (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    Matrix (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) HarmonicEdgeIdx ℂ :=
  (((Real.sqrt (8 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) • edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ)

/-- Unitary bottom-grid 3-column Fourier basis $U_{4h}(\bm\theta)$ on $(N_1, N_2, N_3)$. -/
noncomputable def unitaryCoarseBasisMat (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (Fin 3) ℂ :=
  (((Real.sqrt (N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) • coarseFourierBasisMat N₁ N₂ N₃ (doubleFreq θ)

private lemma inv_sqrt_mul_inv_sqrt_C {x : ℝ} (hx : 0 < x) :
    (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (((Real.sqrt x)⁻¹ : ℝ) : ℂ) * (x : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hx.le,
    inv_mul_cancel₀ hx.ne', Complex.ofReal_one]

/-- Unitary orthonormality $U_{4h}^* U_{4h} = I_3$. -/
theorem unitaryCoarseBasisMat_conjTranspose_mul (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (θ : Fin 3 → ℝ) :
    (unitaryCoarseBasisMat N₁ N₂ N₃ θ)ᴴ * unitaryCoarseBasisMat N₁ N₂ N₃ θ = 1 := by
  have hpos : (0 : ℝ) < (N₁ * N₂ * N₃ : ℝ) := by
    have h1 : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
    have h2 : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (NeZero.pos N₂)
    have h3 : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
    positivity
  rw [unitaryCoarseBasisMat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    coarseFourierBasisMat_conjTranspose_mul, smul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal]
  have hcast : ((N₁ * N₂ * N₃ : ℕ) : ℂ) = ((N₁ * N₂ * N₃ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, inv_sqrt_mul_inv_sqrt_C hpos, one_smul]

/-- Unitary orthonormality $U_{2h}^* U_{2h} = I_{24}$. -/
theorem unitaryMidBasisMat_conjTranspose_mul (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (θ : Fin 3 → ℝ) :
    (unitaryMidBasisMat N₁ N₂ N₃ θ)ᴴ * unitaryMidBasisMat N₁ N₂ N₃ θ = 1 := by
  have hpos : (0 : ℝ) < (8 * N₁ * N₂ * N₃ : ℝ) := by
    have h1 : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
    have h2 : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (NeZero.pos N₂)
    have h3 : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
    positivity
  rw [unitaryMidBasisMat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    edgeHarmonicBasisMat_conjTranspose_mul, smul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal]
  have hcast : ((8 * N₁ * N₂ * N₃ : ℕ) : ℂ) = ((8 * N₁ * N₂ * N₃ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, inv_sqrt_mul_inv_sqrt_C hpos, one_smul]

private lemma zmod_four_mul_orthog_sum (N : ℕ) [NeZero N] (b b' a a' : Fin 2) :
    (∑ m : ZMod (4 * N),
      Complex.exp (Complex.I *
        (((((Real.pi / 2) * ((b.val : ℝ) - (b'.val : ℝ)) +
            Real.pi * ((a.val : ℝ) - (a'.val : ℝ))) * (m.val : ℝ) : ℝ) : ℂ)))) =
      if b = b' ∧ a = a' then ((4 * N : ℕ) : ℂ) else 0 := by
  have _ : NeZero (4 * N) := ⟨mul_ne_zero (by decide) (NeZero.ne N)⟩
  let q : ℤ := ((b.val : ℤ) - (b'.val : ℤ)) + 2 * ((a.val : ℤ) - (a'.val : ℤ))
  have harg : ∀ m : ZMod (4 * N),
      Complex.I *
        (((((Real.pi / 2) * ((b.val : ℝ) - (b'.val : ℝ)) +
            Real.pi * ((a.val : ℝ) - (a'.val : ℝ))) * (m.val : ℝ) : ℝ) : ℂ)) =
        (m.val : ℂ) * (Complex.I * ((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ)) := fun m ↦ by
    dsimp only [q]; push_cast; ring
  have hsum : (∑ m : ZMod (4 * N),
      Complex.exp (Complex.I *
        (((((Real.pi / 2) * ((b.val : ℝ) - (b'.val : ℝ)) +
            Real.pi * ((a.val : ℝ) - (a'.val : ℝ))) * (m.val : ℝ) : ℝ) : ℂ)))) =
      ∑ k ∈ Finset.range (4 * N),
        (Complex.exp (Complex.I * ((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ))) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    refine Fintype.sum_equiv (ZMod.finEquiv (4 * N)).toEquiv _ _ fun k ↦ ?_
    rw [harg, ← Complex.exp_nat_mul]
    congr 2
    have hval : (ZMod.finEquiv (4 * N) k).val = k.val := by
      generalize h4N : 4 * N = M at *
      cases M with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => rfl
    exact_mod_cast hval.symm
  rw [hsum]
  set r : ℂ := Complex.exp (Complex.I * ((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ))
  have hr4 : r ^ 4 = 1 := by
    rw [← Complex.exp_nat_mul]
    have h4 : ((4 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ)) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h4, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hba : b = b' ∧ a = a'
  · rcases hba with ⟨rfl, rfl⟩
    have hq0 : q = 0 := by simp [q]
    have hr1 : r = 1 := by simp [r, hq0]
    simp [hr1]
  · simp only [hba, ↓reduceIte]
    have hr_ne : r ≠ 1 := by
      have hre_eq : r.re = Real.cos (Real.pi / 2 * (q : ℝ)) := by
        have hpi : Complex.I * ((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ) =
            ((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ) * Complex.I := mul_comm _ _
        rw [show r = Complex.exp (((Real.pi / 2 * (q : ℝ) : ℝ) : ℂ) * Complex.I) by
          simpa [r] using congrArg Complex.exp hpi, Complex.exp_ofReal_mul_I_re]
      have hq_vals : q = 1 ∨ q = -1 ∨ q = 2 ∨ q = -2 ∨ q = 3 ∨ q = -3 := by
        have hb1 : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        have hb2 : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
        have ha1 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        have ha2 : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
        rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
          rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        all_goals
          first
          | exact (hba ⟨rfl, rfl⟩).elim
          | (dsimp only [q]; omega)
      intro h1
      have hre := congrArg Complex.re h1
      rw [hre_eq, Complex.one_re] at hre
      rcases hq_vals with hq | hq | hq | hq | hq | hq
      · rw [hq] at hre; norm_num [Real.cos_pi_div_two] at hre
      · rw [hq] at hre; norm_num [Real.cos_neg, Real.cos_pi_div_two] at hre
      · rw [hq] at hre; norm_num [Real.cos_pi] at hre
      · rw [hq] at hre; norm_num [Real.cos_neg, Real.cos_pi] at hre
      · rw [hq] at hre
        have h3 : Real.cos (Real.pi / 2 * ((3 : ℤ) : ℝ)) = 0 := by
          rw [show Real.pi / 2 * ((3 : ℤ) : ℝ) = Real.pi / 2 + Real.pi by push_cast; ring,
            Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        linarith
      · rw [hq] at hre
        have h3 : Real.cos (Real.pi / 2 * ((-3 : ℤ) : ℝ)) = 0 := by
          rw [show Real.pi / 2 * ((-3 : ℤ) : ℝ) = -(Real.pi / 2 + Real.pi) by push_cast; ring,
            Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        linarith
    have hmul := geom_sum_mul r (4 * N)
    have hrpow : r ^ (4 * N) = 1 := by rw [pow_mul, hr4, one_pow]
    rw [hrpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne)

/-- Unitary orthonormality $U_h^* U_h = I_{192}$ of the 192-column two-coarsening Fourier basis. -/
theorem unitaryFineBasisMat_conjTranspose_mul (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (θ : Fin 3 → ℝ) :
    (unitaryFineBasisMat N₁ N₂ N₃ θ)ᴴ * unitaryFineBasisMat N₁ N₂ N₃ θ = 1 := by
  have _ : NeZero (4 * N₁) := ⟨mul_ne_zero (by decide) (NeZero.ne N₁)⟩
  have _ : NeZero (4 * N₂) := ⟨mul_ne_zero (by decide) (NeZero.ne N₂)⟩
  have _ : NeZero (4 * N₃) := ⟨mul_ne_zero (by decide) (NeZero.ne N₃)⟩
  have hpos : (0 : ℝ) < (64 * N₁ * N₂ * N₃ : ℝ) := by
    have h1 : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
    have h2 : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (NeZero.pos N₂)
    have h3 : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
    positivity
  let F := Matrix.of fun (p : PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃))
      (idx : TwoCoarseEdgeIdx) ↦
    edgeFourierMode (twoCoarseFreq θ idx.1 idx.2.1) (Pi.single idx.2.2 1) p
  have hF : Fᴴ * F = ((64 * N₁ * N₂ * N₃ : ℕ) : ℂ) • (1 : Matrix TwoCoarseEdgeIdx _ ℂ) := by
    ext ⟨β, α, r⟩ ⟨β', α', s⟩
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      have hsum_dir : (∑ p : PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃),
            Fᴴ (β, α, r) p * F p (β', α', r)) =
          ∑ m₁ : ZMod (4 * N₁), ∑ m₂ : ZMod (4 * N₂), ∑ m₃ : ZMod (4 * N₃),
            star (Complex.exp (Complex.I * ((twoCoarseFreq θ β α 0 *
                ((m₁.val : ℝ) + if r = 0 then 1 / 2 else 0) +
              twoCoarseFreq θ β α 1 * ((m₂.val : ℝ) + if r = 1 then 1 / 2 else 0) +
              twoCoarseFreq θ β α 2 * ((m₃.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((twoCoarseFreq θ β' α' 0 *
                ((m₁.val : ℝ) + if r = 0 then 1 / 2 else 0) +
              twoCoarseFreq θ β' α' 1 * ((m₂.val : ℝ) + if r = 1 then 1 / 2 else 0) +
              twoCoarseFreq θ β' α' 2 * ((m₃.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ)) := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
            Finset.sum_congr rfl fun m₃ _ ↦ ?_
          simp [F, Matrix.conjTranspose_apply, edgeFourierMode_def]
        · intro t _ htr
          exact Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦
            Finset.sum_eq_zero fun m₃ _ ↦ by
              simp [F, Matrix.conjTranspose_apply, edgeFourierMode_def,
                Pi.single_eq_of_ne htr]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      rw [hsum_dir]
      set δ₀ : ℝ := (Real.pi / 2) * ((β'.1.val : ℝ) - (β.1.val : ℝ)) +
        Real.pi * ((α'.1.val : ℝ) - (α.1.val : ℝ))
      set δ₁ : ℝ := (Real.pi / 2) * ((β'.2.1.val : ℝ) - (β.2.1.val : ℝ)) +
        Real.pi * ((α'.2.1.val : ℝ) - (α.2.1.val : ℝ))
      set δ₂ : ℝ := (Real.pi / 2) * ((β'.2.2.val : ℝ) - (β.2.2.val : ℝ)) +
        Real.pi * ((α'.2.2.val : ℝ) - (α.2.2.val : ℝ))
      set off : ℂ := Complex.exp (Complex.I *
        ((δ₀ * (if r = 0 then (1 / 2 : ℝ) else 0) +
          δ₁ * (if r = 1 then (1 / 2 : ℝ) else 0) +
          δ₂ * (if r = 2 then (1 / 2 : ℝ) else 0) : ℝ) : ℂ))
      have hterm : ∀ (m₁ : ZMod (4 * N₁)) (m₂ : ZMod (4 * N₂)) (m₃ : ZMod (4 * N₃)),
          star (Complex.exp (Complex.I * ((twoCoarseFreq θ β α 0 *
                ((m₁.val : ℝ) + if r = 0 then 1 / 2 else 0) +
              twoCoarseFreq θ β α 1 * ((m₂.val : ℝ) + if r = 1 then 1 / 2 else 0) +
              twoCoarseFreq θ β α 2 * ((m₃.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((twoCoarseFreq θ β' α' 0 *
                ((m₁.val : ℝ) + if r = 0 then 1 / 2 else 0) +
              twoCoarseFreq θ β' α' 1 * ((m₂.val : ℝ) + if r = 1 then 1 / 2 else 0) +
              twoCoarseFreq θ β' α' 2 * ((m₃.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ)) =
          off * (Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ))) := by
        intro m₁ m₂ m₃
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_add]
        simp only [off, ← Complex.exp_add]
        congr 1
        simp only [δ₀, δ₁, δ₂, twoCoarseFreq_def, aliasBit_zero, aliasBit_one, aliasBit_two]
        push_cast; ring
      have hfac3 : (∑ m₁ : ZMod (4 * N₁), ∑ m₂ : ZMod (4 * N₂), ∑ m₃ : ZMod (4 * N₃),
            off * (Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ)))) =
          off * ((∑ m₁ : ZMod (4 * N₁), Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ m₂ : ZMod (4 * N₂), Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ m₃ : ZMod (4 * N₃), Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ)))) := by
        have h12 :
            (∑ m₁ : ZMod (4 * N₁), Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ))) *
              (∑ m₂ : ZMod (4 * N₂), Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ))) *
              (∑ m₃ : ZMod (4 * N₃), Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ))) =
            ∑ m₁ : ZMod (4 * N₁), ∑ m₂ : ZMod (4 * N₂), ∑ m₃ : ZMod (4 * N₃),
              Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ)) := by
          symm
          calc (∑ m₁ : ZMod (4 * N₁), ∑ m₂ : ZMod (4 * N₂), ∑ m₃ : ZMod (4 * N₃),
                Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ)))
              = ∑ m₁ : ZMod (4 * N₁), ∑ m₂ : ZMod (4 * N₂),
                  (Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ)) *
                    Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ))) *
                  ∑ m₃ : ZMod (4 * N₃),
                    Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
                rw [← Finset.mul_sum]
            _ = ∑ m₁ : ZMod (4 * N₁),
                  (Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ)) *
                    ∑ m₂ : ZMod (4 * N₂),
                      Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ))) *
                  ∑ m₃ : ZMod (4 * N₃),
                    Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = (∑ m₁ : ZMod (4 * N₁),
                    Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ))) *
                  (∑ m₂ : ZMod (4 * N₂),
                    Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ))) *
                  (∑ m₃ : ZMod (4 * N₃),
                    Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ))) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul]
        rw [h12, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [hfac3,
        show (∑ m₁ : ZMod (4 * N₁), Complex.exp (Complex.I * ((δ₀ * (m₁.val : ℝ) : ℝ) : ℂ))) =
          if β'.1 = β.1 ∧ α'.1 = α.1 then ((4 * N₁ : ℕ) : ℂ) else 0 from
            zmod_four_mul_orthog_sum N₁ β'.1 β.1 α'.1 α.1,
        show (∑ m₂ : ZMod (4 * N₂), Complex.exp (Complex.I * ((δ₁ * (m₂.val : ℝ) : ℝ) : ℂ))) =
          if β'.2.1 = β.2.1 ∧ α'.2.1 = α.2.1 then ((4 * N₂ : ℕ) : ℂ) else 0 from
            zmod_four_mul_orthog_sum N₂ β'.2.1 β.2.1 α'.2.1 α.2.1,
        show (∑ m₃ : ZMod (4 * N₃), Complex.exp (Complex.I * ((δ₂ * (m₃.val : ℝ) : ℝ) : ℂ))) =
          if β'.2.2 = β.2.2 ∧ α'.2.2 = α.2.2 then ((4 * N₃ : ℕ) : ℂ) else 0 from
            zmod_four_mul_orthog_sum N₃ β'.2.2 β.2.2 α'.2.2 α.2.2]
      by_cases heq : β = β' ∧ α = α'
      · rcases heq with ⟨rfl, rfl⟩
        have hoff1 : off = 1 := by simp [off, δ₀, δ₁, δ₂]
        simp only [and_self, ↓reduceIte, hoff1, one_mul, Matrix.one_apply_eq, mul_one]
        push_cast; ring
      · have hne : (β, α, r) ≠ (β', α', r) := fun h ↦
          heq ⟨congrArg Prod.fst h, congrArg (fun x ↦ x.2.1) h⟩
        rw [Matrix.one_apply_ne hne, mul_zero]
        by_cases h0 : β'.1 = β.1 ∧ α'.1 = α.1
        · by_cases h1 : β'.2.1 = β.2.1 ∧ α'.2.1 = α.2.1
          · by_cases h2 : β'.2.2 = β.2.2 ∧ α'.2.2 = α.2.2
            · exfalso; apply heq
              refine ⟨Prod.ext h0.1.symm (Prod.ext h1.1.symm h2.1.symm),
                Prod.ext h0.2.symm (Prod.ext h1.2.symm h2.2.symm)⟩
            · simp [h2]
          · simp [h1]
        · simp [h0]
    · have hne : (β, α, r) ≠ (β', α', s) := fun h ↦ hrs (congrArg (fun x ↦ x.2.2) h)
      rw [Matrix.one_apply_ne hne, mul_zero]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hpr : p.1 = r
      · subst hpr
        simp [F, Matrix.conjTranspose_apply, edgeFourierMode_def, Pi.single_eq_of_ne hrs]
      · simp [F, Matrix.conjTranspose_apply, edgeFourierMode_def, Pi.single_eq_of_ne hpr]
  rw [unitaryFineBasisMat, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hF,
    smul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
  have hcast : ((64 * N₁ * N₂ * N₃ : ℕ) : ℂ) = ((64 * N₁ * N₂ * N₃ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, inv_sqrt_mul_inv_sqrt_C hpos, one_smul]

private lemma sqrt_eight_mul_inv_sqrt_mul {x : ℝ} (hx : 0 < x) :
    (((Real.sqrt (8 * x))⁻¹ : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) =
      (((Real.sqrt x)⁻¹ : ℝ) : ℂ) := by
  have h8 : (0 : ℝ) ≤ 8 := by norm_num
  have hs : Real.sqrt (8 * x) = Real.sqrt 8 * Real.sqrt x := Real.sqrt_mul h8 x
  have h8pos : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  rw [← Complex.ofReal_mul]; congr 1
  rw [hs, mul_inv]
  field_simp [h8pos.ne']

private lemma edgeFourierMode_periodicEdgeIdxFourEquiv (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (φ : Fin 3 → ℝ) (U : Fin 3 → ℂ)
    (p : PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) :
    edgeFourierMode φ U (periodicEdgeIdxFourEquiv N₁ N₂ N₃ p) = edgeFourierMode φ U p := by
  have hv := periodicEdgeIdxFourEquiv_vals N₁ N₂ N₃ p
  rw [edgeFourierMode_def, edgeFourierMode_def, periodicEdgeIdxFourEquiv_fst, hv.1, hv.2.1, hv.2.2]

private lemma neZeroTwoMul (N : ℕ) [NeZero N] : NeZero (2 * N) :=
  ⟨mul_ne_zero (by decide) (NeZero.ne N)⟩

private lemma neZeroFourMul (N : ℕ) [NeZero N] : NeZero (4 * N) :=
  ⟨mul_ne_zero (by decide) (NeZero.ne N)⟩

/-- **Exact unitary three-level Fourier intertwining**:
on any nested periodic hierarchy $(4N_1, 4N_2, 4N_3) \leftarrow (2N_1, 2N_2, 2N_3) \leftarrow
(N_1, N_2, N_3)$ with admissible bottom frequency $4\bm\theta$, the unitary bases
$U_h, U_{2h}, U_{4h}$ intertwine all three periodic Maxwell operators and both
prolongation/restriction pairs with the 192D / 24D / 3D Fourier symbols. -/
theorem unitary_transfers_and_operators_intertwine {N₁ N₂ N₃ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero N₃] {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    (k₀ σ : ℝ) {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (quadFreq θ)) :
    let U_h := unitaryFineBasisMat N₁ N₂ N₃ θ
    let U_2h := unitaryMidBasisMat N₁ N₂ N₃ θ
    let U_4h := unitaryCoarseBasisMat N₁ N₂ N₃ θ
    periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 * U_h =
        U_h * twoCoarseMaxwellSymbol τ h k₀ 0 θ ∧
      periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ σ * U_2h =
        U_2h * harmonicMaxwellSymbol τ (2 * h) k₀ σ (doubleFreq θ) ∧
      periodicShiftedMatrix N₁ N₂ N₃ τ (4 * h) k₀ σ * U_4h =
        U_4h * edgeMaxwellSymbol τ (4 * h) k₀ σ (quadFreq θ) ∧
      edgeProlongation N₁ N₂ N₃ * U_4h = U_2h * middleUnitaryProlongation θ ∧
      (edgeProlongation N₁ N₂ N₃)ᴴ * U_2h = U_4h * (middleUnitaryProlongation θ)ᴴ ∧
      midToFineProlongation N₁ N₂ N₃ * U_2h = U_h * twoCoarseUnitaryProlongation θ ∧
      (midToFineProlongation N₁ N₂ N₃)ᴴ * U_h = U_2h * (twoCoarseUnitaryProlongation θ)ᴴ := by
  have _ := neZeroTwoMul N₁; have _ := neZeroTwoMul N₂; have _ := neZeroTwoMul N₃
  have _ := neZeroFourMul N₁; have _ := neZeroFourMul N₂; have _ := neZeroFourMul N₃
  have hNpos : (0 : ℝ) < (N₁ * N₂ * N₃ : ℝ) := by
    have h1 : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (NeZero.pos N₁)
    have h2 : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (NeZero.pos N₂)
    have h3 : (0 : ℝ) < N₃ := Nat.cast_pos.mpr (NeZero.pos N₃)
    positivity
  have h2Npos : (0 : ℝ) < (8 * N₁ * N₂ * N₃ : ℝ) := by linarith
  have hprop2 := prop_lfa_edge_harmonics N₁ N₂ N₃ hτ (by linarith : 0 < 2 * h) k₀ σ
    (θ := doubleFreq θ) hθ
  let Fraw : Matrix (PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) TwoCoarseEdgeIdx ℂ :=
    Matrix.of fun p ⟨β, α, s⟩ ↦ edgeFourierMode (twoCoarseFreq θ β α) (Pi.single s 1) p
  have hAh : periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 *
      unitaryFineBasisMat N₁ N₂ N₃ θ =
      unitaryFineBasisMat N₁ N₂ N₃ θ * twoCoarseMaxwellSymbol τ h k₀ 0 θ := by
    rw [unitaryFineBasisMat, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; ext p ⟨β, α, s⟩
    have hcol : (periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 * Fraw) p (β, α, s) =
        (periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 *ᵥ
          edgeFourierMode (twoCoarseFreq θ β α) (Pi.single s 1)) p := by
      rw [Matrix.mul_apply]; simp [Fraw, Matrix.mulVec, dotProduct]
    change (periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 * Fraw) p (β, α, s) =
      (Fraw * twoCoarseMaxwellSymbol τ h k₀ 0 θ) p (β, α, s)
    rw [hcol, periodicShiftedMatrix_mulVec_edgeFourierMode (4 * N₁) (4 * N₂) (4 * N₃) hτ hh k₀ 0
      (isPeriodicGridFreq_twoCoarseFreq hθ β α) (Pi.single s 1),
      Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single β]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single α]
      · simp only [Fraw, twoCoarseMaxwellSymbol_def, twoCoarseBlockDiag_apply, and_self, ↓reduceIte,
          Matrix.of_apply, edgeFourierMode_def]
        rw [Finset.sum_eq_single p.1]
        · simp [mul_comm]
        · intro t _ htp; simp [Pi.single_eq_of_ne (Ne.symm htp)]
        · intro hm; exact (hm (Finset.mem_univ p.1)).elim
      · intro α' _ hα'
        exact Finset.sum_eq_zero fun t _ ↦ by
          simp [twoCoarseMaxwellSymbol_def, twoCoarseBlockDiag_apply, hα']
      · intro hm; exact (hm (Finset.mem_univ α)).elim
    · intro β' _ hβ'
      exact Finset.sum_eq_zero fun ⟨α', t⟩ _ ↦ by
        simp [twoCoarseMaxwellSymbol_def, twoCoarseBlockDiag_apply, hβ']
    · intro hm; exact (hm (Finset.mem_univ β)).elim
  have hA2 : periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ σ *
      unitaryMidBasisMat N₁ N₂ N₃ θ =
      unitaryMidBasisMat N₁ N₂ N₃ θ * harmonicMaxwellSymbol τ (2 * h) k₀ σ (doubleFreq θ) := by
    rw [unitaryMidBasisMat, Matrix.mul_smul, Matrix.smul_mul, hprop2.2.2.1]
  have hA4 : periodicShiftedMatrix N₁ N₂ N₃ τ (4 * h) k₀ σ *
      unitaryCoarseBasisMat N₁ N₂ N₃ θ =
      unitaryCoarseBasisMat N₁ N₂ N₃ θ * edgeMaxwellSymbol τ (4 * h) k₀ σ (quadFreq θ) := by
    rw [unitaryCoarseBasisMat, Matrix.mul_smul, Matrix.smul_mul,
      show 4 * h = 2 * (2 * h) by ring, quadFreq, hprop2.2.2.2.1]
  have hP2 : edgeProlongation N₁ N₂ N₃ * unitaryCoarseBasisMat N₁ N₂ N₃ θ =
      unitaryMidBasisMat N₁ N₂ N₃ θ * middleUnitaryProlongation θ := by
    rw [unitaryCoarseBasisMat, unitaryMidBasisMat, middleUnitaryProlongation_def,
      unitaryHarmonicProlongation_def, Matrix.mul_smul, hprop2.2.2.2.2.1, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    congr 1
    have h8 : (8 * N₁ * N₂ * N₃ : ℝ) = 8 * (N₁ * N₂ * N₃ : ℝ) := by ring
    rw [h8, mul_comm ((Real.sqrt 8 : ℝ) : ℂ), sqrt_eight_mul_inv_sqrt_mul hNpos]
  have hR2 : (edgeProlongation N₁ N₂ N₃)ᴴ * unitaryMidBasisMat N₁ N₂ N₃ θ =
      unitaryCoarseBasisMat N₁ N₂ N₃ θ * (middleUnitaryProlongation θ)ᴴ := by
    rw [← edgeRestriction_def, unitaryMidBasisMat, unitaryCoarseBasisMat,
      middleUnitaryProlongation_def, unitaryHarmonicProlongation_def, Matrix.mul_smul,
      hprop2.2.2.2.2.2.1, harmonicRestrictionSymbol_def, Matrix.conjTranspose_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    have h8 : (8 * N₁ * N₂ * N₃ : ℝ) = 8 * (N₁ * N₂ * N₃ : ℝ) := by ring
    calc (((Real.sqrt (8 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) * (8 : ℂ)
        = (((Real.sqrt (8 * (N₁ * N₂ * N₃ : ℝ)))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt 8 : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ)) := by
            rw [h8, sqrt_eight_mul_self_C]
      _ = ((((Real.sqrt (8 * (N₁ * N₂ * N₃ : ℝ)))⁻¹ : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ)) *
            ((Real.sqrt 8 : ℝ) : ℂ) := by ring
      _ = ((Real.sqrt 8 : ℝ) : ℂ) * (((Real.sqrt (N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) := by
            rw [sqrt_eight_mul_inv_sqrt_mul hNpos, mul_comm]
  have hPh_raw : ∀ (β : AliasIdx) (s : Fin 3) (p : PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)),
      (midToFineProlongation N₁ N₂ N₃ * edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ)) p (β, s) =
        ∑ α : AliasIdx, ∑ r : Fin 3,
          edgeFourierMode (twoCoarseFreq θ β α) (Pi.single r 1) p *
            harmonicProlongationSymbol (halfAliasFreq θ β) (α, r) s := by
    intro β s p
    have hP1 := edgeProlongation_mul_coarseFourierBasisMat (2 * N₁) (2 * N₂) (2 * N₃)
      (isPeriodicGridFreq_halfAliasFreq hθ β)
    have hcol := congrFun (congrFun hP1 (periodicEdgeIdxFourEquiv N₁ N₂ N₃ p)) s
    have hL : (midToFineProlongation N₁ N₂ N₃ *
          edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ)) p (β, s) =
        (edgeProlongation (2 * N₁) (2 * N₂) (2 * N₃) *
          coarseFourierBasisMat (2 * N₁) (2 * N₂) (2 * N₃) (halfAliasFreq θ β))
            (periodicEdgeIdxFourEquiv N₁ N₂ N₃ p) s := by
      simp only [Matrix.mul_apply, midToFineProlongation_def, Matrix.submatrix_apply, id_eq,
        edgeHarmonicBasisMat_def, coarseFourierBasisMat_def, Matrix.of_apply,
        doubleFreq_halfAliasFreq]
    rw [hL, hcol, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [edgeHarmonicBasisMat_def, Matrix.of_apply, aliasFreq_halfAliasFreq,
      edgeFourierMode_periodicEdgeIdxFourEquiv]
  have hPh : midToFineProlongation N₁ N₂ N₃ * unitaryMidBasisMat N₁ N₂ N₃ θ =
      unitaryFineBasisMat N₁ N₂ N₃ θ * twoCoarseUnitaryProlongation θ := by
    ext p ⟨β, s⟩
    rw [unitaryMidBasisMat, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, hPh_raw β s p,
      unitaryFineBasisMat, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hRHS : (Fraw * twoCoarseUnitaryProlongation θ) p (β, s) =
        ∑ α : AliasIdx, ∑ r : Fin 3,
          edgeFourierMode (twoCoarseFreq θ β α) (Pi.single r 1) p *
            (((Real.sqrt 8 : ℝ) : ℂ) *
              harmonicProlongationSymbol (halfAliasFreq θ β) (α, r) s) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single β]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Fraw, Matrix.of_apply, twoCoarseUnitaryProlongation_apply, ↓reduceIte,
          unitaryHarmonicProlongation_def, Matrix.smul_apply, smul_eq_mul]
      · intro β' _ hβ'
        exact Finset.sum_eq_zero fun ⟨α', r'⟩ _ ↦ by
          simp [twoCoarseUnitaryProlongation_apply, hβ']
      · intro hm; exact (hm (Finset.mem_univ β)).elim
    change (((Real.sqrt (8 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
        (∑ α : AliasIdx, ∑ r : Fin 3,
          edgeFourierMode (twoCoarseFreq θ β α) (Pi.single r 1) p *
            harmonicProlongationSymbol (halfAliasFreq θ β) (α, r) s) =
      (((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
        (Fraw * twoCoarseUnitaryProlongation θ) p (β, s)
    rw [hRHS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h64 : (64 * N₁ * N₂ * N₃ : ℝ) = 8 * (8 * N₁ * N₂ * N₃ : ℝ) := by ring
    have hs := sqrt_eight_mul_inv_sqrt_mul h2Npos
    rw [← h64] at hs
    calc (((Real.sqrt (8 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
          (edgeFourierMode (twoCoarseFreq θ β α) (Pi.single r 1) p *
            harmonicProlongationSymbol (halfAliasFreq θ β) (α, r) s)
        = ((((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ)) *
            (edgeFourierMode (twoCoarseFreq θ β α) (Pi.single r 1) p *
              harmonicProlongationSymbol (halfAliasFreq θ β) (α, r) s) := by rw [hs]
      _ = (((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
            (edgeFourierMode (twoCoarseFreq θ β α) (Pi.single r 1) p *
              (((Real.sqrt 8 : ℝ) : ℂ) *
                harmonicProlongationSymbol (halfAliasFreq θ β) (α, r) s)) := by ring
  have hRh_raw : ∀ (β α : AliasIdx) (s : Fin 3) (q : PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)),
      ((midToFineProlongation N₁ N₂ N₃)ᴴ * Fraw) q (β, α, s) =
        ∑ r : Fin 3, edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ) q (β, r) *
          harmonicRestrictionSymbol (halfAliasFreq θ β) r (α, s) := by
    intro β α s q
    have hR1 := edgeRestriction_mul_edgeHarmonicBasisMat (2 * N₁) (2 * N₂) (2 * N₃)
      (isPeriodicGridFreq_halfAliasFreq hθ β)
    have hcol := congrFun (congrFun hR1 q) (α, s)
    have hL : ((midToFineProlongation N₁ N₂ N₃)ᴴ * Fraw) q (β, α, s) =
        (edgeRestriction (2 * N₁) (2 * N₂) (2 * N₃) *
          edgeHarmonicBasisMat (2 * N₁) (2 * N₂) (2 * N₃) (halfAliasFreq θ β)) q (α, s) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv (periodicEdgeIdxFourEquiv N₁ N₂ N₃) _ _ fun p ↦ ?_
      simp only [edgeRestriction_def, Matrix.conjTranspose_apply, midToFineProlongation_def,
        Matrix.submatrix_apply, id_eq, Fraw, Matrix.of_apply, edgeHarmonicBasisMat_def,
        aliasFreq_halfAliasFreq, edgeFourierMode_periodicEdgeIdxFourEquiv]
    rw [hL, hcol, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [coarseFourierBasisMat_def, edgeHarmonicBasisMat_def, doubleFreq_halfAliasFreq]
  have hRh : (midToFineProlongation N₁ N₂ N₃)ᴴ * unitaryFineBasisMat N₁ N₂ N₃ θ =
      unitaryMidBasisMat N₁ N₂ N₃ θ * (twoCoarseUnitaryProlongation θ)ᴴ := by
    ext q ⟨β, α, s⟩
    rw [unitaryFineBasisMat, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      unitaryMidBasisMat, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    change (((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
        (((midToFineProlongation N₁ N₂ N₃)ᴴ * Fraw) q (β, α, s)) =
      (((Real.sqrt (8 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
        (edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ) * (twoCoarseUnitaryProlongation θ)ᴴ)
          q (β, α, s)
    rw [hRh_raw β α s q, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single β]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.conjTranspose_apply, twoCoarseUnitaryProlongation_apply]
      simp only [↓reduceIte, unitaryHarmonicProlongation_def, Matrix.smul_apply, smul_eq_mul,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      have hR := congrFun (congrFun (harmonicRestrictionSymbol_def (halfAliasFreq θ β)) r) (α, s)
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] at hR
      rw [hR]
      have h64 : (64 * N₁ * N₂ * N₃ : ℝ) = 8 * (8 * N₁ * N₂ * N₃ : ℝ) := by ring
      have hs := sqrt_eight_mul_inv_sqrt_mul h2Npos
      rw [← h64] at hs
      calc (((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
            (edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ) q (β, r) *
              ((8 : ℂ) * star (harmonicProlongationSymbol (halfAliasFreq θ β) (α, s) r)))
          = ((((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ)) *
              ((Real.sqrt 8 : ℝ) : ℂ) *
              (edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ) q (β, r) *
                star (harmonicProlongationSymbol (halfAliasFreq θ β) (α, s) r)) := by
              linear_combination
                (((Real.sqrt (64 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
                  edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ) q (β, r) *
                  star (harmonicProlongationSymbol (halfAliasFreq θ β) (α, s) r) *
                  sqrt_eight_mul_self_C.symm
        _ = (((Real.sqrt (8 * N₁ * N₂ * N₃ : ℝ))⁻¹ : ℝ) : ℂ) *
              (edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ) q (β, r) *
                (((Real.sqrt 8 : ℝ) : ℂ) *
                  (starRingEnd ℂ) (harmonicProlongationSymbol (halfAliasFreq θ β) (α, s) r))) := by
              rw [hs, Complex.star_def]; ring
    · intro β' _ hβ'
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Matrix.conjTranspose_apply, twoCoarseUnitaryProlongation_apply]
        simp [Ne.symm hβ']
    · intro hm; exact (hm (Finset.mem_univ β)).elim
  exact ⟨hAh, hA2, hA4, hP2, hR2, hPh, hRh⟩

/-- **Exact three-level Jacobi smoother intertwining on periodic Nédélec hierarchies**:
for $N_1, N_2, N_3 \ge 2$, the physical-space `dampedJacobiApproxInv` smoothers on levels
$h, 2h, 4h$ intertwine via $U_h, U_{2h}, U_{4h}$ with the isotropic scalar-diagonal Jacobi symbols
`twoCoarseJacobiApproxInvSymbol`, `harmonicShiftedJacobiApproxInvSymbol`, and
`jacobiApproxInvSymbol`. -/
theorem unitary_jacobi_intertwine {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃)
    {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ : ℝ)
    (p : ThreeGridSchedule) {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (quadFreq θ)) :
    let U_h := unitaryFineBasisMat N₁ N₂ N₃ θ
    let U_2h := unitaryMidBasisMat N₁ N₂ N₃ θ
    let U_4h := unitaryCoarseBasisMat N₁ N₂ N₃ θ
    dampedJacobiApproxInv (periodicPhysicalMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀)
        p.ω_h p.ν_h * U_h =
      U_h * twoCoarseJacobiApproxInvSymbol τ h k₀ 0 p.ω_h p.ν_h θ ∧
    dampedJacobiApproxInv (periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ p.σ)
        p.ω_2h p.ν_2h * U_2h =
      U_2h * harmonicShiftedJacobiApproxInvSymbol τ (2 * h) k₀ p.σ p.ω_2h p.ν_2h (doubleFreq θ) ∧
    dampedJacobiApproxInv (periodicShiftedMatrix N₁ N₂ N₃ τ (4 * h) k₀ p.σ)
        p.ω_4h p.ν_4h * U_4h =
      U_4h * jacobiApproxInvSymbol τ (4 * h) k₀ p.σ p.ω_4h p.ν_4h (quadFreq θ) := by
  have _ := neZeroTwoMul N₁; have _ := neZeroTwoMul N₂; have _ := neZeroTwoMul N₃
  have _ := neZeroFourMul N₁; have _ := neZeroFourMul N₂; have _ := neZeroFourMul N₃
  let Fraw : Matrix (PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) TwoCoarseEdgeIdx ℂ :=
    Matrix.of fun idx ⟨β, α, s⟩ ↦ edgeFourierMode (twoCoarseFreq θ β α) (Pi.single s 1) idx
  have hA_phys : periodicPhysicalMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ =
      periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 := by
    ext x y; simp [periodicPhysicalMatrix_def, periodicShiftedMatrix_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hA_phys, unitaryFineBasisMat, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; ext idx ⟨β, α, s⟩
    have hcol : (dampedJacobiApproxInv
          (periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0) p.ω_h p.ν_h * Fraw)
          idx (β, α, s) =
        (dampedJacobiApproxInv (periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0)
          p.ω_h p.ν_h *ᵥ edgeFourierMode (twoCoarseFreq θ β α) (Pi.single s 1)) idx := by
      rw [Matrix.mul_apply]; simp [Fraw, Matrix.mulVec, dotProduct]
    change (dampedJacobiApproxInv
          (periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0) p.ω_h p.ν_h * Fraw)
          idx (β, α, s) =
      (Fraw * twoCoarseJacobiApproxInvSymbol τ h k₀ 0 p.ω_h p.ν_h θ) idx (β, α, s)
    rw [hcol, dampedJacobiApproxInv_periodicShiftedMatrix_mulVec_edgeFourierMode
      (by omega) (by omega) (by omega) hτ hh k₀ 0 p.ω_h p.ν_h
      (isPeriodicGridFreq_twoCoarseFreq hθ β α) (Pi.single s 1),
      Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single β]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single α]
      · simp only [Fraw, twoCoarseJacobiApproxInvSymbol_def, twoCoarseBlockDiag_apply, and_self,
          ↓reduceIte, Matrix.of_apply, edgeFourierMode_def]
        rw [Finset.sum_eq_single idx.1]
        · simp [mul_comm]
        · intro t _ ht; simp [Pi.single_eq_of_ne (Ne.symm ht)]
        · intro hm; exact (hm (Finset.mem_univ idx.1)).elim
      · intro α' _ hα'
        exact Finset.sum_eq_zero fun t _ ↦ by
          simp [twoCoarseJacobiApproxInvSymbol_def, twoCoarseBlockDiag_apply, hα']
      · intro hm; exact (hm (Finset.mem_univ α)).elim
    · intro β' _ hβ'
      exact Finset.sum_eq_zero fun ⟨α', t⟩ _ ↦ by
        simp [twoCoarseJacobiApproxInvSymbol_def, twoCoarseBlockDiag_apply, hβ']
    · intro hm; exact (hm (Finset.mem_univ β)).elim
  · rw [unitaryMidBasisMat, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; ext idx ⟨α, s⟩
    have hcol : (dampedJacobiApproxInv
          (periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ p.σ) p.ω_2h p.ν_2h *
          edgeHarmonicBasisMat N₁ N₂ N₃ (doubleFreq θ)) idx (α, s) =
        (dampedJacobiApproxInv
          (periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ p.σ) p.ω_2h p.ν_2h *ᵥ
          edgeFourierMode (aliasFreq (doubleFreq θ) α) (Pi.single s 1)) idx := by
      rw [Matrix.mul_apply]; simp [edgeHarmonicBasisMat_def, Matrix.mulVec, dotProduct]
    rw [hcol, dampedJacobiApproxInv_periodicShiftedMatrix_mulVec_edgeFourierMode
      (by omega) (by omega) (by omega) hτ (by linarith) k₀ p.σ p.ω_2h p.ν_2h
      (isPeriodicGridFreq_aliasFreq hθ α) (Pi.single s 1),
      Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single α]
    · simp only [edgeHarmonicBasisMat_def, harmonicShiftedJacobiApproxInvSymbol_def,
        harmonicBlockDiag_apply, ↓reduceIte, Matrix.of_apply, edgeFourierMode_def]
      rw [Finset.sum_eq_single idx.1]
      · simp [mul_comm]
      · intro t _ ht; simp [Pi.single_eq_of_ne (Ne.symm ht)]
      · intro hm; exact (hm (Finset.mem_univ idx.1)).elim
    · intro α' _ hα'
      exact Finset.sum_eq_zero fun t _ ↦ by
        simp [harmonicShiftedJacobiApproxInvSymbol_def, harmonicBlockDiag_apply, hα']
    · intro hm; exact (hm (Finset.mem_univ α)).elim
  · rw [unitaryCoarseBasisMat, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; ext idx s
    have hcol : (dampedJacobiApproxInv
          (periodicShiftedMatrix N₁ N₂ N₃ τ (4 * h) k₀ p.σ) p.ω_4h p.ν_4h *
          coarseFourierBasisMat N₁ N₂ N₃ (doubleFreq θ)) idx s =
        (dampedJacobiApproxInv
          (periodicShiftedMatrix N₁ N₂ N₃ τ (4 * h) k₀ p.σ) p.ω_4h p.ν_4h *ᵥ
          edgeFourierMode (quadFreq θ) (Pi.single s 1)) idx := by
      rw [Matrix.mul_apply]
      simp [coarseFourierBasisMat_def, quadFreq, Matrix.mulVec, dotProduct]
    rw [hcol, dampedJacobiApproxInv_periodicShiftedMatrix_mulVec_edgeFourierMode
      hN₁ hN₂ hN₃ hτ (by linarith) k₀ p.σ p.ω_4h p.ν_4h hθ (Pi.single s 1),
      Matrix.mul_apply, Finset.sum_eq_single idx.1]
    · simp [coarseFourierBasisMat_def, quadFreq, edgeFourierMode_def, mul_comm]
    · intro t _ ht
      simp [coarseFourierBasisMat_def, edgeFourierMode_def, Pi.single_eq_of_ne (Ne.symm ht)]
    · intro hm; exact (hm (Finset.mem_univ idx.1)).elim

/-- **End-to-end periodic-to-symbol equivalence of `threeGridPreconditioner`**:
on any nested periodic cubic hierarchy $(4N_1, 4N_2, 4N_3) \leftarrow (2N_1, 2N_2, 2N_3) \leftarrow
(N_1, N_2, N_3)$ with $N_1, N_2, N_3 \ge 2$ and admissible bottom frequency $4\bm\theta$, applying
the physical-space nonlinear `threeGridPreconditioner` to any 192-mode harmonic residual
$U_h(\bm\theta) \bm w$ equals $U_h(\bm\theta) \widehat{\mathcal{M}}_h^{-1}(\bm\theta)[\bm w]$. -/
theorem threeGridPreconditioner_periodic_eq_symbol {N₁ N₂ N₃ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃)
    {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ : ℝ)
    (p : ThreeGridSchedule) {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (quadFreq θ))
    (w : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    let U_h := unitaryFineBasisMat N₁ N₂ N₃ θ
    threeGridPreconditioner
        (periodicPhysicalMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀)
        (periodicPhysicalMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀)
        (periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ p.σ)
        (periodicShiftedMatrix N₁ N₂ N₃ τ (4 * h) k₀ p.σ)
        (midToFineProlongation N₁ N₂ N₃)
        (coarseToMidProlongation N₁ N₂ N₃)
        p (U_h.toEuclideanLin w) =
      U_h.toEuclideanLin (threeGridSymbolPreconditioner τ h k₀ p θ w) := by
  have _ := neZeroTwoMul N₁; have _ := neZeroTwoMul N₂; have _ := neZeroTwoMul N₃
  have _ := neZeroFourMul N₁; have _ := neZeroFourMul N₂; have _ := neZeroFourMul N₃
  have hint_σ := unitary_transfers_and_operators_intertwine hτ hh k₀ p.σ hθ
  have hint_0 := unitary_transfers_and_operators_intertwine hτ hh k₀ 0 hθ
  have hjac := unitary_jacobi_intertwine hN₁ hN₂ hN₃ hτ hh k₀ p hθ
  have hAh_eq : periodicPhysicalMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ =
      periodicShiftedMatrix (4 * N₁) (4 * N₂) (4 * N₃) τ h k₀ 0 := by
    ext x y; simp [periodicPhysicalMatrix_def, periodicShiftedMatrix_def]
  have hA2_eq : periodicPhysicalMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ =
      periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ (2 * h) k₀ 0 := by
    ext x y; simp [periodicPhysicalMatrix_def, periodicShiftedMatrix_def]
  rw [threeGridSymbolPreconditioner_def, coarseToMidProlongation_def]
  exact threeGridPreconditioner_symbol_equivariant p
    (unitaryFineBasisMat_conjTranspose_mul N₁ N₂ N₃ θ)
    (unitaryMidBasisMat_conjTranspose_mul N₁ N₂ N₃ θ)
    (unitaryCoarseBasisMat_conjTranspose_mul N₁ N₂ N₃ θ)
    (by rw [hAh_eq]; exact hint_σ.1)
    (by rw [hA2_eq]; exact hint_0.2.1)
    hint_σ.2.1
    hint_σ.2.2.1
    hjac.1 hjac.2.1 hjac.2.2
    hint_σ.2.2.2.2.2.1 hint_σ.2.2.2.2.2.2
    hint_σ.2.2.2.1 hint_σ.2.2.2.2.1 w

end UnitaryFourierBases

end Papers.arxiv_2608_22903

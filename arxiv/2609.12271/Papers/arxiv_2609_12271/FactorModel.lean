module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2609_12271.Assumptions
public import TauCeti.Analysis.InnerProductSpace.Spectral.Eigenframe

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Regime-Switching Pervasive Factor Models and Empirical Block Estimates

High-dimensional regime-switching pervasive factor models, leading-eigenvector PCA score
extraction, automatic positivity of the pervasive rank, market-factor pervasive scaling, operator
Cauchy–Schwarz inequalities, and macroscopic empirical block and global signal moment convergence
under standard Lean axioms, following Section 3 and Subsection 4.2.4 of Hubeyb Gurdogan and Georg
Menz, *A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation*
(`arXiv:2609.12271`).

## Main declarations

- `combinedLoading`, `factorSignal`, `factorObs`, `factorBlockMoment`, `factorCrossMoment`,
  `regimeSignalMoment`, `globalSignalMoment`
- `IsLeadingEigenBasis`, `IsLeadingEigenBasis.isHermitian`, `IsLeadingEigenBasis.le`,
  `IsLeadingEigenBasis.isOrthonormalCols`, `exists_isLeadingEigenBasis`, `rescaledPcaSignal`,
  `empSecondMoment_rescaledPcaSignal`
- `HasPervasiveLoadings`, `HasFactorSLLN`, `HasFactorRegimeSep`, `HasNegligibleFactorError`,
  `pervasive_rank_pos`
- `allOnesLoading`, `spectralNorm_allOnesLoading`, `spectralNorm_allOnesLoading_sq`,
  `eigenvalues₀_allOnesLoading_zero`, `eigenvalues₀_allOnesLoading_of_ne_zero`
- `spectralNorm_crossMoment_le`, `proj_spectralNorm_le_spectralNorm`,
  `proj_frobeniusNorm_eq_proj_projector`, `tendsto_inv_mul_signal_sub_regime`,
  `eventually_inv_mul_factorBlockMoment_signal_le`, `tendsto_inv_mul_crossMoment`,
  `tendsto_inv_mul_globalSignalMoment_sub`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`def:pervasive_factor_model`, `eq:factor_model_controlled_error`,
`eq:projected_signal_factor_section`, `eq:projected_block_moment_factor`,
`ass:assumptions_factor`, `equ:regime_separation`, `rem:pervasive_scale`,
`equ:op_cauchy_schwarz`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_12271

/-! ### 1. Regime-Switching Factor Model, Leading Eigenframe, and Rescaled PCA Scores -/

/-- Combined deterministic loading matrix `[Λ_≤  Λ_>]` with columns indexed by
`Fin qLe ⊕ Fin qGt`. -/
def combinedLoading {m qLe qGt : ℕ} (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ)
    (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ) : Matrix (Fin m) (Fin qLe ⊕ Fin qGt) ℝ :=
  Matrix.fromCols LambdaLe LambdaGt

theorem combinedLoading_def {m qLe qGt : ℕ} (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ)
    (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ) :
    combinedLoading LambdaLe LambdaGt = Matrix.fromCols LambdaLe LambdaGt := by rfl

@[simp, grind =] theorem combinedLoading_apply_inl {m qLe qGt : ℕ}
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ)
    (i : Fin m) (j : Fin qLe) :
    combinedLoading LambdaLe LambdaGt i (Sum.inl j) = LambdaLe i j := by rfl

@[simp, grind =] theorem combinedLoading_apply_inr {m qLe qGt : ℕ}
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ)
    (i : Fin m) (j : Fin qGt) :
    combinedLoading LambdaLe LambdaGt i (Sum.inr j) = LambdaGt i j := by rfl

/-- Regime-switching factor signal series `s_t = Λ_≤ f_{≤,t}` for `t < ⌊θ n⌋` and
`s_t = Λ_> f_{>,t}` for `⌊θ n⌋ ≤ t`. -/
def factorSignal {p : ℕ → ℕ} {qLe qGt : ℕ} (θ : ℝ)
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    (n : ℕ) (t : Fin n) : Fin (p n) → ℝ :=
  if (t : ℕ) < Nat.floor (θ * (n : ℝ)) then LambdaLe n *ᵥ fLe n t else LambdaGt n *ᵥ fGt n t

theorem factorSignal_def {p : ℕ → ℕ} {qLe qGt : ℕ} (θ : ℝ)
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ) (n : ℕ) (t : Fin n) :
    factorSignal θ LambdaLe LambdaGt fLe fGt n t =
      if (t : ℕ) < Nat.floor (θ * (n : ℝ)) then LambdaLe n *ᵥ fLe n t
      else LambdaGt n *ᵥ fGt n t := by rfl

/-- Pre-break evaluation of `factorSignal` on `t < ⌊θ n⌋`. -/
theorem factorSignal_of_lt {p : ℕ → ℕ} {qLe qGt : ℕ} {θ : ℝ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    {n : ℕ} {t : Fin n} (ht : (t : ℕ) < Nat.floor (θ * (n : ℝ))) :
    factorSignal θ LambdaLe LambdaGt fLe fGt n t = LambdaLe n *ᵥ fLe n t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Post-break evaluation of `factorSignal` on `⌊θ n⌋ ≤ t`. -/
theorem factorSignal_of_ge {p : ℕ → ℕ} {qLe qGt : ℕ} {θ : ℝ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    {n : ℕ} {t : Fin n} (ht : Nat.floor (θ * (n : ℝ)) ≤ (t : ℕ)) :
    factorSignal θ LambdaLe LambdaGt fLe fGt n t = LambdaGt n *ᵥ fGt n t :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Observed regime-switching factor data `x_t = s_t + e_t`. -/
def factorObs {p : ℕ → ℕ} {qLe qGt : ℕ} (θ : ℝ)
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    (e : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (t : Fin n) : Fin (p n) → ℝ :=
  factorSignal θ LambdaLe LambdaGt fLe fGt n t + e n t

theorem factorObs_def {p : ℕ → ℕ} {qLe qGt : ℕ} (θ : ℝ)
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    (e : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (t : Fin n) :
    factorObs θ LambdaLe LambdaGt fLe fGt e n t =
      factorSignal θ LambdaLe LambdaGt fLe fGt n t + e n t := by rfl

@[simp, grind =] theorem factorObs_apply {p : ℕ → ℕ} {qLe qGt : ℕ} (θ : ℝ)
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    (e : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (t : Fin n) :
    factorObs θ LambdaLe LambdaGt fLe fGt e n t =
      factorSignal θ LambdaLe LambdaGt fLe fGt n t + e n t := by rfl

/-- Ambient empirical second-moment matrix on `macroBlock n a b` for `v`. -/
def factorBlockMoment {p : ℕ → ℕ} (v : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (a b : ℝ) :
    Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  TauCeti.sampleSecondMoment (fun t : macroBlock n a b ↦ v n t.1)

theorem factorBlockMoment_def {p : ℕ → ℕ} (v : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (a b : ℝ) :
    factorBlockMoment v n a b = TauCeti.sampleSecondMoment (fun t : macroBlock n a b ↦ v n t.1) :=
  by rfl

/-- On `(0, 1)`, `factorBlockMoment v n 0 1` coincides with the full-sample second moment. -/
theorem factorBlockMoment_0_1_eq_sampleSecondMoment {p : ℕ → ℕ}
    (v : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) :
    factorBlockMoment v n 0 1 = TauCeti.sampleSecondMoment (v n) := by
  rw [factorBlockMoment_def, sampleSecondMoment_finset_eq, TauCeti.sampleSecondMoment_def,
    TauCeti.finiteMean_eq_inv_smul_sum, macroBlock_0_1, Finset.card_univ, Fintype.card_fin]
  simp only [star_trivial]

/-- Symmetrized empirical cross-moment matrix `|I(a,b)|⁻¹ ∑_{t ∈ I(a,b)} (s_t e_tᵀ + e_t s_tᵀ)`. -/
def factorCrossMoment {p : ℕ → ℕ} (s e : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (a b : ℝ) :
    Matrix (Fin (p n)) (Fin (p n)) ℝ :=
  TauCeti.finiteMean ℝ fun t : macroBlock n a b ↦
    Matrix.vecMulVec (s n t.1) (e n t.1) + Matrix.vecMulVec (e n t.1) (s n t.1)

theorem factorCrossMoment_def {p : ℕ → ℕ} (s e : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (a b : ℝ) :
    factorCrossMoment s e n a b = TauCeti.finiteMean ℝ fun t : macroBlock n a b ↦
      Matrix.vecMulVec (s n t.1) (e n t.1) + Matrix.vecMulVec (e n t.1) (s n t.1) := by rfl

/-- Signal-cross-noise decomposition of `factorBlockMoment` for an additive series `s + e`. -/
theorem factorBlockMoment_add {p : ℕ → ℕ} (s e : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (a b : ℝ) :
    factorBlockMoment (fun k t ↦ s k t + e k t) n a b =
      factorBlockMoment s n a b + factorCrossMoment s e n a b + factorBlockMoment e n a b := by
  have hvec : ∀ u w : Fin (p n) → ℝ, Matrix.vecMulVec (u + w) (u + w) =
      Matrix.vecMulVec u u + (Matrix.vecMulVec u w + Matrix.vecMulVec w u) +
        Matrix.vecMulVec w w := fun u w ↦ by
    ext i j; simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply]; ring
  simp only [factorBlockMoment_def, factorCrossMoment_def, TauCeti.sampleSecondMoment_def,
    TauCeti.finiteMean_eq_inv_smul_sum, star_trivial, hvec, Finset.sum_add_distrib, smul_add]

/-- Population regime signal second-moment matrix `Σ_•^sig = Λ_• Σ_{F_•} Λ_•ᵀ`. -/
def regimeSignalMoment {m k : ℕ} (Lambda : Matrix (Fin m) (Fin k) ℝ)
    (SigmaF : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ := Lambda * SigmaF * Lambdaᵀ

theorem regimeSignalMoment_def {m k : ℕ} (Lambda : Matrix (Fin m) (Fin k) ℝ)
    (SigmaF : Matrix (Fin k) (Fin k) ℝ) :
    regimeSignalMoment Lambda SigmaF = Lambda * SigmaF * Lambdaᵀ := by rfl

/-- Population global signal second-moment matrix `θ Σ_≤^sig + (1 - θ) Σ_>^sig`. -/
def globalSignalMoment {m qLe qGt : ℕ} (θ : ℝ) (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ)
    (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ) (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ)
    (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  θ • regimeSignalMoment LambdaLe SigmaFLe + (1 - θ) • regimeSignalMoment LambdaGt SigmaFGt

theorem globalSignalMoment_def {m qLe qGt : ℕ} (θ : ℝ) (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ)
    (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ) (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ)
    (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) :
    globalSignalMoment θ LambdaLe LambdaGt SigmaFLe SigmaFGt =
      θ • regimeSignalMoment LambdaLe SigmaFLe + (1 - θ) • regimeSignalMoment LambdaGt SigmaFGt :=
  by rfl

/-- Predicate that `U` has columns forming a leading-`q` orthonormal eigenframe of `M`. -/
def IsLeadingEigenBasis {m q : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin q) ℝ) : Prop :=
  ∃ (hM : M.IsHermitian) (hq : q ≤ m),
    LinearMap.IsSymmetric.IsOrderedEigenframe (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) (Fin.castLEEmb hq)
      (fun j ↦ U.toEuclideanLin (EuclideanSpace.single j 1))

theorem isLeadingEigenBasis_def {m q : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin q) ℝ) : IsLeadingEigenBasis M U ↔
      ∃ (hM : M.IsHermitian) (hq : q ≤ m),
        LinearMap.IsSymmetric.IsOrderedEigenframe (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)) (Fin.castLEEmb hq)
          (fun j ↦ U.toEuclideanLin (EuclideanSpace.single j 1)) := by rfl

private lemma toEuclideanLin_single_coord {m q : ℕ} (U : Matrix (Fin m) (Fin q) ℝ)
    (j : Fin q) (i : Fin m) : (U.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = U i j := by
  simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

/-- A matrix admitting a leading-`q` eigenbasis is symmetric/Hermitian. -/
theorem IsLeadingEigenBasis.isHermitian {m q : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin q) ℝ} (hU : IsLeadingEigenBasis M U) : M.IsHermitian := by exact hU.1

/-- Dimension bound `q ≤ m` for a leading-`q` eigenbasis of an `m × m` matrix. -/
theorem IsLeadingEigenBasis.le {m q : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin q) ℝ} (hU : IsLeadingEigenBasis M U) : q ≤ m := by exact hU.2.1

/-- Every leading-`q` eigenbasis matrix has orthonormal columns. -/
theorem IsLeadingEigenBasis.isOrthonormalCols {m q : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin q) ℝ} (hU : IsLeadingEigenBasis M U) : U.IsOrthonormalCols := by
  obtain ⟨_, _, hframe⟩ := hU
  have horth := (LinearMap.IsSymmetric.isOrderedEigenframe_iff.mp hframe).orthonormal
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  rw [show (Uᵀ * U) i j = ⟪U.toEuclideanLin (EuclideanSpace.single i 1),
      U.toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, toEuclideanLin_single_coord]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, orthonormal_iff_ite.mp horth,
    Matrix.one_apply]

/-- Every real symmetric `m × m` matrix admits a leading-`q` orthonormal eigenbasis for `q ≤ m`. -/
theorem exists_isLeadingEigenBasis {m q : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) (hq : q ≤ m) :
    ∃ U : Matrix (Fin m) (Fin q) ℝ, IsLeadingEigenBasis M U := by
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let hm := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
  let b := hSym.eigenvectorBasis hm
  refine ⟨Matrix.of fun i j ↦ (b (Fin.castLEEmb hq j)).ofLp i, hM, hq, ?_⟩
  rw [show (fun j ↦ (Matrix.of fun i j ↦ (b (Fin.castLEEmb hq j)).ofLp i).toEuclideanLin
      (EuclideanSpace.single j 1)) = fun j ↦ b (Fin.castLEEmb hq j) by
    funext j; ext i; simp [toEuclideanLin_single_coord]]
  exact hSym.isOrderedEigenframe_eigenvectorBasis hm (Fin.castLEEmb hq)

/-- Rescaled PCA score time series `y_t = (√p_n)⁻¹ • (Û_nᵀ *ᵥ x_t)`. -/
def rescaledPcaSignal {p : ℕ → ℕ} {q : ℕ} (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ)
    (x : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (t : Fin n) : Fin q → ℝ :=
  (Real.sqrt (p n : ℝ))⁻¹ • linearSignal (Uhat n) (x n) t

theorem rescaledPcaSignal_def {p : ℕ → ℕ} {q : ℕ} (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ)
    (x : ∀ n, Fin n → Fin (p n) → ℝ) (n : ℕ) (t : Fin n) :
    rescaledPcaSignal Uhat x n t =
      (Real.sqrt (p n : ℝ))⁻¹ • linearSignal (Uhat n) (x n) t := by rfl

@[simp, grind =] theorem rescaledPcaSignal_apply {p : ℕ → ℕ} {q : ℕ}
    (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ) (x : ∀ n, Fin n → Fin (p n) → ℝ)
    (n : ℕ) (t : Fin n) :
    rescaledPcaSignal Uhat x n t =
      (Real.sqrt (p n : ℝ))⁻¹ • linearSignal (Uhat n) (x n) t := by rfl

/-- Empirical block second moment of `rescaledPcaSignal` as compressed `factorBlockMoment`. -/
theorem empSecondMoment_rescaledPcaSignal {p : ℕ → ℕ} {q : ℕ}
    (Uhat : ∀ n, Matrix (Fin (p n)) (Fin q) ℝ) (x : ∀ n, Fin n → Fin (p n) → ℝ)
    (n : ℕ) (a b : ℝ) : empSecondMoment (rescaledPcaSignal Uhat x) n a b =
      (p n : ℝ)⁻¹ • ((Uhat n)ᵀ * factorBlockMoment x n a b * Uhat n) := by
  have hlin : (fun t : macroBlock n a b ↦ rescaledPcaSignal Uhat x n t.1) =
      fun t : macroBlock n a b ↦ ((Real.sqrt (p n : ℝ))⁻¹ • Uhat n)ᵀ *ᵥ x n t.1 := by
    funext t; simp [Matrix.smul_mulVec]
  rw [empSecondMoment_def, hlin, sampleSecondMoment_transpose_mulVec, ← factorBlockMoment_def,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg (p n))]

/-! ### 2. Factor Model Assumptions, Automatic Rank Positivity, and Pervasive Scale -/

/-- Pervasive loadings condition: `p n → ∞` and `(p n)⁻¹ [Λ_≤ Λ_>]ᵀ [Λ_≤ Λ_>] → Σ_Λ ⪰ 0` with
pervasive rank `q = rank(Σ_Λ)`. -/
def HasPervasiveLoadings (p : ℕ → ℕ) {qLe qGt : ℕ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ) (q : ℕ) : Prop :=
  Filter.Tendsto p Filter.atTop Filter.atTop ∧ SigmaLambda.PosSemidef ∧ SigmaLambda.rank = q ∧
    Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ • ((combinedLoading (LambdaLe n) (LambdaGt n))ᵀ *
      combinedLoading (LambdaLe n) (LambdaGt n))) Filter.atTop (nhds SigmaLambda)

/-- Factor SLLN on macroscopic sub-blocks of the left and right regimes with PD limits. -/
def HasFactorSLLN (θ : ℝ) {qLe qGt : ℕ} (fLe : ∀ n, Fin n → Fin qLe → ℝ)
    (fGt : ∀ n, Fin n → Fin qGt → ℝ) (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ)
    (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) : Prop :=
  SigmaFLe.PosDef ∧ SigmaFGt.PosDef ∧
    (∀ a b : ℝ, InLeftRegime θ a b →
      Filter.Tendsto (fun n ↦ empSecondMoment fLe n a b) Filter.atTop (nhds SigmaFLe)) ∧
    (∀ c d : ℝ, InRightRegime θ c d →
      Filter.Tendsto (fun n ↦ empSecondMoment fGt n c d) Filter.atTop (nhds SigmaFGt))

/-- Asymptotic regime separation of the pervasive signal second moments in Frobenius norm. -/
def HasFactorRegimeSep (p : ℕ → ℕ) {qLe qGt : ℕ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ) (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) : Prop :=
  open scoped Matrix.Norms.Frobenius in
  (0 : EReal) < Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
    ‖regimeSignalMoment (LambdaLe n) SigmaFLe - regimeSignalMoment (LambdaGt n) SigmaFGt‖ :
      EReal)) Filter.atTop

/-- Negligible error energy on the pervasive scale across all macroscopic intervals. -/
def HasNegligibleFactorError (p : ℕ → ℕ) (e : ∀ n, Fin n → Fin (p n) → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Filter.Tendsto (fun n ↦
    (p n : ℝ)⁻¹ * Matrix.spectralNorm (factorBlockMoment e n a b)) Filter.atTop (nhds 0)

theorem hasPervasiveLoadings_def (p : ℕ → ℕ) {qLe qGt : ℕ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ) (q : ℕ) :
    HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q ↔
      Filter.Tendsto p Filter.atTop Filter.atTop ∧ SigmaLambda.PosSemidef ∧
        SigmaLambda.rank = q ∧ Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ •
          ((combinedLoading (LambdaLe n) (LambdaGt n))ᵀ *
            combinedLoading (LambdaLe n) (LambdaGt n))) Filter.atTop (nhds SigmaLambda) := Iff.rfl

theorem hasFactorSLLN_def (θ : ℝ) {qLe qGt : ℕ} (fLe : ∀ n, Fin n → Fin qLe → ℝ)
    (fGt : ∀ n, Fin n → Fin qGt → ℝ) (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ)
    (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) :
    HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt ↔ SigmaFLe.PosDef ∧ SigmaFGt.PosDef ∧
      (∀ a b : ℝ, InLeftRegime θ a b →
        Filter.Tendsto (fun n ↦ empSecondMoment fLe n a b) Filter.atTop (nhds SigmaFLe)) ∧
      (∀ c d : ℝ, InRightRegime θ c d →
        Filter.Tendsto (fun n ↦ empSecondMoment fGt n c d) Filter.atTop (nhds SigmaFGt)) := Iff.rfl

theorem hasFactorRegimeSep_def (p : ℕ → ℕ) {qLe qGt : ℕ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ) (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) :
    HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt ↔
      (open scoped Matrix.Norms.Frobenius in
        (0 : EReal) < Filter.liminf (fun n ↦ ((p n : ℝ)⁻¹ *
          ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
            regimeSignalMoment (LambdaGt n) SigmaFGt‖ : EReal)) Filter.atTop) := Iff.rfl

theorem hasNegligibleFactorError_def (p : ℕ → ℕ) (e : ∀ n, Fin n → Fin (p n) → ℝ) :
    HasNegligibleFactorError p e ↔ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun n ↦
        (p n : ℝ)⁻¹ * Matrix.spectralNorm (factorBlockMoment e n a b)) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Continuity of the matrix spectral norm along sequences in finite dimensions. -/
theorem tendsto_spectralNorm_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ℕ → Matrix ι κ ℝ} {B : Matrix ι κ ℝ} (hA : Filter.Tendsto A Filter.atTop (nhds B)) :
    Filter.Tendsto (fun n ↦ Matrix.spectralNorm (A n))
      Filter.atTop (nhds (Matrix.spectralNorm B)) := by
  open scoped Matrix.Norms.Frobenius in
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [sub_self, norm_zero] using (hA.sub_const B).norm)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h1 := Matrix.spectralNorm_le_frobenius_norm (A n - B)
  have h2 := Matrix.spectralNorm_add_le (A n - B) B
  have h3 := Matrix.spectralNorm_add_le (B - A n) (A n)
  rw [sub_add_cancel] at h2 h3; rw [Matrix.spectralNorm_sub_rev] at h3
  exact ⟨by linarith, by linarith⟩

private lemma combinedLoading_mul_fromBlocks_diag {m qLe qGt : ℕ}
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ)
    (A : Matrix (Fin qLe) (Fin qLe) ℝ) (D : Matrix (Fin qGt) (Fin qGt) ℝ) :
    combinedLoading LambdaLe LambdaGt * Matrix.fromBlocks A 0 0 D *
      (combinedLoading LambdaLe LambdaGt)ᵀ = LambdaLe * A * LambdaLeᵀ + LambdaGt * D * LambdaGtᵀ :=
  by ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, combinedLoading]

/-- Factored representation of the between-regime signal second-moment difference in terms of
`combinedLoading`. -/
theorem regimeSignalMoment_sub_eq_combinedLoading {m qLe qGt : ℕ}
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ)
    (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ) (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) :
    regimeSignalMoment LambdaLe SigmaFLe - regimeSignalMoment LambdaGt SigmaFGt =
      combinedLoading LambdaLe LambdaGt * Matrix.fromBlocks SigmaFLe 0 0 (-SigmaFGt) *
        (combinedLoading LambdaLe LambdaGt)ᵀ := by
  rw [combinedLoading_mul_fromBlocks_diag, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg,
    regimeSignalMoment_def, regimeSignalMoment_def]

/-- Factored representation of `globalSignalMoment` in terms of `combinedLoading`. -/
theorem globalSignalMoment_eq_combinedLoading {m qLe qGt : ℕ} (θ : ℝ)
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ)
    (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ) (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) :
    globalSignalMoment θ LambdaLe LambdaGt SigmaFLe SigmaFGt =
      combinedLoading LambdaLe LambdaGt *
        Matrix.fromBlocks (θ • SigmaFLe) 0 0 ((1 - θ) • SigmaFGt) *
        (combinedLoading LambdaLe LambdaGt)ᵀ := by
  rw [combinedLoading_mul_fromBlocks_diag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, globalSignalMoment_def, regimeSignalMoment_def, regimeSignalMoment_def]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm bound for quadratic forms in `combinedLoading`. -/
theorem frobenius_combinedLoading_quad_le {m qLe qGt : ℕ}
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ)
    (A : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ) :
    ‖combinedLoading LambdaLe LambdaGt * A * (combinedLoading LambdaLe LambdaGt)ᵀ‖ ≤
      Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A *
        Matrix.spectralNorm (combinedLoading LambdaLe LambdaGt) ^ 2 := by
  set L := combinedLoading LambdaLe LambdaGt
  have hLF : ‖L‖ ≤ Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm L := by
    simpa only [Fintype.card_sum, Fintype.card_fin, ← Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm L
  calc ‖L * A * Lᵀ‖ ≤ (‖L‖ * Matrix.spectralNorm A) * Matrix.spectralNorm L := by
        refine (Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
        rw [Matrix.spectralNorm_transpose]
        exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul_le_mul_spectralNorm L A)
          (Matrix.spectralNorm_nonneg L)
    _ ≤ (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm L * Matrix.spectralNorm A) *
          Matrix.spectralNorm L := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLF
          (Matrix.spectralNorm_nonneg _)) (Matrix.spectralNorm_nonneg _)
    _ = _ := by ring

/-- Convergence of `(p n)⁻¹ ‖[Λ_≤ Λ_>]‖_op²` to `‖Σ_Λ‖_op` under `HasPervasiveLoadings`. -/
theorem tendsto_inv_mul_spectralNorm_combinedLoading_sq {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q) :
    Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
      Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2)
      Filter.atTop (nhds (Matrix.spectralNorm SigmaLambda)) := by
  have heq : ∀ n, (p n : ℝ)⁻¹ *
      Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2 =
      Matrix.spectralNorm ((p n : ℝ)⁻¹ • ((combinedLoading (LambdaLe n) (LambdaGt n))ᵀ *
        combinedLoading (LambdaLe n) (LambdaGt n))) := fun n ↦ by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (p n))),
      Matrix.spectralNorm_transpose_mul_self]
  simp_rw [heq]; exact tendsto_spectralNorm_matrix hF1.2.2.2

/-- Automatic positivity of the pervasive rank `0 < q` from pervasive loadings and positive
between-regime signal separation. -/
theorem pervasive_rank_pos {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF3 : HasFactorRegimeSep p LambdaLe LambdaGt SigmaFLe SigmaFGt) : 0 < q := by
  by_contra! hle
  have hSL0 : SigmaLambda = 0 := by
    rw [← Matrix.spectralNorm_eq_zero_iff, ← Matrix.singularValue_zero_eq_spectralNorm,
      Matrix.singularValue_eq_zero_iff, hF1.2.2.1, Nat.eq_zero_of_le_zero hle]
  have htendL := tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1
  rw [hSL0, Matrix.spectralNorm_zero] at htendL
  set A := Matrix.fromBlocks SigmaFLe 0 0 (-SigmaFGt)
  have htendXi : open scoped Matrix.Norms.Frobenius in
      Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ *
        ‖regimeSignalMoment (LambdaLe n) SigmaFLe -
          regimeSignalMoment (LambdaGt n) SigmaFGt‖) Filter.atTop (nhds 0) := by
    open scoped Matrix.Norms.Frobenius in
    refine squeeze_zero (fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _))
      (fun n ↦ ?_) (by simpa only [mul_zero] using
        (htendL.const_mul (Real.sqrt ((qLe + qGt : ℕ) : ℝ) * Matrix.spectralNorm A)))
    rw [regimeSignalMoment_sub_eq_combinedLoading]
    linarith [mul_le_mul_of_nonneg_left
      (frobenius_combinedLoading_quad_le (LambdaLe n) (LambdaGt n) A)
      (inv_nonneg.mpr (Nat.cast_nonneg (p n)))]
  have hF3' := (hasFactorRegimeSep_def p LambdaLe LambdaGt SigmaFLe SigmaFGt).mp hF3
  open scoped Matrix.Norms.Frobenius in
  have hlim := (EReal.tendsto_coe.mpr htendXi).liminf_eq
  simp only [EReal.coe_mul, EReal.coe_zero] at hlim
  rw [hlim] at hF3'; exact lt_irrefl (0 : EReal) hF3'

/-- Single-factor all-ones market loading vector `(1, ..., 1)ᵀ ∈ ℝ^{p × 1}`. -/
def allOnesLoading (p : ℕ) : Matrix (Fin p) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesLoading_def (p : ℕ) : allOnesLoading p = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem allOnesLoading_apply (p : ℕ) (i : Fin p) (j : Fin 1) :
    allOnesLoading p i j = 1 := by rfl

/-- Squared spectral norm of `allOnesLoading p` equals `p`. -/
theorem spectralNorm_allOnesLoading_sq (p : ℕ) :
    Matrix.spectralNorm (allOnesLoading p) ^ 2 = (p : ℝ) := by
  rw [← Matrix.spectralNorm_transpose_mul_self]
  rcases eq_or_ne p 0 with rfl | hp
  · rw [show (allOnesLoading 0)ᵀ * allOnesLoading 0 = 0 by ext i j; simp [Matrix.mul_apply],
      Matrix.spectralNorm_zero, Nat.cast_zero]
  · open scoped Matrix.Norms.L2Operator in
    rw [show (allOnesLoading p)ᵀ * allOnesLoading p = (p : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply], Matrix.spectralNorm_smul,
      abs_of_nonneg (Nat.cast_nonneg p), Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_one,
      mul_one]

/-- Spectral norm of `allOnesLoading p` equals `√p`. -/
theorem spectralNorm_allOnesLoading (p : ℕ) :
    Matrix.spectralNorm (allOnesLoading p) = Real.sqrt (p : ℝ) :=
  (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
    rw [spectralNorm_allOnesLoading_sq, Real.sq_sqrt (Nat.cast_nonneg p)]

/-- The rank-one Gram matrix `allOnesLoading p * (allOnesLoading p)ᵀ` is positive semidefinite. -/
theorem allOnesLoading_mul_transpose_posSemidef (p : ℕ) :
    (allOnesLoading p * (allOnesLoading p)ᵀ).PosSemidef := by
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin 1)).mul_mul_conjTranspose_same (allOnesLoading p)

private lemma eigenvalues₀_allOnesLoading_eq_sq_singularValues (p : ℕ)
    (j : Fin (Fintype.card (Fin p))) :
    (allOnesLoading_mul_transpose_posSemidef p).isHermitian.eigenvalues₀ j =
      (allOnesLoading p).toEuclideanLin.singularValues j.1 ^ 2 := by
  have hjp : (j : ℕ) < p := by simpa only [Fintype.card_fin] using j.2
  have hH := (allOnesLoading_mul_transpose_posSemidef p).isHermitian
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hex : hH.eigenvalues₀ j =
      hSym.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)) ⟨j.1, hjp⟩ :=
    hSym.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin p) j
  have hT : (allOnesLoading p * (allOnesLoading p)ᵀ).toEuclideanLin =
      (allOnesLoading p).toEuclideanLin ∘ₗ LinearMap.adjoint (allOnesLoading p).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact LinearMap.ext fun x ↦ mul_toEuclideanLin_apply _ _ x
  rw [hex, LinearMap.IsSymmetric.eigenvalues_congr hT hSym
      (allOnesLoading p).toEuclideanLin.isSymmetric_self_comp_adjoint,
    ← (allOnesLoading p).toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p)) hjp]

/-- Largest sorted eigenvalue of `allOnesLoading p * (allOnesLoading p)ᵀ` equals `p` for `0 < p`. -/
theorem eigenvalues₀_allOnesLoading_zero (p : ℕ) [NeZero p] :
    (allOnesLoading_mul_transpose_posSemidef p).isHermitian.eigenvalues₀
      ⟨0, by simp [NeZero.pos p]⟩ = (p : ℝ) := by
  rw [eigenvalues₀_allOnesLoading_eq_sq_singularValues, ← Matrix.singularValue_def,
    Matrix.singularValue_zero_eq_spectralNorm, spectralNorm_allOnesLoading_sq]

/-- Every non-leading sorted eigenvalue of `allOnesLoading p * (allOnesLoading p)ᵀ` vanishes. -/
theorem eigenvalues₀_allOnesLoading_of_ne_zero (p : ℕ)
    (j : Fin (Fintype.card (Fin p))) (hj : (j : ℕ) ≠ 0) :
    (allOnesLoading_mul_transpose_posSemidef p).isHermitian.eigenvalues₀ j = 0 := by
  rw [eigenvalues₀_allOnesLoading_eq_sq_singularValues,
    (allOnesLoading p).toEuclideanLin.singularValues_of_finrank_le
      (by rw [finrank_euclideanSpace_fin]; omega), zero_pow two_ne_zero]

/-! ### 3. Operator Cauchy–Schwarz and Regime Signal Moment Estimates -/

private lemma inv_mul_sqrt_mul_sqrt {c a b : ℝ} (hc : 0 ≤ c) :
    c⁻¹ * (Real.sqrt a * Real.sqrt b) = Real.sqrt (c⁻¹ * a) * Real.sqrt (c⁻¹ * b) := by
  rw [Real.sqrt_mul (inv_nonneg.mpr hc), Real.sqrt_mul (inv_nonneg.mpr hc), ← mul_mul_mul_comm,
    Real.mul_self_sqrt (inv_nonneg.mpr hc)]

private lemma inner_finiteMean_vecMulVec {ι : Type*} [Fintype ι] {m : ℕ}
    (u w : ι → Fin m → ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, (TauCeti.finiteMean ℝ fun t ↦ Matrix.vecMulVec (u t) (w t)).toEuclideanLin v⟫_ℝ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, (dotProduct (u t) v.ofLp) * (dotProduct (w t) v.ofLp) := by
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, Matrix.toLpLin_apply, Matrix.smul_mulVec,
    Matrix.sum_mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma spectralNorm_le_of_isHermitian_quad {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hsym : M.IsHermitian) {C : ℝ} (hC0 : 0 ≤ C)
    (hquad : ∀ v : EuclideanSpace ℝ (Fin m), |⟪v, M.toEuclideanLin v⟫_ℝ| ≤ C * ‖v‖ ^ 2) :
    Matrix.spectralNorm M ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, hsym.l2_opNorm_eq_norm_eigenvalues,
    pi_norm_le_iff_of_nonneg hC0]
  intro i; set v := hsym.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hsym.eigenvectorBasis.norm_eq_one i
  have hMv : M.toEuclideanLin v = hsym.eigenvalues i • v := by
    ext j; exact congrFun (hsym.mulVec_eigenvectorBasis i) j
  simpa only [Real.norm_eq_abs, hMv, inner_smul_right, real_inner_self_eq_norm_sq, hv1, one_pow,
    mul_one] using hquad v

/-- Operator Cauchy–Schwarz inequality for symmetrized sample cross moments:
`‖|ι|⁻¹ ∑ (sᵢ eᵢᵀ + eᵢ sᵢᵀ)‖_op ≤ 2 √‖|ι|⁻¹ ∑ sᵢ sᵢᵀ‖_op √‖|ι|⁻¹ ∑ eᵢ eᵢᵀ‖_op`. -/
theorem spectralNorm_crossMoment_le {ι : Type*} [Fintype ι] {m : ℕ} (s e : ι → Fin m → ℝ) :
    Matrix.spectralNorm (TauCeti.finiteMean ℝ fun t ↦
        Matrix.vecMulVec (s t) (e t) + Matrix.vecMulVec (e t) (s t)) ≤
      2 * Real.sqrt (Matrix.spectralNorm (TauCeti.sampleSecondMoment s)) *
        Real.sqrt (Matrix.spectralNorm (TauCeti.sampleSecondMoment e)) := by
  set M := TauCeti.finiteMean ℝ fun t ↦ Matrix.vecMulVec (s t) (e t) + Matrix.vecMulVec (e t) (s t)
  have hsym : M.IsHermitian := by
    simp only [M, TauCeti.finiteMean_eq_inv_smul_sum]
    refine Matrix.IsHermitian.smul ?_ (isSelfAdjoint_iff.mpr rfl)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ext i j; simp [Matrix.vecMulVec_apply]; ring
  refine spectralNorm_le_of_isHermitian_quad hsym (by positivity) fun v ↦ ?_
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | _
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp only [M, TauCeti.finiteMean_eq_inv_smul_sum, Finset.univ_eq_empty, Finset.sum_empty,
      smul_zero, map_zero, LinearMap.zero_apply, inner_zero_right, abs_zero]; positivity
  have hM_eq : ⟪v, M.toEuclideanLin v⟫_ℝ = 2 * ((Fintype.card ι : ℝ)⁻¹ *
      ∑ t : ι, dotProduct (s t) v.ofLp * dotProduct (e t) v.ofLp) := by
    rw [show M = (TauCeti.finiteMean ℝ fun t ↦ Matrix.vecMulVec (s t) (e t)) +
        (TauCeti.finiteMean ℝ fun t ↦ Matrix.vecMulVec (e t) (s t)) by
      simp only [M, TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_add_distrib, smul_add],
      map_add, LinearMap.add_apply, inner_add_right, inner_finiteMean_vecMulVec s e v,
      inner_finiteMean_vecMulVec e s v, Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  have hq : ∀ u : ι → Fin m → ℝ, (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, dotProduct (u t) v.ofLp ^ 2 ≤
      Matrix.spectralNorm (TauCeti.sampleSecondMoment u) * ‖v‖ ^ 2 := fun u ↦ by
    rw [show (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, dotProduct (u t) v.ofLp ^ 2 =
        ⟪v, (TauCeti.sampleSecondMoment u).toEuclideanLin v⟫_ℝ from by
      rw [TauCeti.sampleSecondMoment_def]; simp_rw [star_trivial, sq]
      exact (inner_finiteMean_vecMulVec u u v).symm]
    exact (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ v) (norm_nonneg _)).trans_eq (by ring)
  have hcs : |∑ t : ι, dotProduct (s t) v.ofLp * dotProduct (e t) v.ofLp| ≤
      Real.sqrt (∑ t : ι, dotProduct (s t) v.ofLp ^ 2) *
        Real.sqrt (∑ t : ι, dotProduct (e t) v.ofLp ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.le_sqrt (abs_nonneg _) (by positivity)]
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun t ↦ dotProduct (s t) v.ofLp) (fun t ↦ dotProduct (e t) v.ofLp)
  calc |⟪v, M.toEuclideanLin v⟫_ℝ|
      ≤ 2 * ((Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (∑ t : ι, dotProduct (s t) v.ofLp ^ 2) *
          Real.sqrt (∑ t : ι, dotProduct (e t) v.ofLp ^ 2))) := by
        rw [hM_eq, abs_mul, abs_of_nonneg zero_le_two, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; gcongr
    _ = 2 * Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, dotProduct (s t) v.ofLp ^ 2) *
          Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, dotProduct (e t) v.ofLp ^ 2) := by
        rw [inv_mul_sqrt_mul_sqrt (Nat.cast_nonneg _), mul_assoc]
    _ ≤ 2 * Real.sqrt (Matrix.spectralNorm (TauCeti.sampleSecondMoment s) * ‖v‖ ^ 2) *
          Real.sqrt (Matrix.spectralNorm (TauCeti.sampleSecondMoment e) * ‖v‖ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hq s)) zero_le_two)
          (Real.sqrt_le_sqrt (hq e)) (Real.sqrt_nonneg _) (by positivity)
    _ = (2 * Real.sqrt (Matrix.spectralNorm (TauCeti.sampleSecondMoment s)) *
          Real.sqrt (Matrix.spectralNorm (TauCeti.sampleSecondMoment e))) * ‖v‖ ^ 2 := by
        rw [Real.sqrt_mul (Matrix.spectralNorm_nonneg _),
          Real.sqrt_mul (Matrix.spectralNorm_nonneg _), Real.sqrt_sq (norm_nonneg v)]; ring

/-- Two-sided orthonormal contraction in spectral norm: `‖Uᵀ A U‖_op ≤ ‖A‖_op`. -/
theorem proj_spectralNorm_le_spectralNorm {m q : ℕ} {U : Matrix (Fin m) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.spectralNorm (Uᵀ * A * U) ≤ Matrix.spectralNorm A :=
  Matrix.spectralNorm_transpose_mul_mul_le hU hU A

open scoped Matrix.Norms.Frobenius in
/-- Two-sided orthonormal Frobenius norm equivalence: `‖Uᵀ A U‖_F = ‖(U Uᵀ) A (U Uᵀ)‖_F`. -/
theorem proj_frobeniusNorm_eq_proj_projector {m q : ℕ} {U : Matrix (Fin m) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖Uᵀ * A * U‖ = ‖(U * Uᵀ) * A * (U * Uᵀ)‖ := by
  rw [show (U * Uᵀ) * A * (U * Uᵀ) = U * (Uᵀ * A * U) * Uᵀ by simp only [Matrix.mul_assoc],
    hU.frobenius_norm_mul_transpose_right, hU.frobenius_norm_mul_left_eq]

/-- Squared spectral norms of the individual regime loading matrices are bounded by the squared
spectral norm of `combinedLoading`. -/
theorem spectralNorm_Lambda_sq_le {m qLe qGt : ℕ}
    (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ) (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ) :
    Matrix.spectralNorm LambdaLe ^ 2 ≤
      Matrix.spectralNorm (combinedLoading LambdaLe LambdaGt) ^ 2 ∧
    Matrix.spectralNorm LambdaGt ^ 2 ≤
      Matrix.spectralNorm (combinedLoading LambdaLe LambdaGt) ^ 2 := by
  set L := combinedLoading LambdaLe LambdaGt
  have hstep : ∀ {k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
      (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin qLe ⊕ Fin qGt)),
      (∀ y, M.toEuclideanLin y = L.toEuclideanLin (g y)) → (∀ y, ‖g y‖ ≤ ‖y‖) →
      Matrix.spectralNorm M ^ 2 ≤ Matrix.spectralNorm L ^ 2 := fun M g hMg hg ↦
    pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) ((Matrix.spectralNorm_le_iff
      (Matrix.spectralNorm_nonneg L)).mpr fun y ↦ (hMg y ▸
        Matrix.norm_toEuclideanLin_le_spectralNorm L (g y)).trans
      (mul_le_mul_of_nonneg_left (hg y) (Matrix.spectralNorm_nonneg L))) 2
  refine ⟨hstep LambdaLe (fun y ↦ WithLp.toLp 2 (Sum.elim y.ofLp 0))
      (fun y ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, L]) (fun y ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]),
    hstep LambdaGt (fun y ↦ WithLp.toLp 2 (Sum.elim 0 y.ofLp))
      (fun y ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, L]) (fun y ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])⟩

private lemma inv_mul_loading_sandwich_spectralNorm_le {m qLe qGt k : ℕ}
    (L : Matrix (Fin m) (Fin k) ℝ) (LambdaLe : Matrix (Fin m) (Fin qLe) ℝ)
    (LambdaGt : Matrix (Fin m) (Fin qGt) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (p : ℕ)
    (hL : Matrix.spectralNorm L ^ 2 ≤
      Matrix.spectralNorm (combinedLoading LambdaLe LambdaGt) ^ 2) :
    (p : ℝ)⁻¹ * Matrix.spectralNorm (L * M * Lᵀ) ≤
      ((p : ℝ)⁻¹ * Matrix.spectralNorm (combinedLoading LambdaLe LambdaGt) ^ 2) *
        Matrix.spectralNorm M := by
  calc (p : ℝ)⁻¹ * Matrix.spectralNorm (L * M * Lᵀ)
      ≤ (p : ℝ)⁻¹ * (Matrix.spectralNorm L * Matrix.spectralNorm M * Matrix.spectralNorm Lᵀ) := by
        gcongr; exact (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
    _ = ((p : ℝ)⁻¹ * Matrix.spectralNorm L ^ 2) * Matrix.spectralNorm M := by
        rw [Matrix.spectralNorm_transpose]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (Matrix.spectralNorm_nonneg M)

/-- On any macroscopic sub-block of the left regime, `factorBlockMoment` of `factorSignal` factors
through `LambdaLe` and `empSecondMoment fLe`. -/
theorem factorBlockMoment_signal_left {p : ℕ → ℕ} {qLe qGt : ℕ} {θ : ℝ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    {a b : ℝ} (hab : InLeftRegime θ a b) (n : ℕ) :
    factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a b =
      LambdaLe n * empSecondMoment fLe n a b * (LambdaLe n)ᵀ := by
  rw [factorBlockMoment_def, show (fun t : macroBlock n a b ↦
        factorSignal θ LambdaLe LambdaGt fLe fGt n t.1) =
      fun t : macroBlock n a b ↦ (LambdaLe n)ᵀᵀ *ᵥ fLe n t.1 from funext fun t ↦ by
    rw [Matrix.transpose_transpose]; exact factorSignal_of_lt LambdaLe LambdaGt fLe fGt
      (lt_floor_of_mem_macroBlock_of_inLeftRegime hab t.2),
    empSecondMoment_def, sampleSecondMoment_transpose_mulVec, Matrix.transpose_transpose]

/-- On any macroscopic sub-block of the right regime, `factorBlockMoment` of `factorSignal` factors
through `LambdaGt` and `empSecondMoment fGt`. -/
theorem factorBlockMoment_signal_right {p : ℕ → ℕ} {qLe qGt : ℕ} {θ : ℝ}
    (LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ)
    (LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ)
    (fLe : ∀ n, Fin n → Fin qLe → ℝ) (fGt : ∀ n, Fin n → Fin qGt → ℝ)
    {a b : ℝ} (hab : InRightRegime θ a b) (n : ℕ) :
    factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a b =
      LambdaGt n * empSecondMoment fGt n a b * (LambdaGt n)ᵀ := by
  rw [factorBlockMoment_def, show (fun t : macroBlock n a b ↦
        factorSignal θ LambdaLe LambdaGt fLe fGt n t.1) =
      fun t : macroBlock n a b ↦ (LambdaGt n)ᵀᵀ *ᵥ fGt n t.1 from funext fun t ↦ by
    rw [Matrix.transpose_transpose]; exact factorSignal_of_ge LambdaLe LambdaGt fLe fGt
      (floor_le_of_mem_macroBlock_of_inRightRegime hab t.2),
    empSecondMoment_def, sampleSecondMoment_transpose_mulVec, Matrix.transpose_transpose]

private lemma factorBlockMoment_union {p : ℕ → ℕ} (v : ∀ n, Fin n → Fin (p n) → ℝ)
    (n : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hL : (macroBlock n a b).Nonempty) (hR : (macroBlock n b c).Nonempty) :
    factorBlockMoment v n a c =
      (((macroBlock n a b).card : ℝ) /
          (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)) • factorBlockMoment v n a b +
        (((macroBlock n b c).card : ℝ) /
          (((macroBlock n a b).card : ℝ) + (macroBlock n b c).card)) •
          factorBlockMoment v n b c := by
  simp only [factorBlockMoment_def,
    ← sampleSecondMoment_finset_congr (v n) (macroBlock_union n hab hbc)]
  exact sampleSecondMoment_union (v n) (macroBlock_disjoint n le_rfl) hL hR

private lemma eventually_inv_mul_loading_sq_le {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q) :
    ∀ᶠ n in Filter.atTop, (p n : ℝ)⁻¹ *
      Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2 ≤
      Matrix.spectralNorm SigmaLambda + 1 :=
  (tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1).eventually
    (gt_mem_nhds (lt_add_one _)) |>.mono fun _ hn ↦ hn.le

/-- Convergence in `(p n)⁻¹`-rescaled spectral norm of an empirical regime signal block moment to
the corresponding `regimeSignalMoment`. -/
theorem tendsto_inv_mul_signal_sub_regime {p : ℕ → ℕ} {qLe qGt q m : ℕ} {θ : ℝ}
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (L : ∀ n, Matrix (Fin (p n)) (Fin m) ℝ) (SigmaF : Matrix (Fin m) (Fin m) ℝ)
    (hL : ∀ n, Matrix.spectralNorm (L n) ^ 2 ≤
      Matrix.spectralNorm (combinedLoading (LambdaLe n) (LambdaGt n)) ^ 2)
    (G : ℕ → Matrix (Fin m) (Fin m) ℝ) (hG : Filter.Tendsto G Filter.atTop (nhds SigmaF))
    {a b : ℝ} (hblk : ∀ n, factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a b =
      L n * G n * (L n)ᵀ) :
    Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
      (factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a b -
        regimeSignalMoment (L n) SigmaF)) Filter.atTop (nhds 0) := by
  have htG : Filter.Tendsto (fun n ↦ Matrix.spectralNorm (G n - SigmaF)) Filter.atTop (nhds 0) := by
    simpa only [sub_self, Matrix.spectralNorm_zero] using
      tendsto_spectralNorm_matrix (hG.sub_const SigmaF)
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Matrix.spectralNorm_nonneg _)) (fun n ↦ ?_)
    (by simpa only [mul_zero] using (tendsto_inv_mul_spectralNorm_combinedLoading_sq hF1).mul htG)
  rw [hblk n, regimeSignalMoment_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact inv_mul_loading_sandwich_spectralNorm_le (L n) (LambdaLe n) (LambdaGt n) _ (p n) (hL n)

private lemma eventually_inv_mul_regimeSignalMoment_le {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ) (SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ) :
    ∀ᶠ n in Filter.atTop,
      (p n : ℝ)⁻¹ * Matrix.spectralNorm (regimeSignalMoment (LambdaLe n) SigmaFLe) ≤
        (Matrix.spectralNorm SigmaLambda + 1) * Matrix.spectralNorm SigmaFLe ∧
      (p n : ℝ)⁻¹ * Matrix.spectralNorm (regimeSignalMoment (LambdaGt n) SigmaFGt) ≤
        (Matrix.spectralNorm SigmaLambda + 1) * Matrix.spectralNorm SigmaFGt := by
  filter_upwards [eventually_inv_mul_loading_sq_le hF1] with n hn
  exact ⟨(inv_mul_loading_sandwich_spectralNorm_le (LambdaLe n) _ _ SigmaFLe (p n)
      (spectralNorm_Lambda_sq_le _ _).1).trans (mul_le_mul_of_nonneg_right hn
      (Matrix.spectralNorm_nonneg _)),
    (inv_mul_loading_sandwich_spectralNorm_le (LambdaGt n) _ _ SigmaFGt (p n)
      (spectralNorm_Lambda_sq_le _ _).2).trans (mul_le_mul_of_nonneg_right hn
      (Matrix.spectralNorm_nonneg _))⟩

/-- Eventual uniform `(p n)⁻¹`-rescaled spectral norm bound on `factorBlockMoment` of `factorSignal`
across any macroscopic interval `0 ≤ a < b ≤ 1`. -/
theorem eventually_inv_mul_factorBlockMoment_signal_le {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∀ᶠ n in Filter.atTop, (p n : ℝ)⁻¹ * Matrix.spectralNorm
        (factorBlockMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) n a b) ≤
      (Matrix.spectralNorm SigmaLambda + 1) *
        max (Matrix.spectralNorm SigmaFLe) (Matrix.spectralNorm SigmaFGt) + 1 := by
  set B := (Matrix.spectralNorm SigmaLambda + 1) *
    max (Matrix.spectralNorm SigmaFLe) (Matrix.spectralNorm SigmaFGt) + 1
  set s := factorSignal θ LambdaLe LambdaGt fLe fGt
  have hblk : ∀ {c d : ℝ}, InLeftRegime θ c d ∨ InRightRegime θ c d → ∀ᶠ n in Filter.atTop,
      (p n : ℝ)⁻¹ * Matrix.spectralNorm (factorBlockMoment s n c d) ≤ B := by
    have hsp : ∀ (n : ℕ) {S R : Matrix (Fin (p n)) (Fin (p n)) ℝ} {c : ℝ},
        (p n : ℝ)⁻¹ * Matrix.spectralNorm (S - R) < 1 →
        (p n : ℝ)⁻¹ * Matrix.spectralNorm R ≤ (Matrix.spectralNorm SigmaLambda + 1) * c →
        c ≤ max (Matrix.spectralNorm SigmaFLe) (Matrix.spectralNorm SigmaFGt) →
        (p n : ℝ)⁻¹ * Matrix.spectralNorm S ≤ B := fun n {S R c} h1 h2 hc ↦ by
      have htri := Matrix.spectralNorm_add_le (S - R) R; rw [sub_add_cancel] at htri
      have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg (p n)))
      rw [mul_add] at hmul; dsimp only [B]; nlinarith [Matrix.spectralNorm_nonneg SigmaLambda]
    rintro c d (hL | hR)
    · filter_upwards [(tendsto_inv_mul_signal_sub_regime hF1 LambdaLe SigmaFLe
          (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).1) (fun n ↦ empSecondMoment fLe n c d)
          (hF2.2.2.1 c d hL) (factorBlockMoment_signal_left LambdaLe LambdaGt fLe fGt
            hL)).eventually (gt_mem_nhds zero_lt_one),
          eventually_inv_mul_regimeSignalMoment_le hF1 SigmaFLe SigmaFGt] with n h1 h2
      exact hsp n h1 h2.1 (le_max_left _ _)
    · filter_upwards [(tendsto_inv_mul_signal_sub_regime hF1 LambdaGt SigmaFGt
          (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).2) (fun n ↦ empSecondMoment fGt n c d)
          (hF2.2.2.2 c d hR) (factorBlockMoment_signal_right LambdaLe LambdaGt fLe fGt
            hR)).eventually (gt_mem_nhds zero_lt_one),
          eventually_inv_mul_regimeSignalMoment_le hF1 SigmaFLe SigmaFGt] with n h1 h2
      exact hsp n h1 h2.2 (le_max_right _ _)
  by_cases hbθ : b ≤ θ
  · exact hblk (.inl (inLeftRegime_iff.mpr ⟨ha, hab, hbθ⟩))
  · push Not at hbθ; by_cases hθa : θ ≤ a
    · exact hblk (.inr (inRightRegime_iff.mpr ⟨hθa, hab, hb⟩))
    · push Not at hθa
      filter_upwards [hblk (.inl (inLeftRegime_iff.mpr ⟨ha, hθa, le_rfl⟩)),
        hblk (.inr (inRightRegime_iff.mpr ⟨le_rfl, hbθ, hb⟩)),
        macroBlock_nonempty_eventually ha hθa hθ.2.le,
        macroBlock_nonempty_eventually hθ.1.le hbθ hb] with n hL hR hnL hnR
      rw [factorBlockMoment_union s n hθa.le hbθ.le hnL hnR]
      set cL := ((macroBlock n a θ).card : ℝ); set cR := ((macroBlock n θ b).card : ℝ)
      have hc_pos : 0 < cL + cR :=
        add_pos (Nat.cast_pos.mpr hnL.card_pos) (Nat.cast_pos.mpr hnR.card_pos)
      have htri : Matrix.spectralNorm ((cL / (cL + cR)) • factorBlockMoment s n a θ +
            (cR / (cL + cR)) • factorBlockMoment s n θ b) ≤
          (cL / (cL + cR)) * Matrix.spectralNorm (factorBlockMoment s n a θ) +
            (cR / (cL + cR)) * Matrix.spectralNorm (factorBlockMoment s n θ b) :=
        (Matrix.spectralNorm_add_le _ _).trans_eq (by
          rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul,
            abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hc_pos.le),
            abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hc_pos.le)])
      have hmul := (mul_le_mul_of_nonneg_left htri
        (inv_nonneg.mpr (Nat.cast_nonneg (p n)))).trans_eq
        (by rw [mul_add, mul_left_comm _ (cL / _), mul_left_comm _ (cR / _)])
      exact hmul.trans <| (add_le_add (mul_le_mul_of_nonneg_left hL
        (div_nonneg (Nat.cast_nonneg _) hc_pos.le)) (mul_le_mul_of_nonneg_left hR
        (div_nonneg (Nat.cast_nonneg _) hc_pos.le))).trans_eq
        (by rw [← add_mul, ← add_div, div_self hc_pos.ne', one_mul])

/-- Asymptotic vanishing in `(p n)⁻¹`-rescaled spectral norm of the empirical signal-error cross
moment `factorCrossMoment` on any macroscopic interval. -/
theorem tendsto_inv_mul_crossMoment {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt) (hF4 : HasNegligibleFactorError p e)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
      (factorCrossMoment (factorSignal θ LambdaLe LambdaGt fLe fGt) e n a b))
      Filter.atTop (nhds 0) := by
  set s := factorSignal θ LambdaLe LambdaGt fLe fGt
  set B := (Matrix.spectralNorm SigmaLambda + 1) *
    max (Matrix.spectralNorm SigmaFLe) (Matrix.spectralNorm SigmaFGt) + 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Real.sqrt_zero, mul_zero] using
      (((hF4 a b ha hab hb).sqrt).const_mul (2 * Real.sqrt B)))
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Matrix.spectralNorm_nonneg _)) ?_
  filter_upwards [eventually_inv_mul_factorBlockMoment_signal_le hθ hF1 hF2 ha hab hb] with n hnB
  have hcs := spectralNorm_crossMoment_le (fun t : macroBlock n a b ↦ s n t.1)
    (fun t : macroBlock n a b ↦ e n t.1)
  rw [← factorCrossMoment_def, ← factorBlockMoment_def, ← factorBlockMoment_def] at hcs
  refine (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rw [mul_assoc 2, mul_left_comm (p n : ℝ)⁻¹ 2, inv_mul_sqrt_mul_sqrt (Nat.cast_nonneg _),
    ← mul_assoc]
  gcongr

/-- Convergence in `(p n)⁻¹`-rescaled spectral norm of the full-sample observation second moment to
`globalSignalMoment`. -/
theorem tendsto_inv_mul_globalSignalMoment_sub {p : ℕ → ℕ} {qLe qGt q : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {LambdaLe : ∀ n, Matrix (Fin (p n)) (Fin qLe) ℝ}
    {LambdaGt : ∀ n, Matrix (Fin (p n)) (Fin qGt) ℝ}
    {fLe : ∀ n, Fin n → Fin qLe → ℝ} {fGt : ∀ n, Fin n → Fin qGt → ℝ}
    {e : ∀ n, Fin n → Fin (p n) → ℝ}
    {SigmaLambda : Matrix (Fin qLe ⊕ Fin qGt) (Fin qLe ⊕ Fin qGt) ℝ}
    {SigmaFLe : Matrix (Fin qLe) (Fin qLe) ℝ} {SigmaFGt : Matrix (Fin qGt) (Fin qGt) ℝ}
    (hF1 : HasPervasiveLoadings p LambdaLe LambdaGt SigmaLambda q)
    (hF2 : HasFactorSLLN θ fLe fGt SigmaFLe SigmaFGt) (hF4 : HasNegligibleFactorError p e) :
    Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
      (TauCeti.sampleSecondMoment (factorObs θ LambdaLe LambdaGt fLe fGt e n) -
        globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt))
      Filter.atTop (nhds 0) := by
  set s := factorSignal θ LambdaLe LambdaGt fLe fGt
  have hS01 : Filter.Tendsto (fun n ↦ (p n : ℝ)⁻¹ * Matrix.spectralNorm
      (factorBlockMoment s n 0 1 -
        globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt))
      Filter.atTop (nhds 0) := by
    have hwn : Filter.Tendsto (fun n : ℕ ↦ ((macroBlock n 0 θ).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds θ) := by
      simpa only [sub_zero] using tendsto_card_macroBlock_div le_rfl hθ.1.le hθ.2.le
    have htL := tendsto_inv_mul_signal_sub_regime hF1 LambdaLe SigmaFLe
      (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).1) (fun n ↦ empSecondMoment fLe n 0 θ)
      (hF2.2.2.1 0 θ (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩))
      (factorBlockMoment_signal_left LambdaLe LambdaGt fLe fGt
        (inLeftRegime_iff.mpr ⟨le_rfl, hθ.1, le_rfl⟩))
    have htR := tendsto_inv_mul_signal_sub_regime hF1 LambdaGt SigmaFGt
      (fun _ ↦ (spectralNorm_Lambda_sq_le _ _).2) (fun n ↦ empSecondMoment fGt n θ 1)
      (hF2.2.2.2 θ 1 (inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩))
      (factorBlockMoment_signal_right LambdaLe LambdaGt fLe fGt
        (inRightRegime_iff.mpr ⟨le_rfl, hθ.2, le_rfl⟩))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero, zero_mul, sub_self, abs_zero] using
        (htL.add htR).add (((hwn.sub_const θ).abs).mul_const ((Matrix.spectralNorm SigmaLambda +
          1) * (Matrix.spectralNorm SigmaFLe + Matrix.spectralNorm SigmaFGt))))
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Matrix.spectralNorm_nonneg _)) ?_
    filter_upwards [macroBlock_nonempty_eventually le_rfl hθ.1 hθ.2.le,
      macroBlock_nonempty_eventually hθ.1.le hθ.2 le_rfl,
      eventually_inv_mul_regimeSignalMoment_le hF1 SigmaFLe SigmaFGt] with n hnL hnR hreg
    have hcard_nat : (macroBlock n 0 θ).card + (macroBlock n θ 1).card = n := by
      rw [← Finset.card_union_of_disjoint (macroBlock_disjoint n le_rfl),
        macroBlock_union n hθ.1.le hθ.2.le, macroBlock_0_1, Finset.card_univ, Fintype.card_fin]
    have hcard : ((macroBlock n 0 θ).card : ℝ) + (macroBlock n θ 1).card = (n : ℝ) := by
      exact_mod_cast hcard_nat
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le hnL.card_pos (by omega : (macroBlock n 0 θ).card ≤ n)
    set w := ((macroBlock n 0 θ).card : ℝ) / (n : ℝ)
    have h1m : 1 - w = ((macroBlock n θ 1).card : ℝ) / (n : ℝ) := by
      dsimp [w]; field_simp [hn_pos.ne']; linarith
    have hw_le : w ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega :
      (macroBlock n 0 θ).card ≤ n))
    have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hns : Matrix.spectralNorm (factorBlockMoment s n 0 1 -
          globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt) ≤
        w * Matrix.spectralNorm
          (factorBlockMoment s n 0 θ - regimeSignalMoment (LambdaLe n) SigmaFLe) +
        (1 - w) * Matrix.spectralNorm
          (factorBlockMoment s n θ 1 - regimeSignalMoment (LambdaGt n) SigmaFGt) +
        |w - θ| * (Matrix.spectralNorm (regimeSignalMoment (LambdaLe n) SigmaFLe) +
          Matrix.spectralNorm (regimeSignalMoment (LambdaGt n) SigmaFGt)) := by
      rw [show factorBlockMoment s n 0 1 -
          globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt =
        w • (factorBlockMoment s n 0 θ - regimeSignalMoment (LambdaLe n) SigmaFLe) +
        (1 - w) • (factorBlockMoment s n θ 1 - regimeSignalMoment (LambdaGt n) SigmaFGt) +
        (w - θ) • (regimeSignalMoment (LambdaLe n) SigmaFLe -
          regimeSignalMoment (LambdaGt n) SigmaFGt) by
        rw [show factorBlockMoment s n 0 1 = w • factorBlockMoment s n 0 θ +
            (1 - w) • factorBlockMoment s n θ 1 by
          simpa only [hcard, h1m] using factorBlockMoment_union s n hθ.1.le hθ.2.le hnL hnR,
          globalSignalMoment_def]; module]
      refine (Matrix.spectralNorm_add_le _ _).trans (add_le_add
        ((Matrix.spectralNorm_add_le _ _).trans (by
          rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul, abs_of_nonneg hw0,
            abs_of_nonneg (sub_nonneg.mpr hw_le)]))
        (by rw [Matrix.spectralNorm_smul]
            exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _) (abs_nonneg _)))
    have hinv_nn : (0 : ℝ) ≤ (p n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hns hinv_nn; rw [mul_add, mul_add] at h1
    have hL1 : (p n : ℝ)⁻¹ * (w * Matrix.spectralNorm (factorBlockMoment s n 0 θ -
        regimeSignalMoment (LambdaLe n) SigmaFLe)) ≤ (p n : ℝ)⁻¹ * Matrix.spectralNorm
        (factorBlockMoment s n 0 θ - regimeSignalMoment (LambdaLe n) SigmaFLe) := by
      rw [mul_left_comm]
      exact mul_le_of_le_one_left (mul_nonneg hinv_nn (Matrix.spectralNorm_nonneg _)) hw_le
    have hR1 : (p n : ℝ)⁻¹ * ((1 - w) * Matrix.spectralNorm (factorBlockMoment s n θ 1 -
        regimeSignalMoment (LambdaGt n) SigmaFGt)) ≤ (p n : ℝ)⁻¹ * Matrix.spectralNorm
        (factorBlockMoment s n θ 1 - regimeSignalMoment (LambdaGt n) SigmaFGt) := by
      rw [mul_left_comm]
      exact mul_le_of_le_one_left (mul_nonneg hinv_nn (Matrix.spectralNorm_nonneg _)) (by linarith)
    have hW1 : (p n : ℝ)⁻¹ * (|w - θ| * (Matrix.spectralNorm (regimeSignalMoment (LambdaLe n)
        SigmaFLe) + Matrix.spectralNorm (regimeSignalMoment (LambdaGt n) SigmaFGt))) ≤
        |w - θ| * ((Matrix.spectralNorm SigmaLambda + 1) *
          (Matrix.spectralNorm SigmaFLe + Matrix.spectralNorm SigmaFGt)) := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by rw [mul_add, mul_add]; linarith)
        (abs_nonneg _)
    linarith
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Matrix.spectralNorm_nonneg _)) (fun n ↦ ?_) (by simpa only [add_zero] using
      ((hS01.add (tendsto_inv_mul_crossMoment hθ hF1 hF2 hF4 le_rfl zero_lt_one le_rfl)).add
        (hF4 0 1 le_rfl zero_lt_one le_rfl)))
  rw [← factorBlockMoment_0_1_eq_sampleSecondMoment,
    show factorObs θ LambdaLe LambdaGt fLe fGt e = fun k t ↦ s k t + e k t from rfl,
    factorBlockMoment_add,
    show factorBlockMoment s n 0 1 + factorCrossMoment s e n 0 1 + factorBlockMoment e n 0 1 -
      globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt =
    (factorBlockMoment s n 0 1 - globalSignalMoment θ (LambdaLe n) (LambdaGt n) SigmaFLe SigmaFGt) +
      factorCrossMoment s e n 0 1 + factorBlockMoment e n 0 1 by abel]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left
    ((Matrix.spectralNorm_add_le _ _).trans (add_le_add (Matrix.spectralNorm_add_le _ _) le_rfl))
    (inv_nonneg.mpr (Nat.cast_nonneg (p n)))

end Papers.arxiv_2609_12271

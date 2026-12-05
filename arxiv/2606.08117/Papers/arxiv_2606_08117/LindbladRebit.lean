module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Berthier, Gabriel Niebel, Edoardo
   Provenzi, "Markovian dynamics of single-rebit open quantum systems with applications to
   colour perception", arXiv:2606.08117 (v1), https://arxiv.org/abs/2606.08117v1, DOI:
   https://doi.org/10.1007/s10773-026-06379-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Lindblad
public import Papers.arxiv_2606_08117.Defs
public import Papers.arxiv_2606_08117.SemigroupGenerator
public import Papers.arxiv_2606_08117.UnitalClassification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Markovian Rebit Channels and the GKSL Master Equation

Formalization of Section 3 (`sec:GKSL`, `MarkovRebit.tex:998-1163`) of Berthier, Niebel, and
Provenzi (`arXiv:2606.08117v1`): complex GKSL theorem (`gksl_theorem_complex`), orthogonal
commutator (`rebitCommutator`) and factor-of-2 witness, jump operators (`rebitJumpOp`),
dissipators (`rebitDiagL`, `rebitSymmOffDiagL`), rebit Lindbladian (`rebitLindbladian`),
Proposition 5 (`proposition_5_preservesBlochDisk_iff`,
`proposition_5_kossakowski_implies_cptp_and_channelConstraints`,
`exists_kossakowski_of_markovianRebitChannel`), and the `eq:channelconstraints` counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08117

open Matrix
open scoped InnerProductSpace

/-! ### Part 1: Complex GKSL Theorem (`th:GKSL`) -/

section GKSL
open scoped ComplexOrder

/-- Complex Gorini–Kossakowski–Sudarshan–Lindblad generator characterization (`th:GKSL`,
`eq:Linddef`) on finite-dimensional matrix algebras of dimension at least `2`. -/
theorem gksl_theorem_complex {n : Type*} [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n)
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∀ t : ℝ, 0 ≤ t → Matrix.IsQuantumChannel (Matrix.expSuperop t L)) ↔
      ∃ (H : Matrix n n ℂ) (F : Fin (Fintype.card n ^ 2 - 1) → Matrix n n ℂ)
        (α : Matrix (Fin (Fintype.card n ^ 2 - 1)) (Fin (Fintype.card n ^ 2 - 1)) ℂ),
        H.IsHermitian ∧ H.trace = 0 ∧ (∀ k, (F k).trace = 0) ∧
          (∀ k l, (F k * (F l)ᴴ).trace = if k = l then 1 else 0) ∧
          α.PosSemidef ∧ L = Matrix.gkslGenerator H α F :=
  Matrix.isQuantumChannel_expSuperop_iff_exists_gksl_of_two_le_card hn L

end GKSL

/-! ### Part 2: Orthogonal Commutator and ODE Uniqueness Helpers -/

private lemma eq_expSuperop_of_hasDerivAt_entry
    (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (y : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hy : ∀ s i j, HasDerivAt (fun u : ℝ ↦ y u i j) (L (y s) i j) s) (t : ℝ) :
    y t = Matrix.expSuperop t L (y 0) := by
  have hneg (u : ℝ) : Matrix.expSuperop (-u) L = Matrix.expSuperop u (-L) := by
    simpa using Matrix.expSuperop_mul u (-1) L
  have hinv (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ Matrix.expSuperop (-u) L M i j)
        (-(L (Matrix.expSuperop (-s) L M) i j)) s := by
    simpa only [← hneg, LinearMap.neg_apply, Matrix.neg_apply] using
      Matrix.hasDerivAt_expSuperop_entry (-L) M i j s
  have happly (Φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
      ∑ p : Fin 2, ∑ q : Fin 2, Z p q * Φ (Matrix.single p q 1) i j = Φ Z i j := by
    conv_rhs => rw [matrix_eq_sum_single Z]
    simp only [show ∀ p q, Matrix.single p q (Z p q) = Z p q • Matrix.single p q (1 : ℝ) by
      simp [smul_single], map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hconst (i j : Fin 2) : Matrix.expSuperop (-t) L (y t) i j = y 0 i j := by
    let φ (u : ℝ) :=
      ∑ p : Fin 2, ∑ q : Fin 2, y u p q * Matrix.expSuperop (-u) L (Matrix.single p q 1) i j
    have hφ (s : ℝ) : HasDerivAt φ 0 s := by
      refine (HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦
        (hy s p q).mul (hinv (Matrix.single p q 1) i j s)).congr_deriv ?_
      have ht2 := happly (L.comp (Matrix.expSuperop (-s) L)) (y s) i j
      simp only [LinearMap.comp_apply] at ht2
      simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        happly (Matrix.expSuperop (-s) L) (L (y s)) i j, ht2,
        Matrix.apply_expSuperop_comm (-s) L (y s), add_neg_cancel]
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt)
      (fun s ↦ (hφ s).deriv) t 0
    dsimp only [φ] at hc
    rwa [happly _ (y t) i j, happly _ (y 0) i j, neg_zero, Matrix.expSuperop_zero_apply] at hc
  have happ := congrArg (Matrix.expSuperop t L) (Matrix.ext hconst)
  rwa [← LinearMap.comp_apply, Matrix.comp_expSuperop_neg, LinearMap.id_apply] at happ

private lemma hasDerivAt_rebitDensity_entry {v0 v1 : ℝ → ℝ} {d0 d1 u : ℝ}
    (h0 : HasDerivAt v0 d0 u) (h1 : HasDerivAt v1 d1 u) (i j : Fin 2) :
    HasDerivAt (fun r ↦ rebitDensity (blochVec (v0 r) (v1 r)) i j)
      (((1 / 2 : ℝ) • (d0 • sigma1 + d1 • sigma2)) i j) u := by
  fin_cases i <;> fin_cases j
  · convert ((hasDerivAt_const u (1 : ℝ)).add h0).div_const 2 using 1 <;>
      first | (ext r; simp) | (simp; ring)
  · convert h1.div_const 2 using 1 <;> first | (ext r; simp) | (simp; ring)
  · convert h1.div_const 2 using 1 <;> first | (ext r; simp) | (simp; ring)
  · convert ((hasDerivAt_const u (1 : ℝ)).sub h0).div_const 2 using 1 <;>
      first | (ext r; simp) | (simp; ring)

/-- Orthogonal commutator generator `X ↦ [ω σ₃, X]` on `2 × 2` real matrices. -/
def rebitCommutator (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.commutatorDerivation (ω • sigma3)

theorem rebitCommutator_def (ω : ℝ) :
    rebitCommutator ω = Matrix.commutatorDerivation (ω • sigma3) := by rfl
@[simp] theorem rebitCommutator_apply (ω : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    rebitCommutator ω X = (ω • sigma3) * X - X * (ω • sigma3) := by simp [rebitCommutator_def]
theorem rebitCommutator_sigma0 (ω : ℝ) : rebitCommutator ω sigma0 = 0 := by simp
theorem rebitCommutator_sigma1 (ω : ℝ) : rebitCommutator ω sigma1 = (2 * ω) • sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem rebitCommutator_sigma2 (ω : ℝ) : rebitCommutator ω sigma2 = (-2 * ω) • sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem rebitCommutator_sigma3 (ω : ℝ) : rebitCommutator ω sigma3 = 0 := by simp
theorem trace_rebitCommutator_apply (ω : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (rebitCommutator ω X).trace = 0 := Matrix.trace_commutatorDerivation_apply (ω • sigma3) X

/-- Action of `[ω σ₃, ·]` on `rebitDensity s`: `(-ω s₁) σ₁ + (ω s₀) σ₂`. -/
theorem rebitCommutator_rebitDensity (ω : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    rebitCommutator ω (rebitDensity s) = (-ω * s 1) • sigma1 + (ω * s 0) • sigma2 := by
  rw [rebitDensity_def, map_smul, map_add, map_add, map_smul, map_smul,
    rebitCommutator_sigma0, rebitCommutator_sigma1, rebitCommutator_sigma2]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Solution of `expSuperop t (rebitCommutator ω)` on `rebitDensity s`, rotating the Bloch vector
by `2 ω t` (reflecting the factor-of-2 ODE `ṡ₀ = -2 ω s₁`, `ṡ₁ = 2 ω s₀`). -/
theorem expSuperop_rebitCommutator_rebitDensity (ω t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    Matrix.expSuperop t (rebitCommutator ω) (rebitDensity s) =
      rebitDensity ((rotMat (2 * ω * t)).toEuclideanLin s) := by
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ (rotMat (2 * ω * r)).toEuclideanLin s
  have hsol := eq_expSuperop_of_hasDerivAt_entry (rebitCommutator ω) (fun r ↦ rebitDensity (v r))
    (fun u i j ↦ by
      have hc := ((hasDerivAt_id u).const_mul (2 * ω)).cos
      have hs := ((hasDerivAt_id u).const_mul (2 * ω)).sin
      have hv0 : HasDerivAt (fun r : ℝ ↦ v r 0) (-2 * ω * v u 1) u := by
        convert (hc.mul_const (s 0)).add ((hs.neg).mul_const (s 1)) using 1 <;>
          first | (ext r; simp [v]) | (simp [v]; ring)
      have hv1 : HasDerivAt (fun r : ℝ ↦ v r 1) (2 * ω * v u 0) u := by
        convert (hs.mul_const (s 0)).add (hc.mul_const (s 1)) using 1 <;>
          first | (ext r; simp [v]) | (simp [v]; ring)
      convert hasDerivAt_rebitDensity_entry hv0 hv1 i j using 1 <;>
        first | (ext r; simp only [blochVec_eta]) | (rw [rebitCommutator_rebitDensity]; simp; ring))
    t
  rw [show rebitDensity (v 0) = rebitDensity s from by simp [v]] at hsol; exact hsol.symm

/-- Discrepancy witness for the factor-of-2 rotation rate in `sec:GKSL` (lines 1038–1048). -/
theorem exists_rebitCommutator_factor_two_discrepancy :
    ∃ (ω t : ℝ) (s : EuclideanSpace ℝ (Fin 2)),
      Matrix.expSuperop t (rebitCommutator ω) (rebitDensity s) ≠
        rebitDensity ((rotMat (ω * t)).toEuclideanLin s) := by
  refine ⟨1, Real.pi / 2, blochVec 1 0, fun h ↦ ?_⟩
  rw [expSuperop_rebitCommutator_rebitDensity, rebitDensity_eq_iff] at h
  have h0 := congrArg (· 0) h; rw [show 2 * 1 * (Real.pi / 2) = Real.pi by ring] at h0; simp at h0

/-! ### Part 3: Rebit Jump Operators, Dissipators, and General Rebit Lindbladian -/

/-- Canonical traceless orthonormal family `F_k = (1 / √2) σ_{k+1}` (`k : Fin 3`). -/
def rebitJumpOp : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ (1 / √2) • ![sigma1, sigma2, sigma3] k

theorem rebitJumpOp_def :
    rebitJumpOp = fun k ↦ (1 / √2) • ![sigma1, sigma2, sigma3] k := by rfl
@[simp] theorem rebitJumpOp_zero : rebitJumpOp 0 = (1 / √2) • sigma1 := by rfl
@[simp] theorem rebitJumpOp_one : rebitJumpOp 1 = (1 / √2) • sigma2 := by rfl
@[simp] theorem rebitJumpOp_two : rebitJumpOp 2 = (1 / √2) • sigma3 := by rfl
/-- Every jump operator `rebitJumpOp k` has trace zero. -/
theorem trace_rebitJumpOp (k : Fin 3) : (rebitJumpOp k).trace = 0 := by fin_cases k <;> simp

/-- Orthonormality relation `Tr(F_k F_l^T) = δ_{k,l}` for `rebitJumpOp`. -/
theorem trace_rebitJumpOp_mul_transpose (k l : Fin 3) :
    (rebitJumpOp k * (rebitJumpOp l)ᵀ).trace = if k = l then 1 else 0 := by
  rw [rebitJumpOp_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num), trace_smul, smul_eq_mul]
  fin_cases k <;> fin_cases l <;> simp [Matrix.trace, Fin.sum_univ_two]

private lemma lindbladTerm_rebitJumpOp (k l : Fin 3) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.lindbladTerm (rebitJumpOp k) (rebitJumpOp l) X = (1 / 2 : ℝ) •
      Matrix.lindbladTerm (![sigma1, sigma2, sigma3] k) (![sigma1, sigma2, sigma3] l) X := by
  simp only [Matrix.lindbladTerm_def, rebitJumpOp_def, conjTranspose_eq_transpose_of_trivial,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ext i j; simp; ring

/-- Diagonal rebit Lindblad dissipator `L_k` (`eq:Ldiag`). -/
def rebitDiagL (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.lindbladTermLinearMap (rebitJumpOp k) (rebitJumpOp k)

theorem rebitDiagL_def (k : Fin 3) :
    rebitDiagL k = Matrix.lindbladTermLinearMap (rebitJumpOp k) (rebitJumpOp k) := by rfl
@[simp] theorem rebitDiagL_apply (k : Fin 3) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    rebitDiagL k X = Matrix.lindbladTerm (rebitJumpOp k) (rebitJumpOp k) X := by
  simp [rebitDiagL_def]
theorem rebitDiagL_zero_rebitDensity (s : EuclideanSpace ℝ (Fin 2)) :
    rebitDiagL 0 (rebitDensity s) = -(s 1) • sigma2 := by
  rw [rebitDiagL_apply, lindbladTerm_rebitJumpOp]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lindbladTerm_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem rebitDiagL_one_rebitDensity (s : EuclideanSpace ℝ (Fin 2)) :
    rebitDiagL 1 (rebitDensity s) = -(s 0) • sigma1 := by
  rw [rebitDiagL_apply, lindbladTerm_rebitJumpOp]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lindbladTerm_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem rebitDiagL_two_rebitDensity (s : EuclideanSpace ℝ (Fin 2)) :
    rebitDiagL 2 (rebitDensity s) = -(s 0 • sigma1 + s 1 • sigma2) := by
  rw [rebitDiagL_apply, lindbladTerm_rebitJumpOp]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lindbladTerm_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Symmetric off-diagonal rebit Lindblad dissipator `L_{k,l} + L_{l,k}` (`eq:Loffdiag`). -/
def rebitSymmOffDiagL (k l : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.lindbladTermLinearMap (rebitJumpOp k) (rebitJumpOp l) +
    Matrix.lindbladTermLinearMap (rebitJumpOp l) (rebitJumpOp k)

theorem rebitSymmOffDiagL_def (k l : Fin 3) : rebitSymmOffDiagL k l =
    Matrix.lindbladTermLinearMap (rebitJumpOp k) (rebitJumpOp l) +
      Matrix.lindbladTermLinearMap (rebitJumpOp l) (rebitJumpOp k) := by rfl
@[simp] theorem rebitSymmOffDiagL_apply (k l : Fin 3) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    rebitSymmOffDiagL k l X = Matrix.lindbladTerm (rebitJumpOp k) (rebitJumpOp l) X +
      Matrix.lindbladTerm (rebitJumpOp l) (rebitJumpOp k) X := by simp [rebitSymmOffDiagL_def]
theorem rebitSymmOffDiagL_comm (k l : Fin 3) :
    rebitSymmOffDiagL k l = rebitSymmOffDiagL l k := by ext1 X; simp [add_comm]
theorem rebitSymmOffDiagL_zero_one_rebitDensity (s : EuclideanSpace ℝ (Fin 2)) :
    rebitSymmOffDiagL 0 1 (rebitDensity s) = s 1 • sigma1 + s 0 • sigma2 := by
  rw [rebitSymmOffDiagL_apply, lindbladTerm_rebitJumpOp, lindbladTerm_rebitJumpOp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lindbladTerm_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem rebitSymmOffDiagL_zero_two_rebitDensity (s : EuclideanSpace ℝ (Fin 2)) :
    rebitSymmOffDiagL 0 2 (rebitDensity s) = (2 : ℝ) • sigma2 := by
  rw [rebitSymmOffDiagL_apply, lindbladTerm_rebitJumpOp, lindbladTerm_rebitJumpOp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lindbladTerm_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem rebitSymmOffDiagL_one_two_rebitDensity (s : EuclideanSpace ℝ (Fin 2)) :
    rebitSymmOffDiagL 1 2 (rebitDensity s) = (-2 : ℝ) • sigma1 := by
  rw [rebitSymmOffDiagL_apply, lindbladTerm_rebitJumpOp, lindbladTerm_rebitJumpOp]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lindbladTerm_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- General rebit Lindbladian `[ω σ₃, ·] + ∑ k l, M_{k,l} L_{k,l}`. -/
def rebitLindbladian (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.commutatorDerivation (ω • sigma3) + Matrix.lindbladDissipator M rebitJumpOp

theorem rebitLindbladian_def (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : rebitLindbladian ω M =
    Matrix.commutatorDerivation (ω • sigma3) + Matrix.lindbladDissipator M rebitJumpOp := by rfl
@[simp] theorem rebitLindbladian_apply (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : rebitLindbladian ω M X = rebitCommutator ω X +
      ∑ k, ∑ l, M k l • Matrix.lindbladTerm (rebitJumpOp k) (rebitJumpOp l) X := by
  simp [rebitLindbladian_def, rebitCommutator_def]

/-- `2 × 2` Bloch-vector linear generator matrix induced by `rebitLindbladian ω M`. -/
def rebitLindbladianGenMat (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * (M 1 1 + M 2 2), 2 * M 0 1 - 2 * ω],
    ![2 * M 0 1 + 2 * ω, -2 * (M 0 0 + M 2 2)]]

theorem rebitLindbladianGenMat_def (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianGenMat ω M = Matrix.of ![![-2 * (M 1 1 + M 2 2), 2 * M 0 1 - 2 * ω],
      ![2 * M 0 1 + 2 * ω, -2 * (M 0 0 + M 2 2)]] := by rfl
@[simp] theorem rebitLindbladianGenMat_zero_zero (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianGenMat ω M 0 0 = -2 * (M 1 1 + M 2 2) := by rfl
@[simp] theorem rebitLindbladianGenMat_zero_one (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianGenMat ω M 0 1 = 2 * M 0 1 - 2 * ω := by rfl
@[simp] theorem rebitLindbladianGenMat_one_zero (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianGenMat ω M 1 0 = 2 * M 0 1 + 2 * ω := by rfl
@[simp] theorem rebitLindbladianGenMat_one_one (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianGenMat ω M 1 1 = -2 * (M 0 0 + M 2 2) := by rfl

/-- Bloch-vector drift `(-4 M_{1,2}, 4 M_{0,2})` induced by `rebitLindbladian ω M`. -/
def rebitLindbladianDrift (M : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  blochVec (-4 * M 1 2) (4 * M 0 2)

theorem rebitLindbladianDrift_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianDrift M = blochVec (-4 * M 1 2) (4 * M 0 2) := by rfl
@[simp] theorem rebitLindbladianDrift_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianDrift M 0 = -4 * M 1 2 := by simp [rebitLindbladianDrift_def]
@[simp] theorem rebitLindbladianDrift_one (M : Matrix (Fin 3) (Fin 3) ℝ) :
    rebitLindbladianDrift M 1 = 4 * M 0 2 := by simp [rebitLindbladianDrift_def]

private lemma rebitLindbladian_eq_symm_sum (ω : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    rebitLindbladian ω M X = rebitCommutator ω X +
      M 0 0 • rebitDiagL 0 X + M 1 1 • rebitDiagL 1 X + M 2 2 • rebitDiagL 2 X +
      M 0 1 • rebitSymmOffDiagL 0 1 X + M 0 2 • rebitSymmOffDiagL 0 2 X +
      M 1 2 • rebitSymmOffDiagL 1 2 X := by
  have h10 : M 1 0 = M 0 1 := congr_fun₂ hM 0 1; have h20 : M 2 0 = M 0 2 := congr_fun₂ hM 0 2
  have h21 : M 2 1 = M 1 2 := congr_fun₂ hM 1 2
  rw [rebitLindbladian_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, rebitDiagL_apply, rebitSymmOffDiagL_apply,
    h10, h20, h21, smul_add]; abel

/-- For symmetric `M`, `rebitLindbladian ω M` acts on `rebitDensity s` by the affine vector
field `s ↦ rebitLindbladianGenMat ω M * s + rebitLindbladianDrift M`. -/
theorem rebitLindbladian_rebitDensity (ω : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (s : EuclideanSpace ℝ (Fin 2)) :
    rebitLindbladian ω M (rebitDensity s) =
      (1 / 2 : ℝ) •
        (((rebitLindbladianGenMat ω M).toEuclideanLin s + rebitLindbladianDrift M) 0 • sigma1 +
         ((rebitLindbladianGenMat ω M).toEuclideanLin s + rebitLindbladianDrift M) 1 • sigma2) := by
  rw [rebitLindbladian_eq_symm_sum ω hM, rebitCommutator_rebitDensity,
    rebitDiagL_zero_rebitDensity, rebitDiagL_one_rebitDensity, rebitDiagL_two_rebitDensity,
    rebitSymmOffDiagL_zero_one_rebitDensity, rebitSymmOffDiagL_zero_two_rebitDensity,
    rebitSymmOffDiagL_one_two_rebitDensity]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma rebitLindbladian_sigma3 (ω : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    rebitLindbladian ω M sigma3 = (-2 * (M 0 0 + M 1 1)) • sigma3 := by
  rw [rebitLindbladian_eq_symm_sum ω hM, rebitCommutator_sigma3]
  simp only [rebitDiagL_apply, rebitSymmOffDiagL_apply, lindbladTerm_rebitJumpOp]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.lindbladTerm_def] <;> ring

private lemma exp_smul_homogGenMat_entries (G : Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let E := NormedSpace.exp (t • homogGenMat G u)
    E 0 0 = 1 ∧ E 0 1 = 0 ∧ E 0 2 = 0 ∧
      ∀ i j : Fin 2, E i.succ j.succ = NormedSpace.exp (t • G) i j := by
  let A := t • homogGenMat G u; let B := t • G
  have hrow0 : ∀ k : ℕ, (A ^ k) 0 0 = (if k = 0 then 1 else 0) ∧
      ∀ j : Fin 2, (A ^ k) 0 j.succ = 0 := by
    intro k; induction k with
    | zero => exact ⟨by simp, fun j ↦ by fin_cases j <;> simp⟩
    | succ k _ => refine ⟨?_, fun j ↦ ?_⟩ <;>
        (rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]; simp [A, homogGenMat_def])
  have hsub : ∀ k : ℕ, ∀ i j : Fin 2, (A ^ k) i.succ j.succ = (B ^ k) i j := by
    intro k; induction k with
    | zero => intro i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      intro i j
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, (hrow0 k).2 j, mul_zero, zero_add,
        show A i.succ 1 = B i 0 from by fin_cases i <;> simp [A, B, homogGenMat_def],
        show A i.succ 2 = B i 1 from by fin_cases i <;> simp [A, B, homogGenMat_def],
        show (A ^ k) 1 j.succ = (B ^ k) 0 j from ih 0 j,
        show (A ^ k) 2 j.succ = (B ^ k) 1 j from ih 1 j]
  refine ⟨(Matrix.exp_series_hasSum_exp_apply A 0 0).unique
    (by convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1; ext k; cases k <;> simp [(hrow0 _).1]),
    (Matrix.exp_series_hasSum_exp_apply A 0 1).unique (by
      convert hasSum_zero (α := ℝ) (β := ℕ) using 1
      ext k; simp [show (A ^ k) 0 1 = 0 from (hrow0 k).2 0]),
    (Matrix.exp_series_hasSum_exp_apply A 0 2).unique (by
      convert hasSum_zero (α := ℝ) (β := ℕ) using 1
      ext k; simp [show (A ^ k) 0 2 = 0 from (hrow0 k).2 1]),
    fun i j ↦ Matrix.exp_apply_eq_of_forall_pow_apply_eq A B i.succ j.succ i j fun k ↦ hsub k i j⟩

section L2Deriv
open scoped Matrix.Norms.L2Operator

private lemma hasDerivAt_exp_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ x) i)
      ((A *ᵥ (NormedSpace.exp (s • A) *ᵥ x)) i) s := by
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A)) (A * NormedSpace.exp (s • A)) s := by
    rw [(((Commute.refl A).smul_right s).exp_right).eq]; exact hasDerivAt_exp_smul_const A s
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M *ᵥ x) i) := by
    change Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ ∑ j : Fin 3, M i j * x j; fun_prop
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
  rw [Matrix.mulVec_mulVec]
  exact (hcont.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope_zero.mp hexp)).congr
    fun t ↦ by simp only [Function.comp_apply, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Pi.smul_apply, Pi.sub_apply]

end L2Deriv

/-- Exponential evolution of `rebitDensity s` under `rebitLindbladian ω M` when `M` is
symmetric, via the `3 × 3` homogeneous affine matrix exponential. -/
theorem expSuperop_rebitLindbladian_rebitDensity (ω : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsSymm) (t : ℝ) (s : EuclideanSpace ℝ (Fin 2)) :
    Matrix.expSuperop t (rebitLindbladian ω M) (rebitDensity s) =
      let X := NormedSpace.exp
        (t • homogGenMat (rebitLindbladianGenMat ω M) (rebitLindbladianDrift M)) *ᵥ ![1, s 0, s 1]
      rebitDensity (blochVec (X 1) (X 2)) := by
  let G := rebitLindbladianGenMat ω M; let d := rebitLindbladianDrift M; let H := homogGenMat G d
  let X : ℝ → Fin 3 → ℝ := fun u ↦ NormedSpace.exp (u • H) *ᵥ ![1, s 0, s 1]
  have hX0 (u : ℝ) : X u 0 = 1 := by
    obtain ⟨h00, h01, h02, _⟩ := exp_smul_homogGenMat_entries G d u
    simp [X, H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h01, h02]
  have hX_d (k : Fin 2) (u : ℝ) : HasDerivAt (fun r : ℝ ↦ X r k.succ)
      ((G.toEuclideanLin (blochVec (X u 1) (X u 2)) + d) k) u := by
    convert hasDerivAt_exp_mulVec H ![1, s 0, s 1] k.succ u using 1
    change _ = (H *ᵥ X u) k.succ
    fin_cases k <;>
      simp [H, homogGenMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hX0 u] <;> ring
  have hsol := eq_expSuperop_of_hasDerivAt_entry (rebitLindbladian ω M)
    (fun r ↦ rebitDensity (blochVec (X r 1) (X r 2))) (fun u i j ↦ by
      rw [rebitLindbladian_rebitDensity ω hM]
      exact hasDerivAt_rebitDensity_entry (hX_d 0 u) (hX_d 1 u) i j) t
  rw [show rebitDensity (blochVec (X 0 1) (X 0 2)) = rebitDensity s from by simp [X]] at hsol
  exact hsol.symm

/-- Full `4 × 4` representation of `expSuperop t (rebitLindbladian ω M)` as a `rebitLinearMap` for
any symmetric `M`. -/
theorem expSuperop_rebitLindbladian_eq_rebitLinearMap (ω : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsSymm) (t : ℝ) :
    let E := NormedSpace.exp
      (t • homogGenMat (rebitLindbladianGenMat ω M) (rebitLindbladianDrift M))
    Matrix.expSuperop t (rebitLindbladian ω M) =
      rebitLinearMap (NormedSpace.exp (t • rebitLindbladianGenMat ω M))
        (blochVec (E 1 0) (E 2 0)) (Real.exp (-2 * (M 0 0 + M 1 1) * t)) := by
  intro E
  let G := rebitLindbladianGenMat ω M; let d := rebitLindbladianDrift M
  let W := blochVec (E 1 0) (E 2 0); let A := NormedSpace.exp (t • G)
  let c := Real.exp (-2 * (M 0 0 + M 1 1) * t)
  obtain ⟨_, _, _, hsub⟩ := exp_smul_homogGenMat_entries G d t
  have heq_dens (s : EuclideanSpace ℝ (Fin 2)) :
      Matrix.expSuperop t (rebitLindbladian ω M) (rebitDensity s) =
        rebitLinearMap A W c (rebitDensity s) := by
    rw [expSuperop_rebitLindbladian_rebitDensity ω hM t s, rebitLinearMap_rebitDensity]
    have h11 : E 1 1 = A 0 0 := hsub 0 0; have h12 : E 1 2 = A 0 1 := hsub 0 1
    have h21 : E 2 1 = A 1 0 := hsub 1 0; have h22 : E 2 2 = A 1 1 := hsub 1 1
    dsimp only; congr 1; apply ext_blochVec
    · rw [blochVec_zero]; change (E *ᵥ ![1, s 0, s 1]) 1 = (A.toEuclideanLin s + W) 0
      simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h11, h12]; ring
    · rw [blochVec_one]; change (E *ᵥ ![1, s 0, s 1]) 2 = (A.toEuclideanLin s + W) 1
      simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h21, h22]; ring
  have hs0 : Matrix.expSuperop t (rebitLindbladian ω M) sigma0 = rebitLinearMap A W c sigma0 :=
    (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0))
      (by simpa [rebitDensity_zero_vec] using heq_dens 0)
  have hs12 (b : EuclideanSpace ℝ (Fin 2)) (σ : Matrix (Fin 2) (Fin 2) ℝ)
      (hr : rebitDensity b = (1 / 2 : ℝ) • sigma0 + (1 / 2 : ℝ) • σ) :
      Matrix.expSuperop t (rebitLindbladian ω M) σ = rebitLinearMap A W c σ := by
    have hb := heq_dens b
    rw [hr, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hs0, add_right_inj] at hb
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) hb
  have hs1 := hs12 (blochVec 1 0) sigma1 (by simp [rebitDensity_def, smul_add])
  have hs2 := hs12 (blochVec 0 1) sigma2 (by simp [rebitDensity_def, smul_add])
  have hs3 : Matrix.expSuperop t (rebitLindbladian ω M) sigma3 = rebitLinearMap A W c sigma3 := by
    let z (u : ℝ) := Real.exp (-2 * (M 0 0 + M 1 1) * u) • sigma3
    have hsol := eq_expSuperop_of_hasDerivAt_entry (rebitLindbladian ω M) z (fun u i j ↦ by
      convert (((hasDerivAt_id u).const_mul (-2 * (M 0 0 + M 1 1))).exp).mul_const (sigma3 i j)
        using 1 <;> first | (ext r; simp [z]) |
          (simp [z, map_smul, rebitLindbladian_sigma3 ω hM]; ring)) t
    rw [show z 0 = sigma3 from by simp [z]] at hsol; rw [← hsol, rebitLinearMap_sigma3]
  ext1 X; rw [matrix_eq_pauli_sum X]
  change (Matrix.expSuperop t (rebitLindbladian ω M)) _ = rebitLinearMap A W c _
  simp only [map_add, map_smul, hs0, hs1, hs2, hs3]

/-- Complete positivity of `expSuperop t (rebitLindbladian ω M)` when `M.PosSemidef` and `t ≥ 0`. -/
theorem isCompletelyPositiveMap_expSuperop_rebitLindbladian (ω : ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsCompletelyPositiveMap (Matrix.expSuperop t (rebitLindbladian ω M)) :=
  Matrix.isCompletelyPositiveMap_expSuperop_of_lindblad (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, sigma3_transpose, smul_neg])
    hM rebitJumpOp ht

/-- Trace preservation of `expSuperop t (rebitLindbladian ω M)` for all `M` and `t`. -/
theorem isTracePreservingMap_expSuperop_rebitLindbladian (ω : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Matrix.IsTracePreservingMap (Matrix.expSuperop t (rebitLindbladian ω M)) :=
  Matrix.isTracePreservingMap_expSuperop_of_lindblad (ω • sigma3) M rebitJumpOp t

/-- Bloch-disk preservation of the rebit Lindbladian semigroup for `M.PosSemidef` and `t ≥ 0`. -/
theorem preservesBlochDisk_expSuperop_rebitLindbladian (ω : ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    PreservesBlochDisk fun s ↦
      blochVecOf (Matrix.expSuperop t (rebitLindbladian ω M) (rebitDensity s)) := by
  rw [preservesBlochDisk_iff]; intro s hs
  have hρ := (isDensityMatrix_rebitDensity_iff s).mpr hs
  have hpos := (isCompletelyPositiveMap_expSuperop_rebitLindbladian ω hM ht).isPositiveMap
    hρ.posSemidef
  have htr := (isTracePreservingMap_expSuperop_rebitLindbladian ω M t (rebitDensity s)).trans
    hρ.trace
  have hdens := Matrix.isDensityMatrix_iff.mpr ⟨hpos, htr⟩
  rwa [← rebitDensity_blochVecOf_of_isSymm_trace_one (show _ᵀ = _ by
    simpa [Matrix.IsHermitian] using hpos.isHermitian) htr,
    isDensityMatrix_rebitDensity_iff] at hdens

/-- Bloch-disk preservation of the affine matrix exponential generated by
`(rebitLindbladianGenMat ω M, rebitLindbladianDrift M)` when `M.PosSemidef` and `t ≥ 0`. -/
theorem preservesBlochDisk_exp_homogGenMat_rebitLindbladian (ω : ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    PreservesBlochDisk fun s ↦
      let X := NormedSpace.exp
        (t • homogGenMat (rebitLindbladianGenMat ω M) (rebitLindbladianDrift M)) *ᵥ ![1, s 0, s 1]
      blochVec (X 1) (X 2) := by
  have hSymm : M.IsSymm := show Mᵀ = M by simpa [Matrix.IsHermitian] using hM.isHermitian
  rw [preservesBlochDisk_iff]; intro s hs
  simpa [expSuperop_rebitLindbladian_rebitDensity ω hSymm t s] using
    (preservesBlochDisk_iff.mp (preservesBlochDisk_expSuperop_rebitLindbladian ω hM ht)) s hs

/-! ### Part 4: Proposition 5 (`MarkovRebit.tex:1085-1162`) and Counterexample -/

/-- Kossakowski matrix conditions characterizing `(a₁, a₂, b₁, b₂) = (-λ̇₁(0), -λ̇₂(0), ẇ₁(0),
ẇ₂(0))` with vanishing `M_{0,1}`. -/
def Prop5KossakowskiMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) (a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  M.PosSemidef ∧ M 0 1 = 0 ∧ a₁ = 2 * (M 1 1 + M 2 2) ∧ a₂ = 2 * (M 0 0 + M 2 2) ∧
    b₁ = -4 * M 1 2 ∧ b₂ = 4 * M 0 2

theorem prop5KossakowskiMatrix_def (M : Matrix (Fin 3) (Fin 3) ℝ) (a₁ a₂ b₁ b₂ : ℝ) :
    Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂ = (M.PosSemidef ∧ M 0 1 = 0 ∧
      a₁ = 2 * (M 1 1 + M 2 2) ∧ a₂ = 2 * (M 0 0 + M 2 2) ∧ b₁ = -4 * M 1 2 ∧ b₂ = 4 * M 0 2) := by
  rfl
@[simp] theorem prop5KossakowskiMatrix_iff {M : Matrix (Fin 3) (Fin 3) ℝ} {a₁ a₂ b₁ b₂ : ℝ} :
    Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂ ↔ M.PosSemidef ∧ M 0 1 = 0 ∧
      a₁ = 2 * (M 1 1 + M 2 2) ∧ a₂ = 2 * (M 0 0 + M 2 2) ∧ b₁ = -4 * M 1 2 ∧ b₂ = 4 * M 0 2 := by
  rfl

theorem Prop5KossakowskiMatrix.isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (h : Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂) : M.IsSymm :=
  show Mᵀ = M by simpa [Matrix.IsHermitian] using h.1.isHermitian

theorem Prop5KossakowskiMatrix.rebitLindbladianGenMat (ω : ℝ) {M : Matrix (Fin 3) (Fin 3) ℝ}
    {a₁ a₂ b₁ b₂ : ℝ} (h : Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂) :
    rebitLindbladianGenMat ω M = unitalGenMat (-(a₁ + a₂) / 2) (-(a₁ - a₂) / 2) (2 * ω) := by
  obtain ⟨_, h01, ha1, ha2, _, _⟩ := prop5KossakowskiMatrix_iff.mp h
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, ha1, ha2] <;> ring

theorem Prop5KossakowskiMatrix.rebitLindbladianDrift {M : Matrix (Fin 3) (Fin 3) ℝ}
    {a₁ a₂ b₁ b₂ : ℝ} (h : Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂) :
    rebitLindbladianDrift M = blochVec b₁ b₂ := by
  obtain ⟨_, _, _, _, hb1, hb2⟩ := prop5KossakowskiMatrix_iff.mp h
  apply ext_blochVec <;> simp [hb1, hb2]

private lemma nonneg_of_hasDerivAt_zero_of_nonneg {f : ℝ → ℝ} {d : ℝ} (hf0 : f 0 = 0)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hd : HasDerivAt f d 0) : 0 ≤ d := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * f t) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have h1 := hd.hasDerivWithinAt (s := Set.Ioi 0); rw [hasDerivWithinAt_iff_tendsto_slope] at h1
    refine (h1.mono_left (nhdsWithin_mono 0 fun x hx ↦ ⟨hx, ne_of_gt hx⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field, div_eq_inv_mul, hf0]
  exact ge_of_tendsto hlim (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦
    mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (hnn t (le_of_lt ht)))

private def prop5Matrix (a₁ a₂ b₁ b₂ x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(a₂ - x) / 2, 0, b₂ / 4], ![0, (a₁ - x) / 2, -b₁ / 4], ![b₂ / 4, -b₁ / 4, x / 2]]

private lemma prop5KossakowskiMatrix_prop5Matrix {a₁ a₂ b₁ b₂ x : ℝ}
    (hpsd : (prop5Matrix a₁ a₂ b₁ b₂ x).PosSemidef) :
    Prop5KossakowskiMatrix (prop5Matrix a₁ a₂ b₁ b₂ x) a₁ a₂ b₁ b₂ :=
  ⟨hpsd, rfl, by simp [prop5Matrix]; ring, by simp [prop5Matrix]; ring,
    by simp [prop5Matrix]; ring, by simp [prop5Matrix]; ring⟩

private lemma posSemidef_prop5Matrix {a₁ a₂ b₁ b₂ x : ℝ}
    (hx1 : x ≤ a₁) (hx2 : x ≤ a₂) (h01 : x = a₁ → b₁ = 0) (h02 : x = a₂ → b₂ = 0)
    (hineq : b₁ ^ 2 / (4 * (a₁ - x)) + b₂ ^ 2 / (4 * (a₂ - x)) ≤ x) :
    (prop5Matrix a₁ a₂ b₁ b₂ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
             ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v ↦ ?_⟩
  have hp (a b w : ℝ) (hxa : x ≤ a) (hz : x = a → b = 0) :
      0 ≤ ((a - x) / 2) * w ^ 2 + (b / 2) * w * v 2 + (b ^ 2 / (4 * (a - x)) / 2) * v 2 ^ 2 := by
    rcases eq_or_lt_of_le hxa with rfl | hlt
    · simp [hz rfl]
    · rw [show ((a - x) / 2) * w ^ 2 + (b / 2) * w * v 2 + (b ^ 2 / (4 * (a - x)) / 2) * v 2 ^ 2 =
          ((a - x) / 2) * (w + b / (2 * (a - x)) * v 2) ^ 2 by
        field_simp [(sub_pos.mpr hlt).ne']; ring]
      exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [show star v ⬝ᵥ (prop5Matrix a₁ a₂ b₁ b₂ x) *ᵥ v =
      (((a₁ - x) / 2) * v 1 ^ 2 + ((-b₁) / 2) * v 1 * v 2 +
        ((-b₁) ^ 2 / (4 * (a₁ - x)) / 2) * v 2 ^ 2) +
      (((a₂ - x) / 2) * v 0 ^ 2 + (b₂ / 2) * v 0 * v 2 +
        (b₂ ^ 2 / (4 * (a₂ - x)) / 2) * v 2 ^ 2) +
      ((x - b₁ ^ 2 / (4 * (a₁ - x)) - b₂ ^ 2 / (4 * (a₂ - x))) / 2) * v 2 ^ 2 by
    simp [prop5Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]
  linarith [hp a₁ (-b₁) (v 1) hx1 (fun h ↦ by simp [h01 h]), hp a₂ b₂ (v 0) hx2 h02,
    show 0 ≤ ((x - b₁ ^ 2 / (4 * (a₁ - x)) - b₂ ^ 2 / (4 * (a₂ - x))) / 2) * v 2 ^ 2 from
      mul_nonneg (by linarith) (sq_nonneg _)]

private lemma prop5_swap_matrix {a₁ a₂ b₁ b₂ : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : Prop5KossakowskiMatrix M a₂ a₁ b₂ b₁) :
    ∃ M' : Matrix (Fin 3) (Fin 3) ℝ, Prop5KossakowskiMatrix M' a₁ a₂ b₁ b₂ := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, -1, 0], ![-1, 0, 0], ![0, 0, 1]]
  have h10 : M 1 0 = 0 := by simpa [hM.2.1] using congr_fun₂ hM.isSymm 0 1
  obtain ⟨hpsd, _, ha2, ha1, hb2, hb1⟩ := hM
  refine ⟨S * M * Sᴴ, hpsd.mul_mul_conjTranspose_same S, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [S, Matrix.mul_apply, conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; simp [h10, ha1, ha2, hb1, hb2]

private lemma exists_prop5Matrix_of_b1_zero {a₁ a₂ b₂ : ℝ} (hb2 : b₂ ≠ 0)
    (hineq : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → b₂ * v ≤ a₁ * u ^ 2 + a₂ * v ^ 2) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Prop5KossakowskiMatrix M a₁ a₂ 0 b₂ := by
  have hb2_le : |b₂| ≤ a₂ := abs_le.mpr
    ⟨by linarith [hineq 0 (-1) (by norm_num)], by linarith [hineq 0 1 (by norm_num)]⟩
  have ha2_pos : 0 < a₂ := lt_of_lt_of_le (abs_pos.mpr hb2) hb2_le
  have hbsq : b₂ ^ 2 ≤ a₂ ^ 2 := by nlinarith [sq_abs b₂, abs_nonneg b₂]
  by_cases hcmp : 2 * a₁ ≤ a₂
  · have hsub : 0 < a₂ - a₁ := by linarith
    let v := b₂ / (2 * (a₂ - a₁))
    have hv_sq : v ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith [show a₂ ≤ 2 * (a₂ - a₁) by linarith]
    have hp := hineq √(1 - v ^ 2) v (by rw [Real.sq_sqrt (by linarith)]; ring)
    rw [Real.sq_sqrt (by linarith)] at hp
    have hbv : b₂ * v = 2 * (b₂ ^ 2 / (4 * (a₂ - a₁))) := by dsimp [v]; field_simp [hsub.ne']; ring
    have hav : a₁ * (1 - v ^ 2) + a₂ * v ^ 2 = a₁ + b₂ ^ 2 / (4 * (a₂ - a₁)) := by
      dsimp [v]; field_simp [hsub.ne']; ring
    exact ⟨_, prop5KossakowskiMatrix_prop5Matrix (posSemidef_prop5Matrix le_rfl (by linarith)
      (fun _ ↦ rfl) (fun h ↦ absurd h (by linarith)) (by simpa using (by linarith :
        b₂ ^ 2 / (4 * (a₂ - a₁)) ≤ a₁)))⟩
  · refine ⟨_, prop5KossakowskiMatrix_prop5Matrix (posSemidef_prop5Matrix (x := a₂ / 2)
      (by linarith) (by linarith) (fun _ ↦ rfl) (fun h ↦ absurd h (by linarith)) ?_)⟩
    rw [zero_pow (by norm_num), zero_div, zero_add, div_le_iff₀ (by linarith)]; nlinarith

private lemma exists_prop5Matrix_of_unit_ineq {a₁ a₂ b₁ b₂ : ℝ}
    (hineq : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → b₁ * u + b₂ * v ≤ a₁ * u ^ 2 + a₂ * v ^ 2) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂ := by
  have hb1_le : |b₁| ≤ a₁ := abs_le.mpr
    ⟨by linarith [hineq (-1) 0 (by norm_num)], by linarith [hineq 1 0 (by norm_num)]⟩
  have hb2_le : |b₂| ≤ a₂ := abs_le.mpr
    ⟨by linarith [hineq 0 (-1) (by norm_num)], by linarith [hineq 0 1 (by norm_num)]⟩
  by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0
  · exact ⟨_, prop5KossakowskiMatrix_prop5Matrix (posSemidef_prop5Matrix
      (le_trans (abs_nonneg b₁) hb1_le) (le_trans (abs_nonneg b₂) hb2_le)
      (fun _ ↦ hb1) (fun _ ↦ hb2) (by simp [hb1, hb2]))⟩
  · subst hb1; exact exists_prop5Matrix_of_b1_zero hb2 fun u v huv ↦ by simpa using hineq u v huv
  · subst hb2; obtain ⟨M, hM⟩ := exists_prop5Matrix_of_b1_zero hb1 (a₁ := a₂) (a₂ := a₁)
      (b₂ := b₁) fun u v huv ↦ by linarith [hineq v u (by linarith)]
    exact prop5_swap_matrix hM
  · have ha1_pos : 0 < a₁ := lt_of_lt_of_le (abs_pos.mpr hb1) hb1_le
    have ha2_pos : 0 < a₂ := lt_of_lt_of_le (abs_pos.mpr hb2) hb2_le
    let F (t : ℝ) := b₁ ^ 2 / (4 * (a₁ - t) ^ 2) + b₂ ^ 2 / (4 * (a₂ - t) ^ 2)
    have hF0 : F 0 ≤ 1 / 4 := by
      let p := b₁ / (2 * a₁); let q := b₂ / (2 * a₂)
      let r := √(p ^ 2 + q ^ 2); let S := a₁ * p ^ 2 + a₂ * q ^ 2
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
      have h0 := hineq (p / r) (q / r) (by
        rw [show (p / r) ^ 2 + (q / r) ^ 2 = (p ^ 2 + q ^ 2) / r ^ 2 by ring, hr_sq,
          div_self (by positivity)])
      rw [show b₁ * (p / r) + b₂ * (q / r) = 2 * S / r by
          dsimp [S, p, q]; field_simp [ha1_pos.ne', ha2_pos.ne'],
        show a₁ * (p / r) ^ 2 + a₂ * (q / r) ^ 2 = S / r ^ 2 by dsimp [S]; ring] at h0
      have hr_le : 2 * r ≤ 1 := le_of_mul_le_mul_right
        (by linarith [(div_le_div_iff₀ hr_pos (pow_pos hr_pos 2)).mp h0] :
          (2 * r) * (S * r) ≤ 1 * (S * r)) (mul_pos (by positivity : 0 < S) hr_pos)
      rw [show F 0 = r ^ 2 by
        rw [hr_sq]; dsimp [F, p, q]; simp only [sub_zero]; field_simp; norm_num]
      nlinarith
    let m := min a₁ a₂; let ε := min (m / 2) (min (|b₁| / 4) (|b₂| / 4)); let t₁ := m - ε
    have hε_pos : 0 < ε := lt_min (div_pos (lt_min ha1_pos ha2_pos) two_pos)
      (lt_min (div_pos (abs_pos.mpr hb1) (by norm_num)) (div_pos (abs_pos.mpr hb2) (by norm_num)))
    have ht1_pos : 0 < t₁ := by linarith [min_le_left (m / 2) (min (|b₁| / 4) (|b₂| / 4))]
    have ht1_lt : t₁ < m := by linarith
    have hFt1 : 1 ≤ F t₁ := by
      have ht (a b : ℝ) (ha : m = a) (hle : ε ≤ |b| / 4) : 4 ≤ b ^ 2 / (4 * (a - t₁) ^ 2) := by
        rw [show a - t₁ = ε from by dsimp [t₁]; linarith, le_div_iff₀ (by positivity)]
        nlinarith [sq_abs b]
      rcases min_choice a₁ a₂ with hm1 | hm1 <;> dsimp [F]
      · linarith [ht a₁ b₁ hm1 (le_trans (min_le_right _ _) (min_le_left _ _)),
          show 0 ≤ b₂ ^ 2 / (4 * (a₂ - t₁) ^ 2) by positivity]
      · linarith [ht a₂ b₂ hm1 (le_trans (min_le_right _ _) (min_le_right _ _)),
          show 0 ≤ b₁ ^ 2 / (4 * (a₁ - t₁) ^ 2) by positivity]
    have hct (a b : ℝ) (ha : m ≤ a) :
        ContinuousOn (fun t ↦ b ^ 2 / (4 * (a - t) ^ 2)) (Set.Icc 0 t₁) :=
      continuousOn_const.div
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)) fun t ht ↦
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt
            (lt_of_le_of_lt ht.2 (lt_of_lt_of_le ht1_lt ha)))))
    obtain ⟨x, hx_mem, hFx⟩ := intermediate_value_Icc ht1_pos.le
      ((hct a₁ b₁ (min_le_left _ _)).add (hct a₂ b₂ (min_le_right _ _)))
      (show (1 : ℝ) ∈ Set.Icc (F 0) (F t₁) from ⟨by linarith, hFt1⟩)
    have hx_lt1 : x < a₁ := lt_of_le_of_lt hx_mem.2 (lt_of_lt_of_le ht1_lt (min_le_left _ _))
    have hx_lt2 : x < a₂ := lt_of_le_of_lt hx_mem.2 (lt_of_lt_of_le ht1_lt (min_le_right _ _))
    have hdx1 := (sub_pos.mpr hx_lt1).ne'; have hdx2 := (sub_pos.mpr hx_lt2).ne'
    let u := b₁ / (2 * (a₁ - x)); let v := b₂ / (2 * (a₂ - x))
    have huv : u ^ 2 + v ^ 2 = 1 := by rw [← hFx]; dsimp [F, u, v]; field_simp; ring
    have hid : b₁ ^ 2 / (4 * (a₁ - x)) + b₂ ^ 2 / (4 * (a₂ - x)) - x * (u ^ 2 + v ^ 2) =
        b₁ * u + b₂ * v - (a₁ * u ^ 2 + a₂ * v ^ 2) := by dsimp [u, v]; field_simp; ring
    rw [huv, mul_one] at hid
    exact ⟨_, prop5KossakowskiMatrix_prop5Matrix (posSemidef_prop5Matrix hx_lt1.le hx_lt2.le
      (fun h ↦ absurd h hx_lt1.ne) (fun h ↦ absurd h hx_lt2.ne) (by linarith [hineq u v huv]))⟩

/-- **Proposition 5 (`sec:GKSL`)**: the affine semigroup generated by
`unitalGenMat (-(a₁ + a₂)/2) (-(a₁ - a₂)/2) (2ω)` and drift `(b₁, b₂)` preserves the Bloch disk
for all `t ≥ 0` iff there exists a PSD Kossakowski matrix `M` matching `(a₁, a₂, b₁, b₂)` with
`M 0 1 = 0`. -/
theorem proposition_5_preservesBlochDisk_iff (ω a₁ a₂ b₁ b₂ : ℝ) :
    (∀ t : ℝ, 0 ≤ t →
      PreservesBlochDisk fun v ↦
        let y := NormedSpace.exp
          (t • homogGenMat (unitalGenMat (-(a₁ + a₂) / 2) (-(a₁ - a₂) / 2) (2 * ω))
            (blochVec b₁ b₂)) *ᵥ ![1, v 0, v 1]
        blochVec (y 1) (y 2)) ↔
      ∃ M : Matrix (Fin 3) (Fin 3) ℝ, Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂ := by
  constructor
  · intro hpres
    let H := homogGenMat (unitalGenMat (-(a₁ + a₂) / 2) (-(a₁ - a₂) / 2) (2 * ω)) (blochVec b₁ b₂)
    refine exists_prop5Matrix_of_unit_ineq fun u v huv ↦ ?_
    let f (t : ℝ) := 1 - ((NormedSpace.exp (t • H) *ᵥ ![1, u, v]) 1 ^ 2 +
      (NormedSpace.exp (t • H) *ᵥ ![1, u, v]) 2 ^ 2)
    have hf_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := sub_nonneg.mpr (by
      simpa only [f, H, blochVec_zero, blochVec_one] using mem_blochDisk_iff_coords.mp
        ((preservesBlochDisk_iff.mp (hpres t ht)) _ (blochVec_mem_blochDisk_iff.mpr huv.le)))
    have hd1 := (hasDerivAt_exp_mulVec H ![1, u, v] 1 0).pow 2
    have hd2 := (hasDerivAt_exp_mulVec H ![1, u, v] 2 0).pow 2
    simp only [Nat.cast_ofNat, NormedSpace.exp_zero, zero_smul, Matrix.one_mulVec,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at hd1 hd2
    have hd_sq : HasDerivAt f (2 * (a₁ * u ^ 2 + a₂ * v ^ 2 - b₁ * u - b₂ * v)) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hd1.add hd2) using 1
      simp [H, homogGenMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    linarith [nonneg_of_hasDerivAt_zero_of_nonneg (by simp [f, huv]) hf_nn hd_sq]
  · rintro ⟨M, hM⟩ t ht
    rw [← hM.rebitLindbladianGenMat ω, ← hM.rebitLindbladianDrift]
    exact preservesBlochDisk_exp_homogGenMat_rebitLindbladian ω hM.1 ht

/-- Any `Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂` yields a CPTP semigroup `expSuperop t
(rebitLindbladian ω M)` and implies `SatisfiesChannelConstraints` on its singular-value/drift
factorization for all `t ≥ 0`. -/
theorem proposition_5_kossakowski_implies_cptp_and_channelConstraints (ω a₁ a₂ b₁ b₂ : ℝ)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂) :
    (∀ t : ℝ, 0 ≤ t →
      Matrix.IsCompletelyPositiveMap (Matrix.expSuperop t (rebitLindbladian ω M)) ∧
      Matrix.IsTracePreservingMap (Matrix.expSuperop t (rebitLindbladian ω M)) ∧
      PreservesBlochDisk fun v ↦
        blochVecOf (Matrix.expSuperop t (rebitLindbladian ω M) (rebitDensity v))) ∧
    ∃ θ Λ₁ Λ₂ : ℝ → ℝ,
      (∀ t : ℝ, 0 < Λ₁ t ∧ 0 < Λ₂ t) ∧
      (∀ t : ℝ,
        NormedSpace.exp (t • unitalGenMat (-(a₁ + a₂) / 2) (-(a₁ - a₂) / 2) (2 * ω)) =
          rotMat (θ t) * scaleMat (Λ₁ t) (Λ₂ t) * rotMat (θ t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        let E := NormedSpace.exp
          (t • homogGenMat (unitalGenMat (-(a₁ + a₂) / 2) (-(a₁ - a₂) / 2) (2 * ω))
            (blochVec b₁ b₂))
        SatisfiesChannelConstraints (Λ₁ t) (Λ₂ t)
          ((rotMat (-(θ t))).toEuclideanLin (blochVec (E 1 0) (E 2 0)))) := by
  refine ⟨fun t ht ↦ ⟨isCompletelyPositiveMap_expSuperop_rebitLindbladian ω hM.1 ht,
    isTracePreservingMap_expSuperop_rebitLindbladian ω M t,
    preservesBlochDisk_expSuperop_rebitLindbladian ω hM.1 ht⟩, ?_⟩
  obtain ⟨θ, Λ₁, Λ₂, hpos, hexp, _⟩ :=
    corollary_unital_RDR (-(a₁ + a₂) / 2) (-(a₁ - a₂) / 2) (2 * ω)
  refine ⟨θ, Λ₁, Λ₂, hpos, hexp, fun t ht ↦ ?_⟩
  have hcp := isCompletelyPositiveMap_expSuperop_rebitLindbladian ω hM.1 ht
  rw [expSuperop_rebitLindbladian_eq_rebitLinearMap ω hM.isSymm t,
    hM.rebitLindbladianGenMat ω, hM.rebitLindbladianDrift, hexp t] at hcp
  rw [show blochVec _ _ = (rotMat (θ t)).toEuclideanLin ((rotMat (-(θ t))).toEuclideanLin
    (blochVec _ _)) by rw [toEuclideanLin_rotMat_neg]] at hcp
  exact satisfiesChannelConstraints_of_isCompletelyPositiveMap_rebitLinearMap_of_nonneg
    (hpos t).1.le (hpos t).2.le hcp

/-- Every `MarkovianRebitChannel` has a conjugated semigroup represented by a PSD Kossakowski
matrix satisfying `Prop5KossakowskiMatrix`. -/
theorem exists_kossakowski_of_markovianRebitChannel (C : MarkovianRebitChannel) :
    ∃ (l₀ l₁ l₃ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℝ),
      HasDerivWithinAt C.conjChannel.linMat (unitalGenMat l₀ l₁ l₃) (Set.Ici 0) 0 ∧
      HasDerivWithinAt C.conjChannel.shiftVec u (Set.Ici 0) 0 ∧
      Prop5KossakowskiMatrix M (-(l₀ + l₁)) (-(l₀ - l₁)) (u 0) (u 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : EuclideanSpace ℝ (Fin 2),
        rebitDensity (C.conjChannel.action t s) =
          Matrix.expSuperop t (rebitLindbladian (l₃ / 2) M) (rebitDensity s)) := by
  obtain ⟨l₀, l₁, l₃, u, hlin_d, hshift_d, _, _, _, _, _, hhomog⟩ := C.exists_unitalGenMat
  have hl0 : -(-(l₀ + l₁) + -(l₀ - l₁)) / 2 = l₀ := by ring
  have hl1 : -(-(l₀ + l₁) - -(l₀ - l₁)) / 2 = l₁ := by ring
  have hl3 : 2 * (l₃ / 2) = l₃ := by ring
  have hact (t : ℝ) (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 2)) :
      let y0 := NormedSpace.exp (t • homogGenMat (unitalGenMat l₀ l₁ l₃) u) *ᵥ ![1, v 0, v 1]
      blochVec (y0 1) (y0 2) = C.conjChannel.action t v := by
    dsimp only; rw [← hhomog t ht, C.conjChannel.homogMat_def,
      C.conjChannel.action_eq_linMat_add_shiftVec]
    apply ext_blochVec <;>
      simp [homogAffineMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  obtain ⟨M, hM⟩ := (proposition_5_preservesBlochDisk_iff (l₃ / 2) (-(l₀ + l₁)) (-(l₀ - l₁))
    (u 0) (u 1)).mp fun t ht ↦ by
    rw [hl0, hl1, hl3, blochVec_eta, preservesBlochDisk_iff]; intro v hv
    dsimp only; rw [hact t ht v, C.conjChannel.action_apply]
    exact (preservesBlochDisk_iff.mp (C.conjChannel.preserves_blochDisk t ht)) v hv
  refine ⟨l₀, l₁, l₃, u, M, hlin_d, hshift_d, hM, fun t ht s ↦ ?_⟩
  rw [expSuperop_rebitLindbladian_rebitDensity (l₃ / 2) hM.isSymm t s,
    hM.rebitLindbladianGenMat (l₃ / 2), hM.rebitLindbladianDrift, hl0, hl1, hl3, blochVec_eta]
  exact congrArg rebitDensity (hact t ht s).symm

/-! ### Counterexample for Bare `eq:channelconstraints` Without Bloch-Disk Preservation -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ x → 0 ≤ f' x) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ f u := by
  linarith [monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x).deriv ▸ hnn x (le_of_lt (by simpa [interior_Ici] using hx)))
    Set.self_mem_Ici hu hu]

private lemma exp_neg_le_one_sub_add_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y))
      (x - 1 + Real.exp (-x)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub (by simpa using (hasDerivAt_neg x).exp) using 1 <;>
      first | (ext y; simp) | (simp; ring)
  linarith [nonneg_of_hasDerivAt_nonneg (by simp) h
    (fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]) hu]

private lemma quadratic_le_exp {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp y - (1 + y + y ^ 2 / 2))
      (Real.exp x - (1 + x)) x := by
    convert (Real.hasDerivAt_exp x).sub (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)) using 1 <;> first | (ext y; simp) | simp
  linarith [nonneg_of_hasDerivAt_nonneg (by simp) h
    (fun x _ ↦ by linarith [Real.add_one_le_exp x]) hu]

private lemma counterexample_ineq {t : ℝ} (ht : 0 ≤ t) :
    64 * Real.exp (-t / 5) ≤ 39 + 178 * Real.exp (-t) + 39 * Real.exp (-2 * t) := by
  have h5_bd {r : ℝ} (hr : 0 ≤ r) (hrt : 5 * r ≤ t) :
      Real.exp (-t / 5) ≤ (1 + r + r ^ 2 / 2)⁻¹ := by
    rw [show -t / 5 = -(t / 5) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity)
      ((quadratic_le_exp hr).trans (Real.exp_le_exp.mpr (by linarith)))
  have he1 : (4 / 11 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, show (4 / 11 : ℝ) = (11 / 4)⁻¹ by norm_num]
    exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have he2 : (16 / 121 : ℝ) ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by ring, Real.exp_add]; nlinarith
  have he3 : (64 / 1331 : ℝ) ≤ Real.exp (-3) := by
    rw [show (-3 : ℝ) = -2 + -1 by ring, Real.exp_add]; nlinarith
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [(Real.exp_pos (-2 * t)).le, Real.exp_le_one_iff.mpr (by linarith : -t / 5 ≤ 0),
      Real.exp_le_exp.mpr (by linarith : -1 ≤ -t)]
  · rcases le_or_gt t 2 with ht2 | ht2
    · have h5 := h5_bd (r := 1 / 5) (by norm_num) (by linarith); norm_num at h5
      linarith [(Real.exp_pos (-2 * t)).le, Real.exp_le_exp.mpr (by linarith : -2 ≤ -t)]
    · rcases le_or_gt t 3 with ht3 | ht3
      · have h5 := h5_bd (r := 2 / 5) (by norm_num) (by linarith); norm_num at h5
        linarith [(Real.exp_pos (-2 * t)).le, Real.exp_le_exp.mpr (by linarith : -3 ≤ -t)]
      · have h5 := h5_bd (r := 3 / 5) (by norm_num) (by linarith); norm_num at h5
        linarith [(Real.exp_pos (-t)).le, (Real.exp_pos (-2 * t)).le]

/-- Explicit counterexample showing that the literal `eq:channelconstraints` inequalities
(`SatisfiesChannelConstraints`) hold for all `t ≥ 0` even when no PSD Kossakowski matrix exists
and `PreservesBlochDisk` fails: `a₁ = 1, a₂ = 1/10, b₁ = 5/8, b₂ = 0`. -/
theorem exists_satisfiesChannelConstraints_not_kossakowski :
    ∃ a₁ a₂ b₁ b₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
      (∀ t : ℝ, 0 ≤ t → SatisfiesChannelConstraints (Real.exp (-a₁ * t)) (Real.exp (-a₂ * t))
        (blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * t)))
          ((b₂ / a₂) * (1 - Real.exp (-a₂ * t))))) ∧
      ¬(∃ M : Matrix (Fin 3) (Fin 3) ℝ, Prop5KossakowskiMatrix M a₁ a₂ b₁ b₂) ∧
      ¬PreservesBlochDisk
        (affineAction (Real.exp (-a₁ * (1 / 100 : ℝ))) (Real.exp (-a₂ * (1 / 100 : ℝ)))
          (blochVec ((b₁ / a₁) * (1 - Real.exp (-a₁ * (1 / 100 : ℝ))))
            ((b₂ / a₂) * (1 - Real.exp (-a₂ * (1 / 100 : ℝ)))))) := by
  refine ⟨1, 1 / 10, 5 / 8, 0, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [mul_zero, Real.exp_zero, sub_self, blochVec_zero_zero,
        satisfiesChannelConstraints_iff, abs_one, le_refl, zero_mem_blochDisk, implies_true,
        and_self, and_true, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_symmChoiMatrix 1 1 0, fun x ↦ ?_⟩
      rw [show star x ⬝ᵥ (symmChoiMatrix 1 1 0) *ᵥ x = 3 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring]; positivity
    · set l1 := Real.exp (-1 * t); set l2 := Real.exp (-(1 / 10 : ℝ) * t)
      have hl1_pos := Real.exp_pos (-1 * t); have hl2_pos := Real.exp_pos (-(1 / 10 : ℝ) * t)
      have hl1_lt : l1 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hl2_lt : l2 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have ha : 0 < 1 + l1 + l2 := (by linarith); have hb : 0 < 1 + l1 - l2 := (by linarith)
      rw [satisfiesChannelConstraints_iff_div ha hb (by linarith)]
      refine ⟨abs_le.mpr ⟨by linarith, hl1_lt.le⟩, abs_le.mpr ⟨by linarith, hl2_lt.le⟩,
        blochVec_mem_blochDisk_iff.mpr (by nlinarith), fun hmax ↦ ?_, ?_⟩
      · exfalso; rcases max_choice l1 l2 with h | h <;> linarith
      · rw [blochVec_zero, blochVec_one, show (0 / (1 / 10 : ℝ) * (1 - l2)) ^ 2 /
            ((1 + l1 + l2) * (1 - l1 + l2)) = 0 by simp, add_zero, div_le_one (mul_pos ha hb)]
        have h2 : l1 ^ 2 = Real.exp (-2 * t) := by
          dsimp [l1]; rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : l2 ^ 2 = Real.exp (-t / 5) := by
          dsimp [l2]; rw [← Real.exp_nat_mul]; congr 1; ring
        nlinarith [counterexample_ineq ht, show l1 = Real.exp (-t) by simp [l1]]
  · rintro ⟨M, hM⟩
    obtain ⟨hpsd, _, ha1, ha2, hb1, _⟩ := prop5KossakowskiMatrix_iff.mp hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have h00 : 0 ≤ M 0 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hpsd.2 ![1, 0, 0]
    have h21 : M 2 1 = M 1 2 := congr_fun₂ hM.isSymm 1 2
    have hq := hpsd.2 ![0, -M 1 2, M 1 1]
    rw [show star ![0, -M 1 2, M 1 1] ⬝ᵥ M *ᵥ ![0, -M 1 2, M 1 1] = M 1 1 * (M 1 1 * M 2 2 -
        M 1 2 ^ 2) by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h21]; ring] at hq
    have hm22 : M 2 2 ≤ 1 / 20 := (by linarith); have hm11 : 9 / 20 ≤ M 1 1 := (by linarith)
    have hprod : M 1 1 * M 2 2 ≤ 9 / 400 := by
      nlinarith [show M 1 1 * M 2 2 = 9 / 400 - (1 / 20 - M 2 2) * (9 / 20 - M 2 2) by
        rw [show M 1 1 = 1 / 2 - M 2 2 by linarith]; ring]
    nlinarith [show M 1 2 ^ 2 = 25 / 1024 by nlinarith]
  · intro hpres
    let v := blochVec (1 / 3 : ℝ) (√8 / 3)
    have hs : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have himg := mem_blochDisk_iff_coords.mp ((preservesBlochDisk_iff.mp hpres) v
      (blochVec_mem_blochDisk_iff.mpr (by rw [div_pow, div_pow, hs]; norm_num)))
    simp only [v, affineAction_zero, affineAction_one, blochVec_zero, blochVec_one] at himg
    have he1 : Real.exp (-1 * (1 / 100 : ℝ)) ≤ 19801 / 20000 := by
      rw [neg_mul, one_mul]; linarith [exp_neg_le_one_sub_add_sq (u := 1 / 100) (by norm_num)]
    have he2 : 999 / 1000 ≤ Real.exp (-(1 / 10 : ℝ) * (1 / 100 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ) * (1 / 100 : ℝ))]
    have h0 : 161393 / 480000 ≤ Real.exp (-1 * (1 / 100 : ℝ)) * (1 / 3) +
        (5 / 8 / 1) * (1 - Real.exp (-1 * (1 / 100 : ℝ))) := by linarith
    have hsq : ((999 / 1000 : ℝ) * (√8 / 3)) ^ 2 ≤
        (Real.exp (-(1 / 10 : ℝ) * (1 / 100 : ℝ)) * (√8 / 3)) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right he2 (by positivity : (0 : ℝ) ≤ √8 / 3)]
    rw [mul_pow, show (√8 / 3 : ℝ) ^ 2 = 8 / 9 by rw [div_pow, hs]; norm_num] at hsq; nlinarith

end Papers.arxiv_2606_08117
end

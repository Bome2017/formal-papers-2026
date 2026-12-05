module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Bansal, Jiahui Liu, "Online learning
   of quantum states under structure", arXiv:2608.05740, https://arxiv.org/abs/2608.05740.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Mathlib.Analysis.Matrix.Normed
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Frobenius Geometry for Quantum State Learning

Defines the quantum state set `D(X)` (`densityMatrixSet`), measurement effects (`IsEffect`),
sub-normalized `K`-outcome measurements (`IsSubPOVM`), the Frobenius real inner product space
wrapper `FrobMatrix`, the Frobenius-norm projection onto quantum states (`stateProj`), and real
subderivatives (`IsSubderiv`) for Bansal and Liu, *Online learning of quantum states under
structure* (`arXiv:2608.05740`).

## Main definitions

* `Papers.arxiv_2608_05740.FrobMatrix`: wrapper equipping `Matrix ι ι ℂ` with the real
  Hilbert–Schmidt (Frobenius) inner product `⟪A, B⟫ = Re (tr (Aᴴ B))` and Frobenius norm.
* `Papers.arxiv_2608_05740.densityMatrixSet`: the set `D(X)` of density matrices on `ℂ^ι`,
  built on `Cslib.Quantum.IsDensityMatrix`.
* `Papers.arxiv_2608_05740.IsEffect`: a measurement effect `0 ≼ E ≼ 1`.
* `Papers.arxiv_2608_05740.IsSubPOVM`: a `K`-outcome measurement `(E_1, …, E_K)` with
  `E_i ≽ 0` and `∑_i E_i ≼ 1`.
* `Papers.arxiv_2608_05740.maximallyMixed`: the maximally mixed state `1 / |ι|`.
* `Papers.arxiv_2608_05740.stateProj`: the Frobenius-norm metric projection onto `D(X)`,
  defined via `Cslib.metricProjection`.
* `Papers.arxiv_2608_05740.IsSubderiv`: a real subderivative `g` of `ℓ : ℝ → ℝ` at `x`.

## Main results

* `Papers.arxiv_2608_05740.convex_densityMatrixSet`,
  `Papers.arxiv_2608_05740.isCompact_densityMatrixSet`,
  `Papers.arxiv_2608_05740.isComplete_densityMatrixSet`: convexity, compactness, and completeness
  of `D(X)`.
* `Papers.arxiv_2608_05740.frobenius_norm_sub_le_sqrt_two`: exact Frobenius diameter bound `√2`
  (and `≤ 2`) for `D(X)`.
* `Papers.arxiv_2608_05740.stateProj_eq_iff`,
  `Papers.arxiv_2608_05740.stateProj_eq_iff_forall_norm_le`,
  `Papers.arxiv_2608_05740.norm_stateProj_sub_le`: variational, nearest-point, and
  non-expansiveness characterizations of `stateProj`.
* `Papers.arxiv_2608_05740.re_trace_effect_mul_mem_Icc`: outcome probabilities lie in `[0, 1]`.
-/

public section

namespace Papers.arxiv_2608_05740

open Matrix Finset Cslib Cslib.Quantum
open scoped Matrix.Norms.Frobenius ComplexOrder RealInnerProductSpace

section FrobeniusWrapper

variable {ι : Type*}

/-- Wrapper equipping square complex matrices `Matrix ι ι ℂ` with the real Hilbert–Schmidt
(Frobenius) inner product `⟪A, B⟫ = Re (tr (Aᴴ B))` and Frobenius norm without introducing
orphan instances or typeclass diamonds on `Matrix ι ι ℂ`. -/
@[ext]
public structure FrobMatrix (ι : Type*) where
  /-- The underlying complex matrix. -/
  val : Matrix ι ι ℂ

namespace FrobMatrix

instance : AddCommGroup (FrobMatrix ι) where
  zero := ⟨0⟩
  add A B := ⟨A.val + B.val⟩
  neg A := ⟨-A.val⟩
  sub A B := ⟨A.val - B.val⟩
  nsmul n A := ⟨n • A.val⟩
  zsmul n A := ⟨n • A.val⟩
  add_assoc A B C := FrobMatrix.ext (add_assoc A.val B.val C.val)
  zero_add A := FrobMatrix.ext (zero_add A.val)
  add_zero A := FrobMatrix.ext (add_zero A.val)
  nsmul_zero A := FrobMatrix.ext (zero_nsmul A.val)
  nsmul_succ n A := FrobMatrix.ext (succ_nsmul A.val n)
  zsmul_zero' A := FrobMatrix.ext (zero_zsmul A.val)
  zsmul_succ' n A := FrobMatrix.ext (by
    change ((Nat.succ n : ℤ) • A.val) = (n : ℤ) • A.val + A.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n A := FrobMatrix.ext (by
    change (Int.negSucc n • A.val) = -((Nat.succ n : ℤ) • A.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel A := FrobMatrix.ext (neg_add_cancel A.val)
  add_comm A B := FrobMatrix.ext (add_comm A.val B.val)
  sub_eq_add_neg A B := FrobMatrix.ext (sub_eq_add_neg A.val B.val)

noncomputable instance : Module ℝ (FrobMatrix ι) where
  smul r A := ⟨r • A.val⟩
  one_smul A := FrobMatrix.ext (one_smul ℝ A.val)
  mul_smul r s A := FrobMatrix.ext (mul_smul r s A.val)
  smul_zero r := FrobMatrix.ext (smul_zero r)
  smul_add r A B := FrobMatrix.ext (smul_add r A.val B.val)
  add_smul r s A := FrobMatrix.ext (add_smul r s A.val)
  zero_smul A := FrobMatrix.ext (zero_smul ℝ A.val)

@[simp] theorem zero_val : (0 : FrobMatrix ι).val = 0 := rfl
@[simp] theorem add_val (A B : FrobMatrix ι) : (A + B).val = A.val + B.val := rfl
@[simp] theorem neg_val (A : FrobMatrix ι) : (-A).val = -A.val := rfl
@[simp] theorem sub_val (A B : FrobMatrix ι) : (A - B).val = A.val - B.val := rfl
@[simp] theorem smul_val (r : ℝ) (A : FrobMatrix ι) : (r • A).val = r • A.val := rfl

variable [Fintype ι]

/-- The `Matrix ι ι ℂ` Frobenius norm satisfies `‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem norm_sq_eq_sum_sq (A : Matrix ι ι ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- The real Hilbert–Schmidt trace pairing equals the sum of real entrywise inner products. -/
theorem re_trace_conjTranspose_mul_eq_sum (A B : Matrix ι ι ℂ) :
    (Aᴴ * B).trace.re = ∑ i, ∑ j, ⟪A i j, B i j⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.inner, Complex.star_def, Complex.mul_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

noncomputable instance : NormedAddCommGroup (FrobMatrix ι) where
  norm A := ‖A.val‖
  dist A B := dist A.val B.val
  edist A B := edist A.val B.val
  dist_self A := dist_self A.val
  dist_comm A B := dist_comm A.val B.val
  dist_triangle A B C := dist_triangle A.val B.val C.val
  edist_dist A B := edist_dist A.val B.val
  dist_eq A B := by
    change dist A.val B.val = ‖-A.val + B.val‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_neg_add, add_comm]
  eq_of_dist_eq_zero h := FrobMatrix.ext (eq_of_dist_eq_zero h)

/-- The norm on `FrobMatrix ι` equals the Frobenius norm of the underlying matrix. -/
@[simp] theorem norm_val (A : FrobMatrix ι) : ‖A‖ = ‖A.val‖ := rfl

noncomputable instance : NormedSpace ℝ (FrobMatrix ι) where
  norm_smul_le r A := norm_smul_le r A.val

noncomputable instance : InnerProductSpace ℝ (FrobMatrix ι) where
  inner A B := (A.valᴴ * B.val).trace.re
  norm_sq_eq_re_inner A := by
    change ‖A.val‖ ^ 2 = (A.valᴴ * A.val).trace.re
    rw [norm_sq_eq_sum_sq, re_trace_conjTranspose_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (real_inner_self_eq_norm_sq (A.val i j)).symm
  conj_inner_symm A B := by
    change (B.valᴴ * A.val).trace.re = (A.valᴴ * B.val).trace.re
    rw [re_trace_conjTranspose_mul_eq_sum, re_trace_conjTranspose_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
  add_left A B C := by
    change ((A.val + B.val)ᴴ * C.val).trace.re =
      (A.valᴴ * C.val).trace.re + (B.valᴴ * C.val).trace.re
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  smul_left A B r := by
    change ((r • A.val)ᴴ * B.val).trace.re = r * (A.valᴴ * B.val).trace.re
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

@[simp] theorem inner_def (A B : FrobMatrix ι) : ⟪A, B⟫ = (A.valᴴ * B.val).trace.re := rfl

/-- `FrobMatrix.val` is an isometry to `Matrix ι ι ℂ` with the Frobenius metric. -/
theorem isometry_val : Isometry (FrobMatrix.val : FrobMatrix ι → Matrix ι ι ℂ) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

end FrobMatrix

end FrobeniusWrapper

section QuantumCarriers

variable {ι : Type*}

/-- A two-outcome quantum measurement effect `E` satisfying `0 ≼ E ≼ 1`. -/
structure IsEffect [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop where
  /-- `E` is positive semidefinite. -/
  posSemidef : E.PosSemidef
  /-- `1 - E` is positive semidefinite. -/
  one_sub_posSemidef : (1 - E).PosSemidef

/-- Every measurement effect is Hermitian. -/
theorem IsEffect.isHermitian [DecidableEq ι] {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    E.IsHermitian :=
  hE.posSemidef.isHermitian

/-- A `K`-outcome (sub-)POVM `(E_1, …, E_K)` with `E_k ≽ 0` and `∑_k E_k ≼ 1`. -/
structure IsSubPOVM {K : Type*} [Fintype K] [DecidableEq ι] (E : K → Matrix ι ι ℂ) : Prop where
  /-- Every effect `E_k` is positive semidefinite. -/
  posSemidef : ∀ k, (E k).PosSemidef
  /-- The sum of effects satisfies `∑_k E_k ≼ 1`. -/
  one_sub_sum_posSemidef : (1 - ∑ k, E k).PosSemidef

/-- Real nonnegative scalar multiplication preserves positive semidefiniteness on `ℂ`-matrices. -/
theorem posSemidef_real_smul {a : ℝ} (ha : 0 ≤ a) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (a • M).PosSemidef := by
  have ha' : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, rfl⟩
  have heq : a • M = (a : ℂ) • M := by
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact hM.smul ha'

/-- The set `D(X)` of quantum states (positive semidefinite matrices of unit trace) on `ℂ^ι`. -/
@[expose] def densityMatrixSet (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ | IsDensityMatrix ρ}

/-- The set of density matrices lifted to `FrobMatrix ι`. -/
@[expose] def frobDensitySet (ι : Type*) [Fintype ι] : Set (FrobMatrix ι) :=
  {ρ | IsDensityMatrix ρ.val}

/-- The maximally mixed quantum state `1 / |ι|` on `ℂ^ι`. -/
noncomputable def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ)

variable [Fintype ι]

/-- Every full `Cslib.Quantum.POVM` is a sub-POVM. -/
theorem IsSubPOVM.of_povm {K : Type*} [Fintype K] [DecidableEq ι] (M : POVM K ι) :
    IsSubPOVM M.effect where
  posSemidef := M.posSemidef
  one_sub_sum_posSemidef := by
    rw [M.sum_effect, sub_self]
    exact PosSemidef.zero

theorem mem_densityMatrixSet_iff {ρ : Matrix ι ι ℂ} :
    ρ ∈ densityMatrixSet ι ↔ IsDensityMatrix ρ :=
  Iff.rfl

/-- Entrywise formula for the maximally mixed state `1 / |ι|`. -/
theorem maximallyMixed_apply [DecidableEq ι] (i j : ι) :
    maximallyMixed ι i j = if i = j then ((Fintype.card ι : ℝ)⁻¹ : ℂ) else 0 := by
  by_cases h : i = j <;> simp [maximallyMixed, h]

/-- The maximally mixed state is a valid density matrix whenever `ι` is nonempty. -/
theorem isDensityMatrix_maximallyMixed [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maximallyMixed ι) where
  posSemidef := by
    have hpos : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    exact PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by simp [hpos], by simp⟩)
  trace_eq_one := by
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [maximallyMixed, Matrix.trace_smul, Matrix.trace_one, hcard]

/-- `D(X)` is nonempty whenever `ι` is nonempty. -/
theorem densityMatrixSet_nonempty [Nonempty ι] : (densityMatrixSet ι).Nonempty := by
  classical
  exact ⟨maximallyMixed ι, isDensityMatrix_maximallyMixed⟩

/-- `frobDensitySet ι` is nonempty whenever `ι` is nonempty. -/
theorem frobDensitySet_nonempty [Nonempty ι] : (frobDensitySet ι).Nonempty := by
  classical
  exact ⟨⟨maximallyMixed ι⟩, isDensityMatrix_maximallyMixed⟩

/-- The set `D(X)` of density matrices is convex over `ℝ`. -/
theorem convex_densityMatrixSet : Convex ℝ (densityMatrixSet ι) := by
  intro ρ hρ σ hσ a b ha hb hab
  refine ⟨(posSemidef_real_smul ha hρ.posSemidef).add (posSemidef_real_smul hb hσ.posSemidef), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.trace_eq_one, hσ.trace_eq_one,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hab,
    Complex.ofReal_one]

/-- `frobDensitySet ι` is convex over `ℝ`. -/
theorem convex_frobDensitySet : Convex ℝ (frobDensitySet ι) := by
  intro ρ hρ σ hσ a b ha hb hab
  exact convex_densityMatrixSet hρ hσ ha hb hab

/-- The trace of the product of two Hermitian matrices is real. -/
theorem ofReal_re_trace_mul_of_isHermitian {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp hstar

/-- For a Hermitian matrix `A`, `⟪⟨A⟩, ⟨B⟩⟫ = Re (tr (A B))`. -/
theorem frobInner_eq_re_trace_mul_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (B : Matrix ι ι ℂ) : ⟪(⟨A⟩ : FrobMatrix ι), ⟨B⟩⟫ = (A * B).trace.re := by
  simp only [FrobMatrix.inner_def, hA.eq]

/-- For Hermitian matrices, `‖A‖_F^2 = Re (tr (A^2))`. -/
theorem frobenius_norm_sq_eq_re_trace_mul_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = (A * A).trace.re := by
  have h := real_inner_self_eq_norm_sq (⟨A⟩ : FrobMatrix ι)
  simpa only [FrobMatrix.inner_def, FrobMatrix.norm_val, hA.eq] using h.symm

/-- The squared Frobenius norm of any density matrix is at most `1`. -/
theorem frobenius_norm_sq_le_one_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ‖ρ‖ ^ 2 ≤ 1 := by
  classical
  have hH := hρ.posSemidef.isHermitian
  have hnorm : ‖ρ‖ ^ 2 = ∑ i, hH.eigenvalues i ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_mul_self hH]
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    have hspec : ρ = U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := hH.spectral_theorem
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have htr : (ρ * ρ).trace = ∑ i, ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hspec]
      have hmul : (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) *
          (U * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) =
          U * (diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    change (1 : ℂ) = ∑ i, (hH.eigenvalues i : ℂ) at ht
    exact_mod_cast ht.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg
  have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
  rw [hnorm]
  calc ∑ i, hH.eigenvalues i ^ 2
      ≤ ∑ i, hH.eigenvalues i := Finset.sum_le_sum fun i _ ↦ by nlinarith [hnn i, hle1 i]
    _ = 1 := hsum

/-- The Frobenius norm of any density matrix is at most `1`. -/
theorem frobenius_norm_le_one_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ‖ρ‖ ≤ 1 := by
  have h := frobenius_norm_sq_le_one_of_isDensityMatrix hρ
  nlinarith [norm_nonneg ρ]

/-- Any two density matrices are at Frobenius distance at most `√2`. -/
theorem frobenius_norm_sub_le_sqrt_two {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ‖ρ - σ‖ ≤ Real.sqrt 2 := by
  have hsq : ‖ρ - σ‖ ^ 2 ≤ 2 := by
    have hsub := norm_sub_sq_real (⟨ρ⟩ : FrobMatrix ι) (⟨σ⟩ : FrobMatrix ι)
    simp only [FrobMatrix.norm_val, FrobMatrix.sub_val,
      frobInner_eq_re_trace_mul_of_isHermitian hρ.posSemidef.isHermitian] at hsub
    have htr_nn : 0 ≤ (ρ * σ).trace.re :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hσ.posSemidef)).1
    linarith [frobenius_norm_sq_le_one_of_isDensityMatrix hρ,
      frobenius_norm_sq_le_one_of_isDensityMatrix hσ]
  rw [← Real.sqrt_sq (norm_nonneg (ρ - σ))]
  exact Real.sqrt_le_sqrt hsq

/-- Any two density matrices are at Frobenius distance at most `2`. -/
theorem frobenius_norm_sub_le_two {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    ‖ρ - σ‖ ≤ 2 :=
  (frobenius_norm_sub_le_sqrt_two hρ hσ).trans <| by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- The set `D(X)` of density matrices is closed in the Frobenius topology. -/
theorem isClosed_densityMatrixSet : IsClosed (densityMatrixSet ι) := by
  have hclosed_eq :
      densityMatrixSet ι =
        {ρ : Matrix ι ι ℂ | ρᴴ = ρ} ∩
          (⋂ x : ι → ℂ, {ρ : Matrix ι ι ℂ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re ∧
            (star x ⬝ᵥ ρ *ᵥ x).im = 0}) ∩
          {ρ : Matrix ι ι ℂ | ρ.trace = 1} := by
    ext ρ
    simp only [densityMatrixSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hρ
      refine ⟨⟨hρ.posSemidef.isHermitian.eq, fun x ↦ ?_⟩, hρ.trace_eq_one⟩
      have h := Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg x)
      exact ⟨h.1, h.2.symm⟩
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨(Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨hH, fun x ↦ ?_⟩, htr⟩
      exact Complex.nonneg_iff.mpr ⟨(hpos x).1, (hpos x).2.symm⟩
  rw [hclosed_eq]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · have hcont : Continuous fun ρ : Matrix ι ι ℂ ↦ ρᴴ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq hcont continuous_id
  · refine isClosed_iInter fun x ↦ ?_
    have hform : Continuous fun ρ : Matrix ι ι ℂ ↦ star x ⬝ᵥ ρ *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hform)).inter
      (isClosed_eq (Complex.continuous_im.comp hform) continuous_const)
  · have htr : Continuous fun ρ : Matrix ι ι ℂ ↦ ρ.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      fun_prop
    exact isClosed_eq htr continuous_const

/-- The set `D(X)` of density matrices is compact in the Frobenius topology. -/
theorem isCompact_densityMatrixSet : IsCompact (densityMatrixSet ι) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_densityMatrixSet ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun ρ hρ ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using
    frobenius_norm_le_one_of_isDensityMatrix hρ

/-- The set `D(X)` of density matrices is complete in the Frobenius topology. -/
theorem isComplete_densityMatrixSet : IsComplete (densityMatrixSet ι) :=
  isCompact_densityMatrixSet.isComplete

/-- `frobDensitySet ι` is compact in `FrobMatrix ι`. -/
theorem isCompact_frobDensitySet : IsCompact (frobDensitySet ι) := by
  have hmk : Isometry (FrobMatrix.mk : Matrix ι ι ℂ → FrobMatrix ι) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have himg : FrobMatrix.mk '' densityMatrixSet ι = frobDensitySet ι := by
    ext X
    exact ⟨fun ⟨ρ, hρ, hEq⟩ ↦ hEq ▸ hρ, fun hX ↦ ⟨X.val, hX, rfl⟩⟩
  rw [← himg]
  exact isCompact_densityMatrixSet.image hmk.continuous

/-- `frobDensitySet ι` is complete in `FrobMatrix ι`. -/
theorem isComplete_frobDensitySet : IsComplete (frobDensitySet ι) :=
  isCompact_frobDensitySet.isComplete

end QuantumCarriers

section StateProjection

/-- The Frobenius-norm projection `Π_{D(X)}` onto the set of density matrices. -/
noncomputable def stateProj (ι : Type*) [Fintype ι] (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (metricProjection (frobDensitySet ι) ⟨P⟩).val

variable {ι : Type*} [Fintype ι]

/-- The underlying matrix of `metricProjection (frobDensitySet ι) ⟨P⟩` is `stateProj ι P`. -/
theorem val_metricProjection_frobDensitySet (P : Matrix ι ι ℂ) :
    (metricProjection (frobDensitySet ι) ⟨P⟩).val = stateProj ι P := by
  rw [stateProj]

/-- The lifted Frobenius projection satisfies the Pythagorean property on `frobDensitySet ι`. -/
theorem isPythagoreanProjection_frobStateProj [Nonempty ι] :
    MachineLearning.OnlineLearning.OCO.IsPythagoreanProjection
      (frobDensitySet ι) (metricProjection (frobDensitySet ι)) :=
  MachineLearning.OnlineLearning.OCO.isPythagoreanProjection_metricProjection
    frobDensitySet_nonempty isComplete_frobDensitySet convex_frobDensitySet

/-- The Frobenius projection of any matrix lands in `D(X)`. -/
theorem stateProj_mem [Nonempty ι] (P : Matrix ι ι ℂ) :
    stateProj ι P ∈ densityMatrixSet ι :=
  metricProjection_mem frobDensitySet_nonempty isComplete_frobDensitySet convex_frobDensitySet ⟨P⟩

/-- Variational characterization of `stateProj ι P`: a density matrix `X` equals `Π_{D(X)}(P)` iff
`Re (tr ((P - X)ᴴ (Y - X))) ≤ 0` for all `Y ∈ D(X)`. -/
theorem stateProj_eq_iff {P X : Matrix ι ι ℂ} (hX : IsDensityMatrix X) :
    stateProj ι P = X ↔ ∀ Y ∈ densityMatrixSet ι, ((P - X)ᴴ * (Y - X)).trace.re ≤ 0 := by
  have h := metricProjection_eq_iff isComplete_frobDensitySet convex_frobDensitySet
    (y := (⟨P⟩ : FrobMatrix ι)) (x := ⟨X⟩) hX
  constructor
  · intro hEq Y hY
    have hF : metricProjection (frobDensitySet ι) ⟨P⟩ = ⟨X⟩ := FrobMatrix.ext hEq
    exact h.mp hF ⟨Y⟩ hY
  · intro hle
    exact congrArg FrobMatrix.val (h.mpr fun Y hY ↦ hle Y.val hY)

/-- Nearest-point characterization of `stateProj ι P`. -/
theorem stateProj_eq_iff_forall_norm_le {P X : Matrix ι ι ℂ} (hX : IsDensityMatrix X) :
    stateProj ι P = X ↔ ∀ Y ∈ densityMatrixSet ι, ‖P - X‖ ≤ ‖P - Y‖ := by
  have h := metricProjection_eq_iff_forall_norm_le isComplete_frobDensitySet convex_frobDensitySet
    (y := (⟨P⟩ : FrobMatrix ι)) (x := ⟨X⟩) hX
  constructor
  · intro hEq Y hY
    have hF : metricProjection (frobDensitySet ι) ⟨P⟩ = ⟨X⟩ := FrobMatrix.ext hEq
    exact h.mp hF ⟨Y⟩ hY
  · intro hle
    exact congrArg FrobMatrix.val (h.mpr fun Y hY ↦ hle Y.val hY)

/-- Non-expansiveness (Pythagorean inequality) of `stateProj ι`. -/
theorem norm_stateProj_sub_le (P : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : IsDensityMatrix U) :
    ‖stateProj ι P - U‖ ≤ ‖P - U‖ :=
  norm_metricProjection_sub_le isComplete_frobDensitySet convex_frobDensitySet
    (⟨P⟩ : FrobMatrix ι) (z := ⟨U⟩) hU

/-- Every density matrix is fixed by `stateProj ι`. -/
theorem stateProj_eq_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    stateProj ι ρ = ρ :=
  congrArg FrobMatrix.val
    (metricProjection_eq_self isComplete_frobDensitySet convex_frobDensitySet (y := ⟨ρ⟩) hρ)

/-- For any effect `0 ≼ E ≼ 1` and density matrix `ρ`, `Re (tr (E ρ)) ∈ [0, 1]`. -/
theorem re_trace_effect_mul_mem_Icc [DecidableEq ι] {E ρ : Matrix ι ι ℂ}
    (hE : IsEffect E) (hρ : IsDensityMatrix ρ) :
    (E * ρ).trace.re ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo : 0 ≤ (E * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hE.posSemidef.trace_mul_nonneg hρ.posSemidef)).1
  have hhi : 0 ≤ ((1 - E) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hE.one_sub_posSemidef.trace_mul_nonneg hρ.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.trace_eq_one,
    Complex.one_re] at hhi
  exact ⟨hlo, by linarith⟩

end StateProjection

section Subderivative

/-- `g` is a subderivative of `ℓ : ℝ → ℝ` at `x`: `ℓ x + g * (y - x) ≤ ℓ y` for all `y : ℝ`. -/
def IsSubderiv (ℓ : ℝ → ℝ) (x g : ℝ) : Prop :=
  ∀ y : ℝ, ℓ x + g * (y - x) ≤ ℓ y

/-- Characterization of `IsSubderiv`. -/
theorem isSubderiv_iff {ℓ : ℝ → ℝ} {x g : ℝ} :
    IsSubderiv ℓ x g ↔ ∀ y : ℝ, ℓ x + g * (y - x) ≤ ℓ y := by
  rfl

/-- Subgradient inequality for `IsSubderiv`. -/
theorem IsSubderiv.le {ℓ : ℝ → ℝ} {x g : ℝ} (h : IsSubderiv ℓ x g) (y : ℝ) :
    ℓ x + g * (y - x) ≤ ℓ y := by
  exact h y

/-- Any subderivative of an `L`-Lipschitz function `ℓ : ℝ → ℝ` satisfies `|g| ≤ L`. -/
theorem abs_le_of_isSubderiv_of_lipschitz {ℓ : ℝ → ℝ} {L x g : ℝ}
    (hLip : ∀ u v : ℝ, |ℓ u - ℓ v| ≤ L * |u - v|) (hsub : IsSubderiv ℓ x g) :
    |g| ≤ L := by
  have h1 := hsub (x + 1)
  have h2 := hsub (x - 1)
  have hb1 : |ℓ (x + 1) - ℓ x| ≤ L := by
    simpa using hLip (x + 1) x
  have hb2 : |ℓ (x - 1) - ℓ x| ≤ L := by
    simpa using hLip (x - 1) x
  rw [abs_le] at hb1 hb2 ⊢
  constructor <;> linarith

/-- Every convex function `ℓ : ℝ → ℝ` admits a subderivative at every point `x : ℝ`. -/
theorem exists_isSubderiv_of_convexOn {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ) (x : ℝ) :
    ∃ g : ℝ, IsSubderiv ℓ x g := by
  set S : Set ℝ := (fun y ↦ (ℓ y - ℓ x) / (y - x)) '' Set.Iio x
  have hSne : S.Nonempty := ⟨(ℓ (x - 1) - ℓ x) / ((x - 1) - x), x - 1, by simp, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(ℓ (x + 1) - ℓ x) / ((x + 1) - x), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y < x := Set.mem_Iio.mp hy
    exact hconv.secant_mono (Set.mem_univ x) (Set.mem_univ y) (Set.mem_univ (x + 1))
      (ne_of_lt hy') (by linarith) (by linarith)
  refine ⟨sSup S, fun y ↦ ?_⟩
  rcases lt_trichotomy y x with hy | rfl | hy
  · have hle : (ℓ y - ℓ x) / (y - x) ≤ sSup S := le_csSup hSbdd ⟨y, hy, rfl⟩
    have hneg : y - x < 0 := sub_neg.mpr hy
    have hmul : sSup S * (y - x) ≤ (ℓ y - ℓ x) / (y - x) * (y - x) :=
      mul_le_mul_of_nonpos_right hle hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul
    linarith
  · simp
  · have hge : sSup S ≤ (ℓ y - ℓ x) / (y - x) := by
      refine csSup_le hSne ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw' : w < x := Set.mem_Iio.mp hw
      exact hconv.secant_mono (Set.mem_univ x) (Set.mem_univ w) (Set.mem_univ y)
        (ne_of_lt hw') (ne_of_gt hy) (le_of_lt (lt_trans hw' hy))
    have hpos : 0 < y - x := sub_pos.mpr hy
    have hmul : sSup S * (y - x) ≤ (ℓ y - ℓ x) / (y - x) * (y - x) :=
      mul_le_mul_of_nonneg_right hge hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

/-- Canonical deterministic subderivative selector for convex functions `ℓ : ℝ → ℝ`. -/
noncomputable def canonSubderiv (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  @dite _ (ConvexOn ℝ Set.univ ℓ) (Classical.propDecidable _)
    (fun h ↦ (exists_isSubderiv_of_convexOn h x).choose) (fun _ ↦ 0)

/-- For any convex function `ℓ : ℝ → ℝ`, `canonSubderiv ℓ x` is a valid subderivative at `x`. -/
theorem isSubderiv_canonSubderiv {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ℓ) (x : ℝ) :
    IsSubderiv ℓ x (canonSubderiv ℓ x) := by
  unfold canonSubderiv
  split_ifs
  exact (exists_isSubderiv_of_convexOn hconv x).choose_spec

end Subderivative

end Papers.arxiv_2608_05740

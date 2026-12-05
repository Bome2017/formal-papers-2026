module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Daniel Stilck França,
   "Hamiltonian dynamics from pure dissipation", arXiv:2604.18533,
   https://arxiv.org/abs/2604.18533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for "Hamiltonian Dynamics from Pure Dissipation"

Canonical finite-dimensional Lindbladian, dissipator, unitary channel, stabilization, and diamond
norm definitions and foundational algebraic/analytic API for `arXiv:2604.18533`
(Zhong-Xia Shang and Daniel Stilck França, *Hamiltonian dynamics from pure dissipation*).

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2604_18533.hamiltonianSuperop`: coherent generator `ρ ↦ -i [H, ρ]`.
- `Papers.arxiv_2604_18533.dissipator`: single-jump GKSL dissipator
  `ρ ↦ F ρ Fᴴ - (1/2) {Fᴴ F, ρ}`.
- `Papers.arxiv_2604_18533.pureDissipativeLindbladian`: purely dissipative Lindbladian
  `∑ j ∈ s, dissipator (F j)`.
- `Papers.arxiv_2604_18533.gkslLindbladian`: general GKSL Lindbladian
  `hamiltonianSuperop H + pureDissipativeLindbladian s F`.
- `Papers.arxiv_2604_18533.IsLindbladian` / `IsPurelyDissipativeLindbladian`: predicates
  characterizing finite-jump GKSL and purely dissipative generators.
- `Papers.arxiv_2604_18533.unitaryChannel`: unitary evolution `ρ ↦ e^{-i t H} ρ e^{i t H}`.
- `Papers.arxiv_2604_18533.stabilize`: ancilla stabilization `Φ ⊗ id` on
  `Matrix (ι × ι) (ι × ι) ℂ`.
- `Papers.arxiv_2604_18533.diamondNorm`: Watrous diamond norm
  `‖Φ‖_◇ = sup_{‖X‖₁ ≤ 1} ‖(Φ ⊗ id)(X)‖₁`.

## Main results

- `Papers.arxiv_2604_18533.dissipator_one_sub_smul`: algebraic expansion
  `𝒟_{I - δ A} = δ ℒ_{(A - Aᴴ)/(2i)} + δ² 𝒟_A` (Appendix A, Eq. `dmis`).
- `Papers.arxiv_2604_18533.exp_hamiltonianSuperop_eq_unitaryChannel`:
  `exp (t • ℒ_H) = 𝒰_t`.
- `Papers.arxiv_2604_18533.diamondNorm_dissipator_le`: `‖𝒟_A‖_◇ ≤ 2 ‖A‖²`.
- Norm, submultiplicativity, stabilization, and Bochner-integral bounds for `diamondNorm`.
-/

public section

namespace Papers.arxiv_2604_18533

open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

section MatrixNormBridges

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A unitary matrix has `L²` operator norm at most `1`. -/
theorem l2OpNorm_le_one_of_mem_unitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have hinner :
        @inner ℂ (EuclideanSpace ℂ ι) _ (Matrix.toEuclideanCLM (𝕜 := ℂ) U x)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U x) =
        @inner ℂ (EuclideanSpace ℂ ι) _ x x := by
      simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply]
      have hcomm : ∀ v : ι → ℂ,
          (∑ i, v i * (starRingEnd ℂ) (v i)) = star v ⬝ᵥ v := fun v ↦ by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm]
      rw [hcomm, hcomm]
      calc
        star (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp)
            = (star x.ofLp ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ x.ofLp) := by rw [Matrix.star_mulVec]
        _ = star x.ofLp ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ x.ofLp)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star x.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = star x.ofLp ⬝ᵥ x.ofLp := by rw [hU_mul, Matrix.one_mulVec]
    simpa [inner_self_eq_norm_sq_to_K] using hinner
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) U x), norm_nonneg x]

/-- For any positive semidefinite matrix, its trace norm equals the real part of its trace. -/
theorem traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
  have htr : A.trace = ∑ i : ι, (hA.isHermitian.eigenvalues i : ℂ) :=
    hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_re, abs_of_nonneg (hA.eigenvalues_nonneg i)]

/-- The `L²` operator norm of a complex square matrix is bounded by its trace norm. -/
theorem l2OpNorm_le_traceNorm (A : Matrix ι ι ℂ) : ‖A‖ ≤ A.traceNorm := by
  obtain ⟨U, hU, hUA⟩ := A.exists_unitary_polar
  set P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hnorm_A : ‖A‖ ≤ ‖P‖ := by
    rw [← hUA]
    calc ‖U * P‖ ≤ ‖U‖ * ‖P‖ := Matrix.l2_opNorm_mul U P
      _ ≤ 1 * ‖P‖ := mul_le_mul_of_nonneg_right (l2OpNorm_le_one_of_mem_unitaryGroup hU)
          (norm_nonneg P)
      _ = ‖P‖ := one_mul _
  have hP_norm : ‖P‖ ≤ P.traceNorm := by
    rw [hP.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
    have hspec := hP.isHermitian.spectral_theorem
    set W : Matrix ι ι ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    have hW : W ∈ Matrix.unitaryGroup ι ℂ := hP.isHermitian.eigenvectorUnitary.property
    have hWh : Wᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hW
    set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues)
    have hPW : P = W * D * Wᴴ := by
      simpa [W, D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
        Matrix.star_eq_conjTranspose] using hspec
    have hP_le_D : ‖P‖ ≤ ‖D‖ := by
      rw [hPW]
      calc ‖W * D * Wᴴ‖ ≤ ‖W * D‖ * ‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖W‖ * ‖D‖) * ‖Wᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * ‖D‖) * 1 := by
            gcongr
            · exact l2OpNorm_le_one_of_mem_unitaryGroup hW
            · exact l2OpNorm_le_one_of_mem_unitaryGroup hWh
        _ = ‖D‖ := by ring
    have hD_le : ‖D‖ ≤ ∑ i : ι, |hP.isHermitian.eigenvalues i| := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
      have hterm : ‖(RCLike.ofReal (K := ℂ) ∘ hP.isHermitian.eigenvalues) i‖ =
          |hP.isHermitian.eigenvalues i| := by
        simp [Function.comp_apply]
      rw [hterm]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (hP.isHermitian.eigenvalues j))
        (Finset.mem_univ i)
    exact hP_le_D.trans hD_le
  have hP_tr : P.traceNorm = A.traceNorm := by
    rw [traceNorm_of_posSemidef hP, Matrix.traceNorm]
  exact hnorm_A.trans (hP_norm.trans hP_tr.le)

/-- The trace norm is bounded by dimension times the `L²` operator norm. -/
theorem traceNorm_le_card_mul_l2OpNorm (A : Matrix ι ι ℂ) :
    A.traceNorm ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  obtain ⟨U, hU, hUA, _⟩ := A.traceNorm_eq_max_re_trace
  have hUh : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  calc A.traceNorm = (Uᴴ * A).trace.re := hUA.symm
    _ ≤ ‖(Uᴴ * A).trace‖ := Complex.re_le_norm _
    _ ≤ (Fintype.card ι : ℝ) * ‖Uᴴ * A‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card ι : ℝ) * (‖Uᴴ‖ * ‖A‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card ι : ℝ) * (1 * ‖A‖) := by
        gcongr
        exact l2OpNorm_le_one_of_mem_unitaryGroup hUh
    _ = (Fintype.card ι : ℝ) * ‖A‖ := by ring

/-- Left-multiplication Hölder bound `‖A * B‖₁ ≤ ‖A‖_∞ * ‖B‖₁`. -/
theorem traceNorm_mul_le_l2OpNorm_mul_traceNorm (A B : Matrix ι ι ℂ) :
    (A * B).traceNorm ≤ ‖A‖ * B.traceNorm := by
  obtain ⟨U, hU, hUAB, _⟩ := (A * B).traceNorm_eq_max_re_trace
  obtain ⟨V, hV, hVB⟩ := B.exists_unitary_polar
  set P := CFC.sqrt (Bᴴ * B)
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  set W : Matrix ι ι ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := hP.isHermitian.eigenvectorUnitary.property
  have hUh : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  have hWh : Wᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hW
  set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues)
  have hPW : P = W * D * Wᴴ := by
    simpa [W, D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      Matrix.star_eq_conjTranspose] using hP.isHermitian.spectral_theorem
  set M : Matrix ι ι ℂ := Wᴴ * Uᴴ * A * V * W
  have hM_norm : ‖M‖ ≤ ‖A‖ := by
    have h1 : ‖Wᴴ * Uᴴ‖ ≤ 1 := by
      calc ‖Wᴴ * Uᴴ‖ ≤ ‖Wᴴ‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (l2OpNorm_le_one_of_mem_unitaryGroup hWh)
            (l2OpNorm_le_one_of_mem_unitaryGroup hUh) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : ‖V * W‖ ≤ 1 := by
      calc ‖V * W‖ ≤ ‖V‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (l2OpNorm_le_one_of_mem_unitaryGroup hV)
            (l2OpNorm_le_one_of_mem_unitaryGroup hW) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hM_eq : M = (Wᴴ * Uᴴ) * A * (V * W) := by simp [M, Matrix.mul_assoc]
    rw [hM_eq]
    calc ‖(Wᴴ * Uᴴ) * A * (V * W)‖
        ≤ ‖(Wᴴ * Uᴴ) * A‖ * ‖V * W‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Wᴴ * Uᴴ‖ * ‖A‖) * ‖V * W‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  have htr : (Uᴴ * (A * B)).trace = (M * D).trace := by
    calc (Uᴴ * (A * B)).trace = (Uᴴ * A * V * (W * D * Wᴴ)).trace := by
          rw [← hVB, hPW]; simp [Matrix.mul_assoc]
      _ = ((Uᴴ * A * V * W * D) * Wᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Wᴴ * (Uᴴ * A * V * W * D)).trace := Matrix.trace_mul_comm _ _
      _ = (M * D).trace := by simp [M, Matrix.mul_assoc]
  have hP_tr : B.traceNorm = ∑ i : ι, hP.isHermitian.eigenvalues i := by
    have h1 : B.traceNorm = P.trace.re := rfl
    rw [h1, hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [← hUAB, htr, hP_tr, Finset.mul_sum]
  have hMD : (M * D).trace.re = ∑ i : ι, (M i i).re * hP.isHermitian.eigenvalues i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, D, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hMD]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have heig : 0 ≤ hP.isHermitian.eigenvalues i := hP.eigenvalues_nonneg i
  have hdiag : (M i i).re ≤ ‖A‖ :=
    (Complex.re_le_norm (M i i)).trans
      ((Matrix.norm_apply_le_l2_opNorm M i i).trans hM_norm)
  nlinarith

/-- Right-multiplication Hölder bound `‖A * B‖₁ ≤ ‖A‖₁ * ‖B‖_∞`. -/
theorem traceNorm_mul_le_traceNorm_mul_l2OpNorm (A B : Matrix ι ι ℂ) :
    (A * B).traceNorm ≤ A.traceNorm * ‖B‖ := by
  calc (A * B).traceNorm = (A * B)ᴴ.traceNorm := (Matrix.traceNorm_conjTranspose _).symm
    _ = (Bᴴ * Aᴴ).traceNorm := by rw [Matrix.conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * Aᴴ.traceNorm := traceNorm_mul_le_l2OpNorm_mul_traceNorm Bᴴ Aᴴ
    _ = ‖B‖ * A.traceNorm := by rw [Matrix.l2_opNorm_conjTranspose, Matrix.traceNorm_conjTranspose]
    _ = A.traceNorm * ‖B‖ := mul_comm _ _

/-- Tensoring a matrix on the right with the identity matrix does not increase its `L²` operator
norm. -/
theorem l2OpNorm_kronecker_one_le (A : Matrix ι ι ℂ) :
    ‖A ⊗ₖ (1 : Matrix κ κ ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hcol : ∀ k : κ,
      ∑ i : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ)) x).ofLp (i, k)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ∑ j : ι, ‖x.ofLp (j, k)‖ ^ 2 := fun k ↦ by
    let xk : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ x.ofLp (j, k))
    have hnorm := Matrix.l2_opNorm_mulVec A xk
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg xk))).mpr hnorm
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    refine le_trans (le_of_eq ?_) hsq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, xk]
    rfl
  calc ∑ p : ι × κ, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ)) x).ofLp p‖ ^ 2
      = ∑ k : κ, ∑ i : ι,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ)) x).ofLp (i, k)‖ ^ 2 := by
        rw [Fintype.sum_prod_type_right]
    _ ≤ ∑ k : κ, ‖A‖ ^ 2 * ∑ j : ι, ‖x.ofLp (j, k)‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcol k
    _ = ‖A‖ ^ 2 * ∑ k : κ, ∑ j : ι, ‖x.ofLp (j, k)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = ‖A‖ ^ 2 * ∑ p : ι × κ, ‖x.ofLp p‖ ^ 2 := by rw [Fintype.sum_prod_type_right]

end MatrixNormBridges

section SuperoperatorDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Superoperator acting on complex `ι × ι` matrices, equipped with the `L²`-operator-norm
Banach-space structure on `Matrix ι ι ℂ`. -/
abbrev Superop (ι : Type*) :=
  Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ

@[instance_reducible]
private noncomputable def superopNormedAlgebraRat : NormedAlgebra ℚ (Superop ι) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Superop ι)

/-- Coherent Hamiltonian Liouvillian `ℒ_H(ρ) = -i [H, ρ]`. -/
noncomputable def hamiltonianSuperop (H : Matrix ι ι ℂ) : Superop ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ ↦ -I • (H * ρ - ρ * H)
      map_add' := fun ρ σ ↦ by
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_add, add_mul,
          smul_eq_mul]
        ring
      map_smul' := fun c ρ ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm c] }

/-- Evaluation formula for `hamiltonianSuperop`. -/
theorem hamiltonianSuperop_apply (H ρ : Matrix ι ι ℂ) :
    hamiltonianSuperop H ρ = -I • (H * ρ - ρ * H) := by
  simp [hamiltonianSuperop]

/-- Zero Hamiltonian generates the zero superoperator. -/
theorem hamiltonianSuperop_zero : hamiltonianSuperop (0 : Matrix ι ι ℂ) = 0 := by
  ext ρ i j
  simp [hamiltonianSuperop_apply]

/-- Additivity of `hamiltonianSuperop`. -/
theorem hamiltonianSuperop_add (H₁ H₂ : Matrix ι ι ℂ) :
    hamiltonianSuperop (H₁ + H₂) = hamiltonianSuperop H₁ + hamiltonianSuperop H₂ := by
  ext ρ i j
  simp [hamiltonianSuperop_apply, add_mul, mul_add]
  ring

/-- Finite-sum linearity of `hamiltonianSuperop`. -/
theorem hamiltonianSuperop_sum {α : Type*} (s : Finset α) (H : α → Matrix ι ι ℂ) :
    hamiltonianSuperop (∑ j ∈ s, H j) = ∑ j ∈ s, hamiltonianSuperop (H j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hamiltonianSuperop_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hamiltonianSuperop_add, ih, Finset.sum_insert ha]

/-- Complex scalar linearity of `hamiltonianSuperop`. -/
theorem hamiltonianSuperop_smul (c : ℂ) (H : Matrix ι ι ℂ) :
    hamiltonianSuperop (c • H) = c • hamiltonianSuperop H := by
  ext ρ i j
  simp [hamiltonianSuperop_apply]
  ring

/-- Real scalar linearity of `hamiltonianSuperop`. -/
theorem hamiltonianSuperop_real_smul (r : ℝ) (H : Matrix ι ι ℂ) :
    hamiltonianSuperop ((r : ℂ) • H) = r • hamiltonianSuperop H := by
  ext ρ i j
  simp [hamiltonianSuperop_apply, Complex.real_smul]
  ring

/-- Shifting a Hamiltonian by a scalar multiple of the identity leaves `ℒ_H` unchanged. -/
theorem hamiltonianSuperop_add_smul_one (H : Matrix ι ι ℂ) (c : ℂ) :
    hamiltonianSuperop (H + c • (1 : Matrix ι ι ℂ)) = hamiltonianSuperop H := by
  ext ρ i j
  simp [hamiltonianSuperop_apply, add_mul, mul_add]

/-- Single-jump GKSL dissipator `𝒟_F(ρ) = F ρ Fᴴ - (1/2) (Fᴴ F ρ + ρ Fᴴ F)`. -/
noncomputable def dissipator (F : Matrix ι ι ℂ) : Superop ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ ↦ F * ρ * Fᴴ - (2⁻¹ : ℂ) • (Fᴴ * F * ρ + ρ * (Fᴴ * F))
      map_add' := fun ρ σ ↦ by
        simp only [mul_add, add_mul, smul_add]
        abel
      map_smul' := fun c ρ ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
          smul_comm (2⁻¹ : ℂ) c, ← smul_sub] }

/-- Evaluation formula for `dissipator`. -/
theorem dissipator_apply (F ρ : Matrix ι ι ℂ) :
    dissipator F ρ = F * ρ * Fᴴ - (2⁻¹ : ℂ) • (Fᴴ * F * ρ + ρ * (Fᴴ * F)) := by
  simp [dissipator]

/-- Zero jump operator produces the zero dissipator. -/
theorem dissipator_zero : dissipator (0 : Matrix ι ι ℂ) = 0 := by
  ext ρ i j
  simp [dissipator_apply]

/-- Quadratic homogeneity `𝒟_{c F} = |c|² 𝒟_F`. -/
theorem dissipator_smul (c : ℂ) (F : Matrix ι ι ℂ) :
    dissipator (c • F) = (‖c‖ ^ 2 : ℝ) • dissipator F := by
  ext ρ i j
  have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hcc' : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hcc]
  change dissipator (c • F) ρ i j = ((‖c‖ ^ 2 : ℝ) • dissipator F ρ) i j
  simp only [dissipator_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, Complex.real_smul]
  calc
    star c * (c * (F * ρ * Fᴴ) i j) -
        2⁻¹ * (c * (star c * (Fᴴ * F * ρ) i j) + c * (star c * (ρ * (Fᴴ * F)) i j))
      = (star c * c) * (F * ρ * Fᴴ) i j -
        2⁻¹ * ((c * star c) * (Fᴴ * F * ρ) i j + (c * star c) * (ρ * (Fᴴ * F)) i j) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) *
        ((F * ρ * Fᴴ) i j - 2⁻¹ * ((Fᴴ * F * ρ) i j + (ρ * (Fᴴ * F)) i j)) := by
      rw [hcc, hcc']; ring

/-- Phase invariance `𝒟_{u F} = 𝒟_F` for unit-modulus `u : ℂ`. -/
theorem dissipator_smul_unit (u : ℂ) (hu : ‖u‖ = 1) (F : Matrix ι ι ℂ) :
    dissipator (u • F) = dissipator F := by
  rw [dissipator_smul, hu, one_pow, one_smul]

/-- Scalar multiples of the identity yield the zero dissipator. -/
theorem dissipator_scalar_mul_one (c : ℂ) :
    dissipator (c • (1 : Matrix ι ι ℂ)) = 0 := by
  ext ρ i j
  change dissipator (c • (1 : Matrix ι ι ℂ)) ρ i j = 0
  simp only [dissipator_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Core algebraic expansion of `𝒟_{I - δ A}` (Appendix A, `main.tex:226-249`):
for any `A` and real `δ`, setting `H = (A - Aᴴ) / (2i)` gives
`𝒟_{I - δ A} = δ ℒ_H + δ² 𝒟_A`. -/
theorem dissipator_one_sub_smul (A : Matrix ι ι ℂ) (δ : ℝ) :
    dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A) =
      δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) + (δ ^ 2) • dissipator A := by
  ext ρ i j
  change dissipator ((1 : Matrix ι ι ℂ) - (δ : ℂ) • A) ρ i j =
    (δ • hamiltonianSuperop (((2 * I : ℂ)⁻¹) • (A - Aᴴ)) ρ + (δ ^ 2) • dissipator A ρ) i j
  simp only [dissipator_apply, hamiltonianSuperop_apply, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_pow]
  have hI : (-I : ℂ) * (2 * I)⁻¹ = -(2⁻¹ : ℂ) := by
    have hne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
  have hterm : ∀ z : ℂ, (-I : ℂ) * ((2 * I : ℂ)⁻¹ * z) = -(2⁻¹ : ℂ) * z := fun z ↦ by
    rw [← mul_assoc, hI]
  simp only [hterm]
  ring

/-- Special case `A = i H` (`H` Hermitian) of `dissipator_one_sub_smul` (Eq. `dmis`, `main.tex:83`):
`𝒟_{I - i δ H} = δ ℒ_H + δ² 𝒟_H`. -/
theorem dissipator_one_sub_I_smul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (δ : ℝ) :
    dissipator ((1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H) =
      δ • hamiltonianSuperop H + (δ ^ 2) • dissipator H := by
  have h1 : (1 : Matrix ι ι ℂ) - ((δ : ℂ) * I) • H = (1 : Matrix ι ι ℂ) - (δ : ℂ) • (I • H) := by
    rw [mul_smul]
  rw [h1, dissipator_one_sub_smul]
  have hanti : ((2 * I : ℂ)⁻¹) • (I • H - (I • H)ᴴ) = H := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hcoeff : (2 * I : ℂ)⁻¹ * (2 * I) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
    have hmul : (2 * I : ℂ)⁻¹ * 2 * I = 1 := by
      rw [mul_assoc]
      exact hcoeff
    rw [hmul, one_smul]
  rw [hanti, dissipator_smul_unit I Complex.norm_I]

/-- Purely dissipative Lindbladian with jump operators `{F j}_{j ∈ s}`. -/
noncomputable def pureDissipativeLindbladian {α : Type*} (s : Finset α)
    (F : α → Matrix ι ι ℂ) : Superop ι :=
  ∑ j ∈ s, dissipator (F j)

/-- Evaluation formula for `pureDissipativeLindbladian`. -/
theorem pureDissipativeLindbladian_apply {α : Type*} (s : Finset α)
    (F : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    pureDissipativeLindbladian s F ρ = ∑ j ∈ s, dissipator (F j) ρ := by
  simp [pureDissipativeLindbladian]

/-- Sum decomposition of `pureDissipativeLindbladian`. -/
theorem pureDissipativeLindbladian_eq_sum {α : Type*} (s : Finset α)
    (F : α → Matrix ι ι ℂ) :
    pureDissipativeLindbladian s F = ∑ j ∈ s, dissipator (F j) := by
  simp [pureDissipativeLindbladian]

/-- General GKSL Lindbladian `ℒ(ρ) = -i [H, ρ] + ∑ j ∈ s, 𝒟_{F j}(ρ)`. -/
noncomputable def gkslLindbladian {α : Type*} (H : Matrix ι ι ℂ) (s : Finset α)
    (F : α → Matrix ι ι ℂ) : Superop ι :=
  hamiltonianSuperop H + pureDissipativeLindbladian s F

/-- Evaluation formula for `gkslLindbladian`. -/
theorem gkslLindbladian_apply {α : Type*} (H : Matrix ι ι ℂ) (s : Finset α)
    (F : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    gkslLindbladian H s F ρ = hamiltonianSuperop H ρ + ∑ j ∈ s, dissipator (F j) ρ := by
  simp [gkslLindbladian, pureDissipativeLindbladian]

/-- Additive decomposition of `gkslLindbladian`. -/
theorem gkslLindbladian_eq_add {α : Type*} (H : Matrix ι ι ℂ) (s : Finset α)
    (F : α → Matrix ι ι ℂ) :
    gkslLindbladian H s F = hamiltonianSuperop H + pureDissipativeLindbladian s F := by
  simp [gkslLindbladian]

/-- A GKSL Lindbladian with zero Hamiltonian is purely dissipative. -/
theorem gkslLindbladian_zero_eq {α : Type*} (s : Finset α) (F : α → Matrix ι ι ℂ) :
    gkslLindbladian (0 : Matrix ι ι ℂ) s F = pureDissipativeLindbladian s F := by
  rw [gkslLindbladian_eq_add, hamiltonianSuperop_zero, zero_add]

/-- Predicate asserting that a superoperator is a finite-jump GKSL Lindbladian (Eq. `mainlme`). -/
def IsLindbladian (L : Superop ι) : Prop :=
  ∃ (H : Matrix ι ι ℂ), H.IsHermitian ∧
    ∃ (m : ℕ) (F : Fin m → Matrix ι ι ℂ), L = gkslLindbladian H Finset.univ F

/-- Characterization of `IsLindbladian`. -/
theorem isLindbladian_iff {L : Superop ι} :
    IsLindbladian L ↔
      ∃ (H : Matrix ι ι ℂ), H.IsHermitian ∧
        ∃ (m : ℕ) (F : Fin m → Matrix ι ι ℂ), L = gkslLindbladian H Finset.univ F :=
  Iff.rfl

/-- Predicate asserting that a superoperator is a purely dissipative Lindbladian
(zero Hamiltonian term, Eq. `dlm`). -/
def IsPurelyDissipativeLindbladian (L : Superop ι) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Matrix ι ι ℂ), L = pureDissipativeLindbladian Finset.univ F

/-- Characterization of `IsPurelyDissipativeLindbladian`. -/
theorem isPurelyDissipativeLindbladian_iff {L : Superop ι} :
    IsPurelyDissipativeLindbladian L ↔
      ∃ (m : ℕ) (F : Fin m → Matrix ι ι ℂ), L = pureDissipativeLindbladian Finset.univ F :=
  Iff.rfl

/-- Every purely dissipative Lindbladian is a GKSL Lindbladian. -/
theorem IsPurelyDissipativeLindbladian.isLindbladian {L : Superop ι}
    (hL : IsPurelyDissipativeLindbladian L) : IsLindbladian L := by
  rcases hL with ⟨m, F, rfl⟩
  refine ⟨0, Matrix.isHermitian_zero, m, F, ?_⟩
  simp [gkslLindbladian, hamiltonianSuperop_zero]

/-- Any Hermitian Hamiltonian generator is a GKSL Lindbladian. -/
theorem isLindbladian_hamiltonianSuperop {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsLindbladian (hamiltonianSuperop H) := by
  refine ⟨H, hH, 0, Fin.elim0, ?_⟩
  simp [gkslLindbladian, pureDissipativeLindbladian]

/-- Any single-jump dissipator is a purely dissipative Lindbladian. -/
theorem isPurelyDissipative_dissipator (F : Matrix ι ι ℂ) :
    IsPurelyDissipativeLindbladian (dissipator F) :=
  ⟨1, fun _ ↦ F, by simp [pureDissipativeLindbladian]⟩

/-- Nonnegative real multiples of GKSL Lindbladians are GKSL Lindbladians. -/
theorem isLindbladian_smul {L : Superop ι} (hL : IsLindbladian L) {c : ℝ} (hc : 0 ≤ c) :
    IsLindbladian (c • L) := by
  rcases hL with ⟨H, hH, m, F, rfl⟩
  refine ⟨(c : ℂ) • H, ?_, m, fun j ↦ (Real.sqrt c : ℂ) • F j, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  · simp only [gkslLindbladian, smul_add, hamiltonianSuperop_real_smul, pureDissipativeLindbladian,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dissipator_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c),
      Real.sq_sqrt hc]

/-- Any finite-index GKSL Lindbladian satisfies `IsLindbladian`. -/
theorem isLindbladian_gksl {α : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (s : Finset α) (F : α → Matrix ι ι ℂ) :
    IsLindbladian (gkslLindbladian H s F) := by
  classical
  let e := s.equivFin
  refine ⟨H, hH, s.card, fun k ↦ F (e.symm k).1, ?_⟩
  simp only [gkslLindbladian, pureDissipativeLindbladian]
  congr 1
  exact (Finset.sum_coe_sort s (fun x ↦ dissipator (F x))).symm.trans
    (Fintype.sum_equiv e _ _ fun x ↦ by simp)

/-- Unitary Hamiltonian evolution channel `𝒰_t(ρ) = e^{-i t H} ρ e^{i t H}`. -/
noncomputable def unitaryChannel (H : Matrix ι ι ℂ) (t : ℝ) : Superop ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ ↦
        NormedSpace.exp ((-(t : ℂ) * I) • H) * ρ * NormedSpace.exp (((t : ℂ) * I) • H)
      map_add' := fun ρ σ ↦ by simp [mul_add, add_mul]
      map_smul' := fun c ρ ↦ by simp }

/-- Evaluation formula for `unitaryChannel`. -/
theorem unitaryChannel_apply (H : Matrix ι ι ℂ) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    unitaryChannel H t ρ =
      NormedSpace.exp ((-(t : ℂ) * I) • H) * ρ * NormedSpace.exp (((t : ℂ) * I) • H) := by
  simp [unitaryChannel]

/-- The superoperator exponential of `t • ℒ_H` equals the unitary conjugation channel `𝒰_t`. -/
theorem exp_hamiltonianSuperop_eq_unitaryChannel (H : Matrix ι ι ℂ) (t : ℝ) :
    NormedSpace.exp (t • hamiltonianSuperop H) = unitaryChannel H t := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  ext ρ i j
  let g : ℝ → Matrix ι ι ℂ := fun s ↦
    NormedSpace.exp ((-s) • hamiltonianSuperop H) (unitaryChannel H s ρ)
  have hsmul_pos : ∀ u : ℝ, (((u : ℂ) * I) • H) = u • (I • H) := fun u ↦ by
    ext a b
    simp [Complex.real_smul, mul_assoc]
  have hsmul_neg : ∀ u : ℝ, ((-(u : ℂ) * I) • H) = u • ((-I) • H) := fun u ↦ by
    ext a b
    simp [Complex.real_smul, mul_assoc]
  let restL : Superop ι →L[ℝ] (Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) :=
    ContinuousLinearMap.restrictScalarsL ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) ℝ ℝ
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hE : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • hamiltonianSuperop H))
        (-(NormedSpace.exp ((-s) • hamiltonianSuperop H) * hamiltonianSuperop H)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-hamiltonianSuperop H)))
          (NormedSpace.exp (s • (-hamiltonianSuperop H)) * (-hamiltonianSuperop H)) s :=
        hasDerivAt_exp_smul_const (-hamiltonianSuperop H) s
      simpa [smul_neg, neg_smul, mul_neg] using h1
    have hE_real :
        HasDerivAt (fun u : ℝ ↦ restL (NormedSpace.exp ((-u) • hamiltonianSuperop H)))
          (restL (-(NormedSpace.exp ((-s) • hamiltonianSuperop H) * hamiltonianSuperop H))) s := by
      simpa [Function.comp_def] using (restL.hasFDerivAt.comp s hE.hasFDerivAt).hasDerivAt
    have hL : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-(u : ℂ) * I) • H))
        (NormedSpace.exp ((-(s : ℂ) * I) • H) * ((-I) • H)) s := by
      have h1 := hasDerivAt_exp_smul_const ((-I) • H) s
      simpa only [← hsmul_neg] using h1
    have hR : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((u : ℂ) * I) • H))
        (NormedSpace.exp (((s : ℂ) * I) • H) * (I • H)) s := by
      have h1 := hasDerivAt_exp_smul_const (I • H) s
      simpa only [← hsmul_pos] using h1
    have hU : HasDerivAt (fun u : ℝ ↦ unitaryChannel H u ρ)
        (hamiltonianSuperop H (unitaryChannel H s ρ)) s := by
      have hprod := (hL.mul (hasDerivAt_const s ρ)).mul hR
      have hcomm :
          NormedSpace.exp ((-(s : ℂ) * I) • H) * ((-I) • H) =
            ((-I) • H) * NormedSpace.exp ((-(s : ℂ) * I) • H) := by
        have hc : Commute ((-(s : ℂ) * I) • H) ((-I) • H) := by
          change ((-(s : ℂ) * I) • H) * ((-I) • H) = ((-I) • H) * ((-(s : ℂ) * I) • H)
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
        exact hc.exp_left
      have halg :
          hamiltonianSuperop H (unitaryChannel H s ρ) =
          (NormedSpace.exp ((-(s : ℂ) * I) • H) * ((-I) • H) * ρ +
              NormedSpace.exp ((-(s : ℂ) * I) • H) * 0) * NormedSpace.exp (((s : ℂ) * I) • H) +
            NormedSpace.exp ((-(s : ℂ) * I) • H) * ρ *
              (NormedSpace.exp (((s : ℂ) * I) • H) * (I • H)) := by
        rw [hcomm, mul_zero, add_zero, unitaryChannel_apply, hamiltonianSuperop_apply]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_smul, smul_add,
          smul_neg, neg_neg, sub_eq_add_neg, neg_mul]
      rw [halg]
      exact hprod
    have hclm := hE_real.clm_apply hU
    have hzero :
        (0 : Matrix ι ι ℂ) =
          (restL (-(NormedSpace.exp ((-s) • hamiltonianSuperop H) * hamiltonianSuperop H)))
            (unitaryChannel H s ρ) +
          (restL (NormedSpace.exp ((-s) • hamiltonianSuperop H)))
            (hamiltonianSuperop H (unitaryChannel H s ρ)) := by
      change (0 : Matrix ι ι ℂ) =
        -(NormedSpace.exp ((-s) • hamiltonianSuperop H)
            (hamiltonianSuperop H (unitaryChannel H s ρ))) +
          NormedSpace.exp ((-s) • hamiltonianSuperop H)
            (hamiltonianSuperop H (unitaryChannel H s ρ))
      abel
    rw [hzero]
    exact hclm
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hg0 : g 0 = ρ := by
    simp [g, unitaryChannel_apply]
  have hgt : NormedSpace.exp (t • hamiltonianSuperop H) (g t) = unitaryChannel H t ρ := by
    have hmul : NormedSpace.exp (t • hamiltonianSuperop H) *
        NormedSpace.exp ((-t) • hamiltonianSuperop H) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right rfl _) _)]
      simp
    have happly :
        (NormedSpace.exp (t • hamiltonianSuperop H) *
          NormedSpace.exp ((-t) • hamiltonianSuperop H)) (unitaryChannel H t ρ) =
        unitaryChannel H t ρ := by rw [hmul]; rfl
    exact happly
  have hEq : NormedSpace.exp (t • hamiltonianSuperop H) ρ = unitaryChannel H t ρ := by
    calc NormedSpace.exp (t • hamiltonianSuperop H) ρ
        = NormedSpace.exp (t • hamiltonianSuperop H) (g 0) := by rw [hg0]
      _ = NormedSpace.exp (t • hamiltonianSuperop H) (g t) := by rw [← hconst]
      _ = unitaryChannel H t ρ := hgt
  exact congrFun (congrFun hEq i) j

end SuperoperatorDefinitions

section Stabilization

variable {ι : Type*} [Fintype ι]

/-- Ancilla stabilization `Φ ⊗ id_ι` acting on `Matrix (ι × ι) (ι × ι) ℂ` blockwise on the first
register. -/
noncomputable def stabilize (Φ : Superop ι) : Superop (ι × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ Matrix.of fun p q ↦ Φ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1
      map_add' := fun X Y ↦ by
        ext p q
        have h : (Matrix.of fun a b ↦ (X + Y) (a, p.2) (b, q.2)) =
            (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) +
            (Matrix.of fun a b ↦ Y (a, p.2) (b, q.2)) := rfl
        rw [Matrix.of_apply, h, map_add, Matrix.add_apply, Matrix.add_apply, Matrix.of_apply,
          Matrix.of_apply]
      map_smul' := fun c X ↦ by
        ext p q
        have h : (Matrix.of fun a b ↦ (c • X) (a, p.2) (b, q.2)) =
            c • (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) := rfl
        rw [RingHom.id_apply, Matrix.of_apply, h, map_smul, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.of_apply] }

/-- Evaluation formula for `stabilize`. -/
theorem stabilize_apply (Φ : Superop ι) (X : Matrix (ι × ι) (ι × ι) ℂ) (p q : ι × ι) :
    stabilize Φ X p q = Φ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1 := by
  simp [stabilize]

/-- Stabilization of the zero superoperator is zero. -/
theorem stabilize_zero : stabilize (0 : Superop ι) = 0 := by
  ext X p q; simp [stabilize_apply]

/-- Stabilization of the identity superoperator is the identity. -/
theorem stabilize_one : stabilize (1 : Superop ι) = 1 := by
  ext X p q; simp [stabilize_apply]

/-- Additivity of `stabilize`. -/
theorem stabilize_add (Φ Ψ : Superop ι) :
    stabilize (Φ + Ψ) = stabilize Φ + stabilize Ψ := by
  ext X p q; simp [stabilize_apply]

/-- Subtraction linearity of `stabilize`. -/
theorem stabilize_sub (Φ Ψ : Superop ι) :
    stabilize (Φ - Ψ) = stabilize Φ - stabilize Ψ := by
  ext X p q; simp [stabilize_apply]

/-- Negation linearity of `stabilize`. -/
theorem stabilize_neg (Φ : Superop ι) : stabilize (-Φ) = -stabilize Φ := by
  ext X p q; simp [stabilize_apply]

/-- Complex scalar linearity of `stabilize`. -/
theorem stabilize_smul (c : ℂ) (Φ : Superop ι) : stabilize (c • Φ) = c • stabilize Φ := by
  ext X p q; simp [stabilize_apply]

/-- Real scalar linearity of `stabilize`. -/
theorem stabilize_real_smul (r : ℝ) (Φ : Superop ι) : stabilize (r • Φ) = r • stabilize Φ := by
  ext X p q; simp [stabilize_apply]

/-- Multiplicativity of `stabilize` under superoperator composition. -/
theorem stabilize_mul (Φ Ψ : Superop ι) : stabilize (Φ * Ψ) = stabilize Φ * stabilize Ψ := by
  ext X p q
  change stabilize (Φ * Ψ) X p q = stabilize Φ (stabilize Ψ X) p q
  rw [stabilize_apply, stabilize_apply]
  change Φ (Ψ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2))) p.1 q.1 =
    Φ (Matrix.of fun a b ↦ stabilize Ψ X (a, p.2) (b, q.2)) p.1 q.1
  congr 1

/-- Finite-sum linearity of `stabilize`. -/
theorem stabilize_sum {α : Type*} (s : Finset α) (Φ : α → Superop ι) :
    stabilize (∑ j ∈ s, Φ j) = ∑ j ∈ s, stabilize (Φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stabilize_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, stabilize_add, ih, Finset.sum_insert ha]

/-- `stabilize` as a ring homomorphism on superoperators. -/
noncomputable def stabilizeHom : Superop ι →+* Superop (ι × ι) where
  toFun := stabilize
  map_one' := stabilize_one
  map_mul' := stabilize_mul
  map_zero' := stabilize_zero
  map_add' := stabilize_add

/-- Action of `stabilize Φ` on Kronecker product matrices `A ⊗ₖ B`. -/
theorem stabilize_kronecker (Φ : Superop ι) (A B : Matrix ι ι ℂ) :
    stabilize Φ (A ⊗ₖ B) = (Φ A) ⊗ₖ B := by
  ext p q
  have hblock : (Matrix.of fun a b ↦ (A ⊗ₖ B) (a, p.2) (b, q.2)) = B p.2 q.2 • A := by
    ext a b
    simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [stabilize_apply, hblock, map_smul, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    mul_comm]

end Stabilization

section DiamondNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `stabilize` as a continuous `ℂ`-linear map on `L²`-operator-normed superoperators. -/
noncomputable def stabilizeCLM : Superop ι →L[ℂ] Superop (ι × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := stabilize
      map_add' := stabilize_add
      map_smul' := stabilize_smul }

/-- Stabilization of `hamiltonianSuperop H` equals `hamiltonianSuperop (H ⊗ₖ 1)`. -/
theorem stabilize_hamiltonianSuperop (H : Matrix ι ι ℂ) :
    stabilize (hamiltonianSuperop H) = hamiltonianSuperop (H ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  ext X p q
  simp only [stabilize_apply, hamiltonianSuperop_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Stabilization of `dissipator F` equals `dissipator (F ⊗ₖ 1)`. -/
theorem stabilize_dissipator (F : Matrix ι ι ℂ) :
    stabilize (dissipator F) = dissipator (F ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  ext X p q
  have hkron_conj : (F ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ = Fᴴ ⊗ₖ (1 : Matrix ι ι ℂ) := by
    ext a b
    by_cases h : a.2 = b.2 <;>
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h, eq_comm]
  have hkron_mul : (F ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ * (F ⊗ₖ (1 : Matrix ι ι ℂ)) =
      (Fᴴ * F) ⊗ₖ (1 : Matrix ι ι ℂ) := by
    rw [hkron_conj, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [stabilize_apply, dissipator_apply, dissipator_apply, hkron_mul, hkron_conj]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Stabilization of a GKSL Lindbladian is a GKSL Lindbladian on `ι × ι`. -/
theorem stabilize_gkslLindbladian {α : Type*} (H : Matrix ι ι ℂ) (s : Finset α)
    (F : α → Matrix ι ι ℂ) :
    stabilize (gkslLindbladian H s F) =
      gkslLindbladian (H ⊗ₖ (1 : Matrix ι ι ℂ)) s (fun j ↦ F j ⊗ₖ (1 : Matrix ι ι ℂ)) := by
  simp only [gkslLindbladian, pureDissipativeLindbladian, stabilize_add,
    stabilize_hamiltonianSuperop, stabilize_sum, stabilize_dissipator]

/-- Stabilization commutes with the GKSL semigroup exponential. -/
theorem stabilize_exp_gkslLindbladian {α : Type*} (H : Matrix ι ι ℂ) (s : Finset α)
    (F : α → Matrix ι ι ℂ) (t : ℝ) :
    stabilize (NormedSpace.exp (t • gkslLindbladian H s F)) =
      NormedSpace.exp
        (t • gkslLindbladian (H ⊗ₖ (1 : Matrix ι ι ℂ)) s (fun j ↦ F j ⊗ₖ (1 : Matrix ι ι ℂ))) := by
  let _ : NormedAlgebra ℚ (Superop ι) := superopNormedAlgebraRat
  rw [show stabilize (NormedSpace.exp (t • gkslLindbladian H s F)) =
        NormedSpace.exp (stabilize (t • gkslLindbladian H s F)) from
      NormedSpace.map_exp stabilizeHom stabilizeCLM.continuous (t • gkslLindbladian H s F),
    stabilize_real_smul, stabilize_gkslLindbladian]

/-- The Watrous diamond norm `‖Φ‖_◇ = sup { ‖(Φ ⊗ id)(X)‖₁ | ‖X‖₁ ≤ 1 }` (Eq. `uerr`, `daml`). -/
noncomputable def diamondNorm (Φ : Superop ι) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧ r = (stabilize Φ X).traceNorm }

/-- The defining set of `diamondNorm Φ` is bounded above. -/
theorem diamondNorm_bddAbove (Φ : Superop ι) :
    BddAbove
      { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
        X.traceNorm ≤ 1 ∧ r = (stabilize Φ X).traceNorm } := by
  refine ⟨(Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ‖, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  calc (stabilize Φ X).traceNorm
      ≤ (Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ X‖ := traceNorm_le_card_mul_l2OpNorm _
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (‖stabilize Φ‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left ((stabilize Φ).le_opNorm X) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (‖stabilize Φ‖ * 1) := by
        gcongr
        exact (l2OpNorm_le_traceNorm X).trans hX
    _ = (Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ‖ := by ring

/-- Nonnegativity of `diamondNorm`. -/
theorem diamondNorm_nonneg (Φ : Superop ι) : 0 ≤ diamondNorm Φ := by
  have hmem : (0 : ℝ) ∈
      { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧
        r = (stabilize Φ X).traceNorm } :=
    ⟨0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩
  exact le_csSup (diamondNorm_bddAbove Φ) hmem

/-- Evaluation bound for `diamondNorm` on the trace-norm unit ball. -/
theorem traceNorm_stabilize_le_of_traceNorm_le_one (Φ : Superop ι)
    {X : Matrix (ι × ι) (ι × ι) ℂ} (hX : X.traceNorm ≤ 1) :
    (stabilize Φ X).traceNorm ≤ diamondNorm Φ :=
  le_csSup (diamondNorm_bddAbove Φ) ⟨X, hX, rfl⟩

/-- Upper-bound characterization of `diamondNorm Φ ≤ c`. -/
theorem diamondNorm_le_iff {Φ : Superop ι} {c : ℝ} :
    diamondNorm Φ ≤ c ↔
      ∀ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 → (stabilize Φ X).traceNorm ≤ c := by
  constructor
  · intro h X hX
    exact (traceNorm_stabilize_le_of_traceNorm_le_one Φ hX).trans h
  · intro h
    refine csSup_le ⟨0, ⟨0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩⟩ ?_
    rintro r ⟨X, hX, rfl⟩
    exact h X hX

/-- Homogeneous trace-norm bound `‖(Φ ⊗ id)(X)‖₁ ≤ ‖Φ‖_◇ ‖X‖₁`. -/
theorem traceNorm_stabilize_le (Φ : Superop ι) (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (stabilize Φ X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  by_cases hX : X.traceNorm = 0
  · have hX0 : X = 0 := (Matrix.traceNorm_eq_zero_iff X).mp hX
    simp [hX0, Matrix.traceNorm_zero]
  · have hpos : 0 < X.traceNorm := lt_of_le_of_ne (Matrix.traceNorm_nonneg X) (Ne.symm hX)
    let Y : Matrix (ι × ι) (ι × ι) ℂ := ((X.traceNorm : ℂ)⁻¹) • X
    have hY : Y.traceNorm ≤ 1 := by
      simp only [Y, Matrix.traceNorm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hX, le_refl]
    have hbound := traceNorm_stabilize_le_of_traceNorm_le_one Φ hY
    have hscale : (stabilize Φ Y).traceNorm = X.traceNorm⁻¹ * (stabilize Φ X).traceNorm := by
      simp [Y, Matrix.traceNorm_smul, Real.norm_of_nonneg hpos.le]
    rw [hscale] at hbound
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hpos).mp hbound

/-- The diamond norm of the zero superoperator is zero. -/
theorem diamondNorm_zero : diamondNorm (0 : Superop ι) = 0 :=
  le_antisymm (diamondNorm_le_iff.mpr fun X _ ↦ by
    simp [stabilize_zero, Matrix.traceNorm_zero]) (diamondNorm_nonneg 0)

/-- The diamond norm of the identity superoperator is at most `1`. -/
theorem diamondNorm_one_le : diamondNorm (1 : Superop ι) ≤ 1 :=
  diamondNorm_le_iff.mpr fun X hX ↦ by simpa [stabilize_one] using hX

/-- Symmetry under negation `‖-Φ‖_◇ = ‖Φ‖_◇`. -/
theorem diamondNorm_neg (Φ : Superop ι) : diamondNorm (-Φ) = diamondNorm Φ := by
  refine le_antisymm ?_ ?_
  · refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
    rw [stabilize_neg]
    change (-stabilize Φ X).traceNorm ≤ diamondNorm Φ
    rw [Matrix.traceNorm_neg]
    exact traceNorm_stabilize_le_of_traceNorm_le_one Φ hX
  · refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
    have h := traceNorm_stabilize_le_of_traceNorm_le_one (-Φ) hX
    rw [stabilize_neg] at h
    change (-stabilize Φ X).traceNorm ≤ diamondNorm (-Φ) at h
    rwa [Matrix.traceNorm_neg] at h

/-- Triangle inequality for the diamond norm. -/
theorem diamondNorm_add_le (Φ Ψ : Superop ι) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  rw [stabilize_add]
  change (stabilize Φ X + stabilize Ψ X).traceNorm ≤ diamondNorm Φ + diamondNorm Ψ
  exact (Matrix.traceNorm_add_le _ _).trans
    (add_le_add (traceNorm_stabilize_le_of_traceNorm_le_one Φ hX)
      (traceNorm_stabilize_le_of_traceNorm_le_one Ψ hX))

/-- Subadditivity for differences in diamond norm. -/
theorem diamondNorm_sub_le (Φ Ψ : Superop ι) :
    diamondNorm (Φ - Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [sub_eq_add_neg, ← diamondNorm_neg Ψ]
  exact diamondNorm_add_le Φ (-Ψ)

/-- Metric triangle inequality for `diamondNorm`. -/
theorem diamondNorm_sub_triangle (Φ Ψ Ξ : Superop ι) :
    diamondNorm (Φ - Ξ) ≤ diamondNorm (Φ - Ψ) + diamondNorm (Ψ - Ξ) := by
  have h : Φ - Ξ = (Φ - Ψ) + (Ψ - Ξ) := by abel
  rw [h]
  exact diamondNorm_add_le _ _

/-- Finite-sum triangle inequality for `diamondNorm`. -/
theorem diamondNorm_sum_le {α : Type*} (s : Finset α) (Φ : α → Superop ι) :
    diamondNorm (∑ j ∈ s, Φ j) ≤ ∑ j ∈ s, diamondNorm (Φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diamondNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (diamondNorm_add_le _ _).trans (add_le_add_right ih (diamondNorm (Φ a)))

/-- Complex scalar homogeneity of `diamondNorm`. -/
theorem diamondNorm_smul (c : ℂ) (Φ : Superop ι) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  by_cases hc : c = 0
  · simp [hc, diamondNorm_zero]
  · refine le_antisymm ?_ ?_
    · refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
      rw [stabilize_smul]
      change (c • stabilize Φ X).traceNorm ≤ ‖c‖ * diamondNorm Φ
      rw [Matrix.traceNorm_smul]
      exact mul_le_mul_of_nonneg_left (traceNorm_stabilize_le_of_traceNorm_le_one Φ hX)
        (norm_nonneg c)
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
      rw [le_div_iff₀' hcpos]
      have h := traceNorm_stabilize_le_of_traceNorm_le_one (c • Φ) hX
      rw [stabilize_smul] at h
      change (c • stabilize Φ X).traceNorm ≤ diamondNorm (c • Φ) at h
      rwa [Matrix.traceNorm_smul] at h

/-- Real scalar homogeneity of `diamondNorm`. -/
theorem diamondNorm_real_smul (r : ℝ) (Φ : Superop ι) :
    diamondNorm (r • Φ) = |r| * diamondNorm Φ := by
  have h : r • Φ = (r : ℂ) • Φ := by
    ext X i j; simp [Complex.real_smul]
  rw [h, diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Submultiplicativity of the diamond norm under superoperator composition. -/
theorem diamondNorm_mul_le (Φ Ψ : Superop ι) :
    diamondNorm (Φ * Ψ) ≤ diamondNorm Φ * diamondNorm Ψ := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  rw [stabilize_mul]
  change (stabilize Φ (stabilize Ψ X)).traceNorm ≤ diamondNorm Φ * diamondNorm Ψ
  calc (stabilize Φ (stabilize Ψ X)).traceNorm
      ≤ diamondNorm Φ * (stabilize Ψ X).traceNorm := traceNorm_stabilize_le Φ _
    _ ≤ diamondNorm Φ * diamondNorm Ψ :=
        mul_le_mul_of_nonneg_left (traceNorm_stabilize_le_of_traceNorm_le_one Ψ hX)
          (diamondNorm_nonneg Φ)

/-- Power bound `‖Φⁿ‖_◇ ≤ ‖Φ‖_◇ⁿ`. -/
theorem diamondNorm_pow_le (Φ : Superop ι) (n : ℕ) :
    diamondNorm (Φ ^ n) ≤ diamondNorm Φ ^ n := by
  induction n with
  | zero => simpa [pow_zero] using diamondNorm_one_le (ι := ι)
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (diamondNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (diamondNorm_nonneg Φ))

/-- Tensoring with a rank-one basis projector preserves the trace norm. -/
theorem traceNorm_kronecker_single (A : Matrix ι ι ℂ) (i₀ : ι) :
    (A ⊗ₖ Matrix.single i₀ i₀ (1 : ℂ)).traceNorm = A.traceNorm := by
  let V : Matrix (ι × ι) ι ℂ := Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = i₀ then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    have hinner : ∀ a : ι,
        (∑ b : ι, star (if a = j ∧ b = i₀ then (1 : ℂ) else 0) *
          if a = k ∧ b = i₀ then 1 else 0) =
        if a = j ∧ a = k then 1 else 0 := fun a ↦ by
      rw [Finset.sum_eq_single i₀]
      · by_cases hj : a = j <;> by_cases hk : a = k <;> simp [hj, hk]
      · intro b _ hbi
        simp [hbi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₀))
    simp only [hinner]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k <;> simp [hjk]
    · intro a _ haj
      simp [haj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hconj : V * A * Vᴴ = A ⊗ₖ Matrix.single i₀ i₀ (1 : ℂ) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases hp : p.2 = i₀ <;> by_cases hq : q.2 = i₀
    · simp [hp, hq]
    · have hq' : i₀ ≠ q.2 := Ne.symm hq
      simp [hp, hq, hq']
    · have hp' : i₀ ≠ p.2 := Ne.symm hp
      simp [hp, hq, hp']
    · have hp' : i₀ ≠ p.2 := Ne.symm hp
      have hq' : i₀ ≠ q.2 := Ne.symm hq
      simp [hp, hq, hp', hq']
  rw [← hconj]
  exact Matrix.traceNorm_isometry_conj hV A

/-- The diamond norm dominates the trace-norm output on any single-system matrix. -/
theorem traceNorm_apply_le_diamondNorm (Φ : Superop ι) (A : Matrix ι ι ℂ) :
    (Φ A).traceNorm ≤ diamondNorm Φ * A.traceNorm := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have h1 := traceNorm_stabilize_le Φ (A ⊗ₖ Matrix.single i₀ i₀ (1 : ℂ))
    rwa [stabilize_kronecker, traceNorm_kronecker_single, traceNorm_kronecker_single] at h1
  · have hA0 : A = 0 := by ext i; exact False.elim (hne ⟨i⟩)
    simp [hA0, Matrix.traceNorm_zero]

/-- Definiteness of `diamondNorm`. -/
theorem diamondNorm_eq_zero_iff (Φ : Superop ι) : diamondNorm Φ = 0 ↔ Φ = 0 := by
  constructor
  · intro h
    ext A i j
    have hA : (Φ A).traceNorm ≤ 0 := by
      simpa [h] using traceNorm_apply_le_diamondNorm Φ A
    have h0 : Φ A = 0 := (Matrix.traceNorm_eq_zero_iff _).mp
      (le_antisymm hA (Matrix.traceNorm_nonneg _))
    simp [h0]
  · rintro rfl
    exact diamondNorm_zero

/-- Explicit upper bound `‖Φ‖_◇ ≤ (card ι)² * ‖stabilize Φ‖`. -/
theorem diamondNorm_le_card_sq_mul_opNorm_stabilize (Φ : Superop ι) :
    diamondNorm Φ ≤ (Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ‖ := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  calc (stabilize Φ X).traceNorm
      ≤ (Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ X‖ := traceNorm_le_card_mul_l2OpNorm _
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (‖stabilize Φ‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left ((stabilize Φ).le_opNorm X) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (‖stabilize Φ‖ * 1) := by
        gcongr
        exact (l2OpNorm_le_traceNorm X).trans hX
    _ = (Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ‖ := by ring

/-- Equivalence bound between `diamondNorm` and the `L²`-induced operator norm on `Superop ι`. -/
theorem diamondNorm_le_const_mul_opNorm (Φ : Superop ι) :
    diamondNorm Φ ≤ ((Fintype.card (ι × ι) : ℝ) * ‖stabilizeCLM (ι := ι)‖) * ‖Φ‖ := by
  calc diamondNorm Φ ≤ (Fintype.card (ι × ι) : ℝ) * ‖stabilize Φ‖ :=
        diamondNorm_le_card_sq_mul_opNorm_stabilize Φ
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (‖stabilizeCLM (ι := ι)‖ * ‖Φ‖) :=
        mul_le_mul_of_nonneg_left (stabilizeCLM.le_opNorm Φ) (Nat.cast_nonneg _)
    _ = ((Fintype.card (ι × ι) : ℝ) * ‖stabilizeCLM (ι := ι)‖) * ‖Φ‖ := by ring

/-- Reverse equivalence bound `‖Φ‖ ≤ (card ι) * ‖Φ‖_◇`. -/
theorem opNorm_le_card_mul_diamondNorm (Φ : Superop ι) :
    ‖Φ‖ ≤ (Fintype.card ι : ℝ) * diamondNorm Φ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _)
    (diamondNorm_nonneg Φ)) fun A ↦ ?_
  calc ‖Φ A‖ ≤ (Φ A).traceNorm := l2OpNorm_le_traceNorm _
    _ ≤ diamondNorm Φ * A.traceNorm := traceNorm_apply_le_diamondNorm Φ A
    _ ≤ diamondNorm Φ * ((Fintype.card ι : ℝ) * ‖A‖) :=
        mul_le_mul_of_nonneg_left (traceNorm_le_card_mul_l2OpNorm A) (diamondNorm_nonneg Φ)
    _ = (Fintype.card ι : ℝ) * diamondNorm Φ * ‖A‖ := by ring

/-- Continuity of `diamondNorm` on `Superop ι`. -/
theorem continuous_diamondNorm : Continuous (diamondNorm (ι := ι)) := by
  refine Metric.continuous_iff.mpr fun Φ ε hε ↦ ?_
  set K : ℝ := (Fintype.card (ι × ι) : ℝ) * ‖stabilizeCLM (ι := ι)‖ + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun Ψ hΨ ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff : |diamondNorm Ψ - diamondNorm Φ| ≤ diamondNorm (Ψ - Φ) := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 := diamondNorm_add_le (Ψ - Φ) Φ
      rw [sub_add_cancel] at h1
      linarith
    · have h2 := diamondNorm_add_le (Φ - Ψ) Ψ
      rw [sub_add_cancel] at h2
      have hsym : diamondNorm (Φ - Ψ) = diamondNorm (Ψ - Φ) := by
        rw [← diamondNorm_neg (Ψ - Φ), neg_sub]
      linarith
  calc |diamondNorm Ψ - diamondNorm Φ|
      ≤ diamondNorm (Ψ - Φ) := hdiff
    _ ≤ ((Fintype.card (ι × ι) : ℝ) * ‖stabilizeCLM (ι := ι)‖) * ‖Ψ - Φ‖ :=
        diamondNorm_le_const_mul_opNorm (Ψ - Φ)
    _ ≤ K * ‖Ψ - Φ‖ := by
        gcongr
        linarith
    _ = K * dist Ψ Φ := by rw [dist_eq_norm]
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hΨ hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Explicit diamond-norm bound `‖𝒟_A‖_◇ ≤ 2 ‖A‖²` for a single-jump dissipator (App. A,
`main.tex:284`). -/
theorem diamondNorm_dissipator_le (A : Matrix ι ι ℂ) :
    diamondNorm (dissipator A) ≤ 2 * ‖A‖ ^ 2 := by
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  rw [stabilize_dissipator, dissipator_apply]
  set B : Matrix (ι × ι) (ι × ι) ℂ := A ⊗ₖ (1 : Matrix ι ι ℂ)
  have hX0 : 0 ≤ X.traceNorm := Matrix.traceNorm_nonneg X
  have hB : ‖B‖ ≤ ‖A‖ := l2OpNorm_kronecker_one_le A
  have hBh : ‖Bᴴ‖ ≤ ‖A‖ := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hBhB : ‖Bᴴ * B‖ ≤ ‖A‖ ^ 2 := by
    rw [sq]
    exact (Matrix.l2_opNorm_mul Bᴴ B).trans (mul_le_mul hBh hB (norm_nonneg B) (norm_nonneg A))
  have h1 : (B * X * Bᴴ).traceNorm ≤ ‖A‖ ^ 2 := by
    calc (B * X * Bᴴ).traceNorm
        ≤ (B * X).traceNorm * ‖Bᴴ‖ := traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
      _ ≤ (‖B‖ * X.traceNorm) * ‖Bᴴ‖ :=
          mul_le_mul_of_nonneg_right (traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _) (norm_nonneg _)
      _ ≤ (‖A‖ * 1) * ‖A‖ := by gcongr
      _ = ‖A‖ ^ 2 := by ring
  have h2 : (Bᴴ * B * X).traceNorm ≤ ‖A‖ ^ 2 := by
    calc (Bᴴ * B * X).traceNorm
        ≤ ‖Bᴴ * B‖ * X.traceNorm := traceNorm_mul_le_l2OpNorm_mul_traceNorm _ _
      _ ≤ ‖A‖ ^ 2 * 1 := by gcongr
      _ = ‖A‖ ^ 2 := mul_one _
  have h3 : (X * (Bᴴ * B)).traceNorm ≤ ‖A‖ ^ 2 := by
    calc (X * (Bᴴ * B)).traceNorm
        ≤ X.traceNorm * ‖Bᴴ * B‖ := traceNorm_mul_le_traceNorm_mul_l2OpNorm _ _
      _ ≤ 1 * ‖A‖ ^ 2 := by gcongr
      _ = ‖A‖ ^ 2 := one_mul _
  have hhalf : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by simp
  calc (B * X * Bᴴ - (2⁻¹ : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))).traceNorm
      = (B * X * Bᴴ + -((2⁻¹ : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)))).traceNorm := by
          rw [sub_eq_add_neg]
    _ ≤ (B * X * Bᴴ).traceNorm + (-((2⁻¹ : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)))).traceNorm :=
          Matrix.traceNorm_add_le _ _
    _ = (B * X * Bᴴ).traceNorm + 2⁻¹ * (Bᴴ * B * X + X * (Bᴴ * B)).traceNorm := by
          rw [Matrix.traceNorm_neg, Matrix.traceNorm_smul, hhalf]
    _ ≤ ‖A‖ ^ 2 + 2⁻¹ * ((Bᴴ * B * X).traceNorm + (X * (Bᴴ * B)).traceNorm) := by
          gcongr
          exact Matrix.traceNorm_add_le _ _
    _ ≤ ‖A‖ ^ 2 + 2⁻¹ * (‖A‖ ^ 2 + ‖A‖ ^ 2) := by gcongr
    _ = 2 * ‖A‖ ^ 2 := by ring

/-- Diamond-norm bound on a Bochner interval integral of continuous superoperators via unitary
trace duality. -/
theorem diamondNorm_intervalIntegral_le {f : ℝ → Superop ι} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    diamondNorm (∫ s in a..b, f s) ≤ ∫ s in a..b, diamondNorm (f s) := by
  let _ : FiniteDimensional ℝ (Superop ι) := FiniteDimensional.trans ℝ ℂ (Superop ι)
  have hf_int : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable_of_Icc hab
  have hnorm_cont : ContinuousOn (fun s ↦ diamondNorm (f s)) (Set.Icc a b) :=
    continuous_diamondNorm.comp_continuousOn hf
  have hnorm_int : IntervalIntegrable (fun s ↦ diamondNorm (f s)) MeasureTheory.volume a b :=
    hnorm_cont.intervalIntegrable_of_Icc hab
  refine diamondNorm_le_iff.mpr fun X hX ↦ ?_
  obtain ⟨U, hU, hUeq, _⟩ := (stabilize (∫ s in a..b, f s) X).traceNorm_eq_max_re_trace
  let ℓ : Superop ι →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Φ ↦ (Uᴴ * stabilize Φ X).trace.re
        map_add' := fun Φ Ψ ↦ by
          simp [stabilize_add, mul_add, Matrix.trace_add]
        map_smul' := fun r Φ ↦ by
          simp [stabilize_real_smul, Complex.real_smul, Matrix.trace_smul] }
  have hℓ_apply : ∀ Φ : Superop ι, ℓ Φ = (Uᴴ * stabilize Φ X).trace.re := fun _ ↦ rfl
  have hcomm : ℓ (∫ s in a..b, f s) = ∫ s in a..b, ℓ (f s) :=
    (ℓ.intervalIntegral_comp_comm hf_int).symm
  have hℓ_int : IntervalIntegrable (fun s ↦ ℓ (f s)) MeasureTheory.volume a b :=
    (ℓ.continuous.comp_continuousOn hf).intervalIntegrable_of_Icc hab
  calc (stabilize (∫ s in a..b, f s) X).traceNorm
      = ℓ (∫ s in a..b, f s) := by rw [hℓ_apply, hUeq]
    _ = ∫ s in a..b, ℓ (f s) := hcomm
    _ ≤ ∫ s in a..b, diamondNorm (f s) := by
        refine intervalIntegral.integral_mono_on hab hℓ_int hnorm_int fun s _ ↦ ?_
        rw [hℓ_apply]
        exact (Matrix.re_trace_conjTranspose_mul_le_traceNorm (stabilize (f s) X) U hU).trans
          (traceNorm_stabilize_le_of_traceNorm_le_one (f s) hX)

/-- Exponential growth bound `‖exp L‖_◇ ≤ exp ‖L‖_◇`. -/
theorem diamondNorm_exp_le (L : Superop ι) :
    diamondNorm (NormedSpace.exp L) ≤ Real.exp (diamondNorm L) := by
  have htsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ : ℝ) • L ^ k) (NormedSpace.exp L) := by
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) L
  have hpartial : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • L ^ k)
      Filter.atTop (nhds (NormedSpace.exp L)) := htsum.tendsto_sum_nat
  have hdn : Filter.Tendsto
      (fun N : ℕ ↦ diamondNorm (∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • L ^ k))
      Filter.atTop (nhds (diamondNorm (NormedSpace.exp L))) :=
    (continuous_diamondNorm.tendsto _).comp hpartial
  have hexp : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * diamondNorm L ^ k)
      Filter.atTop (nhds (Real.exp (diamondNorm L))) := by
    have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * diamondNorm L ^ k)
        (Real.exp (diamondNorm L)) := by
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (diamondNorm L)
      rw [← Real.exp_eq_exp_ℝ] at h
      exact h.congr_fun fun k ↦ by simp [smul_eq_mul]
    exact hsum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hdn hexp (Filter.Eventually.of_forall fun N ↦ ?_)
  refine (diamondNorm_sum_le (Finset.range N) _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [diamondNorm_real_smul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (diamondNorm_pow_le L k) (by positivity)

end DiamondNorm

end Papers.arxiv_2604_18533

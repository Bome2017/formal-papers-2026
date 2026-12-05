module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Coe Naig, Stephen A. Fenner, "Parallel
   Repetition in the Two-Player Quantum Cloning Game", arXiv:2608.00930,
   https://arxiv.org/abs/2608.00930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix Operator Norm Foundations for the Quantum Cloning Game

Operator-norm (`Matrix.Norms.L2Operator`) infrastructure used throughout the formalization of
Eli Coe Naig and Stephen A. Fenner, *Parallel Repetition in the Two-Player Quantum Cloning Game*
(`arXiv:2608.00930`):

## Main definitions

* `tensorPi`: `n`-fold indexed tensor (Kronecker) product of matrices on `Fin n → α`.

## Main results

* `l2_opNorm_mul_conjTranspose_self_eq`: Gram-norm identity `‖A * Aᴴ‖ = ‖Aᴴ * A‖` (Section 2).
* `l2_opNorm_isometry_mul_conjTranspose`: `‖J₁ * X * J₂ᴴ‖ = ‖X‖` for isometries `J₁, J₂`
  (Section 3, single-coordinate calculation).
* `l2_opNorm_reindex`, `l2_opNorm_kronecker`, `l2_opNorm_tensorPi`: reindexing invariance and
  multiplicativity of the Euclidean operator norm under Kronecker and `n`-fold tensor products.
* `l2_opNorm_block_le`: **Lemma `lem:norm-matrix`** (Norm-matrix bound): `‖B‖ ≤ ‖N‖` when each
  block satisfies `‖B_{x,y}‖ ≤ N_{x,y}` with `N` entrywise nonnegative.
* `sSup_trace_mul_density_eq_l2_opNorm`: `sup_{ρ} Re(Tr(H ρ)) = ‖H‖` for positive semidefinite
  `H` over density matrices `ρ` (Section 2).
* `l2_opNorm_add_proj_eq_one_add_mul`: `‖P + Q‖ = 1 + ‖P * Q‖` for Hermitian projections `P, Q`
  with `P ≠ 0 ∨ Q ≠ 0` (used in Proposition `prop:challenge-independent`).
-/

public section

namespace Papers.arxiv_2608_00930

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Private Euclidean-space matrix helpers -/

private theorem ofLp_toEuclideanLin {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  rfl

private theorem toEuclideanLin_mul_apply {𝕜 m n l : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype l] [DecidableEq n] [DecidableEq l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) (v : EuclideanSpace 𝕜 l) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.mulVec_mulVec]

private theorem toEuclideanLin_add_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  rw [map_add, LinearMap.add_apply]

private theorem inner_toEuclideanLin_eq_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    ⟪u, A.toEuclideanLin v⟫_𝕜 = ⟪Aᴴ.toEuclideanLin u, v⟫_𝕜 := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private theorem norm_toEuclideanLin_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  exact Matrix.l2_opNorm_mulVec A v

private theorem inner_self_eq_ofReal_norm_sq {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℂ ι) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

/-! ### Basic operator-norm identities: Gram, isometries, unitaries, reindexing -/

theorem l2_opNorm_mul_conjTranspose_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  exact h

theorem l2_opNorm_mul_conjTranspose_self_eq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A * Aᴴ‖ = ‖Aᴴ * A‖ := by
  rw [l2_opNorm_mul_conjTranspose_self, Matrix.l2_opNorm_conjTranspose_mul_self]

theorem l2_opNorm_one_eq {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Matrix n n 𝕜)‖ = 1 := by
  have hle : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hge : 1 ≤ ‖(1 : Matrix n n 𝕜)‖ := by
    obtain ⟨i⟩ := ‹Nonempty n›
    have h := Matrix.norm_apply_le_l2_opNorm (1 : Matrix n n 𝕜) i i
    simpa only [Matrix.one_apply_eq, norm_one] using h
  exact le_antisymm hle hge

theorem l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    {J : Matrix m n 𝕜} (hJ : Jᴴ * J = 1) :
    ‖J‖ ≤ 1 := by
  have hsq : ‖J‖ * ‖J‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hJ]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg J]

/-- Left multiplication by an isometry `J₁` (`J₁ᴴ * J₁ = 1`) and right multiplication by the
adjoint of an isometry `J₂` (`J₂ᴴ * J₂ = 1`) preserve the operator norm (Section 3). -/
theorem l2_opNorm_isometry_mul_conjTranspose {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]
    {J₁ : Matrix m₁ n₁ 𝕜} {J₂ : Matrix m₂ n₂ 𝕜}
    (h₁ : J₁ᴴ * J₁ = 1) (h₂ : J₂ᴴ * J₂ = 1) (X : Matrix n₁ n₂ 𝕜) :
    ‖J₁ * X * J₂ᴴ‖ = ‖X‖ := by
  classical
  have hn1 : ‖J₁‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one h₁
  have hn2 : ‖J₂‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one h₂
  have hn1' : ‖J₁ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hn2' : ‖J₂ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  apply le_antisymm
  · calc ‖J₁ * X * J₂ᴴ‖
      _ ≤ ‖J₁ * X‖ * ‖J₂ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J₁‖ * ‖X‖) * ‖J₂ᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖X‖) * 1 := by gcongr
      _ = ‖X‖ := by ring
  · have hX : X = J₁ᴴ * (J₁ * X * J₂ᴴ) * J₂ := by
      calc X = (1 : Matrix n₁ n₁ 𝕜) * X * (1 : Matrix n₂ n₂ 𝕜) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = (J₁ᴴ * J₁) * X * (J₂ᴴ * J₂) := by rw [h₁, h₂]
        _ = J₁ᴴ * (J₁ * X * J₂ᴴ) * J₂ := by simp only [Matrix.mul_assoc]
    calc ‖X‖
      _ = ‖J₁ᴴ * (J₁ * X * J₂ᴴ) * J₂‖ := congrArg norm hX
      _ ≤ ‖J₁ᴴ * (J₁ * X * J₂ᴴ)‖ * ‖J₂‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖J₁ᴴ‖ * ‖J₁ * X * J₂ᴴ‖) * ‖J₂‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖J₁ * X * J₂ᴴ‖) * 1 := by gcongr
      _ = ‖J₁ * X * J₂ᴴ‖ := by ring

theorem l2_opNorm_unitary_mul {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖U * A‖ = ‖A‖ := by
  have h1 : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h := l2_opNorm_isometry_mul_conjTranspose h1 (J₂ := (1 : Matrix n n 𝕜)) (by simp) A
  simpa using h

theorem l2_opNorm_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    {V : Matrix n n 𝕜} (hV : V ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix m n 𝕜) :
    ‖A * V‖ = ‖A‖ := by
  classical
  have hV' : Vᴴ ∈ Matrix.unitaryGroup n 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hV
  have h2 : (Vᴴ)ᴴ * Vᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV'
  have h := l2_opNorm_isometry_mul_conjTranspose (J₁ := (1 : Matrix m m 𝕜)) (by simp) h2 A
  simpa using h

theorem l2_opNorm_conj_unitary {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ‖Uᴴ * A * U‖ = ‖A‖ := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  rw [l2_opNorm_mul_unitary hU, l2_opNorm_unitary_mul hU']

private theorem l2_opNorm_reindex_le {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n 𝕜) :
    ‖Matrix.reindex e₁ e₂ A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  let v' : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun j => v.ofLp (e₂ j))
  have hv' : ‖v'‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, v']
    exact Equiv.sum_comp e₂ (fun j' => ‖v.ofLp j'‖ ^ 2)
  have hmv : ∀ i' : m',
      ((Matrix.reindex e₁ e₂ A) *ᵥ v.ofLp) i' = (A *ᵥ v'.ofLp) (e₁.symm i') := by
    intro i'
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, v']
    exact (Equiv.sum_comp e₂ (fun j' => A (e₁.symm i') (e₂.symm j') * v.ofLp j')).symm.trans
      (by simp)
  have hnorm : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (Matrix.reindex e₁ e₂ A)) v‖ =
      ‖A.toEuclideanLin v'‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin]
    have h1 : ∀ i' : m',
        ‖((Matrix.reindex e₁ e₂ A) *ᵥ v.ofLp) i'‖ ^ 2 =
          ‖(A *ᵥ v'.ofLp) (e₁.symm i')‖ ^ 2 := fun i' => by rw [hmv i']
    simp_rw [h1]
    exact Equiv.sum_comp e₁.symm (fun i => ‖(A *ᵥ v'.ofLp) i‖ ^ 2)
  rw [hnorm, ← hv']
  exact norm_toEuclideanLin_le A v'

/-- Reindexing rows and columns by bijections preserves the Euclidean operator norm. -/
theorem l2_opNorm_reindex {𝕜 m n m' n' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [DecidableEq n] [DecidableEq n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n 𝕜) :
    ‖Matrix.reindex e₁ e₂ A‖ = ‖A‖ := by
  apply le_antisymm (l2_opNorm_reindex_le e₁ e₂ A)
  have h := l2_opNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A)
  simpa using h

/-! ### Multiplicativity of the operator norm under Kronecker and `n`-fold tensor products -/

private theorem l2_opNorm_kronecker_one_le {𝕜 m₁ n₁ m₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂]
    [DecidableEq n₁] [DecidableEq m₂]
    (A : Matrix m₁ n₁ 𝕜) :
    ‖A ⊗ₖ (1 : Matrix m₂ m₂ 𝕜)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let vk : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (fun i => v.ofLp (i, k))
  have hbound : ‖A.toEuclideanLin vk‖ ≤ ‖A‖ * ‖vk‖ := norm_toEuclideanLin_le A vk
  have hsq : ‖A.toEuclideanLin vk‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖vk‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  simpa only [ofLp_toEuclideanLin, Matrix.kronecker_one_mulVec_apply,
    EuclideanSpace.norm_sq_eq, vk] using hsq

private theorem l2_opNorm_one_kronecker_le {𝕜 m₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq n₂]
    (B : Matrix m₂ n₂ 𝕜) :
    ‖(1 : Matrix m₁ m₁ 𝕜) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let vi : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 (fun k => v.ofLp (i, k))
  have hbound : ‖B.toEuclideanLin vi‖ ≤ ‖B‖ * ‖vi‖ := norm_toEuclideanLin_le B vi
  have hsq : ‖B.toEuclideanLin vi‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖vi‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  simpa only [ofLp_toEuclideanLin, Matrix.one_kronecker_mulVec_apply,
    EuclideanSpace.norm_sq_eq, vi] using hsq

/-- Multiplicativity of the Euclidean operator norm under Kronecker products. -/
theorem l2_opNorm_kronecker {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ 𝕜) (B : Matrix m₂ n₂ 𝕜) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  classical
  by_cases hn1 : Nonempty n₁
  · by_cases hn2 : Nonempty n₂
    · apply le_antisymm
      · have hsplit : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix m₂ m₂ 𝕜)) * ((1 : Matrix n₁ n₁ 𝕜) ⊗ₖ B) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hsplit]
        calc ‖(A ⊗ₖ (1 : Matrix m₂ m₂ 𝕜)) * ((1 : Matrix n₁ n₁ 𝕜) ⊗ₖ B)‖
          _ ≤ ‖A ⊗ₖ (1 : Matrix m₂ m₂ 𝕜)‖ * ‖(1 : Matrix n₁ n₁ 𝕜) ⊗ₖ B‖ :=
            Matrix.l2_opNorm_mul _ _
          _ ≤ ‖A‖ * ‖B‖ := by
            gcongr
            · exact l2_opNorm_kronecker_one_le A
            · exact l2_opNorm_one_kronecker_le B
      · obtain ⟨u, hu, _, hAu⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self A
        obtain ⟨v, hv, _, hBv⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self B
        let w : EuclideanSpace 𝕜 (n₁ × n₂) := WithLp.toLp 2 (fun p => u.ofLp p.1 * v.ofLp p.2)
        have hw : ‖w‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          have hmul : ∑ i : n₁, ∑ j : n₂, ‖u.ofLp i * v.ofLp j‖ ^ 2 =
              (∑ i : n₁, ‖u.ofLp i‖ ^ 2) * (∑ j : n₂, ‖v.ofLp j‖ ^ 2) := by
            simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
          calc ∑ i : n₁, ∑ j : n₂, ‖w.ofLp (i, j)‖ ^ 2
            _ = (∑ i : n₁, ‖u.ofLp i‖ ^ 2) * (∑ j : n₂, ‖v.ofLp j‖ ^ 2) := hmul
            _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            _ = 1 ^ 2 := by rw [hu, hv]; ring
        have hABw : ‖(A ⊗ₖ B).toEuclideanLin w‖ = ‖A‖ * ‖B‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          have hvec : (A ⊗ₖ B) *ᵥ w.ofLp =
              fun p => (A *ᵥ u.ofLp) p.1 * (B *ᵥ v.ofLp) p.2 :=
            Matrix.kronecker_mulVec_mul A B u.ofLp v.ofLp
          have hmul : ∑ i : m₁, ∑ j : m₂, ‖(A *ᵥ u.ofLp) i * (B *ᵥ v.ofLp) j‖ ^ 2 =
              (∑ i : m₁, ‖(A *ᵥ u.ofLp) i‖ ^ 2) * (∑ j : m₂, ‖(B *ᵥ v.ofLp) j‖ ^ 2) := by
            simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
          calc ∑ i : m₁, ∑ j : m₂, ‖((A ⊗ₖ B).toEuclideanLin w).ofLp (i, j)‖ ^ 2
            _ = (∑ i : m₁, ‖(A *ᵥ u.ofLp) i‖ ^ 2) * (∑ j : m₂, ‖(B *ᵥ v.ofLp) j‖ ^ 2) := by
              simp only [ofLp_toEuclideanLin, hvec]
              exact hmul
            _ = ‖A.toEuclideanLin u‖ ^ 2 * ‖B.toEuclideanLin v‖ ^ 2 := by
              simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin]
            _ = (‖A‖ * ‖B‖) ^ 2 := by rw [hAu, hBv, mul_pow]
        have hle := norm_toEuclideanLin_le (A ⊗ₖ B) w
        rw [hw, mul_one, hABw] at hle
        exact hle
    · have : IsEmpty n₂ := not_nonempty_iff.mp hn2
      have hB0 : B = 0 := Subsingleton.elim _ _
      rw [hB0, Matrix.kronecker_zero, norm_zero, norm_zero, mul_zero]
  · have : IsEmpty n₁ := not_nonempty_iff.mp hn1
    have hA0 : A = 0 := Subsingleton.elim _ _
    rw [hA0, Matrix.zero_kronecker, norm_zero, norm_zero, zero_mul]

/-- The `n`-fold indexed tensor product `⨂_{j : Fin n} M_j` acting on `Fin n → α`. -/
def tensorPi {R : Type*} [CommSemiring R] {n : ℕ} {α : Type*}
    (M : Fin n → Matrix α α R) : Matrix (Fin n → α) (Fin n → α) R :=
  Matrix.of fun f g => ∏ j : Fin n, M j (f j) (g j)

theorem tensorPi_apply {R : Type*} [CommSemiring R] {n : ℕ} {α : Type*}
    (M : Fin n → Matrix α α R) (f g : Fin n → α) :
    tensorPi M f g = ∏ j : Fin n, M j (f j) (g j) := by
  rfl

theorem tensorPi_one {R : Type*} [CommSemiring R] {n : ℕ} {α : Type*} [DecidableEq α] :
    tensorPi (fun _ : Fin n => (1 : Matrix α α R)) = 1 := by
  ext f g
  rw [tensorPi_apply, Matrix.one_apply]
  by_cases h : f = g
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)]
    have hex : ∃ j : Fin n, f j ≠ g j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem tensorPi_mul {R : Type*} [CommSemiring R] {n : ℕ} {α : Type*} [Fintype α]
    (M N : Fin n → Matrix α α R) :
    tensorPi M * tensorPi N = tensorPi (fun j => M j * N j) := by
  ext f g
  simp only [Matrix.mul_apply, tensorPi_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem tensorPi_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] {n : ℕ} {α : Type*}
    (M : Fin n → Matrix α α R) :
    (tensorPi M)ᴴ = tensorPi (fun j => (M j)ᴴ) := by
  ext f g
  simp only [Matrix.conjTranspose_apply, tensorPi_apply, star_prod]

private def finSuccFunEquiv (k : ℕ) (α : Type*) :
    (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    rcases p with ⟨a, f⟩
    ext <;> simp [Fin.tail]
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [Fin.tail]

theorem l2_opNorm_tensorPi {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
    {n : ℕ} (M : Fin n → Matrix α α 𝕜) :
    ‖tensorPi M‖ = ∏ j : Fin n, ‖M j‖ := by
  induction n with
  | zero =>
    have h1 : tensorPi M = (1 : Matrix (Fin 0 → α) (Fin 0 → α) 𝕜) := by
      ext f g
      have hfg : f = g := Subsingleton.elim f g
      subst hfg
      simp [tensorPi_apply]
    rw [h1, l2_opNorm_one_eq]
    simp
  | succ k ih =>
    let e := finSuccFunEquiv k α
    have hre : Matrix.reindex e e (M 0 ⊗ₖ tensorPi (fun j : Fin k => M j.succ)) = tensorPi M := by
      ext f g
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        tensorPi_apply, Fin.prod_univ_succ, e, finSuccFunEquiv, Equiv.coe_fn_symm_mk, Fin.tail]
    rw [← hre, l2_opNorm_reindex, l2_opNorm_kronecker, ih, Fin.prod_univ_succ]

/-! ### Lemma `lem:norm-matrix`: Norm-matrix bound for block matrices -/

/-- **Lemma `lem:norm-matrix` (Norm-matrix bound)**: Let `B = [B_{x,y}]` be a block matrix with
equal-size square blocks `B_{x,y}` for `x, y ∈ ι`, and let `N` be a real matrix satisfying
`‖B_{x,y}‖ ≤ N_{x,y}` for all `x, y` (which implies `0 ≤ N_{x,y}`). Then `‖B‖ ≤ ‖N‖`. -/
theorem l2_opNorm_block_le {ι κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix (ι × κ) (ι × κ) 𝕜) (N : Matrix ι ι ℝ)
    (hB : ∀ x y, ‖Matrix.of (fun i j : κ => B (x, i) (y, j))‖ ≤ N x y) :
    ‖B‖ ≤ ‖N‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun v => ?_
  let u : EuclideanSpace 𝕜 (ι × κ) :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B) v
  have hinner : ∀ u' : EuclideanSpace 𝕜 (ι × κ),
      ‖⟪u', u⟫_𝕜‖ ≤ ‖N‖ * ‖u'‖ * ‖v‖ := by
    intro u'
    let ux : ι → EuclideanSpace 𝕜 κ := fun x => WithLp.toLp 2 (fun i => u'.ofLp (x, i))
    let vy : ι → EuclideanSpace 𝕜 κ := fun y => WithLp.toLp 2 (fun j => v.ofLp (y, j))
    let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun x => ‖ux x‖)
    let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun y => ‖vy y‖)
    have ha : ‖a‖ = ‖u'‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, a, ux, Real.norm_eq_abs,
        sq_abs]
    have hb : ‖b‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, b, vy, Real.norm_eq_abs,
        sq_abs]
    have hexpand : ⟪u', u⟫_𝕜 =
        ∑ x : ι, ∑ y : ι,
          ⟪ux x, (Matrix.of fun i j => B (x, i) (y, j)).toEuclideanLin (vy y)⟫_𝕜 := by
      simp only [u, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ofLp_toEuclideanLin,
        Fintype.sum_prod_type, ux, vy]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
        Matrix.of_apply, Finset.sum_mul]
    have hstep1 : ‖⟪u', u⟫_𝕜‖ ≤
        ∑ x : ι, ∑ y : ι,
          ‖⟪ux x, (Matrix.of fun i j => B (x, i) (y, j)).toEuclideanLin (vy y)⟫_𝕜‖ := by
      rw [hexpand]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    have hstep2 : ∑ x : ι, ∑ y : ι,
        ‖⟪ux x, (Matrix.of fun i j => B (x, i) (y, j)).toEuclideanLin (vy y)⟫_𝕜‖ ≤
        ∑ x : ι, ∑ y : ι, a.ofLp x * N x y * b.ofLp y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      calc ‖⟪ux x, (Matrix.of fun i j => B (x, i) (y, j)).toEuclideanLin (vy y)⟫_𝕜‖
        _ ≤ ‖ux x‖ * ‖(Matrix.of fun i j => B (x, i) (y, j)).toEuclideanLin (vy y)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖ux x‖ * (‖Matrix.of (fun i j => B (x, i) (y, j))‖ * ‖vy y‖) := by
          gcongr
          exact norm_toEuclideanLin_le _ _
        _ ≤ ‖ux x‖ * (N x y * ‖vy y‖) := by gcongr; exact hB x y
        _ = a.ofLp x * N x y * b.ofLp y := by simp only [a, b]; ring
    have hquad : ∑ x : ι, ∑ y : ι, a.ofLp x * N x y * b.ofLp y =
        ⟪a, (Matrix.toEuclideanCLM (𝕜 := ℝ) N) b⟫_ℝ := by
      rw [Matrix.inner_toEuclideanCLM, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hstep3 : ⟪a, (Matrix.toEuclideanCLM (𝕜 := ℝ) N) b⟫_ℝ ≤ ‖N‖ * ‖u'‖ * ‖v‖ := by
      calc ⟪a, (Matrix.toEuclideanCLM (𝕜 := ℝ) N) b⟫_ℝ
        _ ≤ ‖⟪a, (Matrix.toEuclideanCLM (𝕜 := ℝ) N) b⟫_ℝ‖ := le_abs_self _
        _ ≤ ‖a‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) N) b‖ := norm_inner_le_norm _ _
        _ ≤ ‖a‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) N‖ * ‖b‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖N‖ * ‖u'‖ * ‖v‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, ha, hb]
          ring
    exact (hstep1.trans hstep2).trans (hquad ▸ hstep3)
  have hself := hinner u
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg u), sq] at hself
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact mul_nonneg (norm_nonneg N) (norm_nonneg v)
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith

/-! ### Trace supremum over density matrices for positive semidefinite operators -/

theorem posSemidef_norm_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    ((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
  have hH_herm := hH.isHermitian
  let U : Matrix ι ι ℂ := (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose, U] using
      Matrix.mem_unitaryGroup_iff.mp hH_herm.eigenvectorUnitary.2
  have hH_eq : H = U * Matrix.diagonal (fun i => (hH_herm.eigenvalues i : ℂ)) * Uᴴ := by
    have hst := hH_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hst
    exact hst
  have hdiag_const :
      Matrix.diagonal (fun _ : ι => (‖H‖ : ℂ)) = (‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply]
  have hspec : (‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H =
      U * Matrix.diagonal (fun i => ((‖H‖ - hH_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    calc (‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H
      _ = U * Matrix.diagonal (fun _ => (‖H‖ : ℂ)) * Uᴴ -
          U * Matrix.diagonal (fun i => (hH_herm.eigenvalues i : ℂ)) * Uᴴ := by
        rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1, ← hH_eq]
      _ = U * (Matrix.diagonal (fun _ => (‖H‖ : ℂ)) -
            Matrix.diagonal (fun i => (hH_herm.eigenvalues i : ℂ))) * Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => ((‖H‖ - hH_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hspec]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.zero_le_real]
  have hle : hH_herm.eigenvalues i ≤ ‖H‖ := by
    rw [hH_herm.l2_opNorm_eq_norm_eigenvalues]
    exact (le_abs_self _).trans (norm_le_pi_norm hH_herm.eigenvalues i)
  linarith

theorem posSemidef_trace_mul_density_re_nonneg {ι : Type*} [Fintype ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    0 ≤ ((H * ρ).trace).re := by
  have h0 : 0 ≤ (H * ρ).trace := hH.trace_mul_nonneg hρ.posSemidef
  exact (Complex.le_def.mp h0).1

theorem posSemidef_trace_mul_density_im_eq_zero {ι : Type*} [Fintype ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((H * ρ).trace).im = 0 := by
  have h0 : 0 ≤ (H * ρ).trace := hH.trace_mul_nonneg hρ.posSemidef
  exact (Complex.le_def.mp h0).2.symm

theorem posSemidef_trace_mul_density_re_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.PosSemidef) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((H * ρ).trace).re ≤ ‖H‖ := by
  have hdiff : ((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := posSemidef_norm_smul_one_sub hH
  have h0 : 0 ≤ (((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H) * ρ).trace :=
    hdiff.trace_mul_nonneg hρ.posSemidef
  have htr : (((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H) * ρ).trace = (‖H‖ : ℂ) - (H * ρ).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      hρ.trace_eq_one, smul_eq_mul, mul_one]
  rw [htr] at h0
  have hre : 0 ≤ ((‖H‖ : ℂ) - (H * ρ).trace).re := (Complex.le_def.mp h0).1
  simpa using hre

theorem trace_mul_pureState {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    (H * Cslib.Quantum.pureState ψ).trace = ⟪ψ, H.toEuclideanLin ψ⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ofLp_toEuclideanLin]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem exists_pureState_trace_mul_eq_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧
      ((H * Cslib.Quantum.pureState ψ).trace).re = ‖H‖ := by
  let hHerm := hH.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i0 : ι := e ⟨0, Fintype.card_pos⟩
  let ψ : EuclideanSpace ℂ ι := hHerm.eigenvectorBasis i0
  have hψ : ‖ψ‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one i0
  have heig : H.toEuclideanLin ψ = (‖H‖ : ℂ) • ψ := by
    have hval : hHerm.eigenvalues i0 = ‖H‖ := by
      rw [hH.l2_opNorm_eq_eigenvalues₀_zero]
      simp [Matrix.IsHermitian.eigenvalues, i0, e]
    simpa only [hval, RCLike.ofReal_eq_complex_ofReal, ψ] using
      hHerm.toEuclideanLin_eigenvectorBasis i0
  refine ⟨ψ, hψ, ?_⟩
  rw [trace_mul_pureState, heig, inner_smul_right, inner_self_eq_ofReal_norm_sq, hψ]
  simp

theorem sSup_trace_mul_density_eq_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    sSup { v : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ ((H * ρ).trace).re = v } = ‖H‖ := by
  obtain ⟨ψ, hψ, htr⟩ := exists_pureState_trace_mul_eq_l2_opNorm hH
  have hmem : ‖H‖ ∈ { v : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ ((H * ρ).trace).re = v } :=
    ⟨Cslib.Quantum.pureState ψ, Cslib.Quantum.isDensityMatrix_pureState hψ, htr⟩
  apply le_antisymm
  · refine csSup_le ⟨‖H‖, hmem⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact posSemidef_trace_mul_density_re_le hH hρ
  · refine le_csSup ?_ hmem
    refine ⟨‖H‖, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    exact posSemidef_trace_mul_density_re_le hH hρ

/-! ### Two-projections norm identity: `‖P + Q‖ = 1 + ‖P * Q‖` -/

private theorem posSemidef_of_isHermitian_idempotent {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hPp : P * P = P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hPh.eq, hPp]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private theorem l2_opNorm_proj_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hPp : P * P = P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hPh.eq, hPp]
  nlinarith [norm_nonneg P]

private theorem inner_proj_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hPp : P * P = P) (v : EuclideanSpace ℂ ι) :
    ⟪v, P.toEuclideanLin v⟫_ℂ = ((‖P.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ⟪P.toEuclideanLin v, P.toEuclideanLin v⟫_ℂ =
      ⟪v, (Pᴴ * P).toEuclideanLin v⟫_ℂ := by
    rw [toEuclideanLin_mul_apply]
    have h0 := inner_toEuclideanLin_eq_conjTranspose Pᴴ v (P.toEuclideanLin v)
    rw [Matrix.conjTranspose_conjTranspose] at h0
    exact h0.symm
  rw [hPh.eq, hPp, inner_self_eq_ofReal_norm_sq] at h1
  exact h1.symm

/-- For Hermitian idempotents (orthogonal projections) `P, Q` with `P ≠ 0 ∨ Q ≠ 0`,
`‖P + Q‖ = 1 + ‖P * Q‖`. -/
theorem l2_opNorm_add_proj_eq_one_add_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ}
    (hPh : P.IsHermitian) (hPp : P * P = P)
    (hQh : Q.IsHermitian) (hQp : Q * Q = Q)
    (hne : P ≠ 0 ∨ Q ≠ 0) :
    ‖P + Q‖ = 1 + ‖P * Q‖ := by
  have : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    rcases hne with hP | hQ
    · exact hP (Subsingleton.elim _ _)
    · exact hQ (Subsingleton.elim _ _)
  have hP_psd : P.PosSemidef := posSemidef_of_isHermitian_idempotent hPh hPp
  have hQ_psd : Q.PosSemidef := posSemidef_of_isHermitian_idempotent hQh hQp
  have hPQ_psd : (P + Q).PosSemidef := hP_psd.add hQ_psd
  have hP_le : ‖P‖ ≤ 1 := l2_opNorm_proj_le_one hPh hPp
  have hQ_le : ‖Q‖ ≤ 1 := l2_opNorm_proj_le_one hQh hQp
  apply le_antisymm
  · -- Upper bound: take a unit top eigenvector `v` of `P + Q`
    let hHerm := hPQ_psd.isHermitian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let i0 : ι := e ⟨0, Fintype.card_pos⟩
    let v : EuclideanSpace ℂ ι := hHerm.eigenvectorBasis i0
    have hv : ‖v‖ = 1 := hHerm.eigenvectorBasis.norm_eq_one i0
    have heig : (P + Q).toEuclideanLin v = (‖P + Q‖ : ℂ) • v := by
      have hval : hHerm.eigenvalues i0 = ‖P + Q‖ := by
        rw [hPQ_psd.l2_opNorm_eq_eigenvalues₀_zero]
        simp [Matrix.IsHermitian.eigenvalues, i0, e]
      simpa only [hval, RCLike.ofReal_eq_complex_ofReal, v] using
        hHerm.toEuclideanLin_eigenvectorBasis i0
    by_cases hgt : ‖P + Q‖ ≤ 1
    · linarith [norm_nonneg (P * Q)]
    · push Not at hgt
      have hsum_v : P.toEuclideanLin v + Q.toEuclideanLin v = (‖P + Q‖ : ℂ) • v := by
        rw [← toEuclideanLin_add_apply, heig]
      have hPv_eq : ⟪P.toEuclideanLin v, Q.toEuclideanLin v⟫_ℂ =
          ((‖P + Q‖ - 1 : ℝ) * ‖P.toEuclideanLin v‖ ^ 2 : ℝ) := by
        have h1 : ⟪P.toEuclideanLin v, P.toEuclideanLin v + Q.toEuclideanLin v⟫_ℂ =
            (‖P + Q‖ : ℂ) * ⟪P.toEuclideanLin v, v⟫_ℂ := by
          rw [hsum_v, inner_smul_right]
        rw [inner_add_right, inner_self_eq_ofReal_norm_sq] at h1
        have h2 : ⟪P.toEuclideanLin v, v⟫_ℂ = ((‖P.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
          rw [← inner_conj_symm, inner_proj_self hPh hPp v]
          simp
        rw [h2] at h1
        have h3 : ⟪P.toEuclideanLin v, Q.toEuclideanLin v⟫_ℂ =
            (‖P + Q‖ : ℂ) * ((‖P.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) -
              ((‖P.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := eq_sub_of_add_eq' h1
        rw [h3]
        push_cast
        ring
      have hQv_eq : ⟪Q.toEuclideanLin v, P.toEuclideanLin v⟫_ℂ =
          ((‖P + Q‖ - 1 : ℝ) * ‖Q.toEuclideanLin v‖ ^ 2 : ℝ) := by
        have h1 : ⟪Q.toEuclideanLin v, P.toEuclideanLin v + Q.toEuclideanLin v⟫_ℂ =
            (‖P + Q‖ : ℂ) * ⟪Q.toEuclideanLin v, v⟫_ℂ := by
          rw [hsum_v, inner_smul_right]
        rw [inner_add_right, inner_self_eq_ofReal_norm_sq] at h1
        have h2 : ⟪Q.toEuclideanLin v, v⟫_ℂ = ((‖Q.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
          rw [← inner_conj_symm, inner_proj_self hQh hQp v]
          simp
        rw [h2] at h1
        have h3 : ⟪Q.toEuclideanLin v, P.toEuclideanLin v⟫_ℂ =
            (‖P + Q‖ : ℂ) * ((‖Q.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) -
              ((‖Q.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := eq_sub_of_add_eq h1
        rw [h3]
        push_cast
        ring
      have hnorm_eq : ‖P.toEuclideanLin v‖ ^ 2 = ‖Q.toEuclideanLin v‖ ^ 2 := by
        have hc : ⟪P.toEuclideanLin v, Q.toEuclideanLin v⟫_ℂ =
            starRingEnd ℂ ⟪Q.toEuclideanLin v, P.toEuclideanLin v⟫_ℂ :=
          (inner_conj_symm _ _).symm
        rw [hPv_eq, hQv_eq, Complex.conj_ofReal] at hc
        have hreal : (‖P + Q‖ - 1) * ‖P.toEuclideanLin v‖ ^ 2 =
            (‖P + Q‖ - 1) * ‖Q.toEuclideanLin v‖ ^ 2 := by exact_mod_cast hc
        exact mul_left_cancel₀ (by linarith) hreal
      have hPv_pos : 0 < ‖P.toEuclideanLin v‖ ^ 2 := by
        have hsum_sq : ‖P.toEuclideanLin v‖ ^ 2 + ‖Q.toEuclideanLin v‖ ^ 2 = ‖P + Q‖ := by
          have h1 : ⟪v, (P + Q).toEuclideanLin v⟫_ℂ = (‖P + Q‖ : ℂ) := by
            rw [heig, inner_smul_right, inner_self_eq_ofReal_norm_sq, hv]
            simp
          rw [toEuclideanLin_add_apply, inner_add_right, inner_proj_self hPh hPp v,
            inner_proj_self hQh hQp v] at h1
          exact_mod_cast h1
        linarith
      have hPQ_inner : ⟪P.toEuclideanLin v, Q.toEuclideanLin v⟫_ℂ =
          ⟪P.toEuclideanLin v, (P * Q).toEuclideanLin (Q.toEuclideanLin v)⟫_ℂ := by
        have hP2 : P.toEuclideanLin (P.toEuclideanLin v) = P.toEuclideanLin v := by
          rw [← toEuclideanLin_mul_apply, hPp]
        have hQ2 : Q.toEuclideanLin (Q.toEuclideanLin v) = Q.toEuclideanLin v := by
          rw [← toEuclideanLin_mul_apply, hQp]
        rw [toEuclideanLin_mul_apply, hQ2,
          inner_toEuclideanLin_eq_conjTranspose P (P.toEuclideanLin v) (Q.toEuclideanLin v),
          hPh.eq, hP2]
      have hbound : (‖P + Q‖ - 1) * ‖P.toEuclideanLin v‖ ^ 2 ≤
          ‖P * Q‖ * ‖P.toEuclideanLin v‖ ^ 2 := by
        have h1 : ‖⟪P.toEuclideanLin v, Q.toEuclideanLin v⟫_ℂ‖ ≤
            ‖P.toEuclideanLin v‖ * (‖P * Q‖ * ‖Q.toEuclideanLin v‖) := by
          rw [hPQ_inner]
          calc ‖⟪P.toEuclideanLin v, (P * Q).toEuclideanLin (Q.toEuclideanLin v)⟫_ℂ‖
            _ ≤ ‖P.toEuclideanLin v‖ * ‖(P * Q).toEuclideanLin (Q.toEuclideanLin v)‖ :=
              norm_inner_le_norm _ _
            _ ≤ ‖P.toEuclideanLin v‖ * (‖P * Q‖ * ‖Q.toEuclideanLin v‖) := by
              gcongr
              exact norm_toEuclideanLin_le (P * Q) (Q.toEuclideanLin v)
        have hnormQ : ‖Q.toEuclideanLin v‖ = ‖P.toEuclideanLin v‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_eq.symm
        rw [hPv_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnormQ] at h1
        linarith
      nlinarith
  · -- Lower bound: `1 + ‖P * Q‖ ≤ ‖P + Q‖`
    by_cases hPQ0 : ‖P * Q‖ = 0
    · rw [hPQ0, add_zero]
      have h_one_le : ∀ {R S : Matrix ι ι ℂ},
          R.IsHermitian → R * R = R → S.IsHermitian → S * S = S → R ≠ 0 → 1 ≤ ‖R + S‖ := by
        intro R S hRh hRp hSh hSp hRne
        have hRnorm : ‖R‖ = 1 := by
          have hsq : ‖R‖ * ‖R‖ = ‖R‖ := by
            rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hRh.eq, hRp]
          have hpos : 0 < ‖R‖ := norm_pos_iff.mpr hRne
          nlinarith
        obtain ⟨u, hu, _, hRu⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self R
        rw [hRnorm] at hRu
        have hquad : 1 ≤ ((⟪u, (R + S).toEuclideanLin u⟫_ℂ).re) := by
          rw [toEuclideanLin_add_apply, inner_add_right, inner_proj_self hRh hRp u,
            inner_proj_self hSh hSp u]
          simp only [Complex.add_re, Complex.ofReal_re, hRu, one_pow]
          linarith [sq_nonneg ‖S.toEuclideanLin u‖]
        have hle : ((⟪u, (R + S).toEuclideanLin u⟫_ℂ).re) ≤ ‖R + S‖ := by
          calc (⟪u, (R + S).toEuclideanLin u⟫_ℂ).re
            _ ≤ ‖⟪u, (R + S).toEuclideanLin u⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖u‖ * ‖(R + S).toEuclideanLin u‖ := norm_inner_le_norm _ _
            _ ≤ ‖u‖ * (‖R + S‖ * ‖u‖) := by
              gcongr
              exact norm_toEuclideanLin_le (R + S) u
            _ = ‖R + S‖ := by rw [hu]; ring
        exact hquad.trans hle
      rcases hne with hPne | hQne
      · exact h_one_le hPh hPp hQh hQp hPne
      · rw [add_comm]
        exact h_one_le hQh hQp hPh hPp hQne
    · set s := ‖P * Q‖
      have hs : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPQ0)
      obtain ⟨w, hw, _, hPQw⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self (P * Q)
      have hQw_pos : 0 < ‖Q.toEuclideanLin w‖ := by
        by_contra hle
        push Not at hle
        have hQw0 : Q.toEuclideanLin w = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        have : (P * Q).toEuclideanLin w = 0 := by
          rw [toEuclideanLin_mul_apply, hQw0, map_zero]
        rw [this, norm_zero] at hPQw
        linarith
      let v1 : EuclideanSpace ℂ ι := ((‖Q.toEuclideanLin w‖⁻¹ : ℝ) : ℂ) • Q.toEuclideanLin w
      have hv1_norm : ‖v1‖ = 1 := by
        simp only [v1, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ hQw_pos.ne'
      have hQv1 : Q.toEuclideanLin v1 = v1 := by
        simp only [v1, map_smul]
        congr 1
        rw [← toEuclideanLin_mul_apply, hQp]
      have hPv1_norm : ‖P.toEuclideanLin v1‖ = s := by
        apply le_antisymm
        · have h1 : P.toEuclideanLin v1 = (P * Q).toEuclideanLin v1 := by
            rw [toEuclideanLin_mul_apply, hQv1]
          rw [h1]
          simpa [hv1_norm] using norm_toEuclideanLin_le (P * Q) v1
        · have hQw_le : ‖Q.toEuclideanLin w‖ ≤ 1 := by
            calc ‖Q.toEuclideanLin w‖ ≤ ‖Q‖ * ‖w‖ := norm_toEuclideanLin_le Q w
              _ ≤ 1 * 1 := by rw [hw]; gcongr
              _ = 1 := one_mul 1
          have hscale : ‖P.toEuclideanLin v1‖ = ‖Q.toEuclideanLin w‖⁻¹ * s := by
            simp only [v1, map_smul, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
            rw [← toEuclideanLin_mul_apply, hPQw]
          rw [hscale]
          have h1 : 1 ≤ ‖Q.toEuclideanLin w‖⁻¹ := (one_le_inv₀ hQw_pos).mpr hQw_le
          nlinarith
      let v2 : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • P.toEuclideanLin v1
      have hv2_norm : ‖v2‖ = 1 := by
        simp only [v2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
          hPv1_norm]
        exact inv_mul_cancel₀ hs.ne'
      have hPv2 : P.toEuclideanLin v2 = v2 := by
        simp only [v2, map_smul]
        congr 1
        rw [← toEuclideanLin_mul_apply, hPp]
      have hinner12 : ⟪v1, v2⟫_ℂ = (s : ℂ) := by
        simp only [v2, inner_smul_right, inner_proj_self hPh hPp v1, hPv1_norm]
        push_cast
        field_simp [hs.ne']
      let u : EuclideanSpace ℂ ι := v1 + v2
      have hu_sq : ‖u‖ ^ 2 = 2 + 2 * s := by
        have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪v1 + v2, v1 + v2⟫_ℂ :=
          (inner_self_eq_ofReal_norm_sq u).symm
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
          hv1_norm, hv2_norm, hinner12, ← inner_conj_symm, hinner12, Complex.conj_ofReal] at h1
        have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((2 + 2 * s : ℝ) : ℂ) := by
          rw [h1]; push_cast; ring
        exact_mod_cast h2
      have hPu_sq : ‖P.toEuclideanLin u‖ ^ 2 = (1 + s) ^ 2 := by
        have hPu : P.toEuclideanLin u = ((1 + s : ℝ) : ℂ) • v2 := by
          have hPv1_eq : P.toEuclideanLin v1 = (s : ℂ) • v2 := by
            simp only [v2, smul_smul]
            have : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
              push_cast
              exact mul_inv_cancel₀ (by exact_mod_cast hs.ne')
            rw [this, one_smul]
          calc P.toEuclideanLin u
            _ = P.toEuclideanLin v1 + P.toEuclideanLin v2 := map_add _ _ _
            _ = (s : ℂ) • v2 + (1 : ℂ) • v2 := by rw [hPv1_eq, hPv2, one_smul]
            _ = ((s : ℂ) + 1) • v2 := (add_smul _ _ _).symm
            _ = ((1 + s : ℝ) : ℂ) • v2 := by push_cast; rw [add_comm]
        rw [hPu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hv2_norm,
          mul_one]
      have hQu_sq : (1 + s) ^ 2 ≤ ‖Q.toEuclideanLin u‖ ^ 2 := by
        have hQu : Q.toEuclideanLin u = v1 + Q.toEuclideanLin v2 := by
          simp only [u, map_add, hQv1]
        have h1 : ⟪v1, Q.toEuclideanLin v2⟫_ℂ = (s : ℂ) := by
          rw [inner_toEuclideanLin_eq_conjTranspose, hQh.eq, hQv1, hinner12]
        have hQv2_ge : s ≤ ‖Q.toEuclideanLin v2‖ := by
          have h2 := norm_inner_le_norm (𝕜 := ℂ) v1 (Q.toEuclideanLin v2)
          rw [h1, hv1_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h2
          exact h2
        have hsq_eq : ‖Q.toEuclideanLin u‖ ^ 2 = 1 + 2 * s + ‖Q.toEuclideanLin v2‖ ^ 2 := by
          have h2 : ((‖Q.toEuclideanLin u‖ ^ 2 : ℝ) : ℂ) =
              ⟪v1 + Q.toEuclideanLin v2, v1 + Q.toEuclideanLin v2⟫_ℂ := by
            rw [← hQu, inner_self_eq_ofReal_norm_sq]
          rw [inner_add_left, inner_add_right, inner_add_right,
            inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq, hv1_norm, h1,
            ← inner_conj_symm (𝕜 := ℂ) (Q.toEuclideanLin v2) v1, h1, Complex.conj_ofReal] at h2
          have h3 : ((‖Q.toEuclideanLin u‖ ^ 2 : ℝ) : ℂ) =
              ((1 + 2 * s + ‖Q.toEuclideanLin v2‖ ^ 2 : ℝ) : ℂ) := by
            rw [h2]; push_cast; ring
          exact_mod_cast h3
        rw [hsq_eq]
        nlinarith [sq_nonneg (‖Q.toEuclideanLin v2‖ - s)]
      have hquad_ge : (1 + s) * ‖u‖ ^ 2 ≤ (⟪u, (P + Q).toEuclideanLin u⟫_ℂ).re := by
        rw [toEuclideanLin_add_apply, inner_add_right, inner_proj_self hPh hPp u,
          inner_proj_self hQh hQp u]
        simp only [Complex.add_re, Complex.ofReal_re]
        rw [hu_sq, hPu_sq]
        nlinarith
      have hquad_le : (⟪u, (P + Q).toEuclideanLin u⟫_ℂ).re ≤ ‖P + Q‖ * ‖u‖ ^ 2 := by
        calc (⟪u, (P + Q).toEuclideanLin u⟫_ℂ).re
          _ ≤ ‖⟪u, (P + Q).toEuclideanLin u⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖u‖ * ‖(P + Q).toEuclideanLin u‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖P + Q‖ * ‖u‖) := by
            gcongr
            exact norm_toEuclideanLin_le (P + Q) u
          _ = ‖P + Q‖ * ‖u‖ ^ 2 := by ring
      have hu_pos : 0 < ‖u‖ ^ 2 := by rw [hu_sq]; linarith
      nlinarith

end Papers.arxiv_2608_00930

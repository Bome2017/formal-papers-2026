module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Problem Setup, Assumptions, and GP-Based Dual Bound Definitions

This module formalizes Section II and the optimization and Gaussian-process definitions of
Section III
(`\label{eq:inf_opt_infdim}`, `main.tex:379–387`) and Appendix A of
Lahr et al. (2026), *Optimal uncertainty bounds for multivariate kernel regression under bounded
noise: A Gaussian process-based dual function* (`arXiv:2603.16481v3`).
-/

@[expose] public section

open InnerProductSpace Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2603_16481

/-! ### Kernel and Measurement Block Matrices -/

section BlockMatrices

variable {X : Type*} {n_f : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Block matrix `K^f_{z₁, z₂} ∈ ℝ^{(m₁·n_f) × (m₂·n_f)}` collecting evaluations of the
matrix-valued reproducing kernel `RKHS.kernel H` at pairs `(z₁ i, z₂ j)` in the standard
orthonormal basis of `EuclideanSpace ℝ (Fin n_f)`. -/
noncomputable def kernelBlockMat {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    Matrix (Fin m₁ × Fin n_f) (Fin m₂ × Fin n_f) ℝ :=
  Matrix.of fun p q ↦
    ⟪EuclideanSpace.single p.2 (1 : ℝ),
      RKHS.kernel H (z₁ p.1) (z₂ q.1) (EuclideanSpace.single q.2 (1 : ℝ))⟫_ℝ

/-- Definitional unfolding of `kernelBlockMat`. -/
theorem kernelBlockMat_def {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    kernelBlockMat H z₁ z₂ = Matrix.of fun p q ↦
      ⟪EuclideanSpace.single p.2 (1 : ℝ),
        RKHS.kernel H (z₁ p.1) (z₂ q.1) (EuclideanSpace.single q.2 (1 : ℝ))⟫_ℝ :=
  rfl

/-- Entrywise evaluation of `kernelBlockMat`. -/
@[simp]
theorem kernelBlockMat_apply {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X)
    (p : Fin m₁ × Fin n_f) (q : Fin m₂ × Fin n_f) :
    kernelBlockMat H z₁ z₂ p q =
      ⟪EuclideanSpace.single p.2 (1 : ℝ),
        RKHS.kernel H (z₁ p.1) (z₂ q.1) (EuclideanSpace.single q.2 (1 : ℝ))⟫_ℝ :=
  rfl

/-- `kernelBlockMat H z₁ z₂` is the transpose of `kernelBlockMat H z₂ z₁`. -/
theorem kernelBlockMat_transpose {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    (kernelBlockMat H z₁ z₂)ᵀ = kernelBlockMat H z₂ z₁ := by
  ext p q
  simp only [transpose_apply, kernelBlockMat_apply]
  rw [real_inner_comm, RKHS.kernel_inner]
  symm
  rw [real_inner_comm, RKHS.kernel_inner]
  exact real_inner_comm _ _

/-- Square block kernel matrices `kernelBlockMat H z z` are symmetric (`IsHermitian`). -/
theorem kernelBlockMat_isHermitian {m : ℕ} (z : Fin m → X) :
    (kernelBlockMat H z z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact kernelBlockMat_transpose H z z

/-- Quadratic form of `kernelBlockMat H z z` equals the squared RKHS norm of the corresponding
linear combination of kernel features
`∑ p, α p • RKHS.kerFun H (z p.1) (EuclideanSpace.single p.2 1)`. -/
theorem dotProduct_kernelBlockMat_mulVec {m : ℕ} (z : Fin m → X)
    (α : Fin m × Fin n_f → ℝ) :
    α ⬝ᵥ (kernelBlockMat H z z *ᵥ α) =
      ‖∑ p : Fin m × Fin n_f, α p • RKHS.kerFun H (z p.1) (EuclideanSpace.single p.2 1)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, mulVec, kernelBlockMat_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : ⟪EuclideanSpace.single p.2 (1 : ℝ),
      RKHS.kernel H (z p.1) (z q.1) (EuclideanSpace.single q.2 (1 : ℝ))⟫_ℝ =
      ⟪RKHS.kerFun H (z p.1) (EuclideanSpace.single p.2 (1 : ℝ)),
        RKHS.kerFun H (z q.1) (EuclideanSpace.single q.2 (1 : ℝ))⟫_ℝ := by
    rw [real_inner_comm, RKHS.kernel_inner, real_inner_comm]
  rw [h1]
  ring

/-- Square block kernel matrices `kernelBlockMat H z z` are positive semidefinite. -/
theorem kernelBlockMat_posSemidef {m : ℕ} (z : Fin m → X) :
    (kernelBlockMat H z z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨kernelBlockMat_isHermitian H z, fun α ↦ ?_⟩
  simp only [star_trivial, dotProduct_kernelBlockMat_mulVec]
  exact sq_nonneg _

end BlockMatrices

section MeasurementMatrix

variable {N n_f : ℕ}

/-- Block-diagonal measurement matrix `C ∈ ℝ^{(N·n_f) × N}` whose transpose is
`Cᵀ = blkdiag(c₁ᵀ, …, c_Nᵀ) ∈ ℝ^{N × (N·n_f)}`. -/
def measBlockMat (c : Fin N → EuclideanSpace ℝ (Fin n_f)) :
    Matrix (Fin N × Fin n_f) (Fin N) ℝ :=
  Matrix.of fun p j ↦ if p.1 = j then (c p.1).ofLp p.2 else 0

/-- Definitional unfolding of `measBlockMat`. -/
theorem measBlockMat_def (c : Fin N → EuclideanSpace ℝ (Fin n_f)) :
    measBlockMat c = Matrix.of fun p j ↦ if p.1 = j then (c p.1).ofLp p.2 else 0 :=
  rfl

/-- Entrywise evaluation of `measBlockMat`. -/
@[simp]
theorem measBlockMat_apply (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (p : Fin N × Fin n_f) (j : Fin N) :
    measBlockMat c p j = if p.1 = j then (c p.1).ofLp p.2 else 0 :=
  rfl

/-- Action of `Cᵀ` on a stacked vector `v : Fin N × Fin n_f → ℝ` computes the inner products
`⟪c i, v_i⟫_ℝ` at each sample `i : Fin N`. -/
@[simp]
theorem transpose_measBlockMat_mulVec (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (v : Fin N × Fin n_f → ℝ) (i : Fin N) :
    ((measBlockMat c)ᵀ *ᵥ v) i =
      ⟪c i, WithLp.toLp 2 (fun a : Fin n_f ↦ v (i, a))⟫_ℝ := by
  simp only [mulVec, transpose_apply, measBlockMat_apply, dotProduct, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Action of `C` on `u : Fin N → ℝ` scales each measurement direction `c i` by `u i`. -/
@[simp]
theorem measBlockMat_mulVec (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (u : Fin N → ℝ) (p : Fin N × Fin n_f) :
    (measBlockMat c *ᵥ u) p = u p.1 * (c p.1).ofLp p.2 := by
  simp only [mulVec, measBlockMat_apply, dotProduct, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp [mul_comm]
  · intro j _ hjp
    simp [Ne.symm hjp]
  · intro hp
    exact absurd (Finset.mem_univ p.1) hp

end MeasurementMatrix

/-! ### Assumptions 1 and 2, and Measurement Consistency -/

section Assumptions

variable {X : Type*} {N n_f n_con : ℕ}

/-- **Assumption 1**:
The noise realization `w ∈ ℝ^N` lies strictly inside the intersection of `n_con` ellipsoids
`wᵀ P^w_j w < Γ_{w,j}²`, where `Γ_{w,j} > 0`, each `P^w_j` is positive semidefinite, and
`P^w = ∑_j P^w_j` is positive definite. -/
def BoundedNoiseAssump (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (w : Fin N → ℝ) : Prop :=
  (∀ j : Fin n_con, 0 < Γ_w j) ∧
  (∀ j : Fin n_con, (P_w j).PosSemidef) ∧
  (∑ j : Fin n_con, P_w j).PosDef ∧
  ∀ j : Fin n_con, w ⬝ᵥ ((P_w j) *ᵥ w) < (Γ_w j) ^ 2

/-- Definitional unfolding of `BoundedNoiseAssump`. -/
theorem boundedNoiseAssump_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (w : Fin N → ℝ) :
    BoundedNoiseAssump P_w Γ_w w =
      ((∀ j : Fin n_con, 0 < Γ_w j) ∧
       (∀ j : Fin n_con, (P_w j).PosSemidef) ∧
       (∑ j : Fin n_con, P_w j).PosDef ∧
       ∀ j : Fin n_con, w ⬝ᵥ ((P_w j) *ᵥ w) < (Γ_w j) ^ 2) :=
  rfl

/-- **Assumption 2**:
The latent function `f_tr` belongs to the reproducing kernel Hilbert space `H` with strictly
bounded norm `‖f_tr‖_H < Γ_f` for a known constant `Γ_f > 0`. -/
def RKHSNormAssump (H : Type*) [NormedAddCommGroup H]
    (Γ_f : ℝ) (f_tr : H) : Prop :=
  0 < Γ_f ∧ ‖f_tr‖ < Γ_f

/-- Definitional unfolding of `RKHSNormAssump`. -/
theorem rkhsNormAssump_def (H : Type*) [NormedAddCommGroup H]
    (Γ_f : ℝ) (f_tr : H) :
    RKHSNormAssump H Γ_f f_tr = (0 < Γ_f ∧ ‖f_tr‖ < Γ_f) :=
  rfl

/-- **Measurement model**:
`y_i = c_iᵀ f_tr(x_i) + w_i` for all `i ∈ {1, …, N}`. -/
def DataConsistent (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (f_tr : H) (w : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, y i = ⟪c i, f_tr (x i)⟫_ℝ + w i

/-- Definitional unfolding of `DataConsistent`. -/
theorem dataConsistent_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (f_tr : H) (w : Fin N → ℝ) :
    DataConsistent H x c y f_tr w = ∀ i : Fin N, y i = ⟪c i, f_tr (x i)⟫_ℝ + w i :=
  rfl

/-- **Special case 1 of Assumption 1 (point-wise bounded noise)**:
For `n_con = N` and `P^w_j = e_j e_jᵀ`, the constraints `wᵀ P^w_j w < Γ_{w,j}²` reduce to
`w_j² < Γ_{w,j}²` and `∑_j P^w_j = I_N` is positive definite. -/
theorem boundedNoiseAssump_pointwise_iff {N : ℕ} (Γ_w : Fin N → ℝ) (w : Fin N → ℝ) :
    BoundedNoiseAssump
      (fun j : Fin N ↦ Matrix.single j j (1 : ℝ)) Γ_w w ↔
      (∀ j : Fin N, 0 < Γ_w j) ∧ ∀ j : Fin N, (w j) ^ 2 < (Γ_w j) ^ 2 := by
  have hpsd : ∀ j : Fin N, (Matrix.single j j (1 : ℝ)).PosSemidef := by
    intro j
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext a b
      simp only [conjTranspose_apply, star_trivial, Matrix.single_apply]
      by_cases h1 : j = a <;> by_cases h2 : j = b <;> simp [h1, h2]
    · simp only [star_trivial, dotProduct, mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp only [and_self, ↓reduceIte, one_mul]; exact mul_self_nonneg _
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ haj
        simp [Ne.symm haj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum : (∑ j : Fin N, Matrix.single j j (1 : ℝ)) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hja : j = a
      · subst hja; simp [hab]
      · simp [hja]
  have hquad : ∀ j : Fin N, w ⬝ᵥ ((Matrix.single j j (1 : ℝ)) *ᵥ w) = (w j) ^ 2 := by
    intro j
    simp only [dotProduct, mulVec, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ haj; simp [Ne.symm haj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h1pd : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := Matrix.PosDef.one
  simp only [BoundedNoiseAssump, hpsd, hsum, h1pd, hquad, true_and, implies_true]

/-- **Special case 2 of Assumption 1 (single-ellipsoid noise)**:
For `n_con = 1` and a matrix `P_1`, Assumption 1 reduces to `0 < Γ_{w,0}`, `P_1.PosDef`,
and `wᵀ P_1 w < Γ_{w,0}²` (`main.tex:254–259`). -/
theorem boundedNoiseAssump_single_iff {N : ℕ} (P_1 : Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin 1 → ℝ) (w : Fin N → ℝ) :
    BoundedNoiseAssump (fun _ : Fin 1 ↦ P_1) Γ_w w ↔
      0 < Γ_w 0 ∧ P_1.PosDef ∧ w ⬝ᵥ (P_1 *ᵥ w) < (Γ_w 0) ^ 2 := by
  simp only [BoundedNoiseAssump, Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  exact ⟨fun ⟨hΓ, _, hpd, hw⟩ ↦ ⟨hΓ, hpd, hw⟩,
    fun ⟨hΓ, hpd, hw⟩ ↦ ⟨hΓ, hpd.posSemidef, hpd, hw⟩⟩

/-- **Special case 2 of Assumption 1 (energy-bounded noise)**:
For `n_con = 1` and `P^w_0 = I_N`, the constraint reduces to `∑_i w_i² < Γ_{w,0}²`. -/
theorem boundedNoiseAssump_energy_iff {N : ℕ} (Γ_w : Fin 1 → ℝ) (w : Fin N → ℝ) :
    BoundedNoiseAssump (fun _ : Fin 1 ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) Γ_w w ↔
      0 < Γ_w 0 ∧ ∑ i : Fin N, (w i) ^ 2 < (Γ_w 0) ^ 2 := by
  have h1pd : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := Matrix.PosDef.one
  simp only [boundedNoiseAssump_single_iff, h1pd, Matrix.one_mulVec, dotProduct, sq, true_and]

end Assumptions

/-! ### Infinite-Dimensional and Finite-Dimensional Optimization Problems -/

section OptimizationProblems

variable {X : Type*} {N n_f n_con : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Feasible pairs `(f, w) ∈ H × ℝ^N` for the infinite-dimensional worst-case optimization
problem. -/
def infDimFeasibleSet (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) : Set (H × (Fin N → ℝ)) :=
  { p | (∀ i : Fin N, ⟪c i, p.1 (x i)⟫_ℝ + p.2 i = y i) ∧
        (∀ j : Fin n_con, p.2 ⬝ᵥ ((P_w j) *ᵥ p.2) ≤ (Γ_w j) ^ 2) ∧
        ‖p.1‖ ^ 2 ≤ Γ_f ^ 2 }

/-- Definitional unfolding of `infDimFeasibleSet`. -/
theorem infDimFeasibleSet_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) :
    infDimFeasibleSet H x c y P_w Γ_w Γ_f =
      { p | (∀ i : Fin N, ⟪c i, p.1 (x i)⟫_ℝ + p.2 i = y i) ∧
            (∀ j : Fin n_con, p.2 ⬝ᵥ ((P_w j) *ᵥ p.2) ≤ (Γ_w j) ^ 2) ∧
            ‖p.1‖ ^ 2 ≤ Γ_f ^ 2 } :=
  rfl

/-- Membership characterization for `infDimFeasibleSet`. -/
@[simp]
theorem mem_infDimFeasibleSet_iff {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    {y : Fin N → ℝ} {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ} {p : H × (Fin N → ℝ)} :
    p ∈ infDimFeasibleSet H x c y P_w Γ_w Γ_f ↔
      (∀ i : Fin N, ⟪c i, p.1 (x i)⟫_ℝ + p.2 i = y i) ∧
      (∀ j : Fin n_con, p.2 ⬝ᵥ ((P_w j) *ᵥ p.2) ≤ (Γ_w j) ^ 2) ∧
      ‖p.1‖ ^ 2 ≤ Γ_f ^ 2 :=
  Iff.rfl

/-- **Optimal worst-case uncertainty bound** `\overline{f}_h(x_{N+1})` defined by the
infinite-dimensional optimization problem. -/
noncomputable def infDimWorstCaseBound (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) : ℝ :=
  sSup ((fun p : H × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
    infDimFeasibleSet H x c y P_w Γ_w Γ_f)

/-- Definitional unfolding of `infDimWorstCaseBound`. -/
theorem infDimWorstCaseBound_def (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    infDimWorstCaseBound H x c y P_w Γ_w Γ_f h x_test =
      sSup ((fun p : H × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
        infDimFeasibleSet H x c y P_w Γ_w Γ_f) :=
  rfl

end OptimizationProblems

section FiniteDimProblems

variable {N n_f n_con r : ℕ}

/-- A matrix `Φ ∈ ℝ^{(m·n_f) × r}` is a full-column-rank Gram factorization of `K` if
`K = Φ * Φᵀ` and `Φ.mulVec : (Fin r → ℝ) → (Fin m × Fin n_f → ℝ)` is injective. -/
def IsFeatureFactorization {m : ℕ} (K : Matrix (Fin m × Fin n_f) (Fin m × Fin n_f) ℝ)
    (Φ : Matrix (Fin m × Fin n_f) (Fin r) ℝ) : Prop :=
  K = Φ * Φᵀ ∧ Function.Injective Φ.mulVec

/-- Definitional unfolding of `IsFeatureFactorization`. -/
theorem isFeatureFactorization_def {m : ℕ}
    (K : Matrix (Fin m × Fin n_f) (Fin m × Fin n_f) ℝ)
    (Φ : Matrix (Fin m × Fin n_f) (Fin r) ℝ) :
    IsFeatureFactorization K Φ = (K = Φ * Φᵀ ∧ Function.Injective Φ.mulVec) :=
  rfl

/-- Training block submatrix `Φ_{1:N} ∈ ℝ^{(N·n_f) × r}` extracted from `Φ_{1:N+1}`. -/
def trainFeatureMat (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    Matrix (Fin N × Fin n_f) (Fin r) ℝ :=
  Matrix.of fun p k ↦ Φ (p.1.castSucc, p.2) k

/-- Definitional unfolding of `trainFeatureMat`. -/
theorem trainFeatureMat_def (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    trainFeatureMat Φ = Matrix.of fun p k ↦ Φ (p.1.castSucc, p.2) k :=
  rfl

/-- Entrywise evaluation of `trainFeatureMat`. -/
@[simp]
theorem trainFeatureMat_apply (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (p : Fin N × Fin n_f) (k : Fin r) :
    trainFeatureMat Φ p k = Φ (p.1.castSucc, p.2) k :=
  rfl

/-- Test block submatrix `Φ_{N+1} ∈ ℝ^{n_f × r}` extracted from `Φ_{1:N+1}`. -/
def testFeatureMat (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    Matrix (Fin n_f) (Fin r) ℝ :=
  Matrix.of fun a k ↦ Φ (Fin.last N, a) k

/-- Definitional unfolding of `testFeatureMat`. -/
theorem testFeatureMat_def (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    testFeatureMat Φ = Matrix.of fun a k ↦ Φ (Fin.last N, a) k :=
  rfl

/-- Entrywise evaluation of `testFeatureMat`. -/
@[simp]
theorem testFeatureMat_apply (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (a : Fin n_f) (k : Fin r) :
    testFeatureMat Φ a k = Φ (Fin.last N, a) k :=
  rfl

/-- Feasible set for the finite-dimensional convex program. -/
def finDimFeasibleSet (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) : Set (Fin r → ℝ) :=
  { θ | θ ⬝ᵥ θ ≤ Γ_f ^ 2 ∧
        ∀ j : Fin n_con,
          let res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
          res ⬝ᵥ ((P_w j) *ᵥ res) ≤ (Γ_w j) ^ 2 }

/-- Definitional unfolding of `finDimFeasibleSet`. -/
theorem finDimFeasibleSet_def (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ)
    (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ) :
    finDimFeasibleSet c y P_w Γ_w Γ_f Φ =
      { θ | θ ⬝ᵥ θ ≤ Γ_f ^ 2 ∧
            ∀ j : Fin n_con,
              let res := y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
              res ⬝ᵥ ((P_w j) *ᵥ res) ≤ (Γ_w j) ^ 2 } :=
  rfl

/-- Membership characterization for `finDimFeasibleSet`. -/
@[simp]
theorem mem_finDimFeasibleSet_iff {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ} {θ : Fin r → ℝ} :
    θ ∈ finDimFeasibleSet c y P_w Γ_w Γ_f Φ ↔
      θ ⬝ᵥ θ ≤ Γ_f ^ 2 ∧
      ∀ j : Fin n_con,
        (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) ⬝ᵥ
          ((P_w j) *ᵥ (y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ))) ≤ (Γ_w j) ^ 2 :=
  Iff.rfl

/-- Optimal value of the finite-dimensional convex program. -/
noncomputable def finDimWorstCaseBound (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) : ℝ :=
  sSup ((fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) ''
    finDimFeasibleSet c y P_w Γ_w Γ_f Φ)

/-- Definitional unfolding of `finDimWorstCaseBound`. -/
theorem finDimWorstCaseBound_def (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) :
    finDimWorstCaseBound c y P_w Γ_w Γ_f Φ h =
      sSup ((fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) ''
        finDimFeasibleSet c y P_w Γ_w Γ_f Φ) :=
  rfl

end FiniteDimProblems

/-! ### Gaussian Process Posterior Quantities and Dual Bound Function -/

section GPDefinitions

variable {X : Type*} {N n_f n_con : ℕ}

/-- Strict positivity predicate `σ ∈ ℝ_{>0}^{n_con}` on the dual noise parameters. -/
def PosNoiseParams (σ : Fin n_con → ℝ) : Prop :=
  ∀ j : Fin n_con, 0 < σ j

/-- Definitional unfolding of `PosNoiseParams`. -/
theorem posNoiseParams_def (σ : Fin n_con → ℝ) :
    PosNoiseParams σ = ∀ j : Fin n_con, 0 < σ j :=
  rfl

/-- Weighted noise precision matrix `P^w_σ = ∑_{j=1}^{n_con} σ_j⁻² P^w_j`
(`main.tex:379–387`). -/
noncomputable def noisePrecMat (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ j : Fin n_con, ((σ j)⁻¹ ^ 2) • P_w j

/-- Definitional unfolding of `noisePrecMat`. -/
theorem noisePrecMat_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) :
    noisePrecMat P_w σ = ∑ j : Fin n_con, ((σ j)⁻¹ ^ 2) • P_w j :=
  rfl

/-- `noisePrecMat P_w σ` is positive definite whenever each `P^w_j` is positive semidefinite,
`∑_j P^w_j` is positive definite, and `σ_j > 0` for all `j`. -/
theorem noisePrecMat_posDef {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    (noisePrecMat P_w σ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [noisePrecMat, transpose_sum, transpose_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := (hpsd j).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hj
    rw [hj]
  · have hsum_pos : 0 < star v ⬝ᵥ ((∑ j, P_w j) *ᵥ v) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
    have hsum_eq : v ⬝ᵥ ((∑ j, P_w j) *ᵥ v) = ∑ j : Fin n_con, v ⬝ᵥ (P_w j *ᵥ v) := by
      simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      calc ∑ x : Fin N, ∑ y : Fin N, ∑ j : Fin n_con, v x * (P_w j x y * v y)
          = ∑ x : Fin N, ∑ j : Fin n_con, ∑ y : Fin N, v x * (P_w j x y * v y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin n_con, ∑ x : Fin N, ∑ y : Fin N, v x * (P_w j x y * v y) :=
            Finset.sum_comm
    rw [star_trivial, hsum_eq] at hsum_pos
    have hex_j₀ : ∃ j₀ : Fin n_con, (0 : ℝ) < (v ⬝ᵥ (P_w j₀ *ᵥ v) : ℝ) := by
      by_cases hex : ∃ j₀ : Fin n_con, (0 : ℝ) < (v ⬝ᵥ (P_w j₀ *ᵥ v) : ℝ)
      · exact hex
      · push Not at hex
        have hle : (∑ j : Fin n_con, (v ⬝ᵥ (P_w j *ᵥ v) : ℝ)) ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hex j
        linarith
    obtain ⟨j₀, hj₀⟩ := hex_j₀
    have hprec_eq : v ⬝ᵥ (noisePrecMat P_w σ *ᵥ v) =
        ∑ j : Fin n_con, ((σ j)⁻¹ ^ 2) * (v ⬝ᵥ (P_w j *ᵥ v)) := by
      simp only [noisePrecMat, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ x : Fin N, ∑ y : Fin N, ∑ j : Fin n_con, v x * ((σ j)⁻¹ ^ 2 * P_w j x y * v y)
          = ∑ x : Fin N, ∑ j : Fin n_con, ∑ y : Fin N, v x * ((σ j)⁻¹ ^ 2 * P_w j x y * v y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin n_con, ∑ x : Fin N, ∑ y : Fin N, v x * ((σ j)⁻¹ ^ 2 * P_w j x y * v y) :=
            Finset.sum_comm
        _ = ∑ j : Fin n_con, ∑ x : Fin N, ∑ y : Fin N, (σ j)⁻¹ ^ 2 * (v x * (P_w j x y * v y)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun b _ ↦ by ring
    rw [star_trivial, hprec_eq]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · refine mul_nonneg (sq_nonneg _) ?_
      simpa using (hpsd j).dotProduct_mulVec_nonneg v
    · exact mul_pos (sq_pos_of_pos (inv_pos.mpr (hσ j₀))) hj₀

/-- Equivalent Gaussian-process measurement noise covariance `K^w_σ = (P^w_σ)⁻¹`
(`main.tex:379–387`). -/
noncomputable def noiseCovMat (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (noisePrecMat P_w σ)⁻¹

/-- Definitional unfolding of `noiseCovMat`. -/
theorem noiseCovMat_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) :
    noiseCovMat P_w σ = (noisePrecMat P_w σ)⁻¹ :=
  rfl

/-- `noiseCovMat P_w σ` is positive definite for `σ > 0`. -/
theorem noiseCovMat_posDef {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    (noiseCovMat P_w σ).PosDef :=
  (noisePrecMat_posDef hpsd hpd hσ).inv

/-- **Noise covariance for point-wise bounded noise** (special case 1 of Assumption 1,
`main.tex:360–362`): `K^w_σ = diag(σ_1², …, σ_N²)` for `P^w_j = e_j e_jᵀ` and `σ > 0`. -/
theorem noiseCovMat_pointwise {σ : Fin N → ℝ} (hσ : PosNoiseParams σ) :
    noiseCovMat (fun j : Fin N ↦ Matrix.single j j (1 : ℝ)) σ =
      Matrix.diagonal (fun j : Fin N ↦ (σ j) ^ 2) := by
  rw [noiseCovMat_def]
  refine Matrix.inv_eq_right_inv ?_
  have hprec : noisePrecMat (fun j : Fin N ↦ Matrix.single j j (1 : ℝ)) σ =
      Matrix.diagonal (fun j : Fin N ↦ (σ j)⁻¹ ^ 2) := by
    ext a b
    simp only [noisePrecMat_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hja : j = a
      · subst hja; simp [hab]
      · simp [hja]
  rw [hprec, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have hne : σ a ≠ 0 := ne_of_gt (hσ a)
    simp only [↓reduceIte, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  · simp [hab]

/-- **Noise covariance for single-ellipsoid noise** (special case 2 of Assumption 1,
`main.tex:363–366`): `K^w_σ = σ_1² (P^w_1)⁻¹` for `n_con = 1`, `P^w_1` positive definite, and
`σ_1 > 0`. -/
theorem noiseCovMat_single {P_1 : Matrix (Fin N) (Fin N) ℝ} (hpd : P_1.PosDef)
    {σ : Fin 1 → ℝ} (hσ : PosNoiseParams σ) :
    noiseCovMat (fun _ : Fin 1 ↦ P_1) σ = ((σ 0) ^ 2) • P_1⁻¹ := by
  rw [noiseCovMat_def]
  refine Matrix.inv_eq_right_inv ?_
  have hprec : noisePrecMat (fun _ : Fin 1 ↦ P_1) σ = ((σ 0)⁻¹ ^ 2) • P_1 := by
    simp [noisePrecMat_def]
  have hmul : P_1 * P_1⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P_1).mp hpd.isUnit)
  rw [hprec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, ← mul_pow,
    inv_mul_cancel₀ (ne_of_gt (hσ 0)), one_pow, one_smul]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Projected Gram matrix `\hat{K}_σ = Cᵀ K^f_{1:N,1:N} C + K^w_σ ∈ ℝ^{N × N}`. -/
noncomputable def gramMat (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (σ : Fin n_con → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c + noiseCovMat P_w σ

/-- Definitional unfolding of `gramMat`. -/
theorem gramMat_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (σ : Fin n_con → ℝ) :
    gramMat H x c P_w σ =
      (measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c + noiseCovMat P_w σ :=
  rfl

/-- `gramMat H x c P_w σ` is positive definite for `σ > 0`. -/
theorem gramMat_posDef (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    (gramMat H x c P_w σ).PosDef := by
  have hK_psd : ((measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [transpose_mul, transpose_transpose]
      have hh := kernelBlockMat_isHermitian H x
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
      rw [hh, Matrix.mul_assoc]
    · simp only [star_trivial]
      have hquad : v ⬝ᵥ (((measBlockMat c)ᵀ * kernelBlockMat H x x * measBlockMat c) *ᵥ v) =
          (measBlockMat c *ᵥ v) ⬝ᵥ (kernelBlockMat H x x *ᵥ (measBlockMat c *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hquad]
      simpa using (kernelBlockMat_posSemidef H x).dotProduct_mulVec_nonneg (measBlockMat c *ᵥ v)
  exact Matrix.PosDef.posSemidef_add hK_psd (noiseCovMat_posDef hpsd hpd hσ)

/-- Multi-output GP posterior mean `f^μ_σ(x_{N+1}) = K^f_{N+1,1:N} C \hat{K}_σ⁻¹ y`. -/
noncomputable def gpPosteriorMean (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) (x_test : X) : EuclideanSpace ℝ (Fin n_f) :=
  WithLp.toLp 2 fun a : Fin n_f ↦
    ((kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
      (gramMat H x c P_w σ)⁻¹) *ᵥ y) (0, a)

/-- Definitional unfolding of `gpPosteriorMean`. -/
theorem gpPosteriorMean_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (σ : Fin n_con → ℝ) (x_test : X) :
    gpPosteriorMean H x c y P_w σ x_test =
      WithLp.toLp 2 fun a : Fin n_f ↦
        ((kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
          (gramMat H x c P_w σ)⁻¹) *ᵥ y) (0, a) :=
  rfl

/-- Multi-output GP posterior covariance
`Σ^f_σ(x_{N+1}) = K^f_{N+1,N+1} - K^f_{N+1,1:N} C \hat{K}_σ⁻¹ Cᵀ K^f_{1:N,N+1}`. -/
noncomputable def gpPosteriorCov (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (σ : Fin n_con → ℝ)
    (x_test : X) : Matrix (Fin n_f) (Fin n_f) ℝ :=
  let K_tt := kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test)
  let K_tx := kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x
  let K_xt := kernelBlockMat H x (fun _ : Fin 1 ↦ x_test)
  let M := K_tt - K_tx * measBlockMat c * (gramMat H x c P_w σ)⁻¹ * (measBlockMat c)ᵀ * K_xt
  Matrix.of fun a b ↦ M (0, a) (0, b)

/-- Definitional unfolding of `gpPosteriorCov`. -/
theorem gpPosteriorCov_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (σ : Fin n_con → ℝ)
    (x_test : X) :
    gpPosteriorCov H x c P_w σ x_test =
      let K_tt := kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test)
      let K_tx := kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x
      let K_xt := kernelBlockMat H x (fun _ : Fin 1 ↦ x_test)
      let M := K_tt - K_tx * measBlockMat c * (gramMat H x c P_w σ)⁻¹ * (measBlockMat c)ᵀ * K_xt
      Matrix.of fun a b ↦ M (0, a) (0, b) :=
  rfl

/-- Dual scaling factor
`β_σ = √(Γ_f² + ∑_{j=1}^{n_con} Γ_{w,j}² / σ_j² - ‖y‖_{\hat{K}_σ⁻¹}²)`. -/
noncomputable def dualBeta (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (σ : Fin n_con → ℝ) : ℝ :=
  Real.sqrt (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
    y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y))

/-- Definitional unfolding of `dualBeta`. -/
theorem dualBeta_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (σ : Fin n_con → ℝ) :
    dualBeta H x c y P_w Γ_w Γ_f σ =
      Real.sqrt (Γ_f ^ 2 + ∑ j : Fin n_con, (Γ_w j) ^ 2 / (σ j) ^ 2 -
        y ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ y)) :=
  rfl

/-- GP-based dual upper bound function
`\overline{f}^σ_h(x_{N+1}) = hᵀ f^μ_σ(x_{N+1}) + β_σ √(hᵀ Σ^f_σ(x_{N+1}) h)`. -/
noncomputable def dualBound (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (x_test : X) (σ : Fin n_con → ℝ) : ℝ :=
  ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
    dualBeta H x c y P_w Γ_w Γ_f σ *
      Real.sqrt (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp))

/-- Definitional unfolding of `dualBound`. -/
theorem dualBound_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : ℝ) (h : EuclideanSpace ℝ (Fin n_f))
    (x_test : X) (σ : Fin n_con → ℝ) :
    dualBound H x c y P_w Γ_w Γ_f h x_test σ =
      ⟪h, gpPosteriorMean H x c y P_w σ x_test⟫_ℝ +
        dualBeta H x c y P_w Γ_w Γ_f σ *
          Real.sqrt (h.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h.ofLp)) :=
  rfl

end GPDefinitions

end Papers.arxiv_2603_16481

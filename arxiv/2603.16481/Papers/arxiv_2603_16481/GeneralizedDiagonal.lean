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

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import PaperLib.Analysis.ReproducingKernel.SmoothSobolev.ProductDuality
public import Papers.arxiv_2603_16481.GeneralizedInvex
public import Papers.arxiv_2603_16481.RepresenterAndDuality

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Component-Wise RKHS-Norm Bounds on Diagonal Product RKHSs (Appendix E.5)

This module formalizes Subsection E.5 (`\label{sec:app_general_examples_componentwise_bounds}`,
`main.tex:1804–1975`) of Lahr et al. (2026), *Optimal uncertainty bounds for multivariate kernel
regression under bounded noise: A Gaussian process-based dual function* (`arXiv:2603.16481v3`),
under standard Lean axioms:

- **Diagonal product RKHS kernel** (`\label{ass:app_rkhs_norm_f_diag}`, `main.tex:1812–1825`):
  on `RKHS.ProductRKHS H_l`, the reproducing kernel is diagonal (`productRKHS_kernel_apply`) and
  `kernelBlockMat (RKHS.ProductRKHS H_l)` decomposes as the sum of masked scalar kernel block
  matrices (`kernelBlockMat_productRKHS_eq_sum`).
- **Convex and invex corollaries** (`\label{thm:app_general_examples_diag_convex}`,
  `main.tex:1859–1962`): strong duality, convexity/differentiability of `diagConvexDualObj`, and
  strong duality/invexity of `diagInvexDualObj` along any `GenInvexTrafo` are proved for
  arbitrary positive-semidefinite component scalar RKHSs `H_l l` and arbitrary (possibly repeated)
  inputs by per-component Gram factorization (`exists_isFeatureFactorization`) and scalar nodal
  projection, avoiding matrix inversion of `K^{f,l}_{1:N+1,1:N+1}`.
-/

public section

open InnerProductSpace Matrix Set Filter
open scoped ComplexOrder Topology

namespace Papers.arxiv_2603_16481

/-! ### Private Matrix, Scalar RKHS, and Nodal Projection Helpers -/

section PrivateHelpers

private theorem posDef_mul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private theorem posSemidef_transpose {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) : Mᵀ = M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]

private theorem dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem scalar_kernel_inner_eq {X : Type*} (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ] (x₁ x₂ : X) :
    RKHS.kernel F x₁ x₂ (1 : ℝ) = ⟪RKHS.kerFun F x₁ (1 : ℝ), RKHS.kerFun F x₂ (1 : ℝ)⟫_ℝ := by
  have h1 : ⟪(1 : ℝ), RKHS.kernel F x₁ x₂ (1 : ℝ)⟫_ℝ = RKHS.kernel F x₁ x₂ (1 : ℝ) := by simp
  rw [← h1, real_inner_comm, RKHS.kernel_inner, real_inner_comm]

private theorem scalar_kernel_symm {X : Type*} (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ] (x₁ x₂ : X) :
    RKHS.kernel F x₁ x₂ (1 : ℝ) = RKHS.kernel F x₂ x₁ (1 : ℝ) := by
  rw [scalar_kernel_inner_eq, scalar_kernel_inner_eq, real_inner_comm]

private theorem scalar_kernelBlockMat_posSemidef {X : Type*} {m : ℕ} (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ]
    (z : Fin m → X) :
    (Matrix.of fun (p q : Fin m × Fin 1) ↦ RKHS.kernel F (z p.1) (z q.1) (1 : ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext p q; exact scalar_kernel_symm F (z q.1) (z p.1), fun α ↦ ?_⟩
  have hq : α ⬝ᵥ ((Matrix.of fun (p q : Fin m × Fin 1) ↦
      RKHS.kernel F (z p.1) (z q.1) (1 : ℝ)) *ᵥ α) =
      ‖∑ p : Fin m × Fin 1, α p • RKHS.kerFun F (z p.1) (1 : ℝ)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, mulVec, Matrix.of_apply, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [scalar_kernel_inner_eq]; ring
  simp only [star_trivial, hq]; exact sq_nonneg _

private theorem transpose_mulVec_surjective_of_injective' {m r : ℕ}
    {Φ : Matrix (Fin m × Fin 1) (Fin r) ℝ} (hinj : Function.Injective Φ.mulVec) :
    Function.Surjective Φᵀ.mulVec := by
  classical
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.range (toEuclideanLin Φᵀ)
  have hL_top : L = ⊤ := by
    by_contra hne
    have hL_orth_ne : Lᗮ ≠ ⊥ := by rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_orth_ne
    have hΦw : Φ.mulVec w.ofLp = 0 := by
      ext p
      have hp : ⟪toEuclideanLin Φᵀ (EuclideanSpace.single p 1), w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' L w).mp hw_orth _ (LinearMap.mem_range_self _ _)
      have hcalc : ⟪toEuclideanLin Φᵀ (EuclideanSpace.single p 1), w⟫_ℝ = (Φ *ᵥ w.ofLp) p := by
        simp only [toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
          RCLike.conj_to_real, transpose_apply, mulVec, dotProduct, EuclideanSpace.single,
          PiLp.ofLp_single, Pi.single_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _) fun i _ hip ↦ by simp [hip]]
        simp [mul_comm]
      rwa [hcalc] at hp
    exact hw_ne (WithLp.ofLp_injective 2 (hinj (by simpa using hΦw)))
  intro θ
  obtain ⟨α, hα⟩ := show (WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin r)) ∈ L by
    rw [hL_top]; exact Submodule.mem_top
  refine ⟨α.ofLp, ?_⟩
  ext k
  simpa [toEuclideanLin, Matrix.toLpLin_apply] using
    congr_arg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp k) hα

private noncomputable def scalarNodalSubspace {X : Type*} {N : ℕ} (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ]
    (z : Fin (N + 1) → X) : Submodule ℝ F :=
  Submodule.span ℝ (Set.range fun i : Fin (N + 1) ↦ RKHS.kerFun F (z i) (1 : ℝ))

private instance instFiniteDimensionalScalarNodalSubspace {X : Type*} {N : ℕ} (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ]
    (z : Fin (N + 1) → X) : FiniteDimensional ℝ (scalarNodalSubspace F z) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private theorem scalarNodalProjection_exists_theta {X : Type*} {N r : ℕ} (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ]
    (z : Fin (N + 1) → X) {Φ : Matrix (Fin (N + 1) × Fin 1) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦ RKHS.kernel F (z p.1) (z q.1) (1 : ℝ)) Φ)
    (g : F) :
    ∃ θ : Fin r → ℝ, θ ⬝ᵥ θ ≤ ‖g‖ ^ 2 ∧ ∀ i : Fin (N + 1), (Φ *ᵥ θ) (i, 0) = g (z i) := by
  let V := scalarNodalSubspace F z; let proj : F := (V.orthogonalProjectionOnto g : F)
  have hproj_mem : proj ∈ V := (V.orthogonalProjectionOnto g).2
  dsimp only [V, scalarNodalSubspace] at hproj_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hproj_mem
  obtain ⟨α₀, hα₀⟩ := hproj_mem; let α : Fin (N + 1) × Fin 1 → ℝ := fun p ↦ α₀ p.1
  have hproj_eq : proj = ∑ p : Fin (N + 1) × Fin 1, α p • RKHS.kerFun F (z p.1) (1 : ℝ) := by
    rw [← hα₀, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ by simp [α]
  let K := Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦ RKHS.kernel F (z p.1) (z q.1) (1 : ℝ)
  let θ : Fin r → ℝ := Φᵀ *ᵥ α
  have hΦθ : Φ *ᵥ θ = K *ᵥ α := by
    dsimp only [θ, K]; rw [hPhi.1, Matrix.mulVec_mulVec]
  have hnorm_proj : θ ⬝ᵥ θ = ‖proj‖ ^ 2 := by
    dsimp only [θ]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΦθ,
      ← real_inner_self_eq_norm_sq, hproj_eq, sum_inner]
    simp only [dotProduct, mulVec, K, Matrix.of_apply, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [scalar_kernel_inner_eq]; ring
  have hle : ‖proj‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    simpa [proj] using pow_le_pow_left₀ (norm_nonneg _)
      (V.norm_orthogonalProjectionOnto_apply_le g) 2
  refine ⟨θ, hnorm_proj ▸ hle, fun i ↦ ?_⟩
  have hproj_eval : proj (z i) = g (z i) := by
    have h1 := V.inner_orthogonalProjectionOnto_eq_of_mem_left
      ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩ g
    have hl : ⟪RKHS.kerFun F (z i) (1 : ℝ), proj⟫_ℝ = proj (z i) := by
      rw [RKHS.kerFun_inner]; simp
    have hr : ⟪RKHS.kerFun F (z i) (1 : ℝ), g⟫_ℝ = g (z i) := by
      rw [RKHS.kerFun_inner]; simp
    exact hl.symm.trans (h1.trans hr)
  rw [← hproj_eval, hΦθ, hproj_eq]
  have h1 : ⟪(1 : ℝ),
      (∑ p : Fin (N + 1) × Fin 1, α p • RKHS.kerFun F (z p.1) (1 : ℝ)) (z i)⟫_ℝ =
      (∑ p : Fin (N + 1) × Fin 1, α p • RKHS.kerFun F (z p.1) (1 : ℝ)) (z i) := by simp
  rw [← h1, ← RKHS.kerFun_inner, inner_sum]
  simp only [K, mulVec, dotProduct, Matrix.of_apply, real_inner_smul_right,
    ← scalar_kernel_inner_eq]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

private theorem scalar_exists_fun_of_theta {X : Type*} {N r : ℕ} (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F X ℝ]
    (z : Fin (N + 1) → X) {Φ : Matrix (Fin (N + 1) × Fin 1) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦ RKHS.kernel F (z p.1) (z q.1) (1 : ℝ)) Φ)
    (θ : Fin r → ℝ) :
    ∃ g : F, ‖g‖ ^ 2 = θ ⬝ᵥ θ ∧ ∀ i : Fin (N + 1), g (z i) = (Φ *ᵥ θ) (i, 0) := by
  obtain ⟨α, rfl⟩ := transpose_mulVec_surjective_of_injective' hPhi.2 θ
  let g : F := ∑ p : Fin (N + 1) × Fin 1, α p • RKHS.kerFun F (z p.1) (1 : ℝ)
  let K := Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦ RKHS.kernel F (z p.1) (z q.1) (1 : ℝ)
  have hΦα : Φ *ᵥ (Φᵀ *ᵥ α) = K *ᵥ α := by
    dsimp only [K]; rw [hPhi.1, Matrix.mulVec_mulVec]
  refine ⟨g, ?_, fun i ↦ ?_⟩
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hΦα, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp only [g, dotProduct, mulVec, K, Matrix.of_apply, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [scalar_kernel_inner_eq]; ring
  · have h1 : ⟪(1 : ℝ), g (z i)⟫_ℝ = g (z i) := by simp
    rw [← h1, ← RKHS.kerFun_inner]
    dsimp only [g]; rw [inner_sum, hΦα]
    simp only [real_inner_smul_right, K, mulVec, dotProduct, Matrix.of_apply,
      ← scalar_kernel_inner_eq]
    refine Finset.sum_congr rfl fun p _ ↦ by ring

end PrivateHelpers

/-! ### Diagonal Product RKHS Kernel, Definitions, and Positivity -/

section NoiseAndGammaDefs

variable {N n_f n_con : ℕ}

/-- Weighted noise precision matrix `P^w_λ = ∑_{j=1}^{n_con} λ_{n_f + j} P^w_j`. -/
@[expose] def diagNoisePrecMat (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_f + n_con) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ j : Fin n_con, lam (Fin.natAdd n_f j) • P_w j

theorem diagNoisePrecMat_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_f + n_con) → ℝ) :
    diagNoisePrecMat P_w lam = ∑ j : Fin n_con, lam (Fin.natAdd n_f j) • P_w j := rfl

/-- Equivalent noise covariance `K^w_λ = (P^w_λ)⁻¹` (`main.tex:1599–1601`, `1843–1849`). -/
@[expose] noncomputable def diagNoiseCovMat (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_f + n_con) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (diagNoisePrecMat P_w lam)⁻¹

theorem diagNoiseCovMat_def (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_f + n_con) → ℝ) :
    diagNoiseCovMat P_w lam = (diagNoisePrecMat P_w lam)⁻¹ := rfl

/-- Weighted squared radius `Γ_λ² = ∑_l λ_l Γ_{f,l}² + ∑_j λ_{n_f + j} Γ_{w,j}²`. -/
@[expose] def diagGammaSq (Γ_f : Fin n_f → ℝ) (Γ_w : Fin n_con → ℝ)
    (lam : Fin (n_f + n_con) → ℝ) : ℝ :=
  (∑ l : Fin n_f, lam (Fin.castAdd n_con l) * (Γ_f l) ^ 2) +
    ∑ j : Fin n_con, lam (Fin.natAdd n_f j) * (Γ_w j) ^ 2

theorem diagGammaSq_def (Γ_f : Fin n_f → ℝ) (Γ_w : Fin n_con → ℝ)
    (lam : Fin (n_f + n_con) → ℝ) :
    diagGammaSq Γ_f Γ_w lam =
      (∑ l : Fin n_f, lam (Fin.castAdd n_con l) * (Γ_f l) ^ 2) +
        ∑ j : Fin n_con, lam (Fin.natAdd n_f j) * (Γ_w j) ^ 2 := rfl

/-- `diagNoisePrecMat P_w lam` is positive definite for `λ ∈ ℝ_{>0}^{n_f + n_con}`. -/
theorem diagNoisePrecMat_posDef {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    (diagNoisePrecMat P_w lam).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(by
    rw [diagNoisePrecMat_def]; exact (Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (hpsd j).smul (hlam (Fin.natAdd n_f j)).le).isHermitian), fun v hv ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n_con, 0 < v ⬝ᵥ (P_w j₀ *ᵥ v) := by
    by_contra! hall; have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
    simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum] at hpos
    linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hall j]
  have hrest := Finset.sum_nonneg (s := Finset.univ.erase j₀) fun j _ ↦
    mul_nonneg (hlam (Fin.natAdd n_f j)).le (by simpa using (hpsd j).dotProduct_mulVec_nonneg v)
  simp only [star_trivial, diagNoisePrecMat_def, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  linarith [mul_pos (hlam (Fin.natAdd n_f j₀)) hj₀]

/-- `diagNoiseCovMat P_w lam` is positive definite for `λ ∈ ℝ_{>0}^{n_f + n_con}`. -/
theorem diagNoiseCovMat_posDef {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    (diagNoiseCovMat P_w lam).PosDef := (diagNoisePrecMat_posDef hpsd hpd hlam).inv

end NoiseAndGammaDefs

section DiagonalDefsAndKernel

variable {X : Type*} {N n_f n_con : ℕ}
variable (H_l : Fin n_f → Type*) [∀ l, NormedAddCommGroup (H_l l)]
  [∀ l, InnerProductSpace ℝ (H_l l)] [∀ l, CompleteSpace (H_l l)]
  [∀ l, RKHS ℝ (H_l l) X ℝ]

/-- **Component-wise RKHS-norm assumption** (`\label{ass:app_rkhs_norm_f_diag}`,
`main.tex:1812–1825`). -/
@[expose] def DiagRKHSNormAssump (Γ_f : Fin n_f → ℝ) (f_tr : RKHS.ProductRKHS H_l) : Prop :=
  (∀ l : Fin n_f, 0 < Γ_f l) ∧ ∀ l : Fin n_f, ‖f_tr.ofLp l‖ < Γ_f l

theorem diagRKHSNormAssump_def (Γ_f : Fin n_f → ℝ) (f_tr : RKHS.ProductRKHS H_l) :
    DiagRKHSNormAssump H_l Γ_f f_tr =
      ((∀ l : Fin n_f, 0 < Γ_f l) ∧ ∀ l : Fin n_f, ‖f_tr.ofLp l‖ < Γ_f l) := rfl

/-- Feasible set for Problem (`\label{eq:app_inf_opt_infdim_diag}`, `main.tex:1830–1840`). -/
@[expose] def diagInfDimFeasibleSet (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : Fin n_f → ℝ) :
    Set (RKHS.ProductRKHS H_l × (Fin N → ℝ)) :=
  { p | (∀ i : Fin N, ⟪c i, p.1 (x i)⟫_ℝ + p.2 i = y i) ∧
        (∀ j : Fin n_con, p.2 ⬝ᵥ ((P_w j) *ᵥ p.2) ≤ (Γ_w j) ^ 2) ∧
        ∀ l : Fin n_f, ‖p.1.ofLp l‖ ^ 2 ≤ (Γ_f l) ^ 2 }

theorem diagInfDimFeasibleSet_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : Fin n_f → ℝ) :
    diagInfDimFeasibleSet H_l x c y P_w Γ_w Γ_f =
      { p | (∀ i : Fin N, ⟪c i, p.1 (x i)⟫_ℝ + p.2 i = y i) ∧
            (∀ j : Fin n_con, p.2 ⬝ᵥ ((P_w j) *ᵥ p.2) ≤ (Γ_w j) ^ 2) ∧
            ∀ l : Fin n_f, ‖p.1.ofLp l‖ ^ 2 ≤ (Γ_f l) ^ 2 } := rfl

@[simp]
theorem mem_diagInfDimFeasibleSet_iff {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {p : RKHS.ProductRKHS H_l × (Fin N → ℝ)} :
    p ∈ diagInfDimFeasibleSet H_l x c y P_w Γ_w Γ_f ↔
      (∀ i : Fin N, ⟪c i, p.1 (x i)⟫_ℝ + p.2 i = y i) ∧
      (∀ j : Fin n_con, p.2 ⬝ᵥ ((P_w j) *ᵥ p.2) ≤ (Γ_w j) ^ 2) ∧
      ∀ l : Fin n_f, ‖p.1.ofLp l‖ ^ 2 ≤ (Γ_f l) ^ 2 := Iff.rfl

/-- Optimal worst-case bound `\overline{f}_h(x_{N+1})`. -/
@[expose] noncomputable def diagInfDimWorstCaseBound (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) : ℝ :=
  sSup ((fun p : RKHS.ProductRKHS H_l × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
    diagInfDimFeasibleSet H_l x c y P_w Γ_w Γ_f)

theorem diagInfDimWorstCaseBound_def (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h x_test =
      sSup ((fun p : RKHS.ProductRKHS H_l × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
        diagInfDimFeasibleSet H_l x c y P_w Γ_w Γ_f) := rfl

/-- Masked kernel block matrix `K^{f,l}_{z₁, z₂}` (`main.tex:1850–1853`, `1902`). -/
@[expose] noncomputable def diagKernelBlockMat {m₁ m₂ : ℕ} (l : Fin n_f)
    (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    Matrix (Fin m₁ × Fin n_f) (Fin m₂ × Fin n_f) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = l ∧ q.2 = l then RKHS.kernel (H_l l) (z₁ p.1) (z₂ q.1) (1 : ℝ) else 0

theorem diagKernelBlockMat_def {m₁ m₂ : ℕ} (l : Fin n_f)
    (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    diagKernelBlockMat H_l l z₁ z₂ = Matrix.of fun p q ↦
      if p.2 = l ∧ q.2 = l then RKHS.kernel (H_l l) (z₁ p.1) (z₂ q.1) (1 : ℝ) else 0 := rfl

@[simp]
theorem diagKernelBlockMat_apply {m₁ m₂ : ℕ} (l : Fin n_f) (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X)
    (p : Fin m₁ × Fin n_f) (q : Fin m₂ × Fin n_f) :
    diagKernelBlockMat H_l l z₁ z₂ p q =
      if p.2 = l ∧ q.2 = l then RKHS.kernel (H_l l) (z₁ p.1) (z₂ q.1) (1 : ℝ) else 0 := rfl

/-- Scaled diagonal kernel block matrix `K^{f,λ}_{z₁, z₂} = ∑_l λ_l⁻¹ K^{f,l}_{z₁, z₂}`
(`\label{eq:app_kernel_ex_2_diag}`, `main.tex:1848`). -/
@[expose] noncomputable def diagScaledKernelBlockMat {m₁ m₂ : ℕ}
    (lam : Fin (n_f + n_con) → ℝ) (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    Matrix (Fin m₁ × Fin n_f) (Fin m₂ × Fin n_f) ℝ :=
  ∑ l : Fin n_f, (lam (Fin.castAdd n_con l))⁻¹ • diagKernelBlockMat H_l l z₁ z₂

theorem diagScaledKernelBlockMat_def {m₁ m₂ : ℕ}
    (lam : Fin (n_f + n_con) → ℝ) (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    diagScaledKernelBlockMat (n_con := n_con) H_l lam z₁ z₂ =
      ∑ l : Fin n_f, (lam (Fin.castAdd n_con l))⁻¹ • diagKernelBlockMat H_l l z₁ z₂ := rfl

theorem diagScaledKernelBlockMat_apply {m₁ m₂ : ℕ}
    (lam : Fin (n_f + n_con) → ℝ) (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X)
    (p : Fin m₁ × Fin n_f) (q : Fin m₂ × Fin n_f) :
    diagScaledKernelBlockMat (n_con := n_con) H_l lam z₁ z₂ p q =
      if p.2 = q.2 then
        (lam (Fin.castAdd n_con p.2))⁻¹ * RKHS.kernel (H_l p.2) (z₁ p.1) (z₂ q.1) (1 : ℝ)
      else 0 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  rw [diagScaledKernelBlockMat_def, Matrix.sum_apply]
  by_cases hpq : p2 = q2
  · subst hpq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_eq_single_of_mem p2 (Finset.mem_univ _) fun l _ hlp ↦ by simp [Ne.symm hlp]]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hpl : p2 = l
    · subst hpl; simp [Ne.symm hpq]
    · simp [hpl]

/-- Projected Gram matrix `\hat{K}_λ = Cᵀ K^{f,λ}_{1:N,1:N} C + K^w_λ` (`main.tex:1843–1849`). -/
@[expose] noncomputable def diagGramMat (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_f + n_con) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (measBlockMat c)ᵀ * diagScaledKernelBlockMat H_l lam x x * measBlockMat c +
    diagNoiseCovMat P_w lam

theorem diagGramMat_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_f + n_con) → ℝ) :
    diagGramMat H_l x c P_w lam =
      (measBlockMat c)ᵀ * diagScaledKernelBlockMat H_l lam x x * measBlockMat c +
        diagNoiseCovMat P_w lam := rfl

/-- Diagonal-kernel GP posterior mean `f^μ[λ](x_{N+1})`. -/
@[expose] noncomputable def diagPosteriorMean (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_f + n_con) → ℝ) (x_test : X) : EuclideanSpace ℝ (Fin n_f) :=
  WithLp.toLp 2 fun a : Fin n_f ↦
    ((diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
      (diagGramMat H_l x c P_w lam)⁻¹) *ᵥ y) (0, a)

theorem diagPosteriorMean_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (n_f + n_con) → ℝ) (x_test : X) :
    diagPosteriorMean H_l x c y P_w lam x_test =
      WithLp.toLp 2 fun a : Fin n_f ↦
        ((diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) x * measBlockMat c *
          (diagGramMat H_l x c P_w lam)⁻¹) *ᵥ y) (0, a) := rfl

/-- Diagonal-kernel GP posterior covariance `Σ^f[λ](x_{N+1})`. -/
@[expose] noncomputable def diagPosteriorCov (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_f + n_con) → ℝ)
    (x_test : X) : Matrix (Fin n_f) (Fin n_f) ℝ :=
  let K_tt := diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test)
  let K_tx := diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) x
  let K_xt := diagScaledKernelBlockMat H_l lam x (fun _ : Fin 1 ↦ x_test)
  let M := K_tt - K_tx * measBlockMat c * (diagGramMat H_l x c P_w lam)⁻¹ *
    (measBlockMat c)ᵀ * K_xt
  Matrix.of fun a b ↦ M (0, a) (0, b)

theorem diagPosteriorCov_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (n_f + n_con) → ℝ) (x_test : X) :
    diagPosteriorCov H_l x c P_w lam x_test =
      let K_tt :=
        diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test)
      let K_tx := diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) x
      let K_xt := diagScaledKernelBlockMat H_l lam x (fun _ : Fin 1 ↦ x_test)
      let M := K_tt - K_tx * measBlockMat c * (diagGramMat H_l x c P_w lam)⁻¹ *
        (measBlockMat c)ᵀ * K_xt
      Matrix.of fun a b ↦ M (0, a) (0, b) := rfl

/-- Diagonal-kernel scaling factor `β[λ] = √(Γ_λ² - ‖y‖_{\hat{K}_λ⁻¹}²)`. -/
@[expose] noncomputable def diagBeta (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ)
    (Γ_w : Fin n_con → ℝ) (Γ_f : Fin n_f → ℝ) (lam : Fin (n_f + n_con) → ℝ) : ℝ :=
  Real.sqrt (diagGammaSq Γ_f Γ_w lam - y ⬝ᵥ ((diagGramMat H_l x c P_w lam)⁻¹ *ᵥ y))

theorem diagBeta_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (lam : Fin (n_f + n_con) → ℝ) :
    diagBeta H_l x c y P_w Γ_w Γ_f lam =
      Real.sqrt (diagGammaSq Γ_f Γ_w lam - y ⬝ᵥ ((diagGramMat H_l x c P_w lam)⁻¹ *ᵥ y)) := rfl

/-- Convex dual objective `\overline{f}^λ_h(x_{N+1})`
(`\label{eq:app_general_examples_diag_convex}`, `main.tex:1863`). -/
@[expose] noncomputable def diagConvexDualObj (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (lam : Fin (n_f + n_con) → ℝ) : ℝ :=
  ⟪h, diagPosteriorMean H_l x c y P_w lam x_test⟫_ℝ +
    (h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp) +
      (diagBeta H_l x c y P_w Γ_w Γ_f lam) ^ 2) / 2

theorem diagConvexDualObj_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (lam : Fin (n_f + n_con) → ℝ) :
    diagConvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam =
      ⟪h, diagPosteriorMean H_l x c y P_w lam x_test⟫_ℝ +
        (h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp) +
          (diagBeta H_l x c y P_w Γ_w Γ_f lam) ^ 2) / 2 := rfl

/-- Invex dual objective `\overline{f}^φ_h(x_{N+1})` evaluated at `λ = ρ(φ)`
(`main.tex:1953`). -/
@[expose] noncomputable def diagInvexDualObj (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (lam : Fin (n_f + n_con) → ℝ) : ℝ :=
  ⟪h, diagPosteriorMean H_l x c y P_w lam x_test⟫_ℝ +
    diagBeta H_l x c y P_w Γ_w Γ_f lam *
      Real.sqrt (h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp))

theorem diagInvexDualObj_def (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (y : Fin N → ℝ) (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) (Γ_w : Fin n_con → ℝ)
    (Γ_f : Fin n_f → ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (lam : Fin (n_f + n_con) → ℝ) :
    diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam =
      ⟪h, diagPosteriorMean H_l x c y P_w lam x_test⟫_ℝ +
        diagBeta H_l x c y P_w Γ_w Γ_f lam *
          Real.sqrt (h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp)) := rfl

private theorem productRKHS_kerFun_ofLp_eq (x : X) (a : Fin n_f) :
    (RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ))).ofLp a =
      RKHS.kerFun (H_l a) x (1 : ℝ) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  let g : RKHS.ProductRKHS H_l := ⟨WithLp.toLp 2 fun j ↦ if h : j = a then h ▸ u else 0⟩
  have h1 : ⟪RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ)), g⟫_ℝ =
      ⟪(RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ))).ofLp a, u⟫_ℝ := by
    rw [RKHS.inner_productRKHS,
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun j _ hja ↦ by simp [g, hja]]
    simp [g]
  have h2 : ⟪RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ)), g⟫_ℝ =
      ⟪RKHS.kerFun (H_l a) x (1 : ℝ), u⟫_ℝ := by
    rw [RKHS.kerFun_inner, RKHS.kerFun_inner]
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun j _ hja ↦ by simp [hja]]
    simp [g]
  exact h1.symm.trans h2

private theorem productRKHS_kerFun_ofLp_ne (x : X) {a l : Fin n_f} (hla : l ≠ a) :
    (RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ))).ofLp l = 0 := by
  let u := (RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ))).ofLp l
  let g : RKHS.ProductRKHS H_l := ⟨WithLp.toLp 2 fun j ↦ if h : j = l then h ▸ u else 0⟩
  have h1 : ⟪RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ)), g⟫_ℝ =
      ⟪u, u⟫_ℝ := by
    rw [RKHS.inner_productRKHS,
      Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hjl ↦ by simp [g, hjl]]
    simp [g, u]
  have h2 : ⟪RKHS.kerFun (RKHS.ProductRKHS H_l) x (EuclideanSpace.single a (1 : ℝ)), g⟫_ℝ = 0 := by
    rw [RKHS.kerFun_inner]
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun j _ hja ↦ by simp [hja]]
    simp [g, hla.symm]
  exact inner_self_eq_zero.mp (h1.symm.trans h2)

/-- The reproducing kernel of `RKHS.ProductRKHS H_l` is diagonal in the output coordinate
(`\label{ass:app_rkhs_norm_f_diag}`, `main.tex:1817`). -/
theorem productRKHS_kernel_apply (x₁ x₂ : X) (a b : Fin n_f) :
    ⟪EuclideanSpace.single a (1 : ℝ),
      RKHS.kernel (RKHS.ProductRKHS H_l) x₁ x₂ (EuclideanSpace.single b (1 : ℝ))⟫_ℝ =
      if a = b then RKHS.kernel (H_l a) x₁ x₂ (1 : ℝ) else 0 := by
  rw [real_inner_comm, RKHS.kernel_inner, RKHS.inner_productRKHS]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun l _ hla ↦ by
        rw [productRKHS_kerFun_ofLp_ne H_l x₂ hla,
          productRKHS_kerFun_ofLp_ne H_l x₁ hla, inner_zero_left]]
    rw [productRKHS_kerFun_ofLp_eq, productRKHS_kerFun_ofLp_eq, ← scalar_kernel_inner_eq]
    exact scalar_kernel_symm (H_l a) x₂ x₁
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hla : l = a
    · subst hla; rw [productRKHS_kerFun_ofLp_ne H_l x₂ hab, inner_zero_left]
    · rw [productRKHS_kerFun_ofLp_ne H_l x₁ hla, inner_zero_right]

/-- `kernelBlockMat (RKHS.ProductRKHS H_l) z₁ z₂` decomposes as the sum of masked component
kernel matrices `diagKernelBlockMat H_l l z₁ z₂` (`main.tex:1853`). -/
theorem kernelBlockMat_productRKHS_eq_sum {m₁ m₂ : ℕ} (z₁ : Fin m₁ → X) (z₂ : Fin m₂ → X) :
    kernelBlockMat (RKHS.ProductRKHS H_l) z₁ z₂ =
      ∑ l : Fin n_f, diagKernelBlockMat H_l l z₁ z₂ := by
  ext p q
  rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
  rw [kernelBlockMat_apply, productRKHS_kernel_apply, Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun l _ hla ↦ by simp [Ne.symm hla]]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]; symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hal : a = l
    · subst hal; simp [Ne.symm hab]
    · simp [hal]

/-- `diagGramMat H_l x c P_w lam` is positive definite for every `λ ∈ ℝ_{>0}^{n_f + n_con}`. -/
theorem diagGramMat_posDef (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    (diagGramMat H_l x c P_w lam).PosDef := by
  have hblk_psd : ∀ l : Fin n_f, (diagKernelBlockMat H_l l x x).PosSemidef := by
    intro l; rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun α ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext p q
      simp only [transpose_apply, diagKernelBlockMat_apply]
      by_cases h : q.2 = l ∧ p.2 = l
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h.2, h.1⟩ hn)]
        exact scalar_kernel_symm (H_l l) (x q.1) (x p.1)
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
          ite_eq_right_iff.mpr (fun h' ↦ absurd ⟨h'.2, h'.1⟩ h)]
    · have hq : α ⬝ᵥ (diagKernelBlockMat H_l l x x *ᵥ α) =
          ‖∑ i : Fin N, α (i, l) • RKHS.kerFun (H_l l) (x i) (1 : ℝ)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, diagKernelBlockMat_apply,
          inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun a _ hal ↦ by simp [hal]]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun b _ hbl ↦ by simp [hbl]]
        simp only [and_self, ↓reduceIte]; rw [scalar_kernel_inner_eq]; ring
      rw [star_trivial, hq]; exact sq_nonneg _
  have hsc : (diagScaledKernelBlockMat H_l lam x x).PosSemidef := by
    rw [diagScaledKernelBlockMat_def]; exact Matrix.posSemidef_sum Finset.univ fun l _ ↦
      (hblk_psd l).smul (inv_pos.mpr (hlam (Fin.castAdd n_con l))).le
  have hC :
      ((measBlockMat c)ᵀ * diagScaledKernelBlockMat H_l lam x x * measBlockMat c).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
        posSemidef_transpose hsc, Matrix.mul_assoc]
    · have hq : v ⬝ᵥ (((measBlockMat c)ᵀ * diagScaledKernelBlockMat H_l lam x x *
          measBlockMat c) *ᵥ v) = (measBlockMat c *ᵥ v) ⬝ᵥ
          (diagScaledKernelBlockMat H_l lam x x *ᵥ (measBlockMat c *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [star_trivial, hq]; simpa using hsc.dotProduct_mulVec_nonneg (measBlockMat c *ᵥ v)
  exact Matrix.PosDef.posSemidef_add hC (diagNoiseCovMat_posDef hpsd hpd hlam)

end DiagonalDefsAndKernel

/-! ### Per-Component Feature Reduction to the Generalized Framework -/

section DiagonalReduction

variable {X : Type*} {N n_f n_con : ℕ}
variable {H_l : Fin n_f → Type*} [∀ l, NormedAddCommGroup (H_l l)]
  [∀ l, InnerProductSpace ℝ (H_l l)] [∀ l, CompleteSpace (H_l l)]
  [∀ l, RKHS ℝ (H_l l) X ℝ]

section WithFactorization

variable {r : Fin n_f → ℕ} (Φ : ∀ l, Matrix (Fin (N + 1) × Fin 1) (Fin (r l)) ℝ)
  (e_r : (Σ l : Fin n_f, Fin (r l)) ≃ Fin (Fintype.card (Σ l : Fin n_f, Fin (r l))))

private theorem sigma_apply_symm_apply {γ : Type*} (f : ∀ l : Fin n_f, Fin (r l) → γ)
    (l : Fin n_f) (k : Fin (r l)) :
    f (e_r.symm (e_r ⟨l, k⟩)).1 (e_r.symm (e_r ⟨l, k⟩)).2 = f l k := by
  have h : ∀ s : Σ l', Fin (r l'), s = ⟨l, k⟩ → f s.1 s.2 = f l k := by rintro _ rfl; rfl
  exact h _ (Equiv.symm_apply_apply e_r ⟨l, k⟩)

private noncomputable def diagRedAFeat (c : Fin N → EuclideanSpace ℝ (Fin n_f)) :
    Matrix (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)))) (Fin N) ℝ :=
  Matrix.of fun q i ↦ let s := e_r.symm q; (c i).ofLp s.1 * (Φ s.1) (i.castSucc, 0) s.2

private theorem diagRedAFeat_apply_symm (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (l : Fin n_f) (k : Fin (r l)) (i : Fin N) :
    diagRedAFeat Φ e_r c (e_r ⟨l, k⟩) i = (c i).ofLp l * (Φ l) (i.castSucc, 0) k := by
  simp only [diagRedAFeat, Matrix.of_apply]; exact sigma_apply_symm_apply e_r
    (fun l' k' ↦ (c i).ofLp l' * (Φ l') (i.castSucc, 0) k') l k

private noncomputable def diagRedPFeat (h : EuclideanSpace ℝ (Fin n_f)) :
    Fin (Fintype.card (Σ l : Fin n_f, Fin (r l))) → ℝ :=
  fun q ↦ let s := e_r.symm q; h.ofLp s.1 * (Φ s.1) (Fin.last N, 0) s.2

private theorem diagRedPFeat_apply_symm (h : EuclideanSpace ℝ (Fin n_f))
    (l : Fin n_f) (k : Fin (r l)) :
    diagRedPFeat Φ e_r h (e_r ⟨l, k⟩) = h.ofLp l * (Φ l) (Fin.last N, 0) k := by
  simp only [diagRedPFeat]; exact sigma_apply_symm_apply e_r
    (fun l' k' ↦ h.ofLp l' * (Φ l') (Fin.last N, 0) k') l k

private noncomputable def diagRedP (h : EuclideanSpace ℝ (Fin n_f)) :
    Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)) + N) → ℝ :=
  fun idx ↦ Sum.elim (diagRedPFeat Φ e_r h) 0 (finSumFinEquiv.symm idx)

private noncomputable def diagRedABlk (c : Fin N → EuclideanSpace ℝ (Fin n_f)) :
    Matrix (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l))) ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun row j ↦ match row with
    | Sum.inl q => diagRedAFeat Φ e_r c q j
    | Sum.inr i => (1 : Matrix (Fin N) (Fin N) ℝ) i j

private noncomputable def diagRedA (c : Fin N → EuclideanSpace ℝ (Fin n_f)) :
    Matrix (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)) + N)) (Fin N) ℝ :=
  (diagRedABlk Φ e_r c).submatrix finSumFinEquiv.symm id

private noncomputable def diagRedQ (P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ) :
    Fin (n_f + n_con) →
      Matrix (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)) + N))
        (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)) + N)) ℝ :=
  Fin.addCases
    (fun l ↦ (Matrix.fromBlocks (Matrix.diagonal fun q ↦
      if (e_r.symm q).1 = l then (1 : ℝ) else 0) 0 0 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (fun j ↦ (Matrix.fromBlocks 0 0 0 (P_w j)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)

private theorem diagRedA_injective (c : Fin N → EuclideanSpace ℝ (Fin n_f)) :
    Function.Injective (diagRedA Φ e_r c).mulVec := by
  intro u₁ u₂ huv; ext i
  have hi := congr_fun huv (finSumFinEquiv (Sum.inr i))
  simp only [diagRedA, mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply] at hi
  have hrow : ∀ u : Fin N → ℝ,
      (∑ j : Fin N, diagRedABlk Φ e_r c (Sum.inr i) j * u j) = u i := fun u ↦ by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji ↦ by
      simp [diagRedABlk, hji.symm]]
    simp [diagRedABlk]
  rwa [hrow u₁, hrow u₂] at hi

private theorem diagRedA_transpose_mulVec (c : Fin N → EuclideanSpace ℝ (Fin n_f))
    (α : Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)) + N) → ℝ) :
    (diagRedA Φ e_r c)ᵀ *ᵥ α =
      (diagRedAFeat Φ e_r c)ᵀ *ᵥ (fun q ↦ α (finSumFinEquiv (Sum.inl q))) +
        (fun i ↦ α (finSumFinEquiv (Sum.inr i))) := by
  ext i; rw [mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Pi.add_apply, diagRedA, transpose_apply, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply, diagRedABlk, Matrix.of_apply, mulVec, dotProduct]
  congr 1; rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji ↦ by simp [hji]]
  simp

private theorem diagRedQ_genNoiseAssump {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef) :
    GenNoiseAssump (diagRedQ e_r P_w) := by
  let r_tot := Fintype.card (Σ l : Fin n_f, Fin (r l))
  let e : Fin r_tot ⊕ Fin N ≃ Fin (r_tot + N) := finSumFinEquiv
  have hsq : ∀ (M : Matrix (Fin r_tot ⊕ Fin N) (Fin r_tot ⊕ Fin N) ℝ)
      (α : Fin (r_tot + N) → ℝ),
      α ⬝ᵥ ((M.submatrix e.symm e.symm) *ᵥ α) = (α ∘ e) ⬝ᵥ (M *ᵥ (α ∘ e)) := fun M α ↦ by
    rw [Matrix.submatrix_mulVec_equiv M α e.symm e.symm]
    simp only [dotProduct, Function.comp_apply, Equiv.symm_symm]
    refine (Equiv.sum_comp e (fun idx ↦ α idx * (M *ᵥ (α ∘ e)) (e.symm idx))).symm.trans ?_
    simp only [Equiv.symm_apply_apply]
  have hleft : ∀ l : Fin n_f, (diagRedQ e_r P_w (Fin.castAdd n_con l)).PosSemidef := by
    intro l; simp only [diagRedQ, Fin.addCases_left]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun α ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
      simp only [transpose_apply, Matrix.submatrix_apply]
      cases e.symm a <;> cases e.symm b <;> simp only [Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply, Matrix.zero_apply]
      rename_i q₁ q₂; by_cases hq : q₁ = q₂ <;> simp [hq, eq_comm]
    · rw [star_trivial, hsq, ← Sum.elim_comp_inl_inr (α ∘ e),
        Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, Sum.elim_comp_inl]
      rw [dotProduct]
      refine Finset.sum_nonneg fun q _ ↦ ?_
      simp only [Matrix.mulVec_diagonal]
      by_cases hq : (e_r.symm q).1 = l
      · simp only [hq, ↓reduceIte, one_mul]; exact mul_self_nonneg _
      · simp only [hq, ↓reduceIte, zero_mul, mul_zero, le_rfl]
  have hright : ∀ j : Fin n_con, (diagRedQ e_r P_w (Fin.natAdd n_f j)).PosSemidef := by
    intro j; simp only [diagRedQ, Fin.addCases_right]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hh := posSemidef_transpose (hpsd j)
    refine ⟨?_, fun α ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
      simp only [transpose_apply, Matrix.submatrix_apply]
      cases e.symm a <;> cases e.symm b <;> simp only [Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply]
      exact congr_fun (congr_fun hh _) _
    · rw [star_trivial, hsq, ← Sum.elim_comp_inl_inr (α ∘ e),
        Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct_zero, Sum.elim_comp_inr]
      simpa using (hpsd j).dotProduct_mulVec_nonneg ((α ∘ e) ∘ Sum.inr)
  refine ⟨Fin.addCases hleft hright, ?_⟩
  · have hsum : (∑ idx : Fin (n_f + n_con), diagRedQ e_r P_w idx) =
        (Matrix.fromBlocks (1 : Matrix (Fin r_tot) (Fin r_tot) ℝ) 0 0
          (∑ j : Fin n_con, P_w j)).submatrix e.symm e.symm := by
      rw [Fin.sum_univ_add]; ext a b; simp only [Matrix.add_apply, Matrix.sum_apply, diagRedQ,
        Fin.addCases_left, Fin.addCases_right, Matrix.submatrix_apply]
      cases e.symm a <;> cases e.symm b
      · rename_i q₁ q₂; by_cases hq : q₁ = q₂
        · subst hq; simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, ↓reduceIte,
            Matrix.one_apply_eq, Matrix.zero_apply, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single_of_mem (e_r.symm q₁).1 (Finset.mem_univ _)
            fun l _ hl ↦ by simp [Ne.symm hl]]
          simp
        · simp [hq]
      · simp
      · simp
      · simp [Matrix.sum_apply]
    rw [hsum, Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun α hα ↦ ?_⟩
    · have hh := posSemidef_transpose hpd.posSemidef
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
      simp only [transpose_apply, Matrix.submatrix_apply]
      cases e.symm a <;> cases e.symm b <;> simp only [Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply, eq_comm]
      exact congr_fun (congr_fun hh _) _
    · rw [star_trivial, hsq, ← Sum.elim_comp_inl_inr (α ∘ e),
        Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      set u := (α ∘ e) ∘ Sum.inl; set v := (α ∘ e) ∘ Sum.inr
      have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun q _ ↦ mul_self_nonneg _
      by_cases hu0 : u = 0
      · have hv_ne : v ≠ 0 := fun hv0 ↦ hα (by
          ext idx; have hc : (α ∘ e) (e.symm idx) = 0 := by
            rw [← Sum.elim_comp_inl_inr (α ∘ e)]; cases e.symm idx
            · exact congr_fun hu0 _
            · exact congr_fun hv0 _
          simpa using hc)
        have hv_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv_ne
        simp only [star_trivial] at hv_pos; linarith
      · have hu_pos : 0 < u ⬝ᵥ u :=
          lt_of_le_of_ne hu_nn (Ne.symm (mt dotProduct_self_eq_zero.mp hu0))
        have hv_nn : 0 ≤ v ⬝ᵥ ((∑ j, P_w j) *ᵥ v) := by
          simpa using hpd.posSemidef.dotProduct_mulVec_nonneg v
        linarith

private theorem diagRed_genQMat_inv_eq {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    (genQMat (diagRedQ e_r P_w) lam)⁻¹ =
      (Matrix.fromBlocks
        (Matrix.diagonal fun q ↦ (lam (Fin.castAdd n_con (e_r.symm q).1))⁻¹) 0 0
        (diagNoiseCovMat P_w lam)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  have hq : genQMat (diagRedQ e_r P_w) lam =
      (Matrix.fromBlocks
        (Matrix.diagonal fun q ↦ lam (Fin.castAdd n_con (e_r.symm q).1)) 0 0
        (diagNoisePrecMat P_w lam)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [genQMat_def, Fin.sum_univ_add]; ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      diagRedQ, Fin.addCases_left, Fin.addCases_right, Matrix.submatrix_apply,
      diagNoisePrecMat_def]
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b
    · rename_i q₁ q₂; by_cases hq : q₁ = q₂
      · subst hq; simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, ↓reduceIte,
          Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single_of_mem (e_r.symm q₁).1 (Finset.mem_univ _)
          fun l _ hl ↦ by simp [Ne.symm hl]]
        simp
      · simp [hq]
    · simp
    · simp
    · simp [Matrix.sum_apply]
  rw [hq]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm,
    Matrix.fromBlocks_multiply]
  have hd : (Matrix.diagonal fun q ↦ lam (Fin.castAdd n_con (e_r.symm q).1)) *
      (Matrix.diagonal fun q ↦ (lam (Fin.castAdd n_con (e_r.symm q).1))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext q₁ q₂; simp only [Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp [mul_inv_cancel₀ (hlam _).ne']
    · simp [hq]
  have hp : diagNoisePrecMat P_w lam * diagNoiseCovMat P_w lam = 1 := by
    rw [diagNoiseCovMat_def]; exact posDef_mul_inv (diagNoisePrecMat_posDef hpsd hpd hlam)
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hd, hp, Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv finSumFinEquiv.symm

private theorem diagRed_genQMat_inv_mulVec {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (h : EuclideanSpace ℝ (Fin n_f)) {lam : Fin (n_f + n_con) → ℝ}
    (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    (genQMat (diagRedQ e_r P_w) lam)⁻¹ *ᵥ diagRedP Φ e_r h =
      fun idx ↦ Sum.elim
        (fun q ↦ (lam (Fin.castAdd n_con (e_r.symm q).1))⁻¹ * diagRedPFeat Φ e_r h q)
        0 (finSumFinEquiv.symm idx) := by
  rw [diagRed_genQMat_inv_eq e_r hpsd hpd hlam,
    Matrix.submatrix_mulVec_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm]
  ext idx
  have hc : diagRedP Φ e_r h ∘ finSumFinEquiv = Sum.elim (diagRedPFeat Φ e_r h) 0 := by
    ext (q | i) <;> simp [diagRedP]
  simp only [Function.comp_apply, Equiv.symm_symm, hc, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  cases finSumFinEquiv.symm idx <;> simp [Matrix.mulVec_diagonal]

private theorem diagRed_AT_Q_inv_p (x : Fin N → X) (x_test : X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (h : EuclideanSpace ℝ (Fin n_f))
    (hPhi : ∀ l, IsFeatureFactorization (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦
      RKHS.kernel (H_l l) ((Fin.snoc x x_test : Fin (N + 1) → X) p.1)
        ((Fin.snoc x x_test : Fin (N + 1) → X) q.1) (1 : ℝ)) (Φ l))
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    (diagRedA Φ e_r c)ᵀ *ᵥ ((genQMat (diagRedQ e_r P_w) lam)⁻¹ *ᵥ diagRedP Φ e_r h) =
      fun i ↦ ∑ l : Fin n_f, (lam (Fin.castAdd n_con l))⁻¹ * h.ofLp l *
        RKHS.kernel (H_l l) x_test (x i) (1 : ℝ) * (c i).ofLp l := by
  rw [diagRed_genQMat_inv_mulVec Φ e_r hpsd hpd h hlam, diagRedA_transpose_mulVec]
  ext i; simp only [Pi.add_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, add_zero, mulVec, dotProduct, transpose_apply]
  rw [← Equiv.sum_comp e_r, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hker : RKHS.kernel (H_l l) x_test (x i) (1 : ℝ) =
      ∑ k : Fin (r l), (Φ l) (Fin.last N, 0) k * (Φ l) (i.castSucc, 0) k := by
    simpa [Matrix.mul_apply, transpose_apply, Fin.snoc] using
      congr_fun (congr_fun (hPhi l).1 (Fin.last N, 0)) (i.castSucc, 0)
  rw [hker, Finset.mul_sum]; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diagRedAFeat_apply_symm, diagRedPFeat_apply_symm, Equiv.symm_apply_apply]; ring

private theorem diagScaledKernelBlockMat_meas_mulVec (x : Fin N → X) (x_test : X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (h : EuclideanSpace ℝ (Fin n_f))
    (lam : Fin (n_f + n_con) → ℝ) :
    (diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) x * measBlockMat c)ᵀ *ᵥ
        (fun p : Fin 1 × Fin n_f ↦ h.ofLp p.2) =
      fun i ↦ ∑ l : Fin n_f, (lam (Fin.castAdd n_con l))⁻¹ * h.ofLp l *
        RKHS.kernel (H_l l) x_test (x i) (1 : ℝ) * (c i).ofLp l := by
  ext i; simp only [mulVec, dotProduct, transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, measBlockMat_apply,
    diagScaledKernelBlockMat_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hji ↦ by simp [hji]]
  simp only [↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun a _ hal ↦ by simp [hal.symm]]
  simp only [↓reduceIte]; ring

private theorem diagRed_genMMat_eq (x : Fin N → X) (x_test : X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ}
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (hPhi : ∀ l, IsFeatureFactorization (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦
      RKHS.kernel (H_l l) ((Fin.snoc x x_test : Fin (N + 1) → X) p.1)
        ((Fin.snoc x x_test : Fin (N + 1) → X) q.1) (1 : ℝ)) (Φ l))
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    genMMat (diagRedA Φ e_r c) (diagRedQ e_r P_w) lam = diagGramMat H_l x c P_w lam := by
  rw [genMMat_def, diagRedA, diagRed_genQMat_inv_eq e_r hpsd hpd hlam]
  have hAT : ((diagRedABlk Φ e_r c).submatrix finSumFinEquiv.symm id)ᵀ =
      (diagRedABlk Φ e_r c)ᵀ.submatrix id finSumFinEquiv.symm := rfl
  rw [hAT, Matrix.submatrix_mul_equiv _ _ id finSumFinEquiv.symm finSumFinEquiv.symm,
    Matrix.submatrix_mul_equiv _ _ id finSumFinEquiv.symm id]
  let D : Matrix (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l))))
      (Fin (Fintype.card (Σ l : Fin n_f, Fin (r l)))) ℝ :=
    Matrix.diagonal fun q ↦ (lam (Fin.castAdd n_con (e_r.symm q).1))⁻¹
  have hblk : (diagRedABlk Φ e_r c)ᵀ * Matrix.fromBlocks D 0 0 (diagNoiseCovMat P_w lam) *
      diagRedABlk Φ e_r c =
      (diagRedAFeat Φ e_r c)ᵀ * D * diagRedAFeat Φ e_r c + diagNoiseCovMat P_w lam := by
    ext i j; simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, diagRedABlk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, mul_zero,
      add_zero, zero_add, Matrix.add_apply, Finset.sum_const_zero]
    congr 1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ hk ↦ by simp [hk]]
    simp only [Matrix.one_apply_eq, mul_one]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk ↦ by simp [hk]]
    simp
  rw [show ((diagRedABlk Φ e_r c)ᵀ * Matrix.fromBlocks D 0 0 (diagNoiseCovMat P_w lam) *
      diagRedABlk Φ e_r c).submatrix id id =
      (diagRedAFeat Φ e_r c)ᵀ * D * diagRedAFeat Φ e_r c + diagNoiseCovMat P_w lam from hblk]
  rw [diagGramMat_def]; congr 1; ext i j
  simp only [Matrix.mul_apply, transpose_apply, D, Matrix.diagonal_apply]
  have hd : ∀ q₁, (∑ q₂, diagRedAFeat Φ e_r c q₂ i *
      if q₂ = q₁ then (lam (Fin.castAdd n_con (e_r.symm q₂).1))⁻¹ else 0) =
      diagRedAFeat Φ e_r c q₁ i * (lam (Fin.castAdd n_con (e_r.symm q₁).1))⁻¹ := fun q₁ ↦ by
    rw [Finset.sum_eq_single_of_mem q₁ (Finset.mem_univ _) fun q₂ _ hq₂ ↦ by simp [hq₂]]; simp
  simp_rw [hd]
  have hlhs : (∑ q₁, diagRedAFeat Φ e_r c q₁ i *
        (lam (Fin.castAdd n_con (e_r.symm q₁).1))⁻¹ * diagRedAFeat Φ e_r c q₁ j) =
      ∑ l : Fin n_f, (lam (Fin.castAdd n_con l))⁻¹ * ((c i).ofLp l * (c j).ofLp l) *
        RKHS.kernel (H_l l) (x i) (x j) (1 : ℝ) := by
    rw [← Equiv.sum_comp e_r, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hker : RKHS.kernel (H_l l) (x i) (x j) (1 : ℝ) =
        ∑ k : Fin (r l), (Φ l) (i.castSucc, 0) k * (Φ l) (j.castSucc, 0) k := by
      simpa [Matrix.mul_apply, transpose_apply, Fin.snoc] using
        congr_fun (congr_fun (hPhi l).1 (i.castSucc, 0)) (j.castSucc, 0)
    rw [hker, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diagRedAFeat_apply_symm, diagRedAFeat_apply_symm, Equiv.symm_apply_apply]; ring
  have hrhs : (((measBlockMat c)ᵀ * diagScaledKernelBlockMat H_l lam x x) * measBlockMat c) i j =
      ∑ l : Fin n_f, (lam (Fin.castAdd n_con l))⁻¹ * ((c i).ofLp l * (c j).ofLp l) *
        RKHS.kernel (H_l l) (x i) (x j) (1 : ℝ) := by
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, measBlockMat_apply,
      diagScaledKernelBlockMat_apply]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun a _ haj ↦ by simp [haj]]
    simp only [↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun a _ hai ↦ by simp [hai]]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun b _ hbl ↦ by simp [hbl]]
    simp only [↓reduceIte]; ring
  exact hlhs.trans hrhs.symm

private theorem diagRed_genDualObj_eq (x : Fin N → X) (x_test : X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} (Γ_w : Fin n_con → ℝ) (Γ_f : Fin n_f → ℝ)
    (hpsd : ∀ j, (P_w j).PosSemidef) (hpd : (∑ j, P_w j).PosDef)
    (h : EuclideanSpace ℝ (Fin n_f))
    (hPhi : ∀ l, IsFeatureFactorization (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦
      RKHS.kernel (H_l l) ((Fin.snoc x x_test : Fin (N + 1) → X) p.1)
        ((Fin.snoc x x_test : Fin (N + 1) → X) q.1) (1 : ℝ)) (Φ l))
    {lam : Fin (n_f + n_con) → ℝ} (hlam : lam ∈ genPosOrthant (n_f + n_con)) :
    genConvexDualObj (diagRedP Φ e_r h) (diagRedA Φ e_r c) y (diagRedQ e_r P_w)
        (Fin.addCases Γ_f Γ_w) lam = diagConvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam ∧
    genInvexDualObj (diagRedP Φ e_r h) (diagRedA Φ e_r c) y (diagRedQ e_r P_w)
        (Fin.addCases Γ_f Γ_w) lam = diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam := by
  let Q_lam := genQMat (diagRedQ e_r P_w) lam
  have hQT : (Q_lam⁻¹)ᵀ = Q_lam⁻¹ :=
    posSemidef_transpose (genQMat_posDef (diagRedQ_genNoiseAssump e_r hpsd hpd) hlam).inv.posSemidef
  have hM := diagRed_genMMat_eq Φ e_r x x_test c hpsd hpd hPhi hlam
  have hG : genGammaSq (Fin.addCases Γ_f Γ_w) lam = diagGammaSq Γ_f Γ_w lam := by
    rw [genGammaSq_def, Fin.sum_univ_add, diagGammaSq_def]; simp
  have hB : genBeta (diagRedA Φ e_r c) y (diagRedQ e_r P_w) (Fin.addCases Γ_f Γ_w) lam =
      diagBeta H_l x c y P_w Γ_w Γ_f lam := by rw [genBeta_def, diagBeta_def, hG, hM]
  have hMean : diagRedP Φ e_r h ⬝ᵥ
      genMeanVec (diagRedA Φ e_r c) y (diagRedQ e_r P_w) lam =
      ⟪h, diagPosteriorMean H_l x c y P_w lam x_test⟫_ℝ := by
    rw [genMeanVec_def, hM, dotProduct_transpose_mulVec, hQT, dotProduct_transpose_mulVec,
      diagRed_AT_Q_inv_p Φ e_r x x_test c hpsd hpd h hPhi hlam,
      ← diagScaledKernelBlockMat_meas_mulVec x x_test c h lam, ← dotProduct_transpose_mulVec]
    simp only [diagPosteriorMean_def, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.mulVec_mulVec]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hCov : diagRedP Φ e_r h ⬝ᵥ
      (genCovMat (diagRedA Φ e_r c) (diagRedQ e_r P_w) lam *ᵥ diagRedP Φ e_r h) =
      h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp) := by
    have hlhs : diagRedP Φ e_r h ⬝ᵥ
        (genCovMat (diagRedA Φ e_r c) (diagRedQ e_r P_w) lam *ᵥ diagRedP Φ e_r h) =
        diagRedP Φ e_r h ⬝ᵥ (Q_lam⁻¹ *ᵥ diagRedP Φ e_r h) -
          ((diagRedA Φ e_r c)ᵀ *ᵥ (Q_lam⁻¹ *ᵥ diagRedP Φ e_r h)) ⬝ᵥ
            ((diagGramMat H_l x c P_w lam)⁻¹ *ᵥ
              ((diagRedA Φ e_r c)ᵀ *ᵥ (Q_lam⁻¹ *ᵥ diagRedP Φ e_r h))) := by
      rw [genCovMat_def, Matrix.sub_mulVec, dotProduct_sub, ← hM]; congr 1
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [dotProduct_transpose_mulVec, hQT, dotProduct_transpose_mulVec]
    have hpQp : diagRedP Φ e_r h ⬝ᵥ (Q_lam⁻¹ *ᵥ diagRedP Φ e_r h) = ∑ l : Fin n_f,
        (lam (Fin.castAdd n_con l))⁻¹ * (h.ofLp l) ^ 2 *
          RKHS.kernel (H_l l) x_test x_test (1 : ℝ) := by
      rw [show Q_lam⁻¹ *ᵥ diagRedP Φ e_r h = _ from
          diagRed_genQMat_inv_mulVec Φ e_r hpsd hpd h hlam,
        dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [diagRedP, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Equiv.sum_comp e_r, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hker : RKHS.kernel (H_l l) x_test x_test (1 : ℝ) =
          ∑ k : Fin (r l), (Φ l) (Fin.last N, 0) k * (Φ l) (Fin.last N, 0) k := by
        simpa [Matrix.mul_apply, transpose_apply, Fin.snoc] using
          congr_fun (congr_fun (hPhi l).1 (Fin.last N, 0)) (Fin.last N, 0)
      rw [hker, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [diagRedPFeat_apply_symm, Equiv.symm_apply_apply]; ring
    let K_tt := diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test)
    let K_tx := diagScaledKernelBlockMat H_l lam (fun _ : Fin 1 ↦ x_test) x
    let K_xt := diagScaledKernelBlockMat H_l lam x (fun _ : Fin 1 ↦ x_test)
    let h_blk : Fin 1 × Fin n_f → ℝ := fun q ↦ h.ofLp q.2
    have hKxt : K_xt = K_txᵀ := by
      ext q₁ q₂; simp only [K_xt, K_tx, transpose_apply, diagScaledKernelBlockMat_apply]
      by_cases h12 : q₁.2 = q₂.2
      · rw [ite_eq_left_iff.mpr (fun ha ↦ absurd h12 ha),
          ite_eq_left_iff.mpr (fun ha ↦ absurd h12.symm ha), h12,
          scalar_kernel_symm (H_l q₂.2) (x q₁.1) x_test]
      · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h12),
          ite_eq_right_iff.mpr (fun ha ↦ absurd ha.symm h12)]
    have hrhs : h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp) =
        h_blk ⬝ᵥ (K_tt *ᵥ h_blk) - ((K_tx * measBlockMat c)ᵀ *ᵥ h_blk) ⬝ᵥ
          ((diagGramMat H_l x c P_w lam)⁻¹ *ᵥ ((K_tx * measBlockMat c)ᵀ *ᵥ h_blk)) := by
      have hc : h.ofLp ⬝ᵥ (diagPosteriorCov H_l x c P_w lam x_test *ᵥ h.ofLp) =
          h_blk ⬝ᵥ ((K_tt - K_tx * measBlockMat c * (diagGramMat H_l x c P_w lam)⁻¹ *
            (measBlockMat c)ᵀ * K_xt) *ᵥ h_blk) := by
        simp only [diagPosteriorCov_def, dotProduct, mulVec, Matrix.of_apply,
          Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          h_blk]; rfl
      rw [hc, Matrix.sub_mulVec, dotProduct_sub]; congr 1
      rw [hKxt, Matrix.mul_assoc _ (measBlockMat c)ᵀ K_txᵀ, ← Matrix.transpose_mul,
        Matrix.mul_assoc (K_tx * measBlockMat c),
        ← Matrix.mulVec_mulVec (M := K_tx * measBlockMat c),
        ← Matrix.mulVec_mulVec (M := (diagGramMat H_l x c P_w lam)⁻¹), dotProduct_transpose_mulVec]
    have hKtt : h_blk ⬝ᵥ (K_tt *ᵥ h_blk) = ∑ l : Fin n_f,
        (lam (Fin.castAdd n_con l))⁻¹ * (h.ofLp l) ^ 2 *
          RKHS.kernel (H_l l) x_test x_test (1 : ℝ) := by
      simp only [h_blk, K_tt, dotProduct, mulVec, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, diagScaledKernelBlockMat_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun b _ hbl ↦ by simp [hbl.symm]]
      simp only [↓reduceIte]; ring
    rw [hlhs, hrhs, hpQp, hKtt, diagRed_AT_Q_inv_p Φ e_r x x_test c hpsd hpd h hPhi hlam,
      diagScaledKernelBlockMat_meas_mulVec x x_test c h lam]
  exact ⟨by rw [genConvexDualObj_def, diagConvexDualObj_def, hMean, hCov, hB],
    by rw [genInvexDualObj_def, diagInvexDualObj_def, hMean, hCov, hB]⟩

private theorem diagRed_genSlater_and_bound {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : Fin n_f → ℝ}
    {f_tr : RKHS.ProductRKHS H_l} {w_tr : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w_tr) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w_tr)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (hPhi : ∀ l, IsFeatureFactorization (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦
      RKHS.kernel (H_l l) ((Fin.snoc x x_test : Fin (N + 1) → X) p.1)
        ((Fin.snoc x x_test : Fin (N + 1) → X) q.1) (1 : ℝ)) (Φ l)) :
    GenSlaterAssump (diagRedA Φ e_r c) y (diagRedQ e_r P_w) (Fin.addCases Γ_f Γ_w) ∧
    diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h x_test =
      genWorstCaseBound (diagRedP Φ e_r h) (diagRedA Φ e_r c) y (diagRedQ e_r P_w)
        (Fin.addCases Γ_f Γ_w) := by
  let z : Fin (N + 1) → X := Fin.snoc x x_test
  have hQ_l : ∀ (l : Fin n_f) (θ : ∀ l', Fin (r l') → ℝ) (w : Fin N → ℝ),
      (fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
        (finSumFinEquiv.symm idx)) ⬝ᵥ
        (diagRedQ e_r P_w (Fin.castAdd n_con l) *ᵥ
          fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
            (finSumFinEquiv.symm idx)) = θ l ⬝ᵥ θ l := by
    intro l θ w; simp only [diagRedQ, Fin.addCases_left, Matrix.submatrix_mulVec_equiv]
    rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
    have hc : (fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
        (finSumFinEquiv.symm idx)) ∘ finSumFinEquiv =
        Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w := by ext (q | i) <;> simp
    simp only [Equiv.symm_symm, hc, Function.comp_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [← Equiv.sum_comp e_r, Fintype.sum_sigma,
      Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun l' _ hl' ↦
        Finset.sum_eq_zero fun k _ ↦ by
          simp only [Matrix.mulVec_diagonal, Equiv.symm_apply_apply, hl', ↓reduceIte,
            zero_mul, mul_zero]]
    simp only [Matrix.mulVec_diagonal, Equiv.symm_apply_apply, ↓reduceIte, one_mul,
      Sum.elim_comp_inl, sigma_apply_symm_apply]; rfl
  have hQ_j : ∀ (j : Fin n_con) (θ : ∀ l', Fin (r l') → ℝ) (w : Fin N → ℝ),
      (fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
        (finSumFinEquiv.symm idx)) ⬝ᵥ
        (diagRedQ e_r P_w (Fin.natAdd n_f j) *ᵥ
          fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
            (finSumFinEquiv.symm idx)) = w ⬝ᵥ (P_w j *ᵥ w) := by
    intro j θ w; simp only [diagRedQ, Fin.addCases_right, Matrix.submatrix_mulVec_equiv]
    rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
    have hc : (fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
        (finSumFinEquiv.symm idx)) ∘ finSumFinEquiv =
        Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w := by ext (q | i) <;> simp
    simp only [Equiv.symm_symm, hc, Function.comp_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]; rfl
  have hAT_eval : ∀ (θ : ∀ l', Fin (r l') → ℝ) (w : Fin N → ℝ) (i : Fin N),
      ((diagRedA Φ e_r c)ᵀ *ᵥ (fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
        (finSumFinEquiv.symm idx))) i =
        (∑ l : Fin n_f, (c i).ofLp l * (Φ l *ᵥ θ l) (i.castSucc, 0)) + w i := by
    intro θ w i; rw [diagRedA_transpose_mulVec]
    simp only [Pi.add_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      mulVec, dotProduct, transpose_apply]
    congr 1; rw [← Equiv.sum_comp e_r, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diagRedAFeat_apply_symm, sigma_apply_symm_apply e_r θ]; ring
  have hp_eval : ∀ (θ : ∀ l', Fin (r l') → ℝ) (w : Fin N → ℝ),
      diagRedP Φ e_r h ⬝ᵥ (fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
        (finSumFinEquiv.symm idx)) =
        ∑ l : Fin n_f, h.ofLp l * (Φ l *ᵥ θ l) (Fin.last N, 0) := by
    intro θ w; rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [diagRedP, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Equiv.sum_comp e_r, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diagRedPFeat_apply_symm, sigma_apply_symm_apply e_r θ]; ring
  choose θ_tr hθ_norm hθ_eval using fun l : Fin n_f ↦
    scalarNodalProjection_exists_theta (H_l l) z (hPhi l) (f_tr.ofLp l)
  refine ⟨⟨fun idx ↦ Sum.elim (fun q ↦ θ_tr (e_r.symm q).1 (e_r.symm q).2) w_tr
      (finSumFinEquiv.symm idx), ?_, fun idx ↦ ?_⟩, ?_⟩
  · ext i; rw [hAT_eval]
    have hs : (∑ l, (c i).ofLp l * (Φ l *ᵥ θ_tr l) (i.castSucc, 0)) = ⟪c i, f_tr (x i)⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, RKHS.productRKHS_apply]
      rw [hθ_eval l i.castSucc]; simp [z, mul_comm]
    rw [hs, ← hdata i]
  · refine Fin.addCases (fun l ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Fin.addCases_left, hQ_l l θ_tr w_tr]
      exact (hθ_norm l).trans_lt (pow_lt_pow_left₀ (hf.2 l) (norm_nonneg _) two_ne_zero)
    · simp only [Fin.addCases_right, hQ_j j θ_tr w_tr]; exact hw.2.2.2 j
  · have himg : ((fun p : RKHS.ProductRKHS H_l × (Fin N → ℝ) ↦ ⟪h, p.1 x_test⟫_ℝ) ''
          diagInfDimFeasibleSet H_l x c y P_w Γ_w Γ_f) =
        ((fun α ↦ diagRedP Φ e_r h ⬝ᵥ α) ''
          genFeasibleSet (diagRedA Φ e_r c) y (diagRedQ e_r P_w) (Fin.addCases Γ_f Γ_w)) := by
      ext val; constructor
      · rintro ⟨⟨f, w⟩, hfw, rfl⟩; rw [mem_diagInfDimFeasibleSet_iff] at hfw
        choose θ hθ_n hθ_e using fun l : Fin n_f ↦
          scalarNodalProjection_exists_theta (H_l l) z (hPhi l) (f.ofLp l)
        refine ⟨fun idx ↦ Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w
            (finSumFinEquiv.symm idx), ⟨?_, fun idx ↦ ?_⟩, ?_⟩
        · ext i; rw [hAT_eval]
          have hs : (∑ l, (c i).ofLp l * (Φ l *ᵥ θ l) (i.castSucc, 0)) = ⟪c i, f (x i)⟫_ℝ := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [RCLike.inner_apply, RCLike.conj_to_real, RKHS.productRKHS_apply]
            rw [hθ_e l i.castSucc]; simp [z, mul_comm]
          rw [hs, hfw.1 i]
        · refine Fin.addCases (fun l ↦ ?_) (fun j ↦ ?_) idx
          · simp only [Fin.addCases_left, hQ_l]; exact (hθ_n l).trans (hfw.2.2 l)
          · simp only [Fin.addCases_right, hQ_j]; exact hfw.2.1 j
        · dsimp only; rw [hp_eval, PiLp.inner_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [RCLike.inner_apply, RCLike.conj_to_real, RKHS.productRKHS_apply]
          rw [hθ_e l (Fin.last N)]; simp [z, mul_comm]
      · rintro ⟨α, hα, rfl⟩; rw [mem_genFeasibleSet_iff] at hα
        let θ : ∀ l, Fin (r l) → ℝ := fun l k ↦ α (finSumFinEquiv (Sum.inl (e_r ⟨l, k⟩)))
        let w : Fin N → ℝ := fun i ↦ α (finSumFinEquiv (Sum.inr i))
        have hα_eq : α = fun idx ↦
            Sum.elim (fun q ↦ θ (e_r.symm q).1 (e_r.symm q).2) w (finSumFinEquiv.symm idx) := by
          ext idx; cases hidx : finSumFinEquiv.symm idx
          · simp only [Sum.elim_inl, θ]
            rw [Equiv.symm_apply_eq finSumFinEquiv] at hidx; subst hidx; simp
          · simp only [Sum.elim_inr, w]
            rw [Equiv.symm_apply_eq finSumFinEquiv] at hidx; subst hidx; simp
        choose f_l hf_n hf_e using fun l : Fin n_f ↦
          scalar_exists_fun_of_theta (H_l l) z (hPhi l) (θ l)
        let f : RKHS.ProductRKHS H_l := ⟨WithLp.toLp 2 f_l⟩
        refine ⟨(f, w), (mem_diagInfDimFeasibleSet_iff H_l).mpr
            ⟨fun i ↦ ?_, fun j ↦ ?_, fun l ↦ ?_⟩, ?_⟩
        · have hi := congr_fun hα.1 i; rw [hα_eq, hAT_eval] at hi
          rw [← hi, PiLp.inner_apply]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [RCLike.inner_apply, RCLike.conj_to_real, RKHS.productRKHS_apply, f,
            RKHS.ProductRKHS.ofLp_mk]
          have hzi : z i.castSucc = x i := by simp [z]
          rw [← hzi, hf_e l i.castSucc]; ring
        · have hj := hα.2 (Fin.natAdd n_f j); rw [hα_eq, hQ_j j θ w] at hj; simpa using hj
        · have hl := hα.2 (Fin.castAdd n_con l); rw [hα_eq, hQ_l l θ w] at hl
          simpa [f, RKHS.ProductRKHS.ofLp_mk, WithLp.ofLp_toLp, hf_n l] using hl
        · dsimp only; rw [hα_eq, hp_eval, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [RCLike.inner_apply, RCLike.conj_to_real, RKHS.productRKHS_apply, f,
            RKHS.ProductRKHS.ofLp_mk]
          have hzn : z (Fin.last N) = x_test := by simp [z]
          rw [← hzn, hf_e l (Fin.last N)]; ring
    rw [diagInfDimWorstCaseBound_def, genWorstCaseBound_def, himg]

end WithFactorization

private theorem exists_diagReduction (x : Fin N → X) (x_test : X) :
    ∃ (r : Fin n_f → ℕ) (Φ : ∀ l, Matrix (Fin (N + 1) × Fin 1) (Fin (r l)) ℝ),
      ∀ l, IsFeatureFactorization (Matrix.of fun (p q : Fin (N + 1) × Fin 1) ↦
        RKHS.kernel (H_l l) ((Fin.snoc x x_test : Fin (N + 1) → X) p.1)
          ((Fin.snoc x x_test : Fin (N + 1) → X) q.1) (1 : ℝ))
        (Φ l) := by
  let z : Fin (N + 1) → X := Fin.snoc x x_test
  choose r Φ _ hPhi using fun l : Fin n_f ↦
    exists_isFeatureFactorization (scalar_kernelBlockMat_posSemidef (H_l l) z)
  exact ⟨r, Φ, hPhi⟩

end DiagonalReduction

/-! ### Convex and Invex Corollaries for Component-Wise Bounds (Appendix E.5) -/

section DiagonalCorollaries

variable {X : Type*} {N n_f n_con : ℕ}
variable (H_l : Fin n_f → Type*) [∀ l, NormedAddCommGroup (H_l l)]
  [∀ l, InnerProductSpace ℝ (H_l l)] [∀ l, CompleteSpace (H_l l)]
  [∀ l, RKHS ℝ (H_l l) X ℝ]

private theorem exists_diagSetup {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    ∃ (r_tot : ℕ) (p : Fin (r_tot + N) → ℝ) (A : Matrix (Fin (r_tot + N)) (Fin N) ℝ)
      (Q : Fin (n_f + n_con) → Matrix (Fin (r_tot + N)) (Fin (r_tot + N)) ℝ),
      GenNoiseAssump Q ∧ Function.Injective A.mulVec ∧
      GenSlaterAssump A y Q (Fin.addCases Γ_f Γ_w) ∧
      diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h x_test =
        genWorstCaseBound p A y Q (Fin.addCases Γ_f Γ_w) ∧
      ∀ {lam : Fin (n_f + n_con) → ℝ}, lam ∈ genPosOrthant (n_f + n_con) →
        genConvexDualObj p A y Q (Fin.addCases Γ_f Γ_w) lam =
          diagConvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam ∧
        genInvexDualObj p A y Q (Fin.addCases Γ_f Γ_w) lam =
          diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam := by
  obtain ⟨r, Φ, hPhi⟩ := exists_diagReduction (H_l := H_l) x x_test
  let e_r := Fintype.equivFin (Σ l : Fin n_f, Fin (r l))
  have hQ := diagRedQ_genNoiseAssump e_r hw.2.1 hw.2.2.1
  have hA := diagRedA_injective Φ e_r c
  obtain ⟨hSl, hbd⟩ := diagRed_genSlater_and_bound Φ e_r hw hf hdata h x_test hPhi
  exact ⟨Fintype.card (Σ l : Fin n_f, Fin (r l)), diagRedP Φ e_r h, diagRedA Φ e_r c,
    diagRedQ e_r P_w, hQ, hA, hSl, hbd,
    fun hlam ↦ diagRed_genDualObj_eq Φ e_r x x_test c y Γ_w Γ_f hw.2.1 hw.2.2.1 h hPhi hlam⟩

/-- **Convex strong duality for component-wise RKHS-norm bounds**
(`\label{thm:app_general_examples_diag_convex}`, `main.tex:1859–1871`). -/
theorem diagWorstCaseBound_eq_sInf_diagConvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h x_test =
      sInf { d : ℝ | ∃ lam ∈ genPosOrthant (n_f + n_con),
        d = diagConvexDualObj H_l x c y P_w Γ_w Γ_f h x_test lam } := by
  obtain ⟨_, p, A, Q, hQ, hA, hSl, hbd, hdual⟩ := exists_diagSetup H_l hw hf hdata h x_test
  rw [hbd, genWorstCaseBound_eq_sInf_genConvexDualObj p hQ hSl hA]
  congr 1; ext d
  exact ⟨fun ⟨l, hl, e⟩ ↦ ⟨l, hl, e.trans (hdual hl).1⟩,
    fun ⟨l, hl, e⟩ ↦ ⟨l, hl, e.trans (hdual hl).1.symm⟩⟩

/-- **Convexity of the component-wise dual objective**
(`\label{thm:app_general_examples_diag_convex}`, `main.tex:1870`). -/
theorem convexOn_diagConvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    ConvexOn ℝ (genPosOrthant (n_f + n_con))
      (diagConvexDualObj H_l x c y P_w Γ_w Γ_f h x_test) := by
  obtain ⟨_, p, A, Q, hQ, hA, hSl, _, hdual⟩ := exists_diagSetup H_l hw hf hdata h x_test
  have hconv := convexOn_genConvexDualObj p hQ hSl hA
  refine ⟨hconv.1, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  rw [← (hdual hlam₁).1, ← (hdual hlam₂).1, ← (hdual (hconv.1 hlam₁ hlam₂ ha hb hab)).1]
  exact hconv.2 hlam₁ hlam₂ ha hb hab

/-- Smoothness (Fréchet differentiability) of `diagConvexDualObj` on `ℝ_{>0}^{n_f + n_con}`. -/
theorem differentiableAt_diagConvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {lam₀ : Fin (n_f + n_con) → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant (n_f + n_con)) :
    DifferentiableAt ℝ (diagConvexDualObj H_l x c y P_w Γ_w Γ_f h x_test) lam₀ := by
  obtain ⟨_, p, A, Q, hQ, hA, hSl, _, hdual⟩ := exists_diagSetup H_l hw hf hdata h x_test
  refine (differentiableAt_genConvexDualObj p hQ hSl hA hlam₀).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_genPosOrthant (n_f + n_con)).mem_nhds hlam₀] with lam hlam
  exact (hdual hlam).1.symm

/-- **Invex strong duality for component-wise RKHS-norm bounds** (`main.tex:1949–1962`). -/
theorem diagWorstCaseBound_eq_sInf_diagInvexDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {hm : 0 < n_f + n_con} (ht : GenInvexTrafo (n_f + n_con) hm) :
    diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h x_test =
      sInf { d : ℝ | ∃ φ ∈ ht.Ω,
        d = diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ) } := by
  obtain ⟨_, p, A, Q, hQ, hA, hSl, hbd, hdual⟩ := exists_diagSetup H_l hw hf hdata h x_test
  rw [hbd, genWorstCaseBound_eq_sInf_genInvexDualObj p hQ hSl hA ht]
  congr 1; ext d
  exact ⟨fun ⟨φ, hφ, e⟩ ↦ ⟨φ, hφ, e.trans (hdual (ht.rho_pos φ hφ)).2⟩,
    fun ⟨φ, hφ, e⟩ ↦ ⟨φ, hφ, e.trans (hdual (ht.rho_pos φ hφ)).2.symm⟩⟩

/-- **Invexity characterization for component-wise RKHS-norm bounds** (`main.tex:1949–1962`). -/
theorem diagInvexDualObj_comp_invex_iff {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {hm : 0 < n_f + n_con} (ht : GenInvexTrafo (n_f + n_con) hm)
    {φ_star : Fin (n_f + n_con - 1) → ℝ} (hφ_star : φ_star ∈ ht.Ω) :
    (∀ φ ∈ ht.Ω,
        diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ_star) ≤
          diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ)) ↔
      fderiv ℝ (fun φ ↦ diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ)) φ_star = 0 := by
  obtain ⟨_, p, A, Q, hQ, hA, hSl, _, hdual⟩ := exists_diagSetup H_l hw hf hdata h x_test
  have heq : ∀ φ ∈ ht.Ω, diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ) =
      genInvexDualObj p A y Q (Fin.addCases Γ_f Γ_w) (ht.ρ φ) := fun φ hφ ↦
    (hdual (ht.rho_pos φ hφ)).2.symm
  have hev : (fun φ ↦ diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ)) =ᶠ[𝓝 φ_star]
      (fun φ ↦ genInvexDualObj p A y Q (Fin.addCases Γ_f Γ_w) (ht.ρ φ)) := by
    filter_upwards [ht.isOpen_Ω.mem_nhds hφ_star] with φ hφ; exact heq φ hφ
  rw [hev.fderiv_eq, ← genInvexDualObj_comp_invex_iff p hQ hSl hA ht hφ_star]
  exact ⟨fun hm φ hφ ↦ by rw [← heq φ_star hφ_star, ← heq φ hφ]; exact hm φ hφ,
    fun hm φ hφ ↦ by rw [heq φ_star hφ_star, heq φ hφ]; exact hm φ hφ⟩

/-- **Differential invexity (`IsDiffInvexOn`) for component-wise RKHS-norm bounds**
(`main.tex:1949–1962`). -/
theorem diagInvexDualObj_comp_isDiffInvexOn {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ}
    {Γ_f : Fin n_f → ℝ} {f_tr : RKHS.ProductRKHS H_l} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : DiagRKHSNormAssump H_l Γ_f f_tr)
    (hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {hm : 0 < n_f + n_con} (ht : GenInvexTrafo (n_f + n_con) hm) :
    VariationalAnalysis.IsDiffInvexOn ht.Ω
      (fun φ ↦ diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ φ)) := by
  obtain ⟨_, p, A, Q, hQ, hA, hSl, _, hdual⟩ := exists_diagSetup H_l hw hf hdata h x_test
  have hdiff := differentiableOn_genInvexDualObj_comp p hQ hSl hA ht
  rw [VariationalAnalysis.isDiffInvexOn_iff]
  refine ⟨fun φ hφ ↦ ?_, fun φ_star hφ_star hcrit ↦
    isMinOn_iff.mpr ((diagInvexDualObj_comp_invex_iff H_l hw hf hdata h x_test ht hφ_star).mpr
      hcrit)⟩
  have hev : (fun ψ ↦ diagInvexDualObj H_l x c y P_w Γ_w Γ_f h x_test (ht.ρ ψ)) =ᶠ[𝓝 φ]
      (fun ψ ↦ genInvexDualObj p A y Q (Fin.addCases Γ_f Γ_w) (ht.ρ ψ)) := by
    filter_upwards [ht.isOpen_Ω.mem_nhds hφ] with ψ hψ
    exact (hdual (ht.rho_pos ψ hψ)).2.symm
  exact ((hdiff φ hφ).differentiableAt (ht.isOpen_Ω.mem_nhds hφ)).congr_of_eventuallyEq
    hev |>.differentiableWithinAt

end DiagonalCorollaries

/-! ### Concrete Non-Degenerate Joint Diagonal RKHS Witness -/

section ConcreteDiagonalWitness

/-- Scalar 1D RKHS evaluation map over `Bool` with weights `a` at `true` and `b` at `false`. -/
@[expose] noncomputable def diagBoolCoeCLM (a b : ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] Bool → ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f z ↦ if z then a * f.ofLp 0 else b * f.ofLp 0
      map_add' := fun f g ↦ by ext z; cases z <;> simp [mul_add]
      map_smul' := fun r f ↦ by ext z; cases z <;> simp [mul_left_comm] }
    (max |a| |b|)
    (fun f ↦ by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro z
      have h0 : |f.ofLp 0| ≤ ‖f‖ := by
        rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      cases z
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk,
          Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (le_max_right _ _) h0 (abs_nonneg _) (by positivity)
      · simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (le_max_left _ _) h0 (abs_nonneg _) (by positivity))

/-- `RKHS` instance on `EuclideanSpace ℝ (Fin 1)` over `Bool` with weights `(a, b)` (`a ≠ 0`). -/
@[expose, instance_reducible] noncomputable def instRKHSDiagBool (a b : ℝ) (ha : a ≠ 0) :
    RKHS ℝ (EuclideanSpace ℝ (Fin 1)) Bool ℝ where
  coeCLM := diagBoolCoeCLM a b
  coeCLM_injective := fun f g hfg ↦ by
    have ht := congr_fun hfg true
    simp only [diagBoolCoeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceIte] at ht
    ext i; fin_cases i; exact mul_left_cancel₀ ha ht

/-- Indexed copy of `EuclideanSpace ℝ (Fin 1)` for distinct component RKHS instances. -/
@[expose] def DiagWitnessComp (_l : Fin 2) : Type := EuclideanSpace ℝ (Fin 1)

/-- `NormedAddCommGroup` instance on `DiagWitnessComp l`. -/
noncomputable local instance instDiagWitnessNormedAddCommGroup (l : Fin 2) :
    NormedAddCommGroup (DiagWitnessComp l) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 1)))

/-- `InnerProductSpace ℝ` instance on `DiagWitnessComp l`. -/
noncomputable local instance instDiagWitnessInnerProductSpace (l : Fin 2) :
    InnerProductSpace ℝ (DiagWitnessComp l) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 1)))

noncomputable local instance instDiagWitnessCompleteSpace (l : Fin 2) :
    CompleteSpace (DiagWitnessComp l) :=
  inferInstanceAs (CompleteSpace (EuclideanSpace ℝ (Fin 1)))

/-- Distinct component `RKHS` instances on `DiagWitnessComp l` over `Bool`. -/
noncomputable local instance instDiagWitnessRKHS (l : Fin 2) :
    RKHS ℝ (DiagWitnessComp l) Bool ℝ :=
  if l = 0 then instRKHSDiagBool 1 2 one_ne_zero else instRKHSDiagBool 1 3 one_ne_zero

/-- **Concrete non-degenerate joint diagonal witness** (`n_f = 2`, `N = 2`, `n_con = 2`,
`X = Bool`). -/
theorem concrete_diagonal_rkhs_witness :
    let H_l : Fin 2 → Type := DiagWitnessComp
    let x : Fin 2 → Bool := ![true, false]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), (1 / 2 : ℝ)], WithLp.toLp 2 ![(1 / 2 : ℝ), (1 : ℝ)]]
    let f_tr : RKHS.ProductRKHS H_l :=
      ⟨WithLp.toLp 2 ![WithLp.toLp 2 ![(1 / 2 : ℝ)], WithLp.toLp 2 ![(1 : ℝ)]]⟩
    let w : Fin 2 → ℝ := ![(1 / 5 : ℝ), (-1 / 5 : ℝ)]
    let y : Fin 2 → ℝ := fun i ↦ ⟪c i, f_tr (x i)⟫_ℝ + w i
    let P_w : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![(1 : ℝ), (1 / 4 : ℝ)], ![(1 / 4 : ℝ), (1 : ℝ)]],
        Matrix.of ![![(1 : ℝ), (-1 / 4 : ℝ)], ![(-1 / 4 : ℝ), (1 : ℝ)]]]
    let Γ_w : Fin 2 → ℝ := ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
    let Γ_f : Fin 2 → ℝ := ![(1 : ℝ), (2 : ℝ)]
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), (1 : ℝ)]
    BoundedNoiseAssump P_w Γ_w w ∧ DiagRKHSNormAssump H_l Γ_f f_tr ∧
      DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w ∧
      diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h false =
        sInf { d : ℝ | ∃ lam ∈ genPosOrthant (2 + 2),
          d = diagConvexDualObj H_l x c y P_w Γ_w Γ_f h false lam } ∧
      diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h false =
        sInf { d : ℝ | ∃ φ ∈ (thm1Trafo 3).Ω,
          d = diagInvexDualObj H_l x c y P_w Γ_w Γ_f h false ((thm1Trafo 3).ρ φ) } ∧
      diagInfDimWorstCaseBound H_l x c y P_w Γ_w Γ_f h false =
        sInf { d : ℝ | ∃ φ ∈ (logTrafo 3).Ω,
          d = diagInvexDualObj H_l x c y P_w Γ_w Γ_f h false ((logTrafo 3).ρ φ) } ∧
      VariationalAnalysis.IsDiffInvexOn (logTrafo 3).Ω
        (fun φ ↦ diagInvexDualObj H_l x c y P_w Γ_w Γ_f h false ((logTrafo 3).ρ φ)) := by
  intro H_l x c f_tr w y P_w Γ_w Γ_f h
  have hpsd : ∀ j : Fin 2, (P_w j).PosSemidef := by
    intro j; rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [P_w]
    · fin_cases j
      · simp [P_w, dotProduct, mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 + v 1 / 4), sq_nonneg (v 1)]
      · simp [P_w, dotProduct, mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 - v 1 / 4), sq_nonneg (v 1)]
  have hpd : (∑ j : Fin 2, P_w j).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b; fin_cases a <;> fin_cases b <;> simp [P_w, Fin.sum_univ_two]
    · have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h_all; push Not at h_all; apply hv; ext i; fin_cases i <;> simp [h_all]
      simp only [star_trivial, Fin.sum_univ_two, dotProduct, mulVec, P_w,
        Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hv_ne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hw : BoundedNoiseAssump P_w Γ_w w := by
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [Γ_w], hpsd, hpd, fun j ↦ ?_⟩
    fin_cases j <;> simp [P_w, Γ_w, w, dotProduct, mulVec, Fin.sum_univ_two] <;> norm_num
  have hf : DiagRKHSNormAssump H_l Γ_f f_tr := by
    refine ⟨fun l ↦ by fin_cases l <;> norm_num [Γ_f], fun l ↦ ?_⟩
    fin_cases l
    · change ‖(WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ < 1
      rw [EuclideanSpace.norm_eq]; simp; norm_num
    · change ‖(WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ < 2
      rw [EuclideanSpace.norm_eq]; simp
  have hdata : DataConsistent (RKHS.ProductRKHS H_l) x c y f_tr w := fun _ ↦ rfl
  exact ⟨hw, hf, hdata,
    diagWorstCaseBound_eq_sInf_diagConvexDualObj H_l hw hf hdata h false,
    diagWorstCaseBound_eq_sInf_diagInvexDualObj H_l hw hf hdata h false (thm1Trafo 3),
    diagWorstCaseBound_eq_sInf_diagInvexDualObj H_l hw hf hdata h false (logTrafo 3),
    diagInvexDualObj_comp_isDiffInvexOn H_l hw hf hdata h false (logTrafo 3)⟩

end ConcreteDiagonalWitness

end Papers.arxiv_2603_16481

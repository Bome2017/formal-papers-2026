module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinshi Fu, Li Gao, Sang-Jun Park, "A
   solution to 2-copy distillability of Werner states", arXiv:2607.21367 (v3),
   https://arxiv.org/abs/2607.21367. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_21367/README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

import Mathlib.Analysis.Matrix.Order

/-!
# Basic Definitions for 2-Copy Distillability of Werner States

This module formalizes the foundational definitions and basic algebraic and operator-theoretic
properties from Section 1 and Section 2 of *A solution to 2-copy distillability of Werner states*
(`arXiv:2607.21367v3`) by Jinshi Fu, Li Gao, and Sang-Jun Park:
* Canonical finite-dimensional complex Hilbert spaces `LocalH`, `BipartiteH`, `TwoCopyH`, standard
  computational basis kets `basisKet`, and isometric identifications `bipartiteEquiv`,
  `twoCopyToEuclidean`, and `twoCopyToEuclidean13_24`.
* Partial transpose `partialTranspose`, PPT/NPT predicates `IsPPT` and `IsNPT`, bounded Schmidt
  rank `HasSchmidtRankAtMost`, separable states `IsSeparableState`, and `IsSeparableState.isPPT`.
* Tensor-power matrices `tensorPowMatrix`, $r$-copy distillability `IsRCopyDistillable` and
  `IsRCopyUndistillable`, and the 2-copy Kronecker reduction `isTwoCopyUndistillable_iff_kronecker`.
* Flip operators `flipOp` and `flipMatrix`, projections `symmProjOp` and `antisymmProjOp`,
  subspaces `symmSubspace`, `antisymmSubspace`, and `subspaceSymm`, maximally entangled state
  `omegaKet` / `omegaProjMatrix`, and Werner states `wernerState` with density-matrix and PPT laws.
* Matrix vectorization `vecKet` / `vecKetEquiv`, subsystem reassociation `assoc13_24`, copy-flip
  operators `flip13Op` and `flip24Op`, and tensor antisymmetric projection `projA13_A24`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2607_21367

open scoped ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct

private lemma piLp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private lemma real_smul_matrix_eq {m : Type*} (r : ℝ) (M : Matrix m m ℂ) :
    r • M = (r : ℂ) • M := by ext; simp [Complex.real_smul]

/-! ### 1. Canonical Hilbert Spaces and Basis Kets -/

/-- The local $d$-dimensional complex Hilbert space $\mathbb{C}^d$ with Euclidean inner product. -/
abbrev LocalH (d : ℕ) := EuclideanSpace ℂ (Fin d)
/-- The bipartite complex Hilbert space $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$. -/
abbrev BipartiteH (dA dB : ℕ) := LocalH dA ⊗[ℂ] LocalH dB
/-- The two-copy bipartite space $(\mathbb{C}^d \otimes \mathbb{C}^d)_{A_1 A_2} \otimes
(\mathbb{C}^d \otimes \mathbb{C}^d)_{B_1 B_2}$. -/
abbrev TwoCopyH (d : ℕ) := (LocalH d ⊗[ℂ] LocalH d) ⊗[ℂ] (LocalH d ⊗[ℂ] LocalH d)
/-- The $i$-th standard computational basis ket $|i\rangle \in \mathbb{C}^d$. -/
noncomputable def basisKet {d : ℕ} (i : Fin d) : LocalH d := EuclideanSpace.basisFun (Fin d) ℂ i
theorem basisKet_def {d : ℕ} (i : Fin d) : basisKet i = EuclideanSpace.basisFun (Fin d) ℂ i := rfl
@[simp, grind =] theorem basisKet_apply {d : ℕ} (i j : Fin d) :
    basisKet i j = if j = i then 1 else 0 := by
  rw [basisKet_def, EuclideanSpace.basisFun_apply, PiLp.single_apply]
@[simp, grind =] theorem inner_basisKet {d : ℕ} (i j : Fin d) :
    ⟪basisKet i, basisKet j⟫_ℂ = if i = j then 1 else 0 := by
  rw [basisKet_def, EuclideanSpace.basisFun_inner, basisKet_apply]
theorem inner_basisKet_left {d : ℕ} (i : Fin d) (x : LocalH d) : ⟪basisKet i, x⟫_ℂ = x i := by
  rw [basisKet_def, EuclideanSpace.basisFun_inner]
@[simp, grind =] theorem norm_basisKet {d : ℕ} (i : Fin d) : ‖basisKet i‖ = 1 := by
  rw [basisKet_def, OrthonormalBasis.norm_eq_one]
theorem orthonormal_basisKet (d : ℕ) : Orthonormal ℂ (basisKet (d := d)) :=
  (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal
theorem sum_smul_basisKet {d : ℕ} (x : LocalH d) : ∑ i : Fin d, x i • basisKet i = x := by
  simpa [basisKet_def] using (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr x
/-- Canonical linear isometry `EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ κ ≃ₗᵢ[ℂ]
EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def bipartiteEquiv (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ) :=
  ((EuclideanSpace.basisFun ι ℂ).tensorProduct (EuclideanSpace.basisFun κ ℂ)).repr
@[simp, grind =] theorem bipartiteEquiv_tmul_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) (p : ι × κ) :
    bipartiteEquiv ι κ (x ⊗ₜ[ℂ] y) p = x p.1 * y p.2 := by
  rcases p with ⟨i, j⟩
  rw [bipartiteEquiv, OrthonormalBasis.tensorProduct_repr_tmul_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr, mul_comm]
theorem bipartiteEquiv_map_toEuclideanLin {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ)
    (ψ : LocalH dA ⊗[ℂ] LocalH dB) :
    bipartiteEquiv (Fin dA) (Fin dB) (TensorProduct.map A.toEuclideanLin B.toEuclideanLin ψ) =
      (A ⊗ₖ B).toEuclideanLin (bipartiteEquiv (Fin dA) (Fin dB) ψ) := by
  refine ψ.inductionOn (fun x y ↦ ?_) (fun u v hu hv ↦ by
    rw [map_add, map_add, map_add, map_add, hu, hv])
  ext ⟨i, j⟩; simp only [TensorProduct.map_tmul, bipartiteEquiv_tmul_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i' _; apply Finset.sum_congr rfl; intro j' _
  simp only [Matrix.kroneckerMap_apply]; ring

/-! ### 2. Partial Transpose, PPT/NPT, Schmidt Rank, and Separability -/

section PartialTranspose
variable {dA dB : ℕ}

/-- Partial transpose $\rho^\Gamma = (\mathrm{id}_A \otimes \top_B)(\rho)$ on the second factor. -/
def partialTranspose (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  Matrix.of fun p q ↦ ρ (p.1, q.2) (q.1, p.2)

theorem partialTranspose_def (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTranspose ρ = Matrix.of fun p q ↦ ρ (p.1, q.2) (q.1, p.2) := rfl
@[simp, grind =] theorem partialTranspose_apply (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (p q : Fin dA × Fin dB) : partialTranspose ρ p q = ρ (p.1, q.2) (q.1, p.2) := rfl
@[simp] theorem partialTranspose_partialTranspose
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTranspose (partialTranspose ρ) = ρ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
@[simp] theorem partialTranspose_one :
    partialTranspose (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) = 1 := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, eq_comm]
@[simp] theorem partialTranspose_add (ρ₁ ρ₂ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTranspose (ρ₁ + ρ₂) = partialTranspose ρ₁ + partialTranspose ρ₂ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl
@[simp] theorem partialTranspose_sub (ρ₁ ρ₂ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTranspose (ρ₁ - ρ₂) = partialTranspose ρ₁ - partialTranspose ρ₂ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl
@[simp] theorem partialTranspose_smul {S : Type*} [SMul S ℂ] (c : S)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTranspose (c • ρ) = c • partialTranspose ρ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
theorem partialTranspose_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    partialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, partialTranspose (f i) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply]
@[simp] theorem partialTranspose_kronecker (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) : partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext ⟨_, _⟩ ⟨_, _⟩; rfl
@[simp] theorem partialTranspose_conjTranspose (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTranspose ρ)ᴴ = partialTranspose ρᴴ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
theorem partialTranspose_isHermitian {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.IsHermitian) : (partialTranspose ρ).IsHermitian := by
  rw [Matrix.IsHermitian, partialTranspose_conjTranspose, hρ.eq]

/-- Positive partial transpose (PPT) predicate. -/
def IsPPT (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef
theorem isPPT_iff {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} :
    IsPPT ρ ↔ (partialTranspose ρ).PosSemidef := Iff.rfl

/-- Non-positive partial transpose (NPT) predicate. -/
def IsNPT (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop := ¬ IsPPT ρ
theorem isNPT_iff {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} :
    IsNPT ρ ↔ ¬ (partialTranspose ρ).PosSemidef := Iff.rfl

/-- Separability as a convex combination of product density matrices. -/
def IsSeparableState (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (ρA : Fin m → Matrix (Fin dA) (Fin dA) ℂ)
    (ρB : Fin m → Matrix (Fin dB) (Fin dB) ℂ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
    (∀ j, (ρA j).IsDensityMatrix) ∧ (∀ j, (ρB j).IsDensityMatrix) ∧
    ρ = ∑ j, p j • (ρA j ⊗ₖ ρB j)

theorem IsSeparableState.isDensityMatrix {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsSeparableState ρ) : ρ.IsDensityMatrix := by
  rcases hρ with ⟨m, p, ρA, ρB, hp_nonneg, hp_sum, hρA, hρB, rfl⟩
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_sum _ fun j _ ↦
    (((hρA j).posSemidef.kronecker (hρB j).posSemidef).smul (hp_nonneg j)), ?_⟩
  rw [Matrix.trace_sum]
  have hterm : ∀ j : Fin m, (p j • (ρA j ⊗ₖ ρB j)).trace = (p j : ℂ) := fun j ↦ by
    simp [Matrix.trace_kronecker, (hρA j).trace, (hρB j).trace, RCLike.real_smul_eq_coe_mul]
  simp_rw [hterm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

/-- Peres–Horodecki criterion: every separable bipartite state has positive partial transpose. -/
theorem IsSeparableState.isPPT {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : IsSeparableState ρ) : IsPPT ρ := by
  rcases hρ with ⟨m, p, ρA, ρB, hp_nonneg, _, hρA, hρB, rfl⟩
  rw [isPPT_iff, partialTranspose_sum]
  refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
  rw [partialTranspose_smul, partialTranspose_kronecker]
  exact ((hρA j).posSemidef.kronecker (hρB j).posSemidef.transpose).smul (hp_nonneg j)

end PartialTranspose

section SchmidtRank
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Bounded Schmidt rank: $\psi \in E \otimes F$ is a sum of $r$ pure tensors. -/
def HasSchmidtRankAtMost (r : ℕ) (ψ : E ⊗[ℂ] F) : Prop :=
  ∃ (u : Fin r → E) (v : Fin r → F), ψ = ∑ i : Fin r, u i ⊗ₜ[ℂ] v i

theorem hasSchmidtRankAtMost_def (r : ℕ) (ψ : E ⊗[ℂ] F) :
    HasSchmidtRankAtMost r ψ =
      ∃ (u : Fin r → E) (v : Fin r → F), ψ = ∑ i : Fin r, u i ⊗ₜ[ℂ] v i := rfl
@[simp] theorem hasSchmidtRankAtMost_zero {ψ : E ⊗[ℂ] F} : HasSchmidtRankAtMost 0 ψ ↔ ψ = 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ by simp [h], fun h ↦ ⟨Fin.elim0, Fin.elim0, by simp [h]⟩⟩
theorem HasSchmidtRankAtMost.mono {r s : ℕ} (hrs : r ≤ s) {ψ : E ⊗[ℂ] F}
    (h : HasSchmidtRankAtMost r ψ) : HasSchmidtRankAtMost s ψ := by
  rcases h with ⟨u, v, rfl⟩
  refine ⟨fun j ↦ if hj : j.1 < r then u ⟨j.1, hj⟩ else 0,
    fun j ↦ if hj : j.1 < r then v ⟨j.1, hj⟩ else 0, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs; rw [Fin.sum_univ_add]; simp
theorem HasSchmidtRankAtMost.smul {r : ℕ} (c : ℂ) {ψ : E ⊗[ℂ] F}
    (h : HasSchmidtRankAtMost r ψ) : HasSchmidtRankAtMost r (c • ψ) := by
  rcases h with ⟨u, v, rfl⟩; refine ⟨fun i ↦ c • u i, v, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (TensorProduct.smul_tmul' _ _ _).symm
theorem hasSchmidtRankAtMost_tmul {r : ℕ} (hr : 1 ≤ r) (x : E) (y : F) :
    HasSchmidtRankAtMost r (x ⊗ₜ[ℂ] y) :=
  HasSchmidtRankAtMost.mono hr ⟨fun _ ↦ x, fun _ ↦ y, by simp⟩
theorem HasSchmidtRankAtMost.add {r₁ r₂ : ℕ} {ψ₁ ψ₂ : E ⊗[ℂ] F}
    (h₁ : HasSchmidtRankAtMost r₁ ψ₁) (h₂ : HasSchmidtRankAtMost r₂ ψ₂) :
    HasSchmidtRankAtMost (r₁ + r₂) (ψ₁ + ψ₂) := by
  rcases h₁ with ⟨u₁, v₁, rfl⟩; rcases h₂ with ⟨u₂, v₂, rfl⟩
  exact ⟨Fin.append u₁ u₂, Fin.append v₁ v₂, by rw [Fin.sum_univ_add]; simp⟩
theorem hasSchmidtRankAtMost_two_add_tmul (x₁ x₂ : E) (y₁ y₂ : F) :
    HasSchmidtRankAtMost 2 (x₁ ⊗ₜ[ℂ] y₁ + x₂ ⊗ₜ[ℂ] y₂) :=
  (hasSchmidtRankAtMost_tmul le_rfl x₁ y₁).add (hasSchmidtRankAtMost_tmul le_rfl x₂ y₂)
theorem hasSchmidtRankAtMost_two_sub_tmul (x₁ x₂ : E) (y₁ y₂ : F) :
    HasSchmidtRankAtMost 2 (x₁ ⊗ₜ[ℂ] y₁ - x₂ ⊗ₜ[ℂ] y₂) := by
  rw [sub_eq_add_neg, ← TensorProduct.neg_tmul]; exact hasSchmidtRankAtMost_two_add_tmul _ _ _ _
theorem HasSchmidtRankAtMost.map {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] (f : E →ₗ[ℂ] E') (g : F →ₗ[ℂ] F')
    {r : ℕ} {ψ : E ⊗[ℂ] F} (h : HasSchmidtRankAtMost r ψ) :
    HasSchmidtRankAtMost r (TensorProduct.map f g ψ) := by
  rcases h with ⟨u, v, rfl⟩; exact ⟨fun i ↦ f (u i), fun i ↦ g (v i), by simp [map_sum]⟩
theorem hasSchmidtRankAtMost_congrIsometry_iff {E' F' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (f : E ≃ₗᵢ[ℂ] E') (g : F ≃ₗᵢ[ℂ] F') {r : ℕ} {ψ : E ⊗[ℂ] F} :
    HasSchmidtRankAtMost r (TensorProduct.congrIsometry f g ψ) ↔ HasSchmidtRankAtMost r ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap⟩
  have h' := h.map f.symm.toLinearEquiv.toLinearMap g.symm.toLinearEquiv.toLinearMap
  have hinv : TensorProduct.map f.symm.toLinearEquiv.toLinearMap g.symm.toLinearEquiv.toLinearMap
      (TensorProduct.congrIsometry f g ψ) = ψ := by
    change TensorProduct.congrIsometry f.symm g.symm (TensorProduct.congrIsometry f g ψ) = ψ
    rw [← TensorProduct.congrIsometry_symm, LinearIsometryEquiv.symm_apply_apply]
  rwa [hinv] at h'

end SchmidtRank

/-! ### 3. $r$-Copy Distillability and Undistillability -/

/-- The $r$-fold tensor power matrix $M^{\otimes r}$ on `((Fin r → Fin dA) × (Fin r → Fin dB))`. -/
def tensorPowMatrix (r : ℕ) {dA dB : ℕ} (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix ((Fin r → Fin dA) × (Fin r → Fin dB)) ((Fin r → Fin dA) × (Fin r → Fin dB)) ℂ :=
  Matrix.of fun p q ↦ ∏ k : Fin r, M (p.1 k, p.2 k) (q.1 k, q.2 k)

@[simp, grind =] theorem tensorPowMatrix_apply (r : ℕ) {dA dB : ℕ}
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (p q : (Fin r → Fin dA) × (Fin r → Fin dB)) :
    tensorPowMatrix r M p q = ∏ k : Fin r, M (p.1 k, p.2 k) (q.1 k, q.2 k) := rfl

theorem tensorPowMatrix_posSemidef (r : ℕ) {dA dB : ℕ}
    {M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hM : M.PosSemidef) :
    (tensorPowMatrix r M).PosSemidef := by
  induction r with
  | zero =>
    have h1 : tensorPowMatrix 0 M = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      obtain rfl : a₁ = a₂ := Subsingleton.elim _ _; obtain rfl : b₁ = b₂ := Subsingleton.elim _ _
      simp
    exact h1 ▸ Matrix.PosSemidef.one
  | succ r ih =>
    let e : (Fin (r + 1) → Fin dA) × (Fin (r + 1) → Fin dB) →
        (Fin dA × Fin dB) × ((Fin r → Fin dA) × (Fin r → Fin dB)) :=
      fun p ↦ ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2))
    have hsub : tensorPowMatrix (r + 1) M = (M ⊗ₖ tensorPowMatrix r M).submatrix e e := by
      ext p q; simp [e, Fin.prod_univ_succ, Fin.tail]
    exact hsub ▸ (hM.kronecker ih).submatrix e

/-- $r$-copy distillability via negativity of $(\rho^\Gamma)^{\otimes r}$ on Schmidt rank $\le 2$.
-/
def IsRCopyDistillable (r : ℕ) {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  ∃ ψ : EuclideanSpace ℂ (Fin r → Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin r → Fin dB),
    ‖ψ‖ = 1 ∧ HasSchmidtRankAtMost 2 ψ ∧
      (⟪bipartiteEquiv (Fin r → Fin dA) (Fin r → Fin dB) ψ,
        (tensorPowMatrix r (partialTranspose ρ)).toEuclideanLin
          (bipartiteEquiv (Fin r → Fin dA) (Fin r → Fin dB) ψ)⟫_ℂ).re < 0

/-- A bipartite state $\rho$ is $r$-copy undistillable if it is not $r$-copy distillable. -/
def IsRCopyUndistillable (r : ℕ) {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop := ¬ IsRCopyDistillable r ρ

theorem isRCopyUndistillable_iff (r : ℕ) {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    IsRCopyUndistillable r ρ ↔
      ∀ ψ : EuclideanSpace ℂ (Fin r → Fin dA) ⊗[ℂ] EuclideanSpace ℂ (Fin r → Fin dB),
        ‖ψ‖ = 1 → HasSchmidtRankAtMost 2 ψ →
          0 ≤ (⟪bipartiteEquiv (Fin r → Fin dA) (Fin r → Fin dB) ψ,
            (tensorPowMatrix r (partialTranspose ρ)).toEuclideanLin
              (bipartiteEquiv (Fin r → Fin dA) (Fin r → Fin dB) ψ)⟫_ℂ).re := by
  simp only [IsRCopyUndistillable, IsRCopyDistillable]; push Not; rfl

theorem IsPPT.isRCopyUndistillable (r : ℕ) {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : IsPPT ρ) :
    IsRCopyUndistillable r ρ := by
  rw [isRCopyUndistillable_iff]; intro ψ _ _
  set x := bipartiteEquiv (Fin r → Fin dA) (Fin r → Fin dB) ψ
  have hinner : ⟪x, (tensorPowMatrix r (partialTranspose ρ)).toEuclideanLin x⟫_ℂ =
      star x.ofLp ⬝ᵥ (tensorPowMatrix r (partialTranspose ρ) *ᵥ x.ofLp) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]; exact (tensorPowMatrix_posSemidef r hρ).re_dotProduct_nonneg x.ofLp

/-! ### 4. Flip Operators, Projections, Symmetric/Antisymmetric Subspaces, and Werner States -/

/-- Flip (swap) operator $F_E : E \otimes E \to E \otimes E$ sending $x \otimes y \mapsto y \otimes
x$. -/
def flipOp (E : Type*) [AddCommGroup E] [Module ℂ E] : (E ⊗[ℂ] E) →ₗ[ℂ] (E ⊗[ℂ] E) :=
  (TensorProduct.comm ℂ E E).toLinearMap
/-- Symmetric subspace projection $\Pi_{\mathcal{S}} = \frac{1}{2}(I + F_E)$. -/
noncomputable def symmProjOp (E : Type*) [AddCommGroup E] [Module ℂ E] :
    (E ⊗[ℂ] E) →ₗ[ℂ] (E ⊗[ℂ] E) := ((1 : ℂ) / 2) • (LinearMap.id + flipOp E)
/-- Antisymmetric subspace projection $\Pi_{\mathcal{A}} = \frac{1}{2}(I - F_E)$. -/
noncomputable def antisymmProjOp (E : Type*) [AddCommGroup E] [Module ℂ E] :
    (E ⊗[ℂ] E) →ₗ[ℂ] (E ⊗[ℂ] E) := ((1 : ℂ) / 2) • (LinearMap.id - flipOp E)
/-- Symmetric subspace $E \vee E = \{\psi \in E \otimes E \mid F_E \psi = \psi\}$. -/
def symmSubspace (E : Type*) [AddCommGroup E] [Module ℂ E] : Submodule ℂ (E ⊗[ℂ] E) :=
  Module.End.eigenspace (flipOp E) (1 : ℂ)
/-- Antisymmetric subspace $E \wedge E = \{\psi \in E \otimes E \mid F_E \psi = -\psi\}$. -/
def antisymmSubspace (E : Type*) [AddCommGroup E] [Module ℂ E] : Submodule ℂ (E ⊗[ℂ] E) :=
  Module.End.eigenspace (flipOp E) (-1 : ℂ)
/-- Embedded symmetric subspace $\mathcal{H} \vee \mathcal{H} \subseteq E \otimes E$. -/
def subspaceSymm {E : Type*} [AddCommGroup E] [Module ℂ E] (ℋ : Submodule ℂ E) :
    Submodule ℂ (E ⊗[ℂ] E) := (symmSubspace ℋ).map (TensorProduct.mapIncl ℋ ℋ)

section SymmAntisymmModule
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

@[simp, grind =] theorem flipOp_tmul (x y : E) : flipOp E (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x := rfl
@[simp] theorem flipOp_flipOp (z : E ⊗[ℂ] E) : flipOp E (flipOp E z) = z := by simp [flipOp]
@[simp] theorem flipOp_comp_flipOp : flipOp E ∘ₗ flipOp E = LinearMap.id := by ext z; simp
theorem symmProjOp_apply (z : E ⊗[ℂ] E) : symmProjOp E z = ((1 : ℂ) / 2) • (z + flipOp E z) := rfl
theorem antisymmProjOp_apply (z : E ⊗[ℂ] E) :
    antisymmProjOp E z = ((1 : ℂ) / 2) • (z - flipOp E z) := rfl
theorem symmProjOp_add_antisymmProjOp : symmProjOp E + antisymmProjOp E = LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.add_apply, symmProjOp_apply, antisymmProjOp_apply, LinearMap.id_apply,
    ← smul_add, add_add_sub_cancel, ← two_smul ℂ z, smul_smul]; norm_num
@[simp] theorem flipOp_comp_symmProjOp : flipOp E ∘ₗ symmProjOp E = symmProjOp E := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.comp_apply, symmProjOp_apply, map_smul, map_add, flipOp_flipOp, add_comm]
@[simp] theorem flipOp_comp_antisymmProjOp : flipOp E ∘ₗ antisymmProjOp E = -antisymmProjOp E := by
  refine LinearMap.ext fun z ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.neg_apply, antisymmProjOp_apply, map_smul, map_sub,
    flipOp_flipOp, ← smul_neg, neg_sub]
@[simp] theorem symmProjOp_comp_symmProjOp : symmProjOp E ∘ₗ symmProjOp E = symmProjOp E := by
  nth_rw 1 [symmProjOp]
  rw [LinearMap.smul_comp, LinearMap.add_comp, LinearMap.id_comp, flipOp_comp_symmProjOp,
    ← two_smul ℂ (symmProjOp E), smul_smul]; norm_num
@[simp] theorem antisymmProjOp_comp_antisymmProjOp :
    antisymmProjOp E ∘ₗ antisymmProjOp E = antisymmProjOp E := by
  nth_rw 1 [antisymmProjOp]
  rw [LinearMap.smul_comp, LinearMap.sub_comp, LinearMap.id_comp, flipOp_comp_antisymmProjOp,
    sub_neg_eq_add, ← two_smul ℂ (antisymmProjOp E), smul_smul]; norm_num
@[simp] theorem symmProjOp_comp_antisymmProjOp : symmProjOp E ∘ₗ antisymmProjOp E = 0 := by
  rw [symmProjOp, LinearMap.smul_comp, LinearMap.add_comp, LinearMap.id_comp,
    flipOp_comp_antisymmProjOp, add_neg_cancel, smul_zero]
@[simp] theorem antisymmProjOp_comp_symmProjOp : antisymmProjOp E ∘ₗ symmProjOp E = 0 := by
  rw [antisymmProjOp, LinearMap.smul_comp, LinearMap.sub_comp, LinearMap.id_comp,
    flipOp_comp_symmProjOp, sub_self, smul_zero]
@[simp, grind =] theorem mem_symmSubspace_iff {ψ : E ⊗[ℂ] E} :
    ψ ∈ symmSubspace E ↔ flipOp E ψ = ψ := by simp [symmSubspace]
@[simp, grind =] theorem mem_antisymmSubspace_iff {ψ : E ⊗[ℂ] E} :
    ψ ∈ antisymmSubspace E ↔ flipOp E ψ = -ψ := by simp [antisymmSubspace]
theorem mem_symmSubspace_iff_symmProjOp {ψ : E ⊗[ℂ] E} :
    ψ ∈ symmSubspace E ↔ symmProjOp E ψ = ψ := by
  rw [mem_symmSubspace_iff]
  refine ⟨fun h ↦ by rw [symmProjOp_apply, h, ← two_smul ℂ ψ, smul_smul]; norm_num, fun h ↦ ?_⟩
  have h' := congr_arg (flipOp E) h
  rw [← LinearMap.comp_apply, flipOp_comp_symmProjOp, h] at h'; exact h'.symm
theorem mem_antisymmSubspace_iff_antisymmProjOp {ψ : E ⊗[ℂ] E} :
    ψ ∈ antisymmSubspace E ↔ antisymmProjOp E ψ = ψ := by
  rw [mem_antisymmSubspace_iff]
  refine ⟨fun h ↦ by
    rw [antisymmProjOp_apply, h, sub_neg_eq_add, ← two_smul ℂ ψ, smul_smul]; norm_num, fun h ↦ ?_⟩
  have h' := congr_arg (flipOp E) h
  rw [← LinearMap.comp_apply, flipOp_comp_antisymmProjOp, LinearMap.neg_apply, h] at h'
  exact h'.symm
@[simp] theorem range_symmProjOp : LinearMap.range (symmProjOp E) = symmSubspace E := by
  ext ψ; rw [LinearMap.mem_range, mem_symmSubspace_iff_symmProjOp]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ congr_fun (congr_arg DFunLike.coe symmProjOp_comp_symmProjOp) φ,
    fun h ↦ ⟨ψ, h⟩⟩
@[simp] theorem range_antisymmProjOp : LinearMap.range (antisymmProjOp E) = antisymmSubspace E := by
  ext ψ; rw [LinearMap.mem_range, mem_antisymmSubspace_iff_antisymmProjOp]
  exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ congr_fun (congr_arg DFunLike.coe antisymmProjOp_comp_antisymmProjOp) φ,
    fun h ↦ ⟨ψ, h⟩⟩
theorem flipOp_mapIncl (ℋ : Submodule ℂ E) (z : ℋ ⊗[ℂ] ℋ) :
    flipOp E (TensorProduct.mapIncl ℋ ℋ z) = TensorProduct.mapIncl ℋ ℋ (flipOp ℋ z) :=
  z.inductionOn (fun _ _ ↦ rfl) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
theorem subspaceSymm_le_symmSubspace (ℋ : Submodule ℂ E) : subspaceSymm ℋ ≤ symmSubspace E := by
  rintro _ ⟨z, hz, rfl⟩; rw [mem_symmSubspace_iff, flipOp_mapIncl, mem_symmSubspace_iff.mp hz]
theorem tmul_self_mem_subspaceSymm {ℋ : Submodule ℂ E} {x : E} (hx : x ∈ ℋ) :
    x ⊗ₜ[ℂ] x ∈ subspaceSymm ℋ := ⟨⟨x, hx⟩ ⊗ₜ[ℂ] ⟨x, hx⟩, by simp, rfl⟩

end SymmAntisymmModule

theorem isSymmetric_flipOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (flipOp E).IsSymmetric := fun x y ↦ by
  simpa [flipOp] using TensorProduct.inner_comm_comm x (TensorProduct.comm ℂ E E y)
theorem isSymmetric_symmProjOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (symmProjOp E).IsSymmetric :=
  (LinearMap.IsSymmetric.id.add (isSymmetric_flipOp E)).smul (by simp [map_ofNat])
theorem isSymmetric_antisymmProjOp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (antisymmProjOp E).IsSymmetric :=
  (LinearMap.IsSymmetric.id.sub (isSymmetric_flipOp E)).smul (by simp [map_ofNat])

/-- The matrix flip operator $F_d = \sum_{i,j} |i\rangle\langle j| \otimes |j\rangle\langle i|$. -/
def flipMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.kroneckerComm ℂ (Fin d) (Fin d)

@[simp, grind =] theorem flipMatrix_apply {d : ℕ} (p q : Fin d × Fin d) :
    flipMatrix d p q = if p.swap = q then 1 else 0 := Matrix.kroneckerComm_apply p q
@[simp] theorem flipMatrix_mul_self (d : ℕ) : flipMatrix d * flipMatrix d = 1 :=
  Matrix.kroneckerComm_mul_self_swap
@[simp] theorem conjTranspose_flipMatrix (d : ℕ) : (flipMatrix d)ᴴ = flipMatrix d :=
  Matrix.conjTranspose_kroneckerComm
theorem isHermitian_flipMatrix (d : ℕ) : (flipMatrix d).IsHermitian := conjTranspose_flipMatrix d
@[simp] theorem trace_flipMatrix (d : ℕ) : (flipMatrix d).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, flipMatrix_apply]; rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, (if (i, j).swap = (i, j) then (1 : ℂ) else 0)) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [Prod.swap, hji]
    · simp
  simp_rw [hrow]; simp

/-- Unnormalized maximally entangled ket $|\Omega_d\rangle = \sum_i |i\rangle \otimes |i\rangle$. -/
noncomputable def omegaKet (d : ℕ) : LocalH d ⊗[ℂ] LocalH d :=
  ∑ i : Fin d, basisKet i ⊗ₜ[ℂ] basisKet i

@[simp] theorem bipartiteEquiv_omegaKet_apply {d : ℕ} (p : Fin d × Fin d) :
    bipartiteEquiv (Fin d) (Fin d) (omegaKet d) p = if p.1 = p.2 then 1 else 0 := by
  rcases p with ⟨i, j⟩; rw [omegaKet, map_sum, piLp_sum_apply, Finset.sum_eq_single i]
  · simp [eq_comm]
  · intro k _ hki; simp [hki.symm]
  · simp
@[simp] theorem inner_omegaKet_self (d : ℕ) : ⟪omegaKet d, omegaKet d⟫_ℂ = (d : ℂ) := by
  rw [← (bipartiteEquiv (Fin d) (Fin d)).inner_map_map, PiLp.inner_apply, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin d, (∑ j : Fin d,
      inner ℂ (bipartiteEquiv (Fin d) (Fin d) (omegaKet d) (i, j))
        (bipartiteEquiv (Fin d) (Fin d) (omegaKet d) (i, j))) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [hji.symm]
    · simp
  simp_rw [hrow]; simp
@[simp] theorem norm_omegaKet_sq (d : ℕ) : ‖omegaKet d‖ ^ 2 = (d : ℝ) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_omegaKet_self]; simp

/-- Unnormalized maximally entangled projection matrix $|\Omega_d\rangle\langle\Omega_d|$. -/
def omegaProjMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

@[simp, grind =] theorem omegaProjMatrix_apply {d : ℕ} (p q : Fin d × Fin d) :
    omegaProjMatrix d p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := rfl
theorem omegaProjMatrix_eq_vecMulVec (d : ℕ) :
    omegaProjMatrix d =
      Matrix.vecMulVec (fun p : Fin d × Fin d ↦ if p.1 = p.2 then (1 : ℂ) else 0)
        (star fun p : Fin d × Fin d ↦ if p.1 = p.2 then (1 : ℂ) else 0) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [Matrix.vecMulVec_apply, h1, h2]
theorem posSemidef_omegaProjMatrix (d : ℕ) : (omegaProjMatrix d).PosSemidef := by
  rw [omegaProjMatrix_eq_vecMulVec]; exact Matrix.posSemidef_vecMulVec_self_star _
theorem isHermitian_omegaProjMatrix (d : ℕ) : (omegaProjMatrix d).IsHermitian :=
  (posSemidef_omegaProjMatrix d).isHermitian
@[simp] theorem omegaProjMatrix_mul_self (d : ℕ) :
    omegaProjMatrix d * omegaProjMatrix d = (d : ℂ) • omegaProjMatrix d := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, omegaProjMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a₁ = b₁ ∧ a₂ = b₂
  · rcases h with ⟨rfl, rfl⟩
    simp only [true_and, and_true, ite_mul, one_mul, zero_mul, ite_true, mul_one]
    rw [Fintype.sum_prod_type]; simp
  · simp only [h, ite_false, mul_zero]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : a₁ = b₁
    · have h2 : a₂ ≠ b₂ := fun h2 ↦ h ⟨h1, h2⟩; simp [h2]
    · simp [h1]
@[simp] theorem partialTranspose_flipMatrix (d : ℕ) :
    partialTranspose (flipMatrix d) = omegaProjMatrix d := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Prod.swap, eq_comm, and_comm]
theorem inner_omegaProjMatrix_toEuclideanLin {d : ℕ} (ψ φ : LocalH d ⊗[ℂ] LocalH d) :
    ⟪bipartiteEquiv (Fin d) (Fin d) ψ,
      (omegaProjMatrix d).toEuclideanLin (bipartiteEquiv (Fin d) (Fin d) φ)⟫_ℂ =
      ⟪ψ, omegaKet d⟫_ℂ * ⟪omegaKet d, φ⟫_ℂ := by
  rw [← (bipartiteEquiv (Fin d) (Fin d)).inner_map_map ψ (omegaKet d),
    ← (bipartiteEquiv (Fin d) (Fin d)).inner_map_map (omegaKet d) φ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    omegaProjMatrix_apply, bipartiteEquiv_omegaKet_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]; ring

/-- Werner state $\rho_\alpha^{(d)} = (d^2 + \alpha d)^{-1} (I_{d^2} + \alpha F_d)$. -/
noncomputable def wernerState (d : ℕ) (α : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹) • (1 + (α : ℂ) • flipMatrix d)

theorem wernerDenom_pos {d : ℕ} {α : ℝ} (hd : 2 ≤ d) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (d : ℝ) ^ 2 + α * d := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [hα.1]

private lemma posSemidef_half_one_add_involution {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hH : Uᴴ = U) (h2 : U * U = 1) :
    (((1 : ℂ) / 2) • (1 + U)).PosSemidef := by
  set P := ((1 : ℂ) / 2) • (1 + U)
  have hsq : Pᴴ * P = P := by
    have hU : (1 + U) * (1 + U) = (2 : ℂ) • (1 + U) := by
      rw [add_mul, one_mul, mul_add, mul_one, h2, two_smul]; abel
    have hPH : Pᴴ = P := by simp [P, Matrix.conjTranspose_add, hH]
    rw [hPH]; dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul, smul_smul]; norm_num
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self P

/-- For $d \ge 2$ and $\alpha \in [-1, 1]$, `wernerState d α` is a valid quantum density matrix. -/
theorem isDensityMatrix_wernerState {d : ℕ} {α : ℝ} (hd : 2 ≤ d)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) : (wernerState d α).IsDensityMatrix := by
  have hden : 0 < (d : ℝ) ^ 2 + α * d := wernerDenom_pos hd hα
  have hdenC : (d : ℂ) ^ 2 + (α : ℂ) * d ≠ 0 := by exact_mod_cast hden.ne'
  rw [Matrix.isDensityMatrix_iff]; refine ⟨?_, ?_⟩
  · have hreal : wernerState d α =
        (((d : ℝ) ^ 2 + α * d)⁻¹) • (1 + (α : ℂ) • flipMatrix d) := by
      rw [real_smul_matrix_eq, wernerState]; congr 1; push_cast; rfl
    have hPS := posSemidef_half_one_add_involution (conjTranspose_flipMatrix d)
      (flipMatrix_mul_self d)
    have hPA := posSemidef_half_one_add_involution (U := -flipMatrix d)
      (by simp [conjTranspose_flipMatrix]) (by simp)
    have hcomb : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • flipMatrix d =
        (1 + α) • (((1 : ℂ) / 2) • (1 + flipMatrix d)) +
          (1 - α) • (((1 : ℂ) / 2) • (1 + -flipMatrix d)) := by
      rw [real_smul_matrix_eq, real_smul_matrix_eq]; ext p q
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; push_cast; ring
    rw [hreal, hcomb]
    exact ((hPS.smul (by linarith [hα.1] : 0 ≤ 1 + α)).add
      (hPA.smul (by linarith [hα.2] : 0 ≤ 1 - α))).smul (inv_pos.mpr hden).le
  · rw [wernerState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
      trace_flipMatrix, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul,
      smul_eq_mul, ← sq, inv_mul_cancel₀ hdenC]

/-- Explicit formula for the partial transpose of a Werner state. -/
theorem partialTranspose_wernerState (d : ℕ) (α : ℝ) :
    partialTranspose (wernerState d α) =
      (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹) • (1 + (α : ℂ) • omegaProjMatrix d) := by simp [wernerState]
/-- PPT threshold of Werner states: $-1/d \le \alpha \le 1$ for $d \ge 2$ and $\alpha \in [-1, 1]$.
-/
theorem isPPT_wernerState_iff {d : ℕ} {α : ℝ} (hd : 2 ≤ d) (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsPPT (wernerState d α) ↔ -(1 / (d : ℝ)) ≤ α ∧ α ≤ 1 := by
  have hden : 0 < (d : ℝ) ^ 2 + α * d := wernerDenom_pos hd hα
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hreal : (((d : ℂ) ^ 2 + (α : ℂ) * d)⁻¹) •
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • omegaProjMatrix d) =
      (((d : ℝ) ^ 2 + α * d)⁻¹) • (1 + (α : ℂ) • omegaProjMatrix d) := by
    rw [real_smul_matrix_eq]; congr 1; push_cast; rfl
  rw [isPPT_iff, partialTranspose_wernerState, hreal]; constructor
  · intro hpsd; refine ⟨?_, hα.2⟩
    have hM := hpsd.smul hden.le; rw [smul_smul, mul_inv_cancel₀ hden.ne', one_smul] at hM
    let u : Fin d × Fin d → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
    have hquad := hM.re_dotProduct_nonneg u
    have hu1 : star u ⬝ᵥ u = (d : ℂ) := by
      simp only [u, dotProduct, Pi.star_apply, apply_ite star, star_one, star_zero, mul_ite,
        mul_one, mul_zero]; rw [Fintype.sum_prod_type]; simp
    have huΩ : omegaProjMatrix d *ᵥ u = (d : ℂ) • u := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, omegaProjMatrix_apply, u, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [true_and, ite_mul, one_mul, zero_mul, ite_true, mul_one]
        rw [Fintype.sum_prod_type]; simp
      · simp [hij]
    have hval : star u ⬝ᵥ ((1 + (α : ℂ) • omegaProjMatrix d) *ᵥ u) =
        ((d : ℝ) * (1 + α * d) : ℂ) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, huΩ, dotProduct_add,
        dotProduct_smul, dotProduct_smul, hu1, smul_eq_mul, smul_eq_mul]; push_cast; ring
    rw [hval] at hquad
    have h1 := nonneg_of_mul_nonneg_right (by simpa using hquad : 0 ≤ (d : ℝ) * (1 + α * d)) hd_pos
    rw [← neg_div, div_le_iff₀ hd_pos]; linarith
  · rintro ⟨hα_low, _⟩
    set PΩ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ((d : ℂ)⁻¹) • omegaProjMatrix d
    have hPΩ_idem : PΩ * PΩ = PΩ := by
      simp only [PΩ, Matrix.smul_mul, Matrix.mul_smul, omegaProjMatrix_mul_self, smul_smul]
      congr 1; field_simp
    have hPΩ_herm : PΩᴴ = PΩ := by simp [PΩ, (isHermitian_omegaProjMatrix d).eq]
    have hPΩ_psd : PΩ.PosSemidef :=
      (show PΩᴴ * PΩ = PΩ by rw [hPΩ_herm, hPΩ_idem]) ▸ Matrix.posSemidef_conjTranspose_mul_self PΩ
    have hQ_psd : (1 - PΩ).PosSemidef :=
      (show (1 - PΩ)ᴴ * (1 - PΩ) = 1 - PΩ by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPΩ_herm, sub_mul, one_mul,
          mul_sub, mul_one, hPΩ_idem]; abel) ▸ Matrix.posSemidef_conjTranspose_mul_self (1 - PΩ)
    have hdecomp : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • omegaProjMatrix d =
        (1 - PΩ) + (1 + α * d) • PΩ := by
      rw [real_smul_matrix_eq]; ext p q
      simp only [PΩ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; push_cast; field_simp; ring
    have hcoeff : 0 ≤ 1 + α * d := by
      have h2 : -(1 : ℝ) ≤ α * d := (div_le_iff₀ hd_pos).mp (by simpa [neg_div] using hα_low)
      linarith
    rw [hdecomp]; exact (hQ_psd.add (hPΩ_psd.smul hcoeff)).smul (inv_pos.mpr hden).le

/-! ### 5. Vectorization and 4-Subsystem Flip/Projection Operators on `TwoCopyH d` -/

/-- Row-major matrix vectorization $|\mathrm{vec}\, X\rangle = \sum_{i,j} X_{ij} |i\rangle \otimes
|j\rangle$. -/
noncomputable def vecKet {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : LocalH d ⊗[ℂ] LocalH d :=
  ∑ i : Fin d, ∑ j : Fin d, X i j • (basisKet i ⊗ₜ[ℂ] basisKet j)

theorem vecKet_def {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    vecKet X = ∑ i : Fin d, ∑ j : Fin d, X i j • (basisKet i ⊗ₜ[ℂ] basisKet j) := rfl
@[simp, grind =] theorem bipartiteEquiv_vecKet_apply {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (p : Fin d × Fin d) : bipartiteEquiv (Fin d) (Fin d) (vecKet X) p = X p.1 p.2 := by
  rcases p with ⟨i, j⟩; rw [vecKet_def, map_sum, piLp_sum_apply, Finset.sum_eq_single i]
  · rw [map_sum, piLp_sum_apply, Finset.sum_eq_single j]; · simp
    · intro l _ hlj; simp [hlj.symm]
    · simp
  · intro k _ hki; rw [map_sum, piLp_sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hki.symm]
  · simp
@[simp] theorem vecKet_zero {d : ℕ} : vecKet (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
  simp [vecKet_def]
@[simp] theorem vecKet_one (d : ℕ) : vecKet (1 : Matrix (Fin d) (Fin d) ℂ) = omegaKet d := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective; ext ⟨_, _⟩; simp [Matrix.one_apply]
@[simp] theorem vecKet_add {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    vecKet (X + Y) = vecKet X + vecKet Y := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective; ext ⟨_, _⟩; simp
@[simp] theorem vecKet_sub {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    vecKet (X - Y) = vecKet X - vecKet Y := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective; ext ⟨_, _⟩; simp
@[simp] theorem vecKet_smul {d : ℕ} (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    vecKet (c • X) = c • vecKet X := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective; ext ⟨_, _⟩; simp

/-- Bundled $\mathbb{C}$-linear equivalence induced by `vecKet`. -/
noncomputable def vecKetEquiv (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] (LocalH d ⊗[ℂ] LocalH d) where
  toFun := vecKet
  invFun ψ := Matrix.of fun i j ↦ bipartiteEquiv (Fin d) (Fin d) ψ (i, j)
  map_add' := vecKet_add
  map_smul' := vecKet_smul
  left_inv X := by ext; simp
  right_inv ψ := by apply (bipartiteEquiv (Fin d) (Fin d)).injective; ext ⟨_, _⟩; simp

@[simp] theorem vecKetEquiv_apply {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    vecKetEquiv d X = vecKet X := rfl
@[simp] theorem vecKetEquiv_symm_apply {d : ℕ} (ψ : LocalH d ⊗[ℂ] LocalH d) (i j : Fin d) :
    (vecKetEquiv d).symm ψ i j = bipartiteEquiv (Fin d) (Fin d) ψ (i, j) := rfl

/-- Hilbert–Schmidt inner product identity $\langle \mathrm{vec}\, X, \mathrm{vec}\, Y \rangle =
\mathrm{Tr}(X^* Y)$. -/
theorem inner_vecKet_eq_trace {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ⟪vecKet X, vecKet Y⟫_ℂ = (Xᴴ * Y).trace := by
  rw [← (bipartiteEquiv (Fin d) (Fin d)).inner_map_map, PiLp.inner_apply]
  simp only [bipartiteEquiv_vecKet_apply, RCLike.inner_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem norm_vecKet_sq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖vecKet X‖ ^ 2 = ((Xᴴ * X).trace).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vecKet_eq_trace]; rfl
@[simp] theorem flipOp_vecKet {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    flipOp (LocalH d) (vecKet X) = vecKet Xᵀ := by
  simp only [vecKet_def, map_sum, map_smul, flipOp_tmul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
theorem vecKet_mem_symmSubspace_iff {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} :
    vecKet X ∈ symmSubspace (LocalH d) ↔ X.IsSymm := by
  rw [mem_symmSubspace_iff, flipOp_vecKet, ← vecKetEquiv_apply (X := Xᵀ),
    ← vecKetEquiv_apply (X := X), (vecKetEquiv d).injective.eq_iff]; rfl
theorem vecKet_mul_left {d : ℕ} (A X : Matrix (Fin d) (Fin d) ℂ) :
    vecKet (A * X) = TensorProduct.map A.toEuclideanLin LinearMap.id (vecKet X) := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective
  rw [show (LinearMap.id : LocalH d →ₗ[ℂ] LocalH d) =
      (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin by simp, bipartiteEquiv_map_toEuclideanLin]
  ext ⟨i, j⟩; simp only [bipartiteEquiv_vecKet_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single j]; · simp
  · intro l _ hlj; simp [hlj.symm]
  · simp
theorem vecKet_mul_right {d : ℕ} (X B : Matrix (Fin d) (Fin d) ℂ) :
    vecKet (X * B) = TensorProduct.map LinearMap.id Bᵀ.toEuclideanLin (vecKet X) := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective
  rw [show (LinearMap.id : LocalH d →ₗ[ℂ] LocalH d) =
      (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin by simp, bipartiteEquiv_map_toEuclideanLin]
  ext ⟨i, j⟩; simp only [bipartiteEquiv_vecKet_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, eq_comm, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  · intro k _ hki; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hki.symm]
  · simp
theorem vecKet_vecMulVec {d : ℕ} (u v : Fin d → ℂ) :
    vecKet (Matrix.vecMulVec u v) = WithLp.toLp 2 u ⊗ₜ[ℂ] WithLp.toLp 2 v := by
  apply (bipartiteEquiv (Fin d) (Fin d)).injective; ext ⟨_, _⟩; simp [Matrix.vecMulVec_apply]
/-- Vectorization of $|\psi\rangle\langle\varphi|$ equals
$|\psi\rangle \otimes |\overline{\varphi}\rangle$. -/
theorem vecKet_rankOne {d : ℕ} (x y : LocalH d) :
    vecKet (Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ x y)) =
      x ⊗ₜ[ℂ] WithLp.toLp 2 (star y.ofLp) := by
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne, vecKet_vecMulVec]

theorem inner_tensorTensorTensorComm {E F G H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : (E ⊗[ℂ] F) ⊗[ℂ] (G ⊗[ℂ] H)) :
    ⟪TensorProduct.tensorTensorTensorComm ℂ E F G H x,
      TensorProduct.tensorTensorTensorComm ℂ E F G H y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine x.inductionOn (fun x₁₂ x₃₄ ↦ ?_)
    (fun _ _ hu hv ↦ by rw [map_add, inner_add_left, inner_add_left, hu, hv])
  refine x₁₂.inductionOn (fun x₁ x₂ ↦ ?_) (fun _ _ hu hv ↦ by
    rw [TensorProduct.add_tmul, map_add, inner_add_left, inner_add_left, hu, hv])
  refine x₃₄.inductionOn (fun x₃ x₄ ↦ ?_) (fun _ _ hu hv ↦ by
    rw [TensorProduct.tmul_add, map_add, inner_add_left, inner_add_left, hu, hv])
  refine y.inductionOn (fun y₁₂ y₃₄ ↦ ?_)
    (fun _ _ hu hv ↦ by rw [map_add, inner_add_right, inner_add_right, hu, hv])
  refine y₁₂.inductionOn (fun y₁ y₂ ↦ ?_) (fun _ _ hu hv ↦ by
    rw [TensorProduct.add_tmul, map_add, inner_add_right, inner_add_right, hu, hv])
  refine y₃₄.inductionOn (fun y₃ y₄ ↦ ?_) (fun _ _ hu hv ↦ by
    rw [TensorProduct.tmul_add, map_add, inner_add_right, inner_add_right, hu, hv])
  simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.inner_tmul]; ring
/-- Isometric reassociation regrouping $(1,2) \otimes (3,4)$ into $(1,3) \otimes (2,4)$. -/
noncomputable def assoc13_24 (d : ℕ) :
    TwoCopyH d ≃ₗᵢ[ℂ] (LocalH d ⊗[ℂ] LocalH d) ⊗[ℂ] (LocalH d ⊗[ℂ] LocalH d) :=
  (TensorProduct.tensorTensorTensorComm ℂ (LocalH d) (LocalH d) (LocalH d) (LocalH d)
    ).isometryOfInner inner_tensorTensorTensorComm
@[simp, grind =] theorem assoc13_24_tmul {d : ℕ} (x₁ x₂ x₃ x₄ : LocalH d) :
    assoc13_24 d ((x₁ ⊗ₜ[ℂ] x₂) ⊗ₜ[ℂ] (x₃ ⊗ₜ[ℂ] x₄)) = (x₁ ⊗ₜ[ℂ] x₃) ⊗ₜ[ℂ] (x₂ ⊗ₜ[ℂ] x₄) := rfl
@[simp] theorem assoc13_24_symm (d : ℕ) : (assoc13_24 d).symm = assoc13_24 d := by
  apply LinearIsometryEquiv.toLinearEquiv_injective; ext; rfl
@[simp] theorem assoc13_24_apply_self {d : ℕ} (ψ : TwoCopyH d) :
    assoc13_24 d (assoc13_24 d ψ) = ψ := by simpa using (assoc13_24 d).symm_apply_apply ψ
/-- Isometric identification of `TwoCopyH d` in $(1,2) \times (3,4)$ ordering. -/
noncomputable def twoCopyToEuclidean (d : ℕ) :
    TwoCopyH d ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin d × Fin d) × (Fin d × Fin d)) :=
  (TensorProduct.congrIsometry (bipartiteEquiv (Fin d) (Fin d))
    (bipartiteEquiv (Fin d) (Fin d))).trans (bipartiteEquiv (Fin d × Fin d) (Fin d × Fin d))
/-- Isometric identification of `TwoCopyH d` in $(1,3) \times (2,4)$ copy ordering. -/
noncomputable def twoCopyToEuclidean13_24 (d : ℕ) :
    TwoCopyH d ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin d × Fin d) × (Fin d × Fin d)) :=
  (assoc13_24 d).trans (twoCopyToEuclidean d)
theorem twoCopyToEuclidean13_24_tmul {d : ℕ} (u v : LocalH d ⊗[ℂ] LocalH d)
    (p : (Fin d × Fin d) × (Fin d × Fin d)) :
    twoCopyToEuclidean13_24 d (u ⊗ₜ[ℂ] v) p =
      bipartiteEquiv (Fin d) (Fin d) u (p.1.1, p.2.1) *
        bipartiteEquiv (Fin d) (Fin d) v (p.1.2, p.2.2) := by
  refine u.inductionOn (fun x₁ x₂ ↦ ?_) (fun _ _ ha hb ↦ by
    rw [TensorProduct.add_tmul, map_add, PiLp.add_apply, map_add, PiLp.add_apply, add_mul, ha, hb])
  refine v.inductionOn (fun x₃ x₄ ↦ ?_) (fun _ _ ha hb ↦ by
    rw [TensorProduct.tmul_add, map_add, PiLp.add_apply, map_add, PiLp.add_apply, mul_add, ha, hb])
  rcases p with ⟨⟨i₁, i₃⟩, ⟨i₂, i₄⟩⟩; simp [twoCopyToEuclidean13_24, twoCopyToEuclidean]; ring
/-- Coordinate bijection `(a, b) ↦ ((a 0, b 0), (a 1, b 1))`. -/
def twoCopyCoordEquiv (d : ℕ) :
    (Fin 2 → Fin d) × (Fin 2 → Fin d) ≃ (Fin d × Fin d) × (Fin d × Fin d) :=
  (Equiv.prodCongr (finTwoArrowEquiv (Fin d)) (finTwoArrowEquiv (Fin d))).trans
    (Equiv.prodProdProdComm (Fin d) (Fin d) (Fin d) (Fin d))
theorem submatrix_twoCopyCoordEquiv_kronecker {d : ℕ}
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (M ⊗ₖ M).submatrix (twoCopyCoordEquiv d) (twoCopyCoordEquiv d) = tensorPowMatrix 2 M := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [twoCopyCoordEquiv, Fin.prod_univ_two]
/-- Equivalence between `IsRCopyUndistillable 2 ρ` and nonnegativity of
`((partialTranspose ρ) ⊗ₖ (partialTranspose ρ))` over unit vectors of Schmidt rank $\le 2$. -/
theorem isTwoCopyUndistillable_iff_kronecker {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    IsRCopyUndistillable 2 ρ ↔
      ∀ ψ : TwoCopyH d, ‖ψ‖ = 1 → HasSchmidtRankAtMost 2 ψ →
        0 ≤ (⟪twoCopyToEuclidean13_24 d ψ,
          ((partialTranspose ρ) ⊗ₖ (partialTranspose ρ)).toEuclideanLin
            (twoCopyToEuclidean13_24 d ψ)⟫_ℂ).re := by
  rw [isRCopyUndistillable_iff, ← submatrix_twoCopyCoordEquiv_kronecker]
  let locEq : EuclideanSpace ℂ (Fin 2 → Fin d) ≃ₗᵢ[ℂ] LocalH d ⊗[ℂ] LocalH d :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finTwoArrowEquiv (Fin d))).trans
      (bipartiteEquiv (Fin d) (Fin d)).symm
  let Ψ : (EuclideanSpace ℂ (Fin 2 → Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin 2 → Fin d)) ≃ₗᵢ[ℂ]
      TwoCopyH d := TensorProduct.congrIsometry locEq locEq
  have hcomm : ∀ η : EuclideanSpace ℂ (Fin 2 → Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin 2 → Fin d),
      twoCopyToEuclidean13_24 d (Ψ η) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoCopyCoordEquiv d)
          (bipartiteEquiv (Fin 2 → Fin d) (Fin 2 → Fin d) η) := fun η ↦ by
    refine η.inductionOn (fun x y ↦ ?_) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
    ext ⟨⟨i₁, i₃⟩, ⟨i₂, i₄⟩⟩; change twoCopyToEuclidean13_24 d (locEq x ⊗ₜ[ℂ] locEq y) _ = _
    rw [twoCopyToEuclidean13_24_tmul]
    simp [locEq, twoCopyCoordEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.prodProdProdComm]
  have hsub : ∀ (N : Matrix ((Fin d × Fin d) × (Fin d × Fin d))
        ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
      (v : EuclideanSpace ℂ ((Fin 2 → Fin d) × (Fin 2 → Fin d))),
      ⟪v, (N.submatrix (twoCopyCoordEquiv d) (twoCopyCoordEquiv d)).toEuclideanLin v⟫_ℂ =
        ⟪LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoCopyCoordEquiv d) v,
          N.toEuclideanLin
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoCopyCoordEquiv d) v)⟫_ℂ := fun N v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.submatrix_apply]; rw [← (twoCopyCoordEquiv d).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
    · rw [← (twoCopyCoordEquiv d).sum_comp]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [LinearIsometryEquiv.piLpCongrLeft_apply]
    · simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  refine ⟨fun h ψ hnorm hsr ↦ ?_, fun h η hnorm hsr ↦ ?_⟩
  · have h0 := h (Ψ.symm ψ) (by simpa using hnorm)
      ((hasSchmidtRankAtMost_congrIsometry_iff locEq.symm locEq.symm).mpr hsr)
    rwa [hsub, ← hcomm, Ψ.apply_symm_apply] at h0
  · have h0 := h (Ψ η) (by simpa using hnorm)
      ((hasSchmidtRankAtMost_congrIsometry_iff locEq locEq).mpr hsr)
    rwa [hcomm, ← hsub] at h0
theorem isTwoCopyUndistillable_iff_kronecker_forall {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    IsRCopyUndistillable 2 ρ ↔
      ∀ ψ : TwoCopyH d, HasSchmidtRankAtMost 2 ψ →
        0 ≤ (⟪twoCopyToEuclidean13_24 d ψ,
          ((partialTranspose ρ) ⊗ₖ (partialTranspose ρ)).toEuclideanLin
            (twoCopyToEuclidean13_24 d ψ)⟫_ℂ).re := by
  rw [isTwoCopyUndistillable_iff_kronecker]; refine ⟨fun h ψ hsr ↦ ?_, fun h ψ _ hsr ↦ h ψ hsr⟩
  by_cases hψ : ψ = 0
  · subst hψ; simp
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
    let ψ' : TwoCopyH d := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    have h0 := h ψ' (by simp [ψ', norm_smul, inv_mul_cancel₀ hpos.ne']) (hsr.smul _)
    have hscale : (⟪twoCopyToEuclidean13_24 d ψ',
        ((partialTranspose ρ) ⊗ₖ (partialTranspose ρ)).toEuclideanLin
          (twoCopyToEuclidean13_24 d ψ')⟫_ℂ).re =
        (‖ψ‖⁻¹ * ‖ψ‖⁻¹) * (⟪twoCopyToEuclidean13_24 d ψ,
          ((partialTranspose ρ) ⊗ₖ (partialTranspose ρ)).toEuclideanLin
            (twoCopyToEuclidean13_24 d ψ)⟫_ℂ).re := by
      simp only [ψ', map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [hscale] at h0
    exact nonneg_of_mul_nonneg_right h0 (mul_pos (inv_pos.mpr hpos) (inv_pos.mpr hpos))
/-- Flip operator $F^{(13)}$ on `TwoCopyH d` exchanging subsystems $1$ and $3$. -/
noncomputable def flip13Op (d : ℕ) : TwoCopyH d →ₗ[ℂ] TwoCopyH d :=
  (assoc13_24 d).symm.toLinearEquiv.toLinearMap ∘ₗ
    TensorProduct.map (flipOp (LocalH d)) LinearMap.id ∘ₗ
    (assoc13_24 d).toLinearEquiv.toLinearMap
/-- Flip operator $F^{(24)}$ on `TwoCopyH d` exchanging subsystems $2$ and $4$. -/
noncomputable def flip24Op (d : ℕ) : TwoCopyH d →ₗ[ℂ] TwoCopyH d :=
  (assoc13_24 d).symm.toLinearEquiv.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (flipOp (LocalH d)) ∘ₗ
    (assoc13_24 d).toLinearEquiv.toLinearMap
/-- Tensor antisymmetric projection $Q = \Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}$
on `TwoCopyH d`. -/
noncomputable def projA13_A24 (d : ℕ) : TwoCopyH d →ₗ[ℂ] TwoCopyH d :=
  (assoc13_24 d).symm.toLinearEquiv.toLinearMap ∘ₗ
    TensorProduct.map (antisymmProjOp (LocalH d)) (antisymmProjOp (LocalH d)) ∘ₗ
    (assoc13_24 d).toLinearEquiv.toLinearMap

@[simp, grind =] theorem flip13Op_tmul {d : ℕ} (x₁ x₂ x₃ x₄ : LocalH d) :
    flip13Op d ((x₁ ⊗ₜ[ℂ] x₂) ⊗ₜ[ℂ] (x₃ ⊗ₜ[ℂ] x₄)) = (x₃ ⊗ₜ[ℂ] x₂) ⊗ₜ[ℂ] (x₁ ⊗ₜ[ℂ] x₄) := by
  simp [flip13Op]
@[simp, grind =] theorem flip24Op_tmul {d : ℕ} (x₁ x₂ x₃ x₄ : LocalH d) :
    flip24Op d ((x₁ ⊗ₜ[ℂ] x₂) ⊗ₜ[ℂ] (x₃ ⊗ₜ[ℂ] x₄)) = (x₁ ⊗ₜ[ℂ] x₄) ⊗ₜ[ℂ] (x₃ ⊗ₜ[ℂ] x₂) := by
  simp [flip24Op]
@[simp] theorem flip13Op_comp_flip13Op (d : ℕ) : flip13Op d ∘ₗ flip13Op d = LinearMap.id :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp
@[simp] theorem flip13Op_apply_self {d : ℕ} (ψ : TwoCopyH d) : flip13Op d (flip13Op d ψ) = ψ :=
  congr_fun (congr_arg DFunLike.coe (flip13Op_comp_flip13Op d)) ψ
@[simp] theorem flip24Op_comp_flip24Op (d : ℕ) : flip24Op d ∘ₗ flip24Op d = LinearMap.id :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp
@[simp] theorem flip24Op_apply_self {d : ℕ} (ψ : TwoCopyH d) : flip24Op d (flip24Op d ψ) = ψ :=
  congr_fun (congr_arg DFunLike.coe (flip24Op_comp_flip24Op d)) ψ
theorem commute_flip13Op_flip24Op (d : ℕ) : Commute (flip13Op d) (flip24Op d) :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp [Module.End.mul_eq_comp]
theorem flipOp_twoCopyH_eq_flip13Op_comp_flip24Op (d : ℕ) :
    flipOp (LocalH d ⊗[ℂ] LocalH d) = flip13Op d ∘ₗ flip24Op d :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp
theorem flip13Op_eq_flip24Op_of_mem_symmSubspace {d : ℕ} {ψ : TwoCopyH d}
    (hψ : ψ ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d)) : flip13Op d ψ = flip24Op d ψ := by
  have h1 : flip13Op d (flip24Op d ψ) = ψ := by
    simpa [flipOp_twoCopyH_eq_flip13Op_comp_flip24Op] using mem_symmSubspace_iff.mp hψ
  have h2 := congr_arg (flip13Op d) h1; rwa [flip13Op_apply_self, eq_comm] at h2
theorem isSymmetric_tensorProduct_map {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : E →ₗ[ℂ] E} {T : F →ₗ[ℂ] F} (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
    (TensorProduct.map S T).IsSymmetric := fun x y ↦ by
  refine x.inductionOn (fun x₁ x₂ ↦ ?_)
    (fun _ _ hu hv ↦ by rw [map_add, inner_add_left, inner_add_left, hu, hv])
  refine y.inductionOn (fun y₁ y₂ ↦ ?_)
    (fun _ _ hu hv ↦ by rw [map_add, inner_add_right, inner_add_right, hu, hv])
  simp [hS x₁ y₁, hT x₂ y₂]
theorem isSymmetric_flip13Op (d : ℕ) : (flip13Op d).IsSymmetric :=
  (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff _ (assoc13_24 d).symm).mpr
    (isSymmetric_tensorProduct_map (isSymmetric_flipOp (LocalH d)) LinearMap.IsSymmetric.id)
theorem isSymmetric_flip24Op (d : ℕ) : (flip24Op d).IsSymmetric :=
  (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff _ (assoc13_24 d).symm).mpr
    (isSymmetric_tensorProduct_map LinearMap.IsSymmetric.id (isSymmetric_flipOp (LocalH d)))

/-- Expansion $Q = \frac{1}{4}(I - F^{(13)} - F^{(24)} + F^{(13)} F^{(24)})$. -/
theorem projA13_A24_eq_quarter (d : ℕ) :
    projA13_A24 d =
      ((1 : ℂ) / 4) • (LinearMap.id - flip13Op d - flip24Op d + flip13Op d ∘ₗ flip24Op d) := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ x₃ x₄ ↦ ?_
  rw [projA13_A24, LinearMap.comp_apply, LinearMap.comp_apply]
  change assoc13_24 d (antisymmProjOp (LocalH d) (x₁ ⊗ₜ[ℂ] x₃) ⊗ₜ[ℂ]
    antisymmProjOp (LocalH d) (x₂ ⊗ₜ[ℂ] x₄)) = _
  rw [antisymmProjOp_apply, antisymmProjOp_apply, flipOp_tmul, flipOp_tmul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
    show ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = (1 : ℂ) / 4 by norm_num, map_smul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub]
  simp only [map_sub, assoc13_24_tmul, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, flip13Op_tmul, flip24Op_tmul]
  congr 1; abel

@[simp] theorem projA13_A24_comp_projA13_A24 (d : ℕ) :
    projA13_A24 d ∘ₗ projA13_A24 d = projA13_A24 d := by
  refine TensorProduct.ext_fourfold' fun _ _ _ _ ↦ ?_
  have hidem : ∀ z : LocalH d ⊗[ℂ] LocalH d,
      antisymmProjOp (LocalH d) (antisymmProjOp (LocalH d) z) = antisymmProjOp (LocalH d) z :=
    fun z ↦ congr_fun (congr_arg DFunLike.coe antisymmProjOp_comp_antisymmProjOp) z
  simp [projA13_A24, hidem]
@[simp] theorem projA13_A24_apply_self {d : ℕ} (ψ : TwoCopyH d) :
    projA13_A24 d (projA13_A24 d ψ) = projA13_A24 d ψ :=
  congr_fun (congr_arg DFunLike.coe (projA13_A24_comp_projA13_A24 d)) ψ
@[simp] theorem flip13Op_comp_projA13_A24 (d : ℕ) : flip13Op d ∘ₗ projA13_A24 d = -projA13_A24 d :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by
    have hflip : ∀ z : LocalH d ⊗[ℂ] LocalH d,
        flipOp (LocalH d) (antisymmProjOp (LocalH d) z) = -antisymmProjOp (LocalH d) z :=
      fun z ↦ congr_fun (congr_arg DFunLike.coe flipOp_comp_antisymmProjOp) z
    simp [flip13Op, projA13_A24, hflip, TensorProduct.neg_tmul]
@[simp] theorem flip24Op_comp_projA13_A24 (d : ℕ) : flip24Op d ∘ₗ projA13_A24 d = -projA13_A24 d :=
  TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by
    have hflip : ∀ z : LocalH d ⊗[ℂ] LocalH d,
        flipOp (LocalH d) (antisymmProjOp (LocalH d) z) = -antisymmProjOp (LocalH d) z :=
      fun z ↦ congr_fun (congr_arg DFunLike.coe flipOp_comp_antisymmProjOp) z
    simp [flip24Op, projA13_A24, hflip, TensorProduct.tmul_neg]
theorem projA13_A24_mem_symmSubspace {d : ℕ} (ψ : TwoCopyH d) :
    projA13_A24 d ψ ∈ symmSubspace (LocalH d ⊗[ℂ] LocalH d) := by
  rw [mem_symmSubspace_iff, flipOp_twoCopyH_eq_flip13Op_comp_flip24Op, LinearMap.comp_apply]
  have h24 := congr_fun (congr_arg DFunLike.coe (flip24Op_comp_projA13_A24 d)) ψ
  have h13 := congr_fun (congr_arg DFunLike.coe (flip13Op_comp_projA13_A24 d)) ψ
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h24 h13
  rw [h24, map_neg, h13, neg_neg]
theorem isSymmetric_projA13_A24 (d : ℕ) : (projA13_A24 d).IsSymmetric :=
  (LinearMap.isSymmetric_linearIsometryEquiv_conj_iff _ (assoc13_24 d).symm).mpr
    (isSymmetric_tensorProduct_map (isSymmetric_antisymmProjOp (LocalH d))
      (isSymmetric_antisymmProjOp (LocalH d)))

/-- Since $Q = \Pi_{\mathcal{A}}^{(13)} \otimes \Pi_{\mathcal{A}}^{(24)}$ is an orthogonal
projection, $\|Q \psi\|^2 = \mathrm{Re}\langle \psi, Q \psi \rangle$. -/
theorem norm_projA13_A24_sq_eq_re_inner (d : ℕ) (ψ : TwoCopyH d) :
    ‖projA13_A24 d ψ‖ ^ 2 = (⟪ψ, projA13_A24 d ψ⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (projA13_A24 d ψ),
    isSymmetric_projA13_A24 d ψ (projA13_A24 d ψ), projA13_A24_apply_self]; rfl

end Papers.arxiv_2607_21367

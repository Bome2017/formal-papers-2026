module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bagherian, "Axiomatic Foundation of
   Quantum-Inspired Distance Metrics", arXiv:2603.00406 (v1), https://arxiv.org/abs/2603.00406.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.SchattenNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Foundations of Quantum-Inspired Distance Metric Functions

Formalization of Maryam Bagherian's "Axiomatic Foundation of Quantum-Inspired Distance Metrics"
(`arXiv:2603.00406v1`, Subsections 2.1 and 2.2) on finite-dimensional complex Hilbert spaces:

1. **Pure states, projective Hilbert space, and density matrices**: rays in
   `TauCeti.ComplexProjectiveSpace n`, `projectivizationBridge`, rank-one density matrices
   `pureStateMat` and `pureDensityMatrix`, and mixed density matrices (`Matrix.IsDensityMatrix`).
2. **Bipartite systems, partial trace, separability, and entanglement**: `ketProd`, `bipartiteRay`,
   `reducedDensityLeft`, `reducedDensityRight`, `IsSeparableVec`, `IsEntangledVec`,
   `IsSeparableRay`, `IsEntangledRay`, and Bell states `bellPlus`, `bellMinus`.
3. **POVMs, Born rule, operational indistinguishability, and quantum channels**: `POVM`,
   `MeasurementOps`, `bornProb`, `bornProbPure`, `OperationallyIndistinguishable`, `KrausChannel`,
   `IsPositiveTracePreserving`, `IsCPTP`, and trace-norm contractivity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.00406v1`), Subsections
2.1 and 2.2 (with Subsection 2.3 and Subsection 3.1 in `Papers.arxiv-2603.00406.Distances`).
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexOrder InnerProductSpace Kronecker LinearAlgebra.Projectivization MatrixOrder

namespace Papers.arxiv_2603_00406

/-! ### 1. Pure States, Projective Hilbert Space, and Density Matrices -/

section PureStatesAndDensityMatrices

/-- Pure-state rank-one matrix `|ψ⟩⟨ψ|` associated with `ψ : EuclideanSpace ℂ ι`. -/
def pureStateMat {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)
theorem pureStateMat_def {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    pureStateMat ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by unfold pureStateMat; rfl
@[simp, grind =]
theorem pureStateMat_apply {ι : Type*} (ψ : EuclideanSpace ℂ ι) (i j : ι) :
    pureStateMat ψ i j = ψ i * star (ψ j) := by unfold pureStateMat; rfl
@[simp, grind =]
theorem pureStateMat_smul {ι : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureStateMat (c • ψ) = (‖c‖ ^ 2 : ℂ) • pureStateMat ψ := by
  ext i j
  have hcc : c * star c = (‖c‖ ^ 2 : ℂ) := by
    rw [RCLike.star_def, RCLike.mul_conj, ← Complex.ofReal_pow]; simp
  simp only [pureStateMat_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, star_mul]
  calc c * ψ.ofLp i * (star (ψ.ofLp j) * star c)
      = (c * star c) * (ψ.ofLp i * star (ψ.ofLp j)) := by ring
    _ = (‖c‖ ^ 2 : ℂ) * (ψ.ofLp i * star (ψ.ofLp j)) := by rw [hcc]
theorem pureStateMat_unit_smul {ι : Type*} {c : ℂ} (hc : ‖c‖ = 1) (ψ : EuclideanSpace ℂ ι) :
    pureStateMat (c • ψ) = pureStateMat ψ := by simp [hc]
theorem isHermitian_pureStateMat {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    (pureStateMat ψ).IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply, mul_comm]
theorem posSemidef_pureStateMat {ι : Type*} [Finite ι] (ψ : EuclideanSpace ℂ ι) :
    (pureStateMat ψ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ.ofLp
theorem trace_pureStateMat {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureStateMat ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  have h : (pureStateMat ψ).trace = ∑ i : ι, ((‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, pureStateMat_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.mul_conj]; norm_cast
  rw [h, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]; simp
theorem isDensityMatrix_pureStateMat {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) : (pureStateMat ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_pureStateMat ψ, by rw [trace_pureStateMat, hψ]; norm_num⟩
theorem pureStateMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ x : EuclideanSpace ℂ ι) :
    (pureStateMat ψ).toEuclideanLin x = ⟪ψ, x⟫_ℂ • ψ := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    pureStateMat_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    Finset.sum_mul, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem pureStateMat_mul_pureStateMat {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureStateMat ψ * pureStateMat φ = ⟪ψ, φ⟫_ℂ • Matrix.vecMulVec ψ.ofLp (star φ.ofLp) := by
  ext i j
  simp only [Matrix.mul_apply, pureStateMat_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul,
    Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem pureStateMat_sq_of_norm_eq_one {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : pureStateMat ψ * pureStateMat ψ = pureStateMat ψ := by
  rw [pureStateMat_mul_pureStateMat, inner_self_eq_norm_sq_to_K, hψ]; simp [pureStateMat_def]
theorem cfc_sqrt_pureStateMat_fin {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    CFC.sqrt (pureStateMat ψ) = pureStateMat ψ :=
  (CFC.sqrt_eq_iff (pureStateMat ψ) (pureStateMat ψ) (posSemidef_pureStateMat ψ).nonneg
    (posSemidef_pureStateMat ψ).nonneg).mpr (pureStateMat_sq_of_norm_eq_one hψ)
theorem pureStateMat_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureStateMat (Matrix.UnitaryGroup.toLinearIsometryEquiv U ψ) =
      (U : Matrix ι ι ℂ) * pureStateMat ψ * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  simp only [pureStateMat_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The density matrix `|ψ⟩⟨ψ|` well-defined on projective rays `p : ComplexProjectiveSpace n`. -/
def pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  TauCeti.ComplexProjectiveSpace.lift n (fun v ↦ pureStateMat (v : EuclideanSpace ℂ (Fin (n + 1))))
    (fun c v ↦ by
      rw [TauCeti.Sphere.coe_sphere_smul]
      exact pureStateMat_unit_smul (mem_sphere_zero_iff_norm.mp c.2) _) p
theorem pureDensityMatrix_def {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    pureDensityMatrix p = TauCeti.ComplexProjectiveSpace.lift n
      (fun v ↦ pureStateMat (v : EuclideanSpace ℂ (Fin (n + 1))))
      (fun c v ↦ by
        rw [TauCeti.Sphere.coe_sphere_smul]
        exact pureStateMat_unit_smul (mem_sphere_zero_iff_norm.mp c.2) _) p := by
  unfold pureDensityMatrix; rfl
@[simp, grind =]
theorem pureDensityMatrix_mk {n : ℕ} (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    pureDensityMatrix (TauCeti.ComplexProjectiveSpace.mk n v) =
      pureStateMat (v : EuclideanSpace ℂ (Fin (n + 1))) := by
  unfold pureDensityMatrix; exact TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v
theorem isHermitian_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).IsHermitian := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v => rw [pureDensityMatrix_mk]; exact isHermitian_pureStateMat _
theorem posSemidef_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).PosSemidef := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v => rw [pureDensityMatrix_mk]; exact posSemidef_pureStateMat _
theorem trace_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).trace = 1 := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v => rw [pureDensityMatrix_mk, trace_pureStateMat, norm_eq_of_mem_sphere v]; norm_num
theorem isDensityMatrix_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_pureDensityMatrix p, trace_pureDensityMatrix p⟩
@[simp]
theorem pureDensityMatrix_sq {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    pureDensityMatrix p * pureDensityMatrix p = pureDensityMatrix p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v => rw [pureDensityMatrix_mk]; exact pureStateMat_sq_of_norm_eq_one (norm_eq_of_mem_sphere v)
@[simp]
theorem cfc_sqrt_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    CFC.sqrt (pureDensityMatrix p) = pureDensityMatrix p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v => rw [pureDensityMatrix_mk]; exact cfc_sqrt_pureStateMat_fin (norm_eq_of_mem_sphere v)
@[simp, grind =]
theorem pureDensityMatrix_smul {n : ℕ} (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (p : TauCeti.ComplexProjectiveSpace n) :
    pureDensityMatrix (U • p) = (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
      pureDensityMatrix p * (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [TauCeti.ComplexProjectiveSpace.smul_mk, pureDensityMatrix_mk, pureDensityMatrix_mk,
      LinearIsometryEquiv.coe_smul_unitSphere]
    exact pureStateMat_unitary_conj U _
theorem toEuclideanLin_pureDensityMatrix {n : ℕ} (p : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p).toEuclideanLin =
      (TauCeti.ComplexProjectiveSpace.lineProjection p :
        EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    ext x i
    rw [pureDensityMatrix_mk, pureStateMat_mulVec,
      TauCeti.ComplexProjectiveSpace.lineProjection_mk_eq_rankOne]
    simp
theorem trace_pureDensityMatrix_mul {n : ℕ} (p q : TauCeti.ComplexProjectiveSpace n) :
    (pureDensityMatrix p * pureDensityMatrix q).trace =
      (TauCeti.ComplexProjectiveSpace.innerNorm p q : ℂ) ^ 2 := by
  have hmul : (pureDensityMatrix p * pureDensityMatrix q).toEuclideanLin =
      (pureDensityMatrix p).toEuclideanLin ∘ₗ (pureDensityMatrix q).toEuclideanLin :=
    Matrix.toLpLin_mul_same (p := 2) _ _
  rw [← TauCeti.ComplexProjectiveSpace.trace_lineProjection_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.toLinearMap_comp, ← toEuclideanLin_pureDensityMatrix,
    ← toEuclideanLin_pureDensityMatrix, ← hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.trace_toLin_eq (pureDensityMatrix p * pureDensityMatrix q)
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis).symm
@[simp, grind =]
theorem pureDensityMatrix_eq_iff {n : ℕ} {p q : TauCeti.ComplexProjectiveSpace n} :
    pureDensityMatrix p = pureDensityMatrix q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  apply TauCeti.ComplexProjectiveSpace.lineProjection_injective
  ext x i
  have h1 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦
    (M.toEuclideanLin x).ofLp i) h
  simpa only [toEuclideanLin_pureDensityMatrix, ContinuousLinearMap.coe_coe] using h1

/-- Product of two positive-semidefinite matrices has real nonnegative trace. -/
theorem posSemidef_re_trace_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hcyc : (A * B).trace = (CFC.sqrt A * B * (CFC.sqrt A)ᴴ).trace := by
    rw [hS.eq, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.trace_mul_comm]
  rw [hcyc, ← (hB.mul_mul_conjTranspose_same (CFC.sqrt A)).traceNorm_eq_re_trace]
  exact Matrix.traceNorm_nonneg _

/-- Complex projective ray bridge to Mathlib's `Projectivization ℂ (EuclideanSpace ℂ (Fin (n+1)))`.
-/
def projectivizationBridge (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n ≃ₜ ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
  TauCeti.ComplexProjectiveSpace.projectivizationEuclideanHomeomorph n
theorem projectivizationBridge_def (n : ℕ) :
    projectivizationBridge n =
      TauCeti.ComplexProjectiveSpace.projectivizationEuclideanHomeomorph n := by
  unfold projectivizationBridge; rfl

end PureStatesAndDensityMatrices

/-! ### 2. Bipartite Systems, Partial Traces, Separability, and Bell States -/

section BipartiteSystems

/-- Tensor product `|ψ⟩ ⊗ |φ⟩` of two vectors in `EuclideanSpace ℂ ι` and `EuclideanSpace ℂ κ`. -/
def ketProd {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) := WithLp.toLp 2 fun p : ι × κ ↦ ψ p.1 * φ p.2
theorem ketProd_def {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    ketProd ψ φ = WithLp.toLp 2 fun p : ι × κ ↦ ψ p.1 * φ p.2 := by unfold ketProd; rfl
@[simp, grind =]
theorem ketProd_apply {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ)
    (i : ι) (j : κ) : ketProd ψ φ (i, j) = ψ i * φ j := by unfold ketProd; rfl
@[simp]
theorem ketProd_smul_left {ι κ : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ ι)
    (φ : EuclideanSpace ℂ κ) : ketProd (c • ψ) φ = c • ketProd ψ φ := by
  ext ⟨i, j⟩; simp [mul_assoc]
@[simp]
theorem ketProd_smul_right {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (c : ℂ)
    (φ : EuclideanSpace ℂ κ) : ketProd ψ (c • φ) = c • ketProd ψ φ := by
  ext ⟨i, j⟩; simp [mul_left_comm]
theorem inner_ketProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ₁ ψ₂ : EuclideanSpace ℂ ι) (φ₁ φ₂ : EuclideanSpace ℂ κ) :
    ⟪ketProd ψ₁ φ₁, ketProd ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ketProd, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, Pi.star_apply, star_mul]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem norm_ketProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) : ‖ketProd ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hre := congrArg RCLike.re (inner_ketProd ψ ψ φ φ)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
  simp only [RCLike.re_to_complex] at hre; norm_cast at hre; rw [← mul_pow] at hre; exact hre
theorem pureStateMat_ketProd {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    pureStateMat (ketProd ψ φ) = pureStateMat ψ ⊗ₖ pureStateMat φ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [pureStateMat_apply, ketProd_apply, Matrix.kroneckerMap_apply, star_mul]; ring
theorem isDensityMatrix_partialTraceRight {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.partialTraceRight, by simp [Matrix.trace_partialTraceRight, hρ.trace]⟩
theorem isDensityMatrix_partialTraceLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.partialTraceLeft, by simp [Matrix.trace_partialTraceLeft, hρ.trace]⟩

/-- Canonical index equivalence `Fin (m + 1) × Fin (n + 1) ≃ Fin ((m + 1) * (n + 1) - 1 + 1)`.
-/
def bipartiteIndexEquiv (m n : ℕ) :
    Fin (m + 1) × Fin (n + 1) ≃ Fin ((m + 1) * (n + 1) - 1 + 1) :=
  finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n))).symm)
theorem bipartiteIndexEquiv_def (m n : ℕ) :
    bipartiteIndexEquiv m n = finProdFinEquiv.trans
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n))).symm) := by
  unfold bipartiteIndexEquiv; rfl
/-- Isometric equivalence `EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) ≃ₗᵢ[ℂ] ...`. -/
def bipartiteVecEquiv (m n : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin ((m + 1) * (n + 1) - 1 + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bipartiteIndexEquiv m n)
theorem bipartiteVecEquiv_def (m n : ℕ) :
    bipartiteVecEquiv m n =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bipartiteIndexEquiv m n) := by
  unfold bipartiteVecEquiv; rfl
/-- Projective ray in `ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)` of a unit bipartite vector.
-/
def bipartiteRay {m n : ℕ} (ψ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1) :
    TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1) :=
  TauCeti.ComplexProjectiveSpace.mk ((m + 1) * (n + 1) - 1)
    ⟨bipartiteVecEquiv m n ψ.1, by simp [norm_eq_of_mem_sphere ψ]⟩
theorem bipartiteRay_def {m n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1) :
    bipartiteRay ψ = TauCeti.ComplexProjectiveSpace.mk ((m + 1) * (n + 1) - 1)
      ⟨bipartiteVecEquiv m n ψ.1, by simp [norm_eq_of_mem_sphere ψ]⟩ := by
  unfold bipartiteRay; rfl
theorem bipartiteRay_surjective (m n : ℕ) :
    Function.Surjective (bipartiteRay (m := m) (n := n)) := by
  intro p
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
  | h v =>
    refine ⟨⟨(bipartiteVecEquiv m n).symm v.1, by simp [norm_eq_of_mem_sphere v]⟩, ?_⟩
    rw [bipartiteRay_def]
    congr 1
    ext1
    simp
/-- Bipartite pure-state density matrix on `Fin (m + 1) × Fin (n + 1)` associated with a ray `p`.
-/
def bipartiteDensity (m n : ℕ) (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    Matrix (Fin (m + 1) × Fin (n + 1)) (Fin (m + 1) × Fin (n + 1)) ℂ :=
  (pureDensityMatrix p).submatrix (bipartiteIndexEquiv m n) (bipartiteIndexEquiv m n)
theorem bipartiteDensity_def (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    bipartiteDensity m n p =
      (pureDensityMatrix p).submatrix (bipartiteIndexEquiv m n) (bipartiteIndexEquiv m n) := by
  unfold bipartiteDensity; rfl
@[simp, grind =]
theorem bipartiteDensity_bipartiteRay {m n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) 1) :
    bipartiteDensity m n (bipartiteRay ψ) =
      pureStateMat (ψ : EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))) := by
  unfold bipartiteDensity bipartiteRay; rw [pureDensityMatrix_mk]
  ext p q; simp [bipartiteVecEquiv, pureStateMat_apply]
theorem isDensityMatrix_bipartiteDensity (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    (bipartiteDensity m n p).IsDensityMatrix := by
  unfold bipartiteDensity; rw [Matrix.isDensityMatrix_submatrix_equiv]
  exact isDensityMatrix_pureDensityMatrix p

/-- Reduced density matrix `ρ_A = Tr_B(|ψ⟩⟨ψ|)` on subsystem `A`. -/
def reducedDensityLeft (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (bipartiteDensity m n p).partialTraceRight
theorem reducedDensityLeft_def (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    reducedDensityLeft m n p = (bipartiteDensity m n p).partialTraceRight := by
  unfold reducedDensityLeft; rfl
/-- Reduced density matrix `ρ_B = Tr_A(|ψ⟩⟨ψ|)` on subsystem `B`. -/
def reducedDensityRight (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (bipartiteDensity m n p).partialTraceLeft
theorem reducedDensityRight_def (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    reducedDensityRight m n p = (bipartiteDensity m n p).partialTraceLeft := by
  unfold reducedDensityRight; rfl
theorem isDensityMatrix_reducedDensityLeft (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    (reducedDensityLeft m n p).IsDensityMatrix :=
  isDensityMatrix_partialTraceRight (isDensityMatrix_bipartiteDensity m n p)
theorem isDensityMatrix_reducedDensityRight (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    (reducedDensityRight m n p).IsDensityMatrix :=
  isDensityMatrix_partialTraceLeft (isDensityMatrix_bipartiteDensity m n p)

/-- Local unitary action `U_A ⊗ U_B` turns `Tr_B` into conjugation by `U_A`. -/
theorem partialTraceRight_kronecker_conj_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (UA : Matrix.unitaryGroup ι ℂ) (UB : Matrix.unitaryGroup κ ℂ)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (((UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ)) * ρ *
        ((UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ))ᴴ).partialTraceRight =
      (UA : Matrix ι ι ℂ) * ρ.partialTraceRight * (UA : Matrix ι ι ℂ)ᴴ := by
  have hUB : (UB : Matrix κ κ ℂ)ᴴ * (UB : Matrix κ κ ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem UB.2
  have hsplit : ((UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ)) * ρ *
      ((UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ))ᴴ =
      ((UA : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (((1 : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ)) * ρ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ)ᴴ)) *
        ((UA : Matrix ι ι ℂ)ᴴ ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [Matrix.conjTranspose_kronecker]
    calc ((UA : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ)) * ρ *
          ((UA : Matrix ι ι ℂ)ᴴ ⊗ₖ (UB : Matrix κ κ ℂ)ᴴ)
        = (((UA : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *
            ((1 : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ))) * ρ *
          (((1 : Matrix ι ι ℂ) ⊗ₖ (UB : Matrix κ κ ℂ)ᴴ) *
            ((UA : Matrix ι ι ℂ)ᴴ ⊗ₖ (1 : Matrix κ κ ℂ))) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hsplit, Matrix.partialTraceRight_mul_kronecker_one,
    Matrix.partialTraceRight_kronecker_one_mul]
  congr 2; ext i j
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hM (k b : κ) : ∑ x : ι, ∑ y : κ, (if i = x then 1 else 0) * UB k y * ρ (x, y) (j, b) =
      ∑ y : κ, UB k y * ρ (i, y) (j, b) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  calc ∑ k : κ, ∑ a : ι, ∑ b : κ,
        (∑ x : ι, ∑ y : κ, (if i = x then 1 else 0) * UB k y * ρ (x, y) (a, b)) *
          ((if a = j then 1 else 0) * (UB : Matrix κ κ ℂ)ᴴ b k)
      = ∑ k : κ, ∑ b : κ, (∑ y : κ, UB k y * ρ (i, y) (j, b)) * (UB : Matrix κ κ ℂ)ᴴ b k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_eq_single j]
        · exact Finset.sum_congr rfl fun b _ ↦ by simp only [↓reduceIte, one_mul]; rw [hM k b]
        · intro a _ ha; simp [ha]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = ∑ y : κ, ∑ b : κ, (∑ k : κ, (UB : Matrix κ κ ℂ)ᴴ b k * UB k y) * ρ (i, y) (j, b) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        calc ∑ b : κ, ∑ k : κ, ∑ y : κ, UB k y * ρ (i, y) (j, b) * (UB : Matrix κ κ ℂ)ᴴ b k
            = ∑ b : κ, ∑ y : κ, ∑ k : κ,
                (UB : Matrix κ κ ℂ)ᴴ b k * UB k y * ρ (i, y) (j, b) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by rw [Finset.sum_comm]
    _ = ∑ y : κ, ρ (i, y) (j, y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_eq_single y]
        · have hy := congrFun (congrFun hUB y) y
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hy; rw [hy, one_mul]
        · intro b _ hb; have hby := congrFun (congrFun hUB b) y
          simp only [Matrix.mul_apply, Matrix.one_apply, hb, ↓reduceIte] at hby; rw [hby, zero_mul]
        · intro hy; exact absurd (Finset.mem_univ y) hy

/-- A vector in `EuclideanSpace ℂ (ι × κ)` is separable if it factors as `|ψ_A⟩ ⊗ |ψ_B⟩`. -/
def IsSeparableVec {ι κ : Type*} (ψ : EuclideanSpace ℂ (ι × κ)) : Prop :=
  ∃ (ψA : EuclideanSpace ℂ ι) (ψB : EuclideanSpace ℂ κ), ψ = ketProd ψA ψB
theorem isSeparableVec_def {ι κ : Type*} (ψ : EuclideanSpace ℂ (ι × κ)) :
    IsSeparableVec ψ ↔ ∃ (ψA : EuclideanSpace ℂ ι) (ψB : EuclideanSpace ℂ κ), ψ = ketProd ψA ψB :=
  Iff.rfl
/-- A vector in `EuclideanSpace ℂ (ι × κ)` is entangled if it is not separable. -/
def IsEntangledVec {ι κ : Type*} (ψ : EuclideanSpace ℂ (ι × κ)) : Prop := ¬ IsSeparableVec ψ
theorem isEntangledVec_def {ι κ : Type*} (ψ : EuclideanSpace ℂ (ι × κ)) :
    IsEntangledVec ψ ↔ ¬ IsSeparableVec ψ := Iff.rfl
/-- A bipartite projective ray is separable if it is represented by a product of unit vectors. -/
def IsSeparableRay (m n : ℕ) (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    Prop :=
  ∃ (ψA : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
    (ψB : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
    p = bipartiteRay ⟨ketProd ψA.1 ψB.1, by
      simp [norm_ketProd, norm_eq_of_mem_sphere ψA, norm_eq_of_mem_sphere ψB]⟩
theorem isSeparableRay_def (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    IsSeparableRay m n p ↔
      ∃ (ψA : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)
        (ψB : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
        p = bipartiteRay ⟨ketProd ψA.1 ψB.1, by
          simp [norm_ketProd, norm_eq_of_mem_sphere ψA, norm_eq_of_mem_sphere ψB]⟩ := Iff.rfl
/-- A bipartite projective ray is entangled if it is not separable. -/
def IsEntangledRay (m n : ℕ) (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    Prop := ¬ IsSeparableRay m n p
theorem isEntangledRay_def (m n : ℕ)
    (p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)) :
    IsEntangledRay m n p ↔ ¬ IsSeparableRay m n p := Iff.rfl
theorem IsSeparableRay.reducedDensityLeft_sq {m n : ℕ}
    {p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)} (hp : IsSeparableRay m n p) :
    reducedDensityLeft m n p * reducedDensityLeft m n p = reducedDensityLeft m n p := by
  obtain ⟨ψA, ψB, rfl⟩ := hp
  rw [reducedDensityLeft_def, bipartiteDensity_bipartiteRay, pureStateMat_ketProd,
    Matrix.partialTraceRight_kronecker, trace_pureStateMat, norm_eq_of_mem_sphere ψB]
  simpa using pureStateMat_sq_of_norm_eq_one (norm_eq_of_mem_sphere ψA)
theorem isEntangledRay_of_reducedDensityLeft_sq_ne {m n : ℕ}
    {p : TauCeti.ComplexProjectiveSpace ((m + 1) * (n + 1) - 1)}
    (h : reducedDensityLeft m n p * reducedDensityLeft m n p ≠ reducedDensityLeft m n p) :
    IsEntangledRay m n p := fun hp ↦ h hp.reducedDensityLeft_sq

/-- Phase-parameterized Bell state `(|00⟩ + s |11⟩) / √2` in `EuclideanSpace ℂ (Fin 2 × Fin 2)`.
-/
def bellState (s : ℂ) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (ketProd (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) +
      s • ketProd (EuclideanSpace.single (1 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1))
theorem bellState_def (s : ℂ) : bellState s =
    ((Real.sqrt 2 : ℂ)⁻¹) •
      (ketProd (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) +
        s • ketProd (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1)) := by
  unfold bellState; rfl
/-- Two-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
def bellPlus : EuclideanSpace ℂ (Fin 2 × Fin 2) := bellState 1
theorem bellPlus_def : bellPlus = bellState 1 := by unfold bellPlus; rfl
/-- Two-qubit Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩) / √2`. -/
def bellMinus : EuclideanSpace ℂ (Fin 2 × Fin 2) := bellState (-1)
theorem bellMinus_def : bellMinus = bellState (-1) := by unfold bellMinus; rfl
theorem norm_bellState {s : ℂ} (hs : ‖s‖ = 1) : ‖bellState s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hsq : ‖ketProd (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) +
      s • ketProd (EuclideanSpace.single (1 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1)‖ ^ 2 =
      2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply, hs]; norm_num
  rw [bellState, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num), hsq]; norm_num
theorem norm_bellPlus : ‖bellPlus‖ = 1 := norm_bellState (by simp)
theorem norm_bellMinus : ‖bellMinus‖ = 1 := norm_bellState (by simp)
/-- Projective ray `[Φ⁺]` of the Bell state `|Φ⁺⟩` in `ComplexProjectiveSpace 3`. -/
def bellPlusRay : TauCeti.ComplexProjectiveSpace 3 :=
  bipartiteRay (m := 1) (n := 1) ⟨bellPlus, mem_sphere_zero_iff_norm.mpr norm_bellPlus⟩
theorem bellPlusRay_def : bellPlusRay =
    bipartiteRay (m := 1) (n := 1) ⟨bellPlus, mem_sphere_zero_iff_norm.mpr norm_bellPlus⟩ := by
  unfold bellPlusRay; rfl
/-- Projective ray `[Φ⁻]` of the Bell state `|Φ⁻⟩` in `ComplexProjectiveSpace 3`. -/
def bellMinusRay : TauCeti.ComplexProjectiveSpace 3 :=
  bipartiteRay (m := 1) (n := 1) ⟨bellMinus, mem_sphere_zero_iff_norm.mpr norm_bellMinus⟩
theorem bellMinusRay_def : bellMinusRay =
    bipartiteRay (m := 1) (n := 1) ⟨bellMinus, mem_sphere_zero_iff_norm.mpr norm_bellMinus⟩ := by
  unfold bellMinusRay; rfl

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
private lemma partialTraceRight_pureStateMat_bellState {s : ℂ} (hs : ‖s‖ = 1) :
    (pureStateMat (bellState s)).partialTraceRight =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hss : s * starRingEnd ℂ s = 1 := by rw [RCLike.mul_conj, hs]; norm_num
  have h01 : ∑ k : Fin 2, bellState s (0, k) * star (bellState s (1, k)) = 0 := by
    simp [bellState, EuclideanSpace.single, PiLp.single_apply]
  have h10 : ∑ k : Fin 2, bellState s (1, k) * star (bellState s (0, k)) = 0 := by
    simp [bellState, EuclideanSpace.single, PiLp.single_apply]
  have h00 : ∑ k : Fin 2, bellState s (0, k) * star (bellState s (0, k)) = 2⁻¹ := by
    simp only [Fin.sum_univ_two, bellState, PiLp.smul_apply, PiLp.add_apply, ketProd_apply,
      EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, mul_one,
      one_ne_zero, mul_zero, add_zero, zero_ne_one, RCLike.star_def, map_inv₀, map_zero,
      zero_mul, Complex.conj_ofReal]
    exact inv_sqrt_two_mul_self
  have h11 : ∑ k : Fin 2, bellState s (1, k) * star (bellState s (1, k)) = 2⁻¹ := by
    simp only [Fin.sum_univ_two, bellState, PiLp.smul_apply, PiLp.add_apply, ketProd_apply,
      EuclideanSpace.single, PiLp.single_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte,
      mul_zero, zero_ne_one, mul_one, zero_add, star_mul, RCLike.star_def, map_inv₀, map_zero,
      map_one, zero_mul, Complex.conj_ofReal]
    calc ((Real.sqrt 2 : ℂ)⁻¹ * s) * (1 * starRingEnd ℂ s * (Real.sqrt 2 : ℂ)⁻¹)
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (s * starRingEnd ℂ s) := by ring
      _ = 2⁻¹ := by rw [inv_sqrt_two_mul_self, hss, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.partialTraceRight_apply, pureStateMat_apply, Matrix.smul_apply,
      Matrix.one_apply, Complex.real_smul]
  · simpa using h00
  · simpa using h01
  · simpa using h10
  · simpa using h11
private lemma partialTraceLeft_pureStateMat_bellState (s : ℂ) :
    (pureStateMat (bellState s)).partialTraceLeft =
      (pureStateMat (bellState s)).partialTraceRight := by
  ext i j
  simp only [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply, pureStateMat_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bellState, EuclideanSpace.single]
@[simp]
theorem reducedDensityLeft_bellPlusRay :
    reducedDensityLeft 1 1 bellPlusRay = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [reducedDensityLeft_def, bellPlusRay, bipartiteDensity_bipartiteRay]
  exact partialTraceRight_pureStateMat_bellState (s := 1) (by simp)
@[simp]
theorem reducedDensityLeft_bellMinusRay :
    reducedDensityLeft 1 1 bellMinusRay = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [reducedDensityLeft_def, bellMinusRay, bipartiteDensity_bipartiteRay]
  exact partialTraceRight_pureStateMat_bellState (s := -1) (by simp)
@[simp]
theorem reducedDensityRight_bellPlusRay :
    reducedDensityRight 1 1 bellPlusRay = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [reducedDensityRight_def, bellPlusRay, bipartiteDensity_bipartiteRay]
  change (pureStateMat (bellState 1)).partialTraceLeft = _
  rw [partialTraceLeft_pureStateMat_bellState]
  exact partialTraceRight_pureStateMat_bellState (s := 1) (by simp)
@[simp]
theorem reducedDensityRight_bellMinusRay :
    reducedDensityRight 1 1 bellMinusRay = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [reducedDensityRight_def, bellMinusRay, bipartiteDensity_bipartiteRay]
  change (pureStateMat (bellState (-1))).partialTraceLeft = _
  rw [partialTraceLeft_pureStateMat_bellState]
  exact partialTraceRight_pureStateMat_bellState (s := -1) (by simp)
theorem isOrthogonal_bellPlusRay_bellMinusRay :
    TauCeti.ComplexProjectiveSpace.IsOrthogonal bellPlusRay bellMinusRay := by
  unfold bellPlusRay bellMinusRay bipartiteRay
  rw [TauCeti.ComplexProjectiveSpace.isOrthogonal_mk_iff, LinearIsometryEquiv.inner_map_map]
  simp [bellPlus, bellMinus, bellState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply]
theorem bellPlusRay_ne_bellMinusRay : bellPlusRay ≠ bellMinusRay :=
  isOrthogonal_bellPlusRay_bellMinusRay.ne
theorem isEntangledRay_bellPlusRay : IsEntangledRay 1 1 bellPlusRay := by
  refine isEntangledRay_of_reducedDensityLeft_sq_ne fun heq ↦ ?_
  rw [reducedDensityLeft_bellPlusRay] at heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp [Complex.real_smul] at h00
theorem isEntangledRay_bellMinusRay : IsEntangledRay 1 1 bellMinusRay := by
  refine isEntangledRay_of_reducedDensityLeft_sq_ne fun heq ↦ ?_
  rw [reducedDensityLeft_bellMinusRay] at heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp [Complex.real_smul] at h00

end BipartiteSystems

/-! ### 3. POVMs, Born Rule, Operational Indistinguishability, and Quantum Channels -/

section POVMsAndChannels

/-- A positive operator-valued measure (POVM) `{E_m}` with positive-semidefinite effects summing to
`1`. -/
@[ext]
structure POVM (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] where
  /-- Effect operator `E_m` for outcome `m`. -/
  effect : α → Matrix ι ι ℂ
  /-- Each effect operator is positive semidefinite. -/
  posSemidef : ∀ m, (effect m).PosSemidef
  /-- Completeness relation `∑ m, E_m = 1`. -/
  sum_eq_one : ∑ m, effect m = 1

/-- Measurement-operator representation `{M_m}` of a quantum measurement (`∑ m, M_mᴴ M_m = 1`). -/
structure MeasurementOps (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] where
  /-- Measurement operator `M_m` for outcome `m`. -/
  op : α → Matrix ι ι ℂ
  /-- Completeness relation `∑ m, M_mᴴ * M_m = 1`. -/
  sum_conjTranspose_mul_eq_one : ∑ m, (op m)ᴴ * op m = 1

/-- The POVM `{M_mᴴ M_m}` induced by a family of measurement operators `{M_m}`. -/
def MeasurementOps.toPOVM {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (M : MeasurementOps ι α) : POVM ι α where
  effect m := (M.op m)ᴴ * M.op m
  posSemidef m := Matrix.posSemidef_conjTranspose_mul_self (M.op m)
  sum_eq_one := M.sum_conjTranspose_mul_eq_one
@[simp, grind =]
theorem MeasurementOps.toPOVM_effect {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (M : MeasurementOps ι α) (m : α) : M.toPOVM.effect m = (M.op m)ᴴ * M.op m := by
  unfold MeasurementOps.toPOVM; rfl

/-- Canonical square-root measurement operators `M_m = √E_m` realizing a POVM `E`. -/
def POVM.toMeasurementOps {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) : MeasurementOps ι α where
  op m := CFC.sqrt (E.effect m)
  sum_conjTranspose_mul_eq_one := by
    have hterm (m : α) : (CFC.sqrt (E.effect m))ᴴ * CFC.sqrt (E.effect m) = E.effect m := by
      have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E.effect m))).isHermitian
      rw [hh.eq, CFC.sqrt_mul_sqrt_self _ (E.posSemidef m).nonneg]
    simp_rw [hterm]; exact E.sum_eq_one
@[simp]
theorem POVM.toMeasurementOps_toPOVM {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) : E.toMeasurementOps.toPOVM = E := by
  ext m i j
  have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E.effect m))).isHermitian
  dsimp [MeasurementOps.toPOVM, POVM.toMeasurementOps]
  rw [hh.eq, CFC.sqrt_mul_sqrt_self _ (E.posSemidef m).nonneg]

/-- Born probability `p_ρ(m) = Re Tr(E_m ρ)` of outcome `m` for POVM `E` on state `ρ`. -/
def bornProb {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) (ρ : Matrix ι ι ℂ) (m : α) : ℝ := RCLike.re (E.effect m * ρ).trace
theorem bornProb_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) (ρ : Matrix ι ι ℂ) (m : α) :
    bornProb E ρ m = RCLike.re (E.effect m * ρ).trace := by unfold bornProb; rfl
/-- Pure-state Born probability `p_ψ(m) = Tr(E_m |ψ⟩⟨ψ|)` on projective rays. -/
def bornProbPure {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) (m : α) : ℝ :=
  bornProb E (pureDensityMatrix p) m
theorem bornProbPure_def {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) (m : α) :
    bornProbPure E p m = bornProb E (pureDensityMatrix p) m := by unfold bornProbPure; rfl
theorem bornProb_nonneg {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (m : α) : 0 ≤ bornProb E ρ m :=
  posSemidef_re_trace_mul_nonneg (E.posSemidef m) hρ
theorem bornProbPure_nonneg {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) (m : α) :
    0 ≤ bornProbPure E p m := bornProb_nonneg E (posSemidef_pureDensityMatrix p) m
theorem sum_bornProb_eq_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) {ρ : Matrix ι ι ℂ} (htr : ρ.trace = 1) : ∑ m, bornProb E ρ m = 1 := by
  simp only [bornProb_def, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, E.sum_eq_one,
    Matrix.one_mul, htr, RCLike.one_re]
theorem sum_bornProbPure_eq_one {n : ℕ} {α : Type*} [Fintype α]
    (E : POVM (Fin (n + 1)) α) (p : TauCeti.ComplexProjectiveSpace n) :
    ∑ m, bornProbPure E p m = 1 := sum_bornProb_eq_one E (trace_pureDensityMatrix p)
private lemma trace_mul_pureStateMat {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : (A * pureStateMat ψ).trace = star ψ.ofLp ⬝ᵥ A *ᵥ ψ.ofLp := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateMat_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem bornProb_pureStateMat {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) (ψ : EuclideanSpace ℂ ι) (m : α) :
    bornProb E (pureStateMat ψ) m = RCLike.re ⟪ψ, (E.effect m).toEuclideanLin ψ⟫_ℂ := by
  rw [bornProb_def, trace_mul_pureStateMat, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

/-- Operational indistinguishability: every POVM induces identical Born distributions. -/
def OperationallyIndistinguishable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : Prop :=
  ∀ (α : Type) [Fintype α] (E : POVM ι α) (m : α), bornProb E ρ m = bornProb E σ m
theorem operationallyIndistinguishable_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    OperationallyIndistinguishable ρ σ ↔
      ∀ (α : Type) [Fintype α] (E : POVM ι α) (m : α), bornProb E ρ m = bornProb E σ m :=
  Iff.rfl

private lemma posSemidef_one_sub_pureStateMat_of_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ ≤ 1) : (1 - pureStateMat v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (isHermitian_pureStateMat v)) fun x ↦ ?_
  let xv : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ x = ((‖xv‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [xv, dotProduct, RCLike.conj_mul]
  have h2 : star x ⬝ᵥ (pureStateMat v) *ᵥ x = ((‖⟪v, xv⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hs : star x ⬝ᵥ (pureStateMat v) *ᵥ x = ⟪xv, v⟫_ℂ * ⟪v, xv⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, pureStateMat_apply, Pi.star_apply,
        EuclideanSpace.inner_eq_star_dotProduct, xv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs, ← inner_conj_symm xv v, RCLike.conj_mul]
    norm_cast
  have hcs : ‖⟪v, xv⟫_ℂ‖ ≤ ‖xv‖ :=
    (norm_inner_le_norm v xv).trans (mul_le_of_le_one_left (norm_nonneg xv) hv)
  have hdiff : 0 ≤ ‖xv‖ ^ 2 - ‖⟪v, xv⟫_ℂ‖ ^ 2 := by
    nlinarith [norm_nonneg ⟪v, xv⟫_ℂ, norm_nonneg xv]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr hdiff

theorem operationallyIndistinguishable_iff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    OperationallyIndistinguishable ρ σ ↔ ρ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; intro _ _ _ _; rfl⟩
  have hD : (ρ - σ).IsHermitian := hρ.sub hσ
  have heig (i : ι) : hD.eigenvalues i = 0 := by
    let v : EuclideanSpace ℂ ι := hD.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hD.eigenvectorBasis.orthonormal.1 i
    let E : POVM ι Bool :=
      { effect b := if b then pureStateMat v else 1 - pureStateMat v
        posSemidef b := by
          cases b
          · exact posSemidef_one_sub_pureStateMat_of_norm_le_one hv.le
          · exact posSemidef_pureStateMat v
        sum_eq_one := by simp }
    have heq := h Bool E true
    have hEt : E.effect true = pureStateMat v := rfl
    rw [bornProb_def, bornProb_def, hEt, Matrix.trace_mul_comm (pureStateMat v),
      Matrix.trace_mul_comm (pureStateMat v), trace_mul_pureStateMat, trace_mul_pureStateMat] at heq
    have hre0 : RCLike.re (star (hD.eigenvectorBasis i).ofLp ⬝ᵥ
        (ρ - σ) *ᵥ (hD.eigenvectorBasis i).ofLp) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_eq_zero]; exact heq
    rw [hD.mulVec_eigenvectorBasis i] at hre0
    have hdot : star (hD.eigenvectorBasis i).ofLp ⬝ᵥ
        (hD.eigenvalues i : ℝ) • (hD.eigenvectorBasis i).ofLp = (hD.eigenvalues i : ℂ) := by
      have h1 : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hv1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hv]; norm_num
        rw [← hv1, EuclideanSpace.norm_sq_eq]; simp [dotProduct, RCLike.conj_mul]
      simp only [dotProduct, Pi.smul_apply, Complex.real_smul, mul_left_comm, ← Finset.mul_sum]
      change (hD.eigenvalues i : ℂ) * (star v.ofLp ⬝ᵥ v.ofLp) = (hD.eigenvalues i : ℂ)
      rw [h1, mul_one]
    rw [hdot, RCLike.re_to_complex, Complex.ofReal_re] at hre0; exact hre0
  have htn : (ρ - σ).traceNorm = 0 := by rw [hD.traceNorm_eq_sum_abs_eigenvalues]; simp [heig]
  exact sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp htn)

theorem operationallyIndistinguishable_pure_iff_eq {n : ℕ}
    {p q : TauCeti.ComplexProjectiveSpace n} :
    OperationallyIndistinguishable (pureDensityMatrix p) (pureDensityMatrix q) ↔ p = q := by
  rw [operationallyIndistinguishable_iff_eq (isHermitian_pureDensityMatrix p)
    (isHermitian_pureDensityMatrix q), pureDensityMatrix_eq_iff]

/-- A finite-dimensional quantum channel in Kraus form `Φ(ρ) = ∑ m, K_m ρ K_mᴴ`. -/
structure KrausChannel (ι κ α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] where
  /-- Kraus operator `K_m` for index `m`. -/
  kraus : α → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑ m, K_mᴴ * K_m = 1`. -/
  sum_conjTranspose_mul_eq_one : ∑ m, (kraus m)ᴴ * kraus m = 1

/-- Action of a Kraus channel `Φ` on a matrix `ρ`. -/
def KrausChannel.apply {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α]
    (Φ : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ m, Φ.kraus m * ρ * (Φ.kraus m)ᴴ
theorem KrausChannel.apply_def {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α]
    (Φ : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) :
    Φ.apply ρ = ∑ m, Φ.kraus m * ρ * (Φ.kraus m)ᴴ := by unfold KrausChannel.apply; rfl
/-- Bundled `ℂ`-linear map of a Kraus channel. -/
def KrausChannel.toLinearMap {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α]
    (Φ : KrausChannel ι κ α) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun := Φ.apply
  map_add' _ _ := by
    simp only [KrausChannel.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [KrausChannel.apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]
@[simp, grind =]
theorem KrausChannel.toLinearMap_apply {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α]
    (Φ : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) : Φ.toLinearMap ρ = Φ.apply ρ := by
  unfold KrausChannel.toLinearMap; rfl

/-- A `ℂ`-linear matrix map is positive and trace-preserving. -/
def IsPositiveTracePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  (∀ ρ, ρ.PosSemidef → (Φ ρ).PosSemidef) ∧ (∀ ρ, (Φ ρ).trace = ρ.trace)
theorem isPositiveTracePreserving_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsPositiveTracePreserving Φ ↔
      (∀ ρ, ρ.PosSemidef → (Φ ρ).PosSemidef) ∧ (∀ ρ, (Φ ρ).trace = ρ.trace) := Iff.rfl
/-- Blockwise tensor lift `(id_β ⊗ Φ)` of a linear map `Φ : M_ι → M_κ`. -/
def ancillaLift (β : Type*) {ι κ : Type*}
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (β × ι) (β × ι) ℂ) :
    Matrix (β × κ) (β × κ) ℂ := Matrix.of fun p q ↦ Φ (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2
theorem ancillaLift_def (β : Type*) {ι κ : Type*}
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (β × ι) (β × ι) ℂ) :
    ancillaLift β Φ X = Matrix.of fun p q ↦ Φ (X.submatrix (p.1, ·) (q.1, ·)) p.2 q.2 := by
  unfold ancillaLift; rfl
/-- A `ℂ`-linear map is completely positive and trace-preserving (CPTP). -/
def IsCPTP {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  (∀ (β : Type) [Fintype β] (X : Matrix (β × ι) (β × ι) ℂ),
    X.PosSemidef → (ancillaLift β Φ X).PosSemidef) ∧ (∀ ρ, (Φ ρ).trace = ρ.trace)
theorem isCPTP_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    IsCPTP Φ ↔
      (∀ (β : Type) [Fintype β] (X : Matrix (β × ι) (β × ι) ℂ),
        X.PosSemidef → (ancillaLift β Φ X).PosSemidef) ∧ (∀ ρ, (Φ ρ).trace = ρ.trace) := Iff.rfl

theorem IsCPTP.to_isPositiveTracePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ) : IsPositiveTracePreserving Φ := by
  refine ⟨fun ρ hρ ↦ ?_, hΦ.2⟩
  have hanc := hΦ.1 Unit (ρ.submatrix Prod.snd Prod.snd) (hρ.submatrix Prod.snd)
  have heq : Φ ρ = (ancillaLift Unit Φ (ρ.submatrix Prod.snd Prod.snd)).submatrix
      (fun i ↦ ((), i)) (fun j ↦ ((), j)) := by
    ext i j; simp only [Matrix.submatrix_apply, ancillaLift, Matrix.of_apply]; congr 2
  rw [heq]; exact hanc.submatrix _

theorem KrausChannel.isCPTP {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] (Φ : KrausChannel ι κ α) :
    IsCPTP Φ.toLinearMap := by
  classical
  refine ⟨fun β _ X hX ↦ ?_, fun ρ ↦ ?_⟩
  · have hsum : ancillaLift β Φ.toLinearMap X =
        ∑ m : α, ((1 : Matrix β β ℂ) ⊗ₖ Φ.kraus m) * X *
          ((1 : Matrix β β ℂ) ⊗ₖ Φ.kraus m)ᴴ := by
      ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩
      simp only [ancillaLift, Matrix.of_apply, KrausChannel.toLinearMap_apply, KrausChannel.apply,
        Matrix.sum_apply, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single b₁]
        · simp [mul_assoc]
        · intro a _ ha; simp [ha.symm]
        · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
      · intro a _ ha; simp [ha.symm]
      · intro hb₂; exact absurd (Finset.mem_univ b₂) hb₂
    rw [hsum]
    exact Matrix.posSemidef_sum _ fun m _ ↦
      hX.mul_mul_conjTranspose_same ((1 : Matrix β β ℂ) ⊗ₖ Φ.kraus m)
  · simp only [KrausChannel.toLinearMap_apply, KrausChannel.apply, Matrix.trace_sum]
    have hcyc (m : α) : (Φ.kraus m * ρ * (Φ.kraus m)ᴴ).trace =
        ((Φ.kraus m)ᴴ * Φ.kraus m * ρ).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, Φ.sum_conjTranspose_mul_eq_one,
      Matrix.one_mul]

theorem IsPositiveTracePreserving.isDensityMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsPositiveTracePreserving Φ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hΦ.1 ρ hρ.posSemidef, (hΦ.2 ρ).trans hρ.trace⟩

private def hermPosPart {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    Matrix ι ι ℂ := cfc (fun x : ℝ ↦ max x 0) H
private def hermNegPart {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    Matrix ι ι ℂ := cfc (fun x : ℝ ↦ max (-x) 0) H
private lemma split_hermitian_pos_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermPosPart H).PosSemidef ∧ (hermNegPart H).PosSemidef ∧
      H = hermPosPart H - hermNegPart H ∧
      H.traceNorm = RCLike.re (hermPosPart H).trace + RCLike.re (hermNegPart H).trace := by
  refine ⟨Matrix.posSemidef_cfc_of_nonneg fun x _ ↦ le_max_right x 0,
    Matrix.posSemidef_cfc_of_nonneg fun x _ ↦ le_max_right (-x) 0, ?_, ?_⟩
  · rw [hermPosPart, hermNegPart, ← cfc_sub (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) H]
    conv_lhs => rw [← cfc_id' ℝ H hH.isSelfAdjoint]
    exact cfc_congr fun x _ ↦ by rcases le_total 0 x with hx | hx <;> simp [hx]
  · rw [hermPosPart, hermNegPart, hH.traceNorm_eq_sum_abs_eigenvalues, hH.trace_cfc, hH.trace_cfc,
      map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re, RCLike.ofReal_re]
    rcases le_total 0 (hH.eigenvalues i) with hi | hi <;> simp [hi, abs_of_nonneg, abs_of_nonpos]

/-- Positive trace-preserving maps contract the trace norm on Hermitian matrices. -/
theorem IsPositiveTracePreserving.traceNorm_apply_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsPositiveTracePreserving Φ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (Φ H).traceNorm ≤ H.traceNorm := by
  classical
  obtain ⟨hp, hn, hsub, htn⟩ := split_hermitian_pos_neg hH
  have hΦpos := hΦ.1 (hermPosPart H) hp; have hΦneg := hΦ.1 (hermNegPart H) hn
  calc (Φ H).traceNorm
      = (Φ (hermPosPart H) + (-Φ (hermNegPart H))).traceNorm := by
        conv_lhs => rw [hsub, map_sub, sub_eq_add_neg]
    _ ≤ (Φ (hermPosPart H)).traceNorm + (-Φ (hermNegPart H)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = RCLike.re (hermPosPart H).trace + RCLike.re (hermNegPart H).trace := by
        rw [Matrix.traceNorm_neg, hΦpos.traceNorm_eq_re_trace, hΦneg.traceNorm_eq_re_trace,
          hΦ.2, hΦ.2]
    _ = H.traceNorm := htn.symm
theorem IsCPTP.traceNorm_apply_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsCPTP Φ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (Φ H).traceNorm ≤ H.traceNorm :=
  hΦ.to_isPositiveTracePreserving.traceNorm_apply_le hH

theorem traceNorm_partialTraceRight_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix (ι × κ) (ι × κ) ℂ) : X.partialTraceRight.traceNorm ≤ X.traceNorm := by
  classical
  obtain ⟨P, hP, hPY⟩ := Matrix.exists_unitary_mul_posSemidef X.partialTraceRight
  have hPK : (P ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hP, Matrix.one_kronecker_one]
  calc X.partialTraceRight.traceNorm
      = RCLike.re (P * X.partialTraceRight).trace := by
        rw [← Matrix.traceNorm_unitary_mul ⟨P, hP⟩, hPY.traceNorm_eq_re_trace]
    _ = RCLike.re (P ⊗ₖ (1 : Matrix κ κ ℂ) * X).trace := by
        rw [← Matrix.partialTraceRight_kronecker_one_mul, Matrix.trace_partialTraceRight]
    _ ≤ X.traceNorm := Matrix.re_trace_unitary_mul_le_traceNorm X hPK

theorem traceNorm_partialTraceLeft_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix (ι × κ) (ι × κ) ℂ) : X.partialTraceLeft.traceNorm ≤ X.traceNorm := by
  classical
  obtain ⟨P, hP, hPY⟩ := Matrix.exists_unitary_mul_posSemidef X.partialTraceLeft
  have hPK : ((1 : Matrix ι ι ℂ) ⊗ₖ P) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hP, Matrix.one_kronecker_one]
  calc X.partialTraceLeft.traceNorm
      = RCLike.re (P * X.partialTraceLeft).trace := by
        rw [← Matrix.traceNorm_unitary_mul ⟨P, hP⟩, hPY.traceNorm_eq_re_trace]
    _ = RCLike.re ((1 : Matrix ι ι ℂ) ⊗ₖ P * X).trace := by
        rw [← Matrix.partialTraceLeft_one_kronecker_mul, Matrix.trace_partialTraceLeft]
    _ ≤ X.traceNorm := Matrix.re_trace_unitary_mul_le_traceNorm X hPK

/-- Total-variation `L¹` distance between POVM Born distributions is bounded by trace norm. -/
theorem sum_abs_bornProb_sub_le_traceNorm {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : POVM ι α) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∑ m, |bornProb E ρ m - bornProb E σ m| ≤ (ρ - σ).traceNorm := by
  obtain ⟨hp, hn, hsub, htn⟩ := split_hermitian_pos_neg (hρ.sub hσ)
  have hterm (m : α) : |bornProb E ρ m - bornProb E σ m| ≤
      bornProb E (hermPosPart (ρ - σ)) m + bornProb E (hermNegPart (ρ - σ)) m := by
    have heq : bornProb E ρ m - bornProb E σ m =
        bornProb E (hermPosPart (ρ - σ)) m - bornProb E (hermNegPart (ρ - σ)) m := by
      simp only [bornProb_def, ← map_sub, ← Matrix.trace_sub, ← Matrix.mul_sub, ← hsub]
    rw [heq]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (bornProb_nonneg E hp m), abs_of_nonneg (bornProb_nonneg E hn m)])
  calc ∑ m, |bornProb E ρ m - bornProb E σ m|
      ≤ ∑ m, bornProb E (hermPosPart (ρ - σ)) m + ∑ m, bornProb E (hermNegPart (ρ - σ)) m := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (ρ - σ).traceNorm := by
        simp only [bornProb_def, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
          E.sum_eq_one, Matrix.one_mul, htn]

end POVMsAndChannels

end Papers.arxiv_2603_00406

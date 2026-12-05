module

/-
Source paper attribution (adapted work):
* Authors: Evagoras Stylianou, Holger Boche
* Title: Bounds for Pure Disjoint (r, δ)-Quantum Locally Recoverable Codes
* Source: arXiv:2608.10922 (v1), https://arxiv.org/abs/2608.10922
* Copyright: Copyright © 2026 Evagoras Stylianou, Holger Boche. Retained under CC BY 4.0.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
* Disclaimer of warranties: Provided "as-is" without warranty of any kind; see Section 5
  of the CC BY 4.0 legal code.
* Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source preprint above.
* Non-endorsement: The authors and attribution parties do not endorse this adaptation.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import Papers.arxiv_2608_10922.Krawtchouk

/-!
# Core Definitions for Pure Disjoint $(r, \delta)$-Quantum Locally Recoverable Codes

This module formalizes the foundational definitions and structural bridges for
`arXiv:2608.10922v1` under standard Lean axioms, using canonical `Matrix.IsDensityMatrix`,
`QuantumInformation.krausConjLinearMap`, `QuantumInformation.IsQuantumChannel`,
`Matrix.subsystemLift`, `Matrix.piKronecker`, and `Matrix.weylHeisenberg` carriers.

## Main definitions

* `Papers.arxiv_2608_10922.IsCodeProjector`, `Papers.arxiv_2608_10922.CodeDensityStates`:
  orthogonal code projectors $P$ of dimension $K$ and density operators $\mathcal{D}(\mathcal{Q})$
  supported on $\mathcal{Q}$.
* `Papers.arxiv_2608_10922.IsKrausFamily`, `Papers.arxiv_2608_10922.krausApply`,
  `Papers.arxiv_2608_10922.subsetLift`, `Papers.arxiv_2608_10922.subsetRestrictLift`:
  CPTP Kraus families and subsystem operator lifts.
* `Papers.arxiv_2608_10922.IsQuantumLRC`, `Papers.arxiv_2608_10922.IsDisjointQuantumLRC`:
  Definition 1 (`\label{def:qLRCs}`, $(r, \delta)$-qLRC with recovery channel independent of the
  error Kraus family on the erased subset) and Definition 2 (`\label{def:qlrcsdis}`, disjoint
  $(r, \delta)$-qLRC).
* `Papers.arxiv_2608_10922.BlockCfg`, `Papers.arxiv_2608_10922.blockCfgEquiv`,
  `Papers.arxiv_2608_10922.flattenProjector`, `Papers.arxiv_2608_10922.uniformBlockRecoverySet`,
  `Papers.arxiv_2608_10922.blockSubsetLift`: blockwise configuration space and canonical bridge
  between the flattened $sN$-qudit space and the $s$-block tensor space.
* `Papers.arxiv_2608_10922.localSupportBasis`, `Papers.arxiv_2608_10922.localProjector`,
  `Papers.arxiv_2608_10922.localSupportDim`, `Papers.arxiv_2608_10922.productSupportBasis`:
  Definition 3 (local code support $\mathcal{Q}_\ell$, local projector $P_\ell$, local support
  dimension $a_\ell$, and product orthonormal basis).
* `Papers.arxiv_2608_10922.quditBasisOp`, `Papers.arxiv_2608_10922.blockBasisOp`,
  `Papers.arxiv_2608_10922.errorBasisOp`, `Papers.arxiv_2608_10922.IsDetectable`,
  `Papers.arxiv_2608_10922.HasGlobalDistanceAtLeast`,
  `Papers.arxiv_2608_10922.HasLocalDistanceAtLeast`,
  `Papers.arxiv_2608_10922.IsErasureCorrectable`: Weyl–Heisenberg operator basis, global/local
  minimum distances, and operational erasure correctability.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_10922

open Finset Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Code projectors, density states, quantum channels, and `subsetLift` -/

/-- A matrix $P$ on a finite basis type $\Omega$ is an orthogonal projector onto a $K$-dimensional
quantum code $\mathcal{Q}$ if $P$ is Hermitian, idempotent ($P^2 = P$), and has trace $K$. -/
def IsCodeProjector {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℂ) (K : ℕ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.trace = (K : ℂ)

/-- Definitional characterization of `IsCodeProjector`. -/
theorem isCodeProjector_def {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℂ) (K : ℕ) :
    IsCodeProjector P K ↔ P.IsHermitian ∧ P * P = P ∧ P.trace = (K : ℂ) := by rfl

/-- Every orthogonal code projector is positive semidefinite ($P = P^\dagger P \succeq 0$). -/
theorem IsCodeProjector.posSemidef {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℂ} {K : ℕ}
    (hP : IsCodeProjector P K) : P.PosSemidef := by
  have hsq : P = Pᴴ * P := by rw [hP.1.eq, hP.2.1]
  rw [hsq]
  exact posSemidef_conjTranspose_mul_self P

/-- Given an orthonormal basis represented as an isometry $V$ with $V^\dagger V = 1$,
$P = V V^\dagger$ is a $K$-dimensional code projector. -/
theorem isCodeProjector_mul_conjTranspose_of_isometry {Ω : Type*} [Fintype Ω] {K : ℕ}
    (V : Matrix Ω (Fin K) ℂ) (hV : Vᴴ * V = 1) :
    IsCodeProjector (V * Vᴴ) K := by
  refine ⟨isHermitian_mul_conjTranspose_self V, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V Vᴴ, hV, Matrix.one_mul]
  · rw [trace_mul_comm, hV, trace_one, Fintype.card_fin]

/-- The set $\mathcal{D}(\mathcal{Q})$ of density matrices supported on the code space $\mathcal{Q}$
with orthogonal projector $P$. -/
def CodeDensityStates {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℂ) : Set (Matrix Ω Ω ℂ) :=
  { ρ | ρ.IsDensityMatrix ∧ P * ρ * P = ρ }

/-- Definitional membership characterization for `CodeDensityStates`. -/
theorem mem_codeDensityStates_def {Ω : Type*} [Fintype Ω] (P ρ : Matrix Ω Ω ℂ) :
    ρ ∈ CodeDensityStates P ↔ ρ.IsDensityMatrix ∧ P * ρ * P = ρ := by rfl

/-- Explicit positive-semidefinite and unit-trace characterization of `CodeDensityStates`. -/
theorem mem_codeDensityStates_iff {Ω : Type*} [Fintype Ω] (P ρ : Matrix Ω Ω ℂ) :
    ρ ∈ CodeDensityStates P ↔ ρ.PosSemidef ∧ ρ.trace = 1 ∧ P * ρ * P = ρ := by
  rw [mem_codeDensityStates_def, Matrix.isDensityMatrix_iff, and_assoc]

/-- Left projector invariance $P \rho = \rho$ for $\rho \in \mathcal{D}(\mathcal{Q})$. -/
theorem mem_codeDensityStates_mul_left {Ω : Type*} [Fintype Ω] {P ρ : Matrix Ω Ω ℂ}
    (hP : P * P = P) (hρ : ρ ∈ CodeDensityStates P) :
    P * ρ = ρ := by
  calc P * ρ = P * (P * ρ * P) := by rw [hρ.2]
    _ = (P * P) * ρ * P := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hP, hρ.2]

/-- Right projector invariance $\rho P = \rho$ for $\rho \in \mathcal{D}(\mathcal{Q})$. -/
theorem mem_codeDensityStates_mul_right {Ω : Type*} [Fintype Ω] {P ρ : Matrix Ω Ω ℂ}
    (hP : P * P = P) (hρ : ρ ∈ CodeDensityStates P) :
    ρ * P = ρ := by
  calc ρ * P = (P * ρ * P) * P := by rw [hρ.2]
    _ = P * ρ * (P * P) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hP, hρ.2]

/-- Any unit vector $v$ in the code space ($P v = v$, $\langle v, v \rangle = 1$) defines a rank-1
pure state $\ket{v}\bra{v}$ in $\mathcal{D}(\mathcal{Q})$. -/
theorem vecMulVec_mem_codeDensityStates {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℂ}
    (hPHerm : P.IsHermitian) {v : Ω → ℂ} (hPv : P *ᵥ v = v)
    (hnorm : star v ⬝ᵥ v = 1) :
    vecMulVec v (star v) ∈ CodeDensityStates P := by
  rw [mem_codeDensityStates_iff]
  let Vcol : Matrix Ω Unit ℂ := of fun x _ ↦ v x
  have hcol : Vcol * Vcolᴴ = vecMulVec v (star v) := by
    ext x y
    simp [Vcol, vecMulVec_apply, Matrix.mul_apply]
  have hPV : P * Vcol = Vcol := by
    ext x _
    exact congrFun hPv x
  have hVP : Vcolᴴ * P = Vcolᴴ := by
    rw [← hPHerm.eq, ← conjTranspose_mul, hPV]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcol]
    simpa using posSemidef_conjTranspose_mul_self Vcolᴴ
  · simp only [trace, diag_apply, vecMulVec_apply]
    simpa [dotProduct, mul_comm] using hnorm
  · rw [← hcol, ← Matrix.mul_assoc, hPV, Matrix.mul_assoc, hVP]

/-- A finite family of Kraus operators $\{K_a\}_{a \in A}$ is trace-preserving (CPTP) if
$\sum_{a \in A} K_a^\dagger K_a = 1$. -/
def IsKrausFamily {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (K : A → Matrix α α ℂ) : Prop :=
  ∑ a : A, (K a)ᴴ * K a = 1

/-- Definitional characterization of `IsKrausFamily`. -/
theorem isKrausFamily_def {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (K : A → Matrix α α ℂ) :
    IsKrausFamily K ↔ ∑ a : A, (K a)ᴴ * K a = 1 := by rfl

/-- The linear map $\rho \mapsto \sum_{a \in A} K_a \rho K_a^\dagger$ associated to a finite
Kraus family $\{K_a\}_{a \in A}$, built from the canonical
`QuantumInformation.krausConjLinearMap`. -/
def krausLinearMap {α A : Type*} [Fintype α] [Fintype A]
    (K : A → Matrix α α ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ :=
  ∑ a : A, QuantumInformation.krausConjLinearMap (K a)

/-- Definitional characterization of `krausLinearMap`. -/
theorem krausLinearMap_def {α A : Type*} [Fintype α] [Fintype A]
    (K : A → Matrix α α ℂ) :
    krausLinearMap K = ∑ a : A, QuantumInformation.krausConjLinearMap (K a) := by rfl

/-- Application of a quantum channel with Kraus operators $\{K_a\}_{a \in A}$ via
`QuantumInformation.krausConjLinearMap`. -/
def krausApply {α A : Type*} [Fintype α] [Fintype A]
    (K : A → Matrix α α ℂ) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  krausLinearMap K ρ

/-- Definitional expansion of `krausApply` as $\sum_{a \in A} K_a \rho K_a^\dagger$. -/
theorem krausApply_def {α A : Type*} [Fintype α] [Fintype A]
    (K : A → Matrix α α ℂ) (ρ : Matrix α α ℂ) :
    krausApply K ρ = ∑ a : A, K a * ρ * (K a)ᴴ := by
  simp only [krausApply, krausLinearMap, LinearMap.sum_apply,
    QuantumInformation.krausConjLinearMap_apply]

/-- Every trace-preserving Kraus family defines a canonical quantum channel
(`QuantumInformation.IsQuantumChannel`). -/
theorem isQuantumChannel_krausLinearMap_of_isKrausFamily {α A : Type*}
    [Fintype α] [DecidableEq α] [Fintype A] {K : A → Matrix α α ℂ}
    (hK : IsKrausFamily K) :
    QuantumInformation.IsQuantumChannel (krausLinearMap K) := by
  rw [QuantumInformation.isQuantumChannel_iff]
  refine ⟨QuantumInformation.isCPMap_sum Finset.univ _ fun a _ ↦
    QuantumInformation.isCPMap_conj (K a), fun X ↦ ?_⟩
  simp only [krausLinearMap, LinearMap.sum_apply,
    QuantumInformation.krausConjLinearMap_apply, trace_sum]
  calc
    ∑ a : A, (K a * X * (K a)ᴴ).trace
        = ∑ a : A, ((K a)ᴴ * K a * X).trace := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [trace_mul_comm, ← Matrix.mul_assoc]
    _ = ((∑ a : A, (K a)ᴴ * K a) * X).trace := by
          rw [Finset.sum_mul, trace_sum]
    _ = X.trace := by rw [hK, Matrix.one_mul]

/-- Lift of an operator $M$ on a qudit subset $I \subseteq \iota$ to the full system
$\iota \to \mathrm{ZMod}\; q$ as $M \otimes \mathbb{I}_{I^c}$. -/
def subsetLift {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι)
    (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    Matrix (ι → ZMod q) (ι → ZMod q) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ j ∉ I, σ j = τ j then M (fun j : I ↦ σ j.1) (fun j : I ↦ τ j.1) else 0

/-- Entrywise evaluation of `subsetLift`. -/
theorem subsetLift_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι)
    (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) (σ τ : ι → ZMod q) :
    subsetLift I M σ τ =
      if ∀ j ∉ I, σ j = τ j then M (fun j : I ↦ σ j.1) (fun j : I ↦ τ j.1) else 0 := by rfl

/-- Lifting the identity on $I$ yields the identity on $\iota \to \mathrm{ZMod}\; q$. -/
@[simp]
theorem subsetLift_one {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι) :
    subsetLift I (1 : Matrix (I → ZMod q) (I → ZMod q) ℂ) = 1 := by
  ext σ τ
  simp only [subsetLift_apply, Matrix.one_apply]
  split_ifs with hcompl hI hστ hστ hστ
  · rfl
  · exfalso
    exact hστ (funext fun j ↦ if hj : j ∈ I then congrFun hI ⟨j, hj⟩ else hcompl j hj)
  · exfalso
    exact hI (by subst hστ; rfl)
  · rfl
  · exfalso
    exact hcompl (by subst hστ; intro _ _; rfl)
  · rfl

/-- Lifting the zero matrix on $I$ yields the zero matrix. -/
@[simp]
theorem subsetLift_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι) :
    subsetLift I (0 : Matrix (I → ZMod q) (I → ZMod q) ℂ) = 0 := by
  ext σ τ
  simp [subsetLift_apply]

/-- `subsetLift` preserves matrix addition. -/
theorem subsetLift_add {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι)
    (M N : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift I (M + N) = subsetLift I M + subsetLift I N := by
  ext σ τ
  change subsetLift I (M + N) σ τ = subsetLift I M σ τ + subsetLift I N σ τ
  simp only [subsetLift_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `subsetLift` preserves scalar multiplication. -/
theorem subsetLift_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι)
    (c : ℂ) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift I (c • M) = c • subsetLift I M := by
  ext σ τ
  change subsetLift I (c • M) σ τ = c * subsetLift I M σ τ
  simp only [subsetLift_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `subsetLift` preserves matrix multiplication. -/
@[simp]
theorem subsetLift_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (I : Finset ι) (M N : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift I M * subsetLift I N = subsetLift I (M * N) := by
  ext σ τ
  simp only [Matrix.mul_apply, subsetLift_apply]
  split_ifs with hστ
  · let patch : (I → ZMod q) → (ι → ZMod q) :=
      fun ν j ↦ if hj : j ∈ I then ν ⟨j, hj⟩ else σ j
    rw [← Finset.sum_filter_of_ne (p := fun μ ↦ ∀ j ∉ I, σ j = μ j)]
    · refine Finset.sum_bij (fun μ _ ↦ fun j : I ↦ μ j.1) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro μ₁ hμ₁ μ₂ hμ₂ heq
        simp only [mem_filter, mem_univ, true_and] at hμ₁ hμ₂
        funext j
        by_cases hj : j ∈ I
        · exact congrFun heq ⟨j, hj⟩
        · exact (hμ₁ j hj).symm.trans (hμ₂ j hj)
      · intro ν _
        refine ⟨patch ν, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          intro j hj; simp [patch, hj]
        · funext j; simp [patch, j.2]
      · intro μ hμ
        simp only [mem_filter, mem_univ, true_and] at hμ
        have hμτ : ∀ j ∉ I, μ j = τ j := fun j hj ↦ (hμ j hj).symm.trans (hστ j hj)
        split_ifs
        rfl
    · intro μ _ hne
      by_contra h
      exact hne (by simp [h])
  · refine Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases h1 : ∀ j ∉ I, σ j = μ j
    · have h2 : ¬ ∀ j ∉ I, μ j = τ j :=
        fun h2 ↦ hστ fun j hj ↦ (h1 j hj).trans (h2 j hj)
      simp [h2]
    · simp [h1]

/-- `subsetLift` commutes with conjugate transposition. -/
@[simp]
theorem subsetLift_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι)
    (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    (subsetLift I M)ᴴ = subsetLift I Mᴴ := by
  ext σ τ
  simp only [conjTranspose_apply, subsetLift_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 fun j hj ↦ (h1 j hj).symm
  · exfalso; exact h1 fun j hj ↦ (h2 j hj).symm
  · exact star_zero ℂ

/-- `subsetLift` distributes over finite sums. -/
theorem subsetLift_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (I : Finset ι)
    (s : Finset α) (f : α → Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift I (∑ a ∈ s, f a) = ∑ a ∈ s, subsetLift I (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, subsetLift_add, ih, sum_insert ha]

/-- Lifting a trace-preserving Kraus family on $I$ yields a trace-preserving Kraus family on
$\iota$. -/
theorem isKrausFamily_subsetLift {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    {q : ℕ} [NeZero q] (I : Finset ι) {K : A → Matrix (I → ZMod q) (I → ZMod q) ℂ}
    (hK : IsKrausFamily K) :
    IsKrausFamily (fun a ↦ subsetLift I (K a)) := by
  rw [isKrausFamily_def] at hK ⊢
  simp only [subsetLift_conjTranspose, subsetLift_mul]
  rw [← subsetLift_sum, hK, subsetLift_one]

/-- Lift of an operator on a subset $I \subseteq J$ to an operator on $J$, acting as the identity
on $J \setminus I$. -/
def subsetRestrictLift {ι : Type*} [DecidableEq ι] {q : ℕ} {I J : Finset ι} (hIJ : I ⊆ J)
    (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    Matrix (J → ZMod q) (J → ZMod q) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ j : J, j.1 ∉ I → σ j = τ j then
      M (fun i : I ↦ σ ⟨i.1, hIJ i.2⟩) (fun i : I ↦ τ ⟨i.1, hIJ i.2⟩)
    else 0

/-- Entrywise evaluation of `subsetRestrictLift`. -/
theorem subsetRestrictLift_apply {ι : Type*} [DecidableEq ι] {q : ℕ} {I J : Finset ι}
    (hIJ : I ⊆ J) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) (σ τ : J → ZMod q) :
    subsetRestrictLift hIJ M σ τ =
      if ∀ j : J, j.1 ∉ I → σ j = τ j then
        M (fun i : I ↦ σ ⟨i.1, hIJ i.2⟩) (fun i : I ↦ τ ⟨i.1, hIJ i.2⟩)
      else 0 := by rfl

/-- Monotonicity of `subsetLift`: lifting an operator from $I$ to $J$ and then to the full system
agrees with lifting directly from $I$. -/
theorem subsetLift_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} {I J : Finset ι}
    (hIJ : I ⊆ J) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift J (subsetRestrictLift hIJ M) = subsetLift I M := by
  ext σ τ
  simp only [subsetLift_apply, subsetRestrictLift_apply]
  split_ifs with hJ hJI hI hI hI
  · rfl
  · exfalso; apply hI; intro j hjI
    by_cases hjJ : j ∈ J
    · exact hJI ⟨j, hjJ⟩ hjI
    · exact hJ j hjJ
  · exfalso; exact hJI fun j hj ↦ hI j.1 hj
  · rfl
  · exfalso; exact hJ fun j hj ↦ hI j fun hjI ↦ hj (hIJ hjI)
  · rfl

/-! ### 2. Definitions 1 and 2: $(r, \delta)$-qLRCs and Disjoint $(r, \delta)$-qLRCs -/

/-- **Definition 1 (`\label{def:qLRCs}`, $(r, \delta)$-qLRC)**:
A quantum code with projector $P$ on $n$ qudits is an $(r, \delta)$-qLRC with recovery sets
$R : \mathrm{Fin}\; n \to \mathrm{Finset}\; (\mathrm{Fin}\; n)$ if for every $i$,
$i \in R_i$ and $|R_i| \le r + \delta - 1$, and for every subset $I \subseteq R_i$ with
$|I| \le \delta - 1$ there exists a recovery channel supported on $R_i$ that corrects every
trace-preserving Kraus channel supported on $I$ for all code states $\rho \in \mathcal{D}(P)$. -/
def IsQuantumLRC {n q : ℕ} [NeZero q] (r δ : ℕ)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ)
    (R : Fin n → Finset (Fin n)) : Prop :=
  (∀ i : Fin n, i ∈ R i ∧ (R i).card ≤ r + δ - 1) ∧
    ∀ (i : Fin n) (I : Finset (Fin n)), I ⊆ R i → I.card ≤ δ - 1 →
      ∃ (m' : ℕ) (Rec : Fin m' → Matrix (R i → ZMod q) (R i → ZMod q) ℂ),
        IsKrausFamily Rec ∧
        ∀ (m : ℕ) (K : Fin m → Matrix (I → ZMod q) (I → ZMod q) ℂ),
          IsKrausFamily K →
          ∀ ρ ∈ CodeDensityStates P,
            krausApply (fun a ↦ subsetLift (R i) (Rec a))
              (krausApply (fun b ↦ subsetLift I (K b)) ρ) = ρ

/-- Definitional characterization of `IsQuantumLRC`. -/
theorem isQuantumLRC_def {n q : ℕ} [NeZero q] (r δ : ℕ)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ)
    (R : Fin n → Finset (Fin n)) :
    IsQuantumLRC r δ P R ↔
      (∀ i : Fin n, i ∈ R i ∧ (R i).card ≤ r + δ - 1) ∧
        ∀ (i : Fin n) (I : Finset (Fin n)), I ⊆ R i → I.card ≤ δ - 1 →
          ∃ (m' : ℕ) (Rec : Fin m' → Matrix (R i → ZMod q) (R i → ZMod q) ℂ),
            IsKrausFamily Rec ∧
            ∀ (m : ℕ) (K : Fin m → Matrix (I → ZMod q) (I → ZMod q) ℂ),
              IsKrausFamily K →
              ∀ ρ ∈ CodeDensityStates P,
                krausApply (fun a ↦ subsetLift (R i) (Rec a))
                  (krausApply (fun b ↦ subsetLift I (K b)) ρ) = ρ := by rfl

/-- **Definition 2 (`\label{def:qlrcsdis}`, Disjoint $(r, \delta)$-qLRC)**:
An $(r, \delta)$-qLRC whose recovery sets are pairwise either disjoint or identical. -/
def IsDisjointQuantumLRC {n q : ℕ} [NeZero q] (r δ : ℕ)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ)
    (R : Fin n → Finset (Fin n)) : Prop :=
  IsQuantumLRC r δ P R ∧ ∀ i j : Fin n, Disjoint (R i) (R j) ∨ R i = R j

/-- Definitional characterization of `IsDisjointQuantumLRC`. -/
theorem isDisjointQuantumLRC_def {n q : ℕ} [NeZero q] (r δ : ℕ)
    (P : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ)
    (R : Fin n → Finset (Fin n)) :
    IsDisjointQuantumLRC r δ P R ↔
      IsQuantumLRC r δ P R ∧ ∀ i j : Fin n, Disjoint (R i) (R j) ∨ R i = R j := by rfl

/-! ### 3. Blockwise Hilbert space, flattening bridge, and Definition 3 -/

/-- Configuration space of $s$ disjoint recovery blocks $J_1, \dots, J_s$ of size $N$ with local
dimension $q$. -/
abbrev BlockCfg (s N q : ℕ) : Type :=
  Fin s → (Fin N → ZMod q)

/-- Canonical equivalence identifying $s$-block configurations `BlockCfg s N q` with flattened
$sN$-qudit configurations `Fin (s * N) → ZMod q` via `finProdFinEquiv`. -/
def blockCfgEquiv (s N q : ℕ) : BlockCfg s N q ≃ (Fin (s * N) → ZMod q) where
  toFun σ k := σ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun τ ℓ r := τ (finProdFinEquiv (ℓ, r))
  left_inv σ := by funext ℓ r; simp
  right_inv τ := by funext k; exact congrArg τ (Equiv.apply_symm_apply finProdFinEquiv k)

/-- Evaluation of `blockCfgEquiv`. -/
@[simp]
theorem blockCfgEquiv_apply {s N q : ℕ} (σ : BlockCfg s N q) (k : Fin (s * N)) :
    blockCfgEquiv s N q σ k = σ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Evaluation of `(blockCfgEquiv s N q).symm`. -/
@[simp]
theorem blockCfgEquiv_symm_apply {s N q : ℕ} (τ : Fin (s * N) → ZMod q)
    (ℓ : Fin s) (r : Fin N) :
    (blockCfgEquiv s N q).symm τ ℓ r = τ (finProdFinEquiv (ℓ, r)) := by rfl

/-- Transfer of an operator on `BlockCfg s N q` to the flattened space `Fin (s * N) → ZMod q`
along `blockCfgEquiv`. -/
def flattenProjector {s N q : ℕ} (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    Matrix (Fin (s * N) → ZMod q) (Fin (s * N) → ZMod q) ℂ :=
  P.submatrix (blockCfgEquiv s N q).symm (blockCfgEquiv s N q).symm

/-- Definitional expansion of `flattenProjector`. -/
theorem flattenProjector_def {s N q : ℕ} (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    flattenProjector P =
      P.submatrix (blockCfgEquiv s N q).symm (blockCfgEquiv s N q).symm := by rfl

/-- Uniform block recovery set $R_i$ on `Fin (s * N)` consisting of all qudits in the same block
of size $N$ as qudit $i$. -/
def uniformBlockRecoverySet (s N : ℕ) (i : Fin (s * N)) : Finset (Fin (s * N)) :=
  univ.filter fun j ↦ (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm i).1

/-- Membership characterization for `uniformBlockRecoverySet`. -/
theorem mem_uniformBlockRecoverySet_iff {s N : ℕ} {i j : Fin (s * N)} :
    j ∈ uniformBlockRecoverySet s N i ↔
      (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm i).1 := by
  simp [uniformBlockRecoverySet]

/-- Every qudit belongs to its own uniform block recovery set. -/
theorem mem_uniformBlockRecoverySet_self (s N : ℕ) (i : Fin (s * N)) :
    i ∈ uniformBlockRecoverySet s N i :=
  mem_uniformBlockRecoverySet_iff.mpr rfl

/-- Each uniform block recovery set has cardinality $N$. -/
theorem card_uniformBlockRecoverySet (s N : ℕ) (i : Fin (s * N)) :
    (uniformBlockRecoverySet s N i).card = N := by
  let f : Fin N ↪ Fin (s * N) :=
    ⟨fun r ↦ finProdFinEquiv ((finProdFinEquiv.symm i).1, r),
      fun r₁ r₂ h ↦ by simpa using congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have hmap : uniformBlockRecoverySet s N i = univ.map f := by
    ext j
    simp only [mem_uniformBlockRecoverySet_iff, mem_map, mem_univ, true_and, f]
    constructor
    · intro hj
      refine ⟨(finProdFinEquiv.symm j).2, ?_⟩
      change finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm j).2) = j
      rw [← hj]
      exact Equiv.apply_symm_apply finProdFinEquiv j
    · rintro ⟨r, rfl⟩
      simp
  rw [hmap, card_map, card_univ, Fintype.card_fin]

/-- Any two uniform block recovery sets are either disjoint or identical. -/
theorem uniformBlockRecoverySet_disjoint_or_eq (s N : ℕ) (i j : Fin (s * N)) :
    Disjoint (uniformBlockRecoverySet s N i) (uniformBlockRecoverySet s N j) ∨
      uniformBlockRecoverySet s N i = uniformBlockRecoverySet s N j := by
  by_cases h : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
  · right
    ext k
    rw [mem_uniformBlockRecoverySet_iff, mem_uniformBlockRecoverySet_iff, h]
  · left
    rw [Finset.disjoint_left]
    intro k hki hkj
    rw [mem_uniformBlockRecoverySet_iff] at hki hkj
    exact h (hki.symm.trans hkj)

private theorem isHermitian_submatrix_equiv_iff {α β : Type*} (e : α ≃ β)
    (A : Matrix α α ℂ) :
    (A.submatrix e.symm e.symm).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    ext x y
    have hxy := congrFun (congrFun h.eq (e x)) (e y)
    simpa [conjTranspose_apply] using hxy
  · intro h
    ext x y
    simpa [conjTranspose_apply] using congrFun (congrFun h.eq (e.symm x)) (e.symm y)

private theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (A.submatrix e.symm e.symm).trace = A.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private theorem posSemidef_submatrix_equiv_iff {α β : Type*}
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (A.submatrix e.symm e.symm).PosSemidef ↔ A.PosSemidef := by
  constructor
  · intro h
    have h' := h.submatrix e
    simpa [submatrix_submatrix] using h'
  · intro h
    exact h.submatrix e.symm

private theorem submatrix_finset_sum {α β γ : Type*} (s : Finset γ)
    (f : γ → Matrix α α ℂ) (e : β → α) :
    (∑ a ∈ s, f a).submatrix e e = ∑ a ∈ s, (f a).submatrix e e := by
  ext x y; simp [Matrix.sum_apply]

/-- Flattening along `blockCfgEquiv` preserves the `IsCodeProjector` predicate. -/
theorem isCodeProjector_flattenProjector_iff {s N q K : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    IsCodeProjector (flattenProjector P) K ↔ IsCodeProjector P K := by
  let e := blockCfgEquiv s N q
  have hmul : flattenProjector P * flattenProjector P = flattenProjector P ↔ P * P = P := by
    rw [flattenProjector_def, Matrix.submatrix_mul_equiv P P e.symm e.symm e.symm]
    constructor
    · intro h
      have h' := congrArg (fun M ↦ M.submatrix e e) h
      simpa [e, submatrix_submatrix] using h'
    · intro h
      rw [h]
  simp only [isCodeProjector_def, flattenProjector_def, isHermitian_submatrix_equiv_iff,
    trace_submatrix_equiv]
  exact and_congr Iff.rfl (and_congr hmul Iff.rfl)

/-- Flattening along `blockCfgEquiv` preserves `CodeDensityStates` membership. -/
theorem mem_codeDensityStates_flattenProjector_iff {s N q : ℕ} [NeZero q]
    (P ρ : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) :
    ρ.submatrix (blockCfgEquiv s N q).symm (blockCfgEquiv s N q).symm ∈
        CodeDensityStates (flattenProjector P) ↔
      ρ ∈ CodeDensityStates P := by
  let e := blockCfgEquiv s N q
  have hconj :
      flattenProjector P * ρ.submatrix e.symm e.symm * flattenProjector P =
        ρ.submatrix e.symm e.symm ↔ P * ρ * P = ρ := by
    rw [flattenProjector_def, Matrix.submatrix_mul_equiv P ρ e.symm e.symm e.symm,
      Matrix.submatrix_mul_equiv (P * ρ) P e.symm e.symm e.symm]
    constructor
    · intro h
      have h' := congrArg (fun M ↦ M.submatrix e e) h
      simpa [e, submatrix_submatrix] using h'
    · intro h
      rw [h]
  simp only [mem_codeDensityStates_iff, posSemidef_submatrix_equiv_iff, trace_submatrix_equiv]
  exact and_congr Iff.rfl (and_congr Iff.rfl hconj)

/-- Conjugation by an equivalence commutes with `krausApply`. -/
theorem submatrix_krausApply_equiv {α β A : Type*} [Fintype α] [Fintype β] [Fintype A]
    (e : α ≃ β) (K : A → Matrix α α ℂ) (ρ : Matrix α α ℂ) :
    (krausApply K ρ).submatrix e.symm e.symm =
      krausApply (fun a ↦ (K a).submatrix e.symm e.symm) (ρ.submatrix e.symm e.symm) := by
  rw [krausApply_def, krausApply_def, submatrix_finset_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv (K a) ρ e.symm e.symm e.symm,
    Matrix.submatrix_mul_equiv (K a * ρ) (K a)ᴴ e.symm e.symm e.symm]

/-- Conjugation by an equivalence preserves `IsKrausFamily`. -/
theorem isKrausFamily_submatrix_equiv {α β A : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype A]
    (e : α ≃ β) (K : A → Matrix α α ℂ) :
    IsKrausFamily (fun a ↦ (K a).submatrix e.symm e.symm) ↔ IsKrausFamily K := by
  simp only [isKrausFamily_def]
  have hsum :
      (∑ a : A, ((K a).submatrix e.symm e.symm)ᴴ * (K a).submatrix e.symm e.symm) =
        (∑ a : A, (K a)ᴴ * K a).submatrix e.symm e.symm := by
    rw [submatrix_finset_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv (K a)ᴴ (K a) e.symm e.symm e.symm]
  rw [hsum]
  constructor
  · intro h
    have h' := congrArg (fun M ↦ M.submatrix e e) h
    simpa [submatrix_submatrix, Matrix.submatrix_one_equiv] using h'
  · intro h
    rw [h]
    exact Matrix.submatrix_one_equiv e.symm

/-- Lift of an operator on a subset $S \subseteq \mathrm{Fin}\; s \times \mathrm{Fin}\; N$ of
block coordinates to `BlockCfg s N q` as $M \otimes \mathbb{I}_{S^c}$. -/
def blockSubsetLift {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ p ∉ S, σ p.1 p.2 = τ p.1 p.2 then
      M (fun p : S ↦ σ p.1.1 p.1.2) (fun p : S ↦ τ p.1.1 p.1.2)
    else 0

/-- Entrywise evaluation of `blockSubsetLift`. -/
theorem blockSubsetLift_apply {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) (σ τ : BlockCfg s N q) :
    blockSubsetLift S M σ τ =
      if ∀ p ∉ S, σ p.1 p.2 = τ p.1 p.2 then
        M (fun p : S ↦ σ p.1.1 p.1.2) (fun p : S ↦ τ p.1.1 p.1.2)
      else 0 := by rfl

private theorem blockSubsetLift_eq_curry_subsetLift {s N q : ℕ}
    (S : Finset (Fin s × Fin N)) (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S M =
      (subsetLift S M).submatrix
        (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm
        (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm := by
  ext σ τ; rfl

/-- Lifting the identity on $S$ yields the identity on `BlockCfg s N q`. -/
@[simp]
theorem blockSubsetLift_one {s N q : ℕ} (S : Finset (Fin s × Fin N)) :
    blockSubsetLift S (1 : Matrix (S → ZMod q) (S → ZMod q) ℂ) = 1 := by
  rw [blockSubsetLift_eq_curry_subsetLift, subsetLift_one]
  exact Matrix.submatrix_one_equiv (Equiv.curry (Fin s) (Fin N) (ZMod q)).symm

/-- Lifting the zero matrix on $S$ yields the zero matrix. -/
@[simp]
theorem blockSubsetLift_zero {s N q : ℕ} (S : Finset (Fin s × Fin N)) :
    blockSubsetLift S (0 : Matrix (S → ZMod q) (S → ZMod q) ℂ) = 0 := by
  ext σ τ; simp [blockSubsetLift_eq_curry_subsetLift]

/-- `blockSubsetLift` preserves matrix addition. -/
theorem blockSubsetLift_add {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (M N' : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S (M + N') = blockSubsetLift S M + blockSubsetLift S N' := by
  ext σ τ; simp [blockSubsetLift_eq_curry_subsetLift, subsetLift_add]

/-- `blockSubsetLift` preserves scalar multiplication. -/
theorem blockSubsetLift_smul {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (c : ℂ) (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S (c • M) = c • blockSubsetLift S M := by
  ext σ τ; simp [blockSubsetLift_eq_curry_subsetLift, subsetLift_smul]

/-- `blockSubsetLift` preserves matrix multiplication. -/
@[simp]
theorem blockSubsetLift_mul {s N q : ℕ} [NeZero q] (S : Finset (Fin s × Fin N))
    (M N' : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S M * blockSubsetLift S N' = blockSubsetLift S (M * N') := by
  let e := Equiv.curry (Fin s) (Fin N) (ZMod q)
  rw [blockSubsetLift_eq_curry_subsetLift, blockSubsetLift_eq_curry_subsetLift,
    blockSubsetLift_eq_curry_subsetLift,
    Matrix.submatrix_mul_equiv (subsetLift S M) (subsetLift S N') e.symm e.symm e.symm,
    subsetLift_mul]

/-- `blockSubsetLift` commutes with conjugate transposition. -/
@[simp]
theorem blockSubsetLift_conjTranspose {s N q : ℕ} (S : Finset (Fin s × Fin N))
    (M : Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    (blockSubsetLift S M)ᴴ = blockSubsetLift S Mᴴ := by
  rw [blockSubsetLift_eq_curry_subsetLift, Matrix.conjTranspose_submatrix,
    subsetLift_conjTranspose, ← blockSubsetLift_eq_curry_subsetLift]

/-- `blockSubsetLift` distributes over finite sums. -/
theorem blockSubsetLift_sum {s N q : ℕ} {α : Type*} (S : Finset (Fin s × Fin N))
    (t : Finset α) (f : α → Matrix (S → ZMod q) (S → ZMod q) ℂ) :
    blockSubsetLift S (∑ a ∈ t, f a) = ∑ a ∈ t, blockSubsetLift S (f a) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, blockSubsetLift_add, ih, sum_insert ha]

/-- Lifting a trace-preserving Kraus family on $S$ yields a trace-preserving Kraus family on
`BlockCfg s N q`. -/
theorem isKrausFamily_blockSubsetLift {s N q : ℕ} [NeZero q] {A : Type*} [Fintype A]
    (S : Finset (Fin s × Fin N)) {K : A → Matrix (S → ZMod q) (S → ZMod q) ℂ}
    (hK : IsKrausFamily K) :
    IsKrausFamily (fun a ↦ blockSubsetLift S (K a)) := by
  rw [isKrausFamily_def] at hK ⊢
  simp only [blockSubsetLift_conjTranspose, blockSubsetLift_mul]
  rw [← blockSubsetLift_sum, hK, blockSubsetLift_one]

/-- Canonical equivalence between the mapped block-coordinate subset
`I.map finProdFinEquiv.symm.toEmbedding` and `I : Finset (Fin (s * N))`. -/
def blockSubsetEquiv {s N : ℕ} (I : Finset (Fin (s * N))) :
    (I.map finProdFinEquiv.symm.toEmbedding) ≃ I where
  toFun p := ⟨finProdFinEquiv p.1, by
    rcases Finset.mem_map.mp p.2 with ⟨k, hk, hEq⟩
    have h : finProdFinEquiv p.1 = k := by
      rw [← hEq]; exact Equiv.apply_symm_apply finProdFinEquiv k
    rwa [h]⟩
  invFun k := ⟨finProdFinEquiv.symm k.1, Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩
  left_inv p := Subtype.ext (Equiv.symm_apply_apply finProdFinEquiv p.1)
  right_inv k := Subtype.ext (Equiv.apply_symm_apply finProdFinEquiv k.1)

/-- Bridge relating `subsetLift I` on `Fin (s * N) → ZMod q` to `blockSubsetLift` on
`BlockCfg s N q` conjugated by `blockCfgEquiv`. -/
theorem subsetLift_eq_submatrix_blockSubsetLift {s N q : ℕ}
    (I : Finset (Fin (s * N))) (M : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    subsetLift I M =
      (blockSubsetLift (I.map finProdFinEquiv.symm.toEmbedding)
        (M.submatrix (fun f k ↦ f ((blockSubsetEquiv I).symm k))
          (fun f k ↦ f ((blockSubsetEquiv I).symm k)))).submatrix
        (blockCfgEquiv s N q).symm (blockCfgEquiv s N q).symm := by
  ext σ τ
  simp only [subsetLift_apply, submatrix_apply, blockSubsetLift_apply, blockCfgEquiv_symm_apply]
  have hiff :
      (∀ j ∉ I, σ j = τ j) ↔
        ∀ p ∉ I.map finProdFinEquiv.symm.toEmbedding,
          σ (finProdFinEquiv p) = τ (finProdFinEquiv p) := by
    constructor
    · intro h p hp
      apply h
      intro hmem
      exact hp (Finset.mem_map.mpr ⟨finProdFinEquiv p, hmem, by simp⟩)
    · intro h j hj
      have hp : finProdFinEquiv.symm j ∉ I.map finProdFinEquiv.symm.toEmbedding := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨k, hk, hEq⟩
        exact hj ((finProdFinEquiv.symm.injective hEq) ▸ hk)
      simpa only [Equiv.apply_symm_apply] using h (finProdFinEquiv.symm j) hp
  split_ifs with hI hS hS
  · congr 1 <;> funext k <;>
      exact congrArg _ (Equiv.apply_symm_apply finProdFinEquiv k.1).symm
  · exact (hS (hiff.mp hI)).elim
  · exact (hI (hiff.mpr hS)).elim
  · rfl

/-- The coordinate subset `blockCoords ℓ = {(ℓ, r) | r ∈ Fin N}` of recovery block $\ell$. -/
def blockCoords {s N : ℕ} (ℓ : Fin s) : Finset (Fin s × Fin N) :=
  univ.map ⟨fun r : Fin N ↦ (ℓ, r), fun _ _ h ↦ by simpa using h⟩

/-- Membership characterization for `blockCoords`. -/
theorem mem_blockCoords_iff {s N : ℕ} {ℓ : Fin s} {p : Fin s × Fin N} :
    p ∈ blockCoords ℓ ↔ p.1 = ℓ := by
  simp only [blockCoords, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩; rfl
  · intro h; exact ⟨p.2, Prod.ext h.symm rfl⟩

/-- Every `(ℓ, r)` belongs to `blockCoords ℓ`. -/
theorem mem_blockCoords {s N : ℕ} (ℓ : Fin s) (r : Fin N) :
    (ℓ, r) ∈ blockCoords ℓ :=
  mem_blockCoords_iff.mpr rfl

/-- `blockCoords ℓ` has cardinality $N$. -/
theorem card_blockCoords {s N : ℕ} (ℓ : Fin s) :
    (blockCoords (N := N) ℓ).card = N := by
  simp [blockCoords]

/-- The image of `uniformBlockRecoverySet s N (finProdFinEquiv (ℓ, r))` under
`finProdFinEquiv.symm` equals `blockCoords ℓ`. -/
theorem map_uniformBlockRecoverySet_eq_blockCoords {s N : ℕ} (ℓ : Fin s) (r : Fin N) :
    (uniformBlockRecoverySet s N (finProdFinEquiv (ℓ, r))).map
      finProdFinEquiv.symm.toEmbedding = blockCoords ℓ := by
  ext p
  simp only [mem_map, mem_uniformBlockRecoverySet_iff, mem_blockCoords_iff,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro hp
    exact ⟨finProdFinEquiv p, by simpa using hp, by simp⟩

/-- Bridge relating `Matrix.subsystemLift ℓ` to `blockSubsetLift (blockCoords ℓ)`. -/
theorem subsystemLift_eq_blockSubsetLift {s N q : ℕ} (ℓ : Fin s)
    (M : Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ) :
    subsystemLift ℓ M =
      blockSubsetLift (blockCoords ℓ)
        (M.submatrix (fun f r ↦ f ⟨(ℓ, r), mem_blockCoords ℓ r⟩)
          (fun f r ↦ f ⟨(ℓ, r), mem_blockCoords ℓ r⟩)) := by
  ext σ τ
  simp only [subsystemLift_apply, blockSubsetLift_apply, submatrix_apply]
  have hiff :
      (∀ j, j ≠ ℓ → σ j = τ j) ↔ ∀ p ∉ blockCoords ℓ, σ p.1 p.2 = τ p.1 p.2 := by
    constructor
    · intro h p hp
      have hne : p.1 ≠ ℓ := by simpa [mem_blockCoords_iff] using hp
      exact congrFun (h p.1 hne) p.2
    · intro h j hj
      funext r
      exact h (j, r) (by simpa [mem_blockCoords_iff] using hj)
  split_ifs with h hS hS
  · rfl
  · exact (hS (hiff.mp h)).elim
  · exact (h (hiff.mpr hS)).elim
  · rfl

/-- Converse bridge expressing `blockSubsetLift (blockCoords ℓ)` as `Matrix.subsystemLift ℓ`. -/
theorem blockSubsetLift_blockCoords_eq_subsystemLift {s N q : ℕ} (ℓ : Fin s)
    (M : Matrix (blockCoords (N := N) ℓ → ZMod q) (blockCoords (N := N) ℓ → ZMod q) ℂ) :
    blockSubsetLift (blockCoords (N := N) ℓ) M =
      subsystemLift ℓ
        (M.submatrix (fun (f : Fin N → ZMod q) (p : blockCoords (N := N) ℓ) ↦ f p.1.2)
          (fun (f : Fin N → ZMod q) (p : blockCoords (N := N) ℓ) ↦ f p.1.2)) := by
  rw [subsystemLift_eq_blockSubsetLift]
  congr 1
  ext f g
  simp only [submatrix_apply]
  congr 1 <;> funext p <;>
    exact congrArg _ (Subtype.ext (Prod.ext (mem_blockCoords_iff.mp p.2) rfl))

section LocalSupport
variable {s N q : ℕ} [NeZero q]

/-- **Definition 3 (Local code support ONB)**:
for each recovery block $J_\ell$, `localSupportBasis hP ℓ` is the canonical orthonormal eigenbasis
$\{\ket{\alpha_t^{(\ell)}}\}_{t=1}^{a_\ell}$ of the local code support
$\mathcal{Q}_\ell := \mathrm{supp}(\mathrm{Tr}_{J_\ell^c}(P))$. -/
def localSupportBasis {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    Matrix (Fin N → ZMod q) (SupportIdx (hP.marginal (i := ℓ))) ℂ :=
  supportIsometry (hP.marginal (i := ℓ))

/-- Definitional expansion of `localSupportBasis`. -/
theorem localSupportBasis_def {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localSupportBasis hP ℓ = supportIsometry (hP.marginal (i := ℓ)) := by rfl

/-- **Definition 3 (Local projector $P_\ell$)**:
the orthogonal projector onto the local code support $\mathcal{Q}_\ell$. -/
def localProjector {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ :=
  localSupportBasis hP ℓ * (localSupportBasis hP ℓ)ᴴ

/-- Definitional expansion of `localProjector`. -/
theorem localProjector_def {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localProjector hP ℓ = localSupportBasis hP ℓ * (localSupportBasis hP ℓ)ᴴ := by rfl

/-- **Definition 3 (Local support dimension $a_\ell := \dim \mathcal{Q}_\ell$)**. -/
def localSupportDim {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) : ℕ :=
  Fintype.card (SupportIdx (hP.marginal (i := ℓ)))

/-- Definitional expansion of `localSupportDim`. -/
theorem localSupportDim_def {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localSupportDim hP ℓ = Fintype.card (SupportIdx (hP.marginal (i := ℓ))) := by rfl

/-- Orthonormality of the local support basis: $(W_\ell)^\dagger W_\ell = 1$. -/
@[simp]
theorem conjTranspose_mul_localSupportBasis
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    (localSupportBasis hP ℓ)ᴴ * localSupportBasis hP ℓ = 1 :=
  conjTranspose_mul_supportIsometry (hP.marginal (i := ℓ))

/-- The local projector $P_\ell$ is Hermitian ($P_\ell^\dagger = P_\ell$). -/
theorem isHermitian_localProjector
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    (localProjector hP ℓ).IsHermitian :=
  isHermitian_mul_conjTranspose_self (localSupportBasis hP ℓ)

/-- The local projector $P_\ell$ is idempotent ($P_\ell^2 = P_\ell$). -/
@[simp]
theorem localProjector_mul_self
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localProjector hP ℓ * localProjector hP ℓ = localProjector hP ℓ := by
  dsimp [localProjector]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localSupportBasis hP ℓ)ᴴ,
    conjTranspose_mul_localSupportBasis, Matrix.one_mul]

/-- The local projector $P_\ell$ is positive semidefinite. -/
theorem posSemidef_localProjector
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    (localProjector hP ℓ).PosSemidef := by
  dsimp [localProjector]
  simpa using posSemidef_conjTranspose_mul_self (localSupportBasis hP ℓ)ᴴ

/-- Left absorption $P_\ell W_\ell = W_\ell$ for the local projector and local ONB. -/
@[simp]
theorem localProjector_mul_localSupportBasis
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localProjector hP ℓ * localSupportBasis hP ℓ = localSupportBasis hP ℓ := by
  dsimp [localProjector]
  rw [Matrix.mul_assoc, conjTranspose_mul_localSupportBasis, Matrix.mul_one]

/-- Right absorption $W_\ell^\dagger P_\ell = W_\ell^\dagger$ for the local ONB and local
projector. -/
@[simp]
theorem conjTranspose_localSupportBasis_mul_localProjector
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    (localSupportBasis hP ℓ)ᴴ * localProjector hP ℓ = (localSupportBasis hP ℓ)ᴴ := by
  dsimp [localProjector]
  rw [← Matrix.mul_assoc, conjTranspose_mul_localSupportBasis, Matrix.one_mul]

/-- The local dimension $a_\ell = \dim \mathcal{Q}_\ell$ satisfies $a_\ell \le q^N$ and
$\mathrm{Tr}(P_\ell) = a_\ell$. -/
theorem localSupportDim_le_and_trace
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localSupportDim hP ℓ ≤ q ^ N ∧
      (localProjector hP ℓ).trace = (localSupportDim hP ℓ : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [localSupportDim_def]
    calc Fintype.card (SupportIdx (hP.marginal (i := ℓ)))
        ≤ Fintype.card (Fin N → ZMod q) := Fintype.card_subtype_le _
      _ = q ^ N := by simp [ZMod.card q]
  · dsimp [localProjector, localSupportDim]
    rw [trace_mul_comm, conjTranspose_mul_localSupportBasis, trace_one]

/-- The reduced code operator $\mathrm{Tr}_{J_\ell^c}(P)$ is invariant under left multiplication
by the local projector $P_\ell$. -/
@[simp]
theorem localProjector_mul_marginal
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    localProjector hP ℓ * marginal ℓ P = marginal ℓ P := by
  have h := one_sub_supportIsometry_mul_conjTranspose_mul (hP.marginal (i := ℓ))
  rw [sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact h.symm

/-- Reconstructing the local projector $P_\ell$ from the reduced code operator
$\mathrm{marginal}\;\ell\;P$: there exists $M_\ell$ with $(\mathrm{marginal}\;\ell\;P) M_\ell =
P_\ell$. -/
theorem exists_marginal_mul_eq_localProjector
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) (ℓ : Fin s) :
    ∃ M : Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ,
      marginal ℓ P * M = localProjector hP ℓ := by
  let W := localSupportBasis hP ℓ
  let Dinv : SupportIdx (hP.marginal (i := ℓ)) → ℂ :=
    fun k ↦ ((hP.marginal (i := ℓ)).isHermitian.eigenvalues k.1 : ℂ)⁻¹
  refine ⟨W * diagonal Dinv * Wᴴ, ?_⟩
  have hSD : supportState (hP.marginal (i := ℓ)) * diagonal Dinv = 1 := by
    rw [supportState_eq_diagonal (hP.marginal (i := ℓ)), diagonal_mul_diagonal]
    ext k₁ k₂
    by_cases hk : k₁ = k₂
    · subst hk
      have hne : ((hP.marginal (i := ℓ)).isHermitian.eigenvalues k₁.1 : ℂ) ≠ 0 := by
        exact_mod_cast k₁.2.ne'
      simp [Dinv, mul_inv_cancel₀ hne]
    · simp [hk]
  calc marginal ℓ P * (W * diagonal Dinv * Wᴴ)
      = (supportIsometry (hP.marginal (i := ℓ)) * supportState (hP.marginal (i := ℓ)) *
          (supportIsometry (hP.marginal (i := ℓ)))ᴴ) *
          (W * diagonal Dinv * Wᴴ) := by
        rw [supportIsometry_conj_supportState (hP.marginal (i := ℓ))]
    _ = W * supportState (hP.marginal (i := ℓ)) * (Wᴴ * W) * diagonal Dinv * Wᴴ := by
        dsimp [W, localSupportBasis]
        simp only [Matrix.mul_assoc]
    _ = W * (supportState (hP.marginal (i := ℓ)) * diagonal Dinv) * Wᴴ := by
        rw [conjTranspose_mul_localSupportBasis, Matrix.mul_one, Matrix.mul_assoc W]
    _ = localProjector hP ℓ := by
        rw [hSD, Matrix.mul_one]
        rfl

/-- The product ONB $\ket{\alpha_{\mathbf{t}}} = \bigotimes_{\ell=1}^s
\ket{\alpha_{t_\ell}^{(\ell)}}$ of $\bigotimes_{\ell=1}^s \mathcal{Q}_\ell$. -/
def productSupportBasis {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) :
    Matrix (BlockCfg s N q) (∀ ℓ : Fin s, SupportIdx (hP.marginal (i := ℓ))) ℂ :=
  piIsometry (localSupportBasis hP)

/-- Definitional expansion of `productSupportBasis`. -/
theorem productSupportBasis_def {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ}
    (hP : P.PosSemidef) :
    productSupportBasis hP = piIsometry (localSupportBasis hP) := by rfl

/-- Orthonormality of the product basis: $(W_{\otimes})^\dagger W_{\otimes} = 1$. -/
@[simp]
theorem conjTranspose_mul_productSupportBasis
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) :
    (productSupportBasis hP)ᴴ * productSupportBasis hP = 1 :=
  conjTranspose_mul_piIsometry_of_isometry (localSupportBasis hP)
    (conjTranspose_mul_localSupportBasis hP)

/-- Outer product of the product ONB equals the tensor product $\bigotimes_{\ell=1}^s P_\ell$. -/
theorem productSupportBasis_mul_conjTranspose
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) :
    productSupportBasis hP * (productSupportBasis hP)ᴴ =
      piKronecker (localProjector hP) :=
  piIsometry_mul_conjTranspose_eq_piKronecker (localSupportBasis hP)

/-- Product support inclusion $\mathcal{Q} \subseteq \bigotimes_{\ell=1}^s \mathcal{Q}_\ell$:
the tensor product $\bigotimes_{\ell=1}^s P_\ell$ absorbs $P$ on both sides. -/
theorem piKronecker_localProjector_mul_self
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) :
    piKronecker (localProjector hP) * P = P ∧
      P * piKronecker (localProjector hP) = P := by
  have hW : productSupportBasis hP *
      ((productSupportBasis hP)ᴴ * P * productSupportBasis hP) *
      (productSupportBasis hP)ᴴ = P :=
    (support_localization_of_marginals (fun ℓ ↦ hP.marginal (i := ℓ)) hP (fun _ ↦ rfl)).1
  have hL : piKronecker (localProjector hP) * P = P := by
    rw [← productSupportBasis_mul_conjTranspose]
    conv_lhs => rhs; rw [← hW]
    have hassoc :
        productSupportBasis hP * (productSupportBasis hP)ᴴ *
          (productSupportBasis hP * ((productSupportBasis hP)ᴴ * P * productSupportBasis hP) *
            (productSupportBasis hP)ᴴ) =
        productSupportBasis hP *
          ((productSupportBasis hP)ᴴ * productSupportBasis hP) *
          ((productSupportBasis hP)ᴴ * P * productSupportBasis hP) *
          (productSupportBasis hP)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, conjTranspose_mul_productSupportBasis, Matrix.mul_one, hW]
  refine ⟨hL, ?_⟩
  have hR := congrArg conjTranspose hL
  rw [conjTranspose_mul, hP.isHermitian.eq,
    (IsHermitian.piKronecker (isHermitian_localProjector hP)).eq] at hR
  exact hR

/-- Single-block support inclusion $\mathcal{Q} \subseteq \mathcal{Q}_\ell \otimes
\mathcal{H}_{J_\ell^c}$: lifting $P_\ell$ absorbs $P$ on both sides. -/
theorem subsystemLift_localProjector_mul_self
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) (ℓ : Fin s) :
    subsystemLift ℓ (localProjector hP ℓ) * P = P ∧
      P * subsystemLift ℓ (localProjector hP ℓ) = P := by
  have hsub :
      subsystemLift ℓ (localProjector hP ℓ) * piKronecker (localProjector hP) =
        piKronecker (localProjector hP) := by
    have hupd : subsystemLift ℓ (localProjector hP ℓ) =
        piKronecker (Function.update (fun _ ↦ (1 : Matrix (Fin N → ZMod q) _ ℂ)) ℓ
          (localProjector hP ℓ)) := by
      ext σ τ
      rw [subsystemLift_apply, piKronecker_apply, Fintype.prod_eq_mul_prod_subtype_ne _ ℓ,
        Function.update_self]
      split_ifs with h
      · rw [Finset.prod_eq_one fun j _ ↦ by simp [Function.update_of_ne j.2, h j.1 j.2], mul_one]
      · push Not at h
        obtain ⟨j, hj, hne⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : {k : Fin s // k ≠ ℓ}))
          (by simp [Function.update_of_ne hj, hne]), mul_zero]
    rw [hupd, piKronecker_mul]
    congr 1
    funext j
    by_cases hj : j = ℓ
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hpi := piKronecker_localProjector_mul_self hP
  have hL : subsystemLift ℓ (localProjector hP ℓ) * P = P := by
    calc subsystemLift ℓ (localProjector hP ℓ) * P
        = subsystemLift ℓ (localProjector hP ℓ) * (piKronecker (localProjector hP) * P) := by
          rw [hpi.1]
      _ = (subsystemLift ℓ (localProjector hP ℓ) * piKronecker (localProjector hP)) * P := by
          rw [Matrix.mul_assoc]
      _ = P := by rw [hsub, hpi.1]
  refine ⟨hL, ?_⟩
  have hR := congrArg conjTranspose hL
  rw [conjTranspose_mul, hP.isHermitian.eq,
    (isHermitian_localProjector hP ℓ).subsystemLift.eq] at hR
  exact hR

/-- **Product ONB decomposition of code states**:
every code vector $\ket{\psi}$ ($P \ket{\psi} = \ket{\psi}$) expands in the product ONB
$\{\ket{\alpha_{\mathbf{t}}}\}$ with coefficients $\nu_{\mathbf{t}} =
\langle \alpha_{\mathbf{t}} | \psi \rangle$. -/
theorem code_state_product_decomp
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef)
    (ψ : BlockCfg s N q → ℂ) (hψ : P *ᵥ ψ = ψ) :
    let ν : (∀ ℓ : Fin s, SupportIdx (hP.marginal (i := ℓ))) → ℂ :=
      (productSupportBasis hP)ᴴ *ᵥ ψ
    productSupportBasis hP *ᵥ ν = ψ ∧
      ∀ σ : BlockCfg s N q,
        ψ σ = ∑ t : (∀ ℓ : Fin s, SupportIdx (hP.marginal (i := ℓ))),
          ν t * ∏ ℓ : Fin s, localSupportBasis hP ℓ (σ ℓ) (t ℓ) := by
  intro ν
  have h1 : productSupportBasis hP *ᵥ ν = ψ := by
    dsimp [ν]
    rw [mulVec_mulVec, productSupportBasis_mul_conjTranspose]
    calc piKronecker (localProjector hP) *ᵥ ψ
        = piKronecker (localProjector hP) *ᵥ (P *ᵥ ψ) := by rw [hψ]
      _ = (piKronecker (localProjector hP) * P) *ᵥ ψ := by rw [mulVec_mulVec]
      _ = ψ := by rw [(piKronecker_localProjector_mul_self hP).1, hψ]
  refine ⟨h1, fun σ ↦ ?_⟩
  conv_lhs => rw [← h1]
  simp [Matrix.mulVec, dotProduct, productSupportBasis, piIsometry_apply, mul_comm]

end LocalSupport

/-! ### 4. Weyl–Heisenberg operator basis, distances, and operational erasure correctability -/

/-- Single-qudit Weyl–Heisenberg operator basis element $E_{(u, v)}$ on $\mathbb{C}^q$. -/
def quditBasisOp {q : ℕ} [NeZero q] (idx : ZMod q × ZMod q) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  weylHeisenberg idx.1 idx.2

/-- Definitional expansion of `quditBasisOp`. -/
theorem quditBasisOp_def {q : ℕ} [NeZero q] (idx : ZMod q × ZMod q) :
    quditBasisOp idx = weylHeisenberg idx.1 idx.2 := by rfl

/-- At index `(0, 0)`, `quditBasisOp (0, 0) = 1`. -/
@[simp]
theorem quditBasisOp_zero {q : ℕ} [NeZero q] :
    quditBasisOp (0 : ZMod q × ZMod q) = 1 :=
  weylHeisenberg_zero_zero

/-- Unitarity of `quditBasisOp`: $E_j^\dagger E_j = 1$. -/
@[simp]
theorem quditBasisOp_conjTranspose_mul_self {q : ℕ} [NeZero q] (j : ZMod q × ZMod q) :
    (quditBasisOp j)ᴴ * quditBasisOp j = 1 :=
  weylHeisenberg_conjTranspose_mul_self j.1 j.2

/-- Unitarity of `quditBasisOp`: $E_j E_j^\dagger = 1$. -/
@[simp]
theorem quditBasisOp_mul_conjTranspose_self {q : ℕ} [NeZero q] (j : ZMod q × ZMod q) :
    quditBasisOp j * (quditBasisOp j)ᴴ = 1 :=
  weylHeisenberg_mul_conjTranspose_self j.1 j.2

/-- Single-qudit Hilbert–Schmidt trace orthogonality
$\mathrm{Tr}(E_j^\dagger E_k) = q\, \delta_{j, k}$. -/
theorem trace_conjTranspose_quditBasisOp_mul {q : ℕ} [NeZero q]
    (j k : ZMod q × ZMod q) :
    ((quditBasisOp j)ᴴ * quditBasisOp k).trace = if j = k then (q : ℂ) else 0 := by
  dsimp [quditBasisOp]
  rw [trace_conjTranspose_weylHeisenberg_mul]
  simp [Prod.ext_iff]

/-- Single-block tensor-product basis operator $E^{(\ell)} = \bigotimes_{r=1}^N E_{u_r}$ on
$\mathcal{H}_{J_\ell} = (\mathbb{C}^q)^{\otimes N}$. -/
def blockBasisOp {N q : ℕ} [NeZero q] (u : Fin N → ZMod q × ZMod q) :
    Matrix (Fin N → ZMod q) (Fin N → ZMod q) ℂ :=
  piKronecker (fun r ↦ quditBasisOp (u r))

/-- Definitional expansion of `blockBasisOp`. -/
theorem blockBasisOp_def {N q : ℕ} [NeZero q] (u : Fin N → ZMod q × ZMod q) :
    blockBasisOp u = piKronecker (fun r ↦ quditBasisOp (u r)) := by rfl

/-- At `u = 0`, `blockBasisOp 0 = 1`. -/
@[simp]
theorem blockBasisOp_zero {N q : ℕ} [NeZero q] :
    blockBasisOp (0 : Fin N → ZMod q × ZMod q) = 1 := by
  simp [blockBasisOp, piKronecker_one]

/-- Unitarity of `blockBasisOp`: $(E_u^{(\ell)})^\dagger E_u^{(\ell)} = 1$. -/
@[simp]
theorem blockBasisOp_conjTranspose_mul_self {N q : ℕ} [NeZero q]
    (u : Fin N → ZMod q × ZMod q) :
    (blockBasisOp u)ᴴ * blockBasisOp u = 1 := by
  simp [blockBasisOp, piKronecker_conjTranspose, piKronecker_mul, piKronecker_one]

/-- Unitarity of `blockBasisOp`: $E_u^{(\ell)} (E_u^{(\ell)})^\dagger = 1$. -/
@[simp]
theorem blockBasisOp_mul_conjTranspose_self {N q : ℕ} [NeZero q]
    (u : Fin N → ZMod q × ZMod q) :
    blockBasisOp u * (blockBasisOp u)ᴴ = 1 := by
  simp [blockBasisOp, piKronecker_conjTranspose, piKronecker_mul, piKronecker_one]

/-- Block-level trace orthogonality
$\mathrm{Tr}((E_u^{(\ell)})^\dagger E_v^{(\ell)}) = q^N \delta_{u, v}$. -/
theorem trace_conjTranspose_blockBasisOp_mul {N q : ℕ} [NeZero q]
    (u v : Fin N → ZMod q × ZMod q) :
    ((blockBasisOp u)ᴴ * blockBasisOp v).trace =
      if u = v then (q : ℂ) ^ N else 0 := by
  dsimp [blockBasisOp]
  rw [piKronecker_conjTranspose, piKronecker_mul, trace_piKronecker]
  simp_rw [trace_conjTranspose_quditBasisOp_mul]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp huv
    exact prod_eq_zero (mem_univ r) (by simp [hr])

/-- Support $\mathrm{supp}(E^{(\ell)}) = \{r \in [N] \mid E_{u_r} \neq \mathbb{I}\}$ of a
single-block basis operator. -/
def blockOpSupport {N q : ℕ} (u : Fin N → ZMod q × ZMod q) : Finset (Fin N) :=
  univ.filter (fun r ↦ u r ≠ 0)

/-- Definitional expansion of `blockOpSupport`. -/
theorem blockOpSupport_def {N q : ℕ} (u : Fin N → ZMod q × ZMod q) :
    blockOpSupport u = univ.filter (fun r ↦ u r ≠ 0) := by rfl

/-- Weight $\mathrm{wt}(E^{(\ell)}) = |\mathrm{supp}(E^{(\ell)})|$ of a single-block basis
operator. -/
def blockOpWeight {N q : ℕ} (u : Fin N → ZMod q × ZMod q) : ℕ :=
  (blockOpSupport u).card

/-- Definitional expansion of `blockOpWeight`. -/
theorem blockOpWeight_def {N q : ℕ} (u : Fin N → ZMod q × ZMod q) :
    blockOpWeight u = (blockOpSupport u).card := by rfl

/-- `blockOpWeight u = 0` iff `u = 0`. -/
@[simp]
theorem blockOpWeight_eq_zero_iff {N q : ℕ} (u : Fin N → ZMod q × ZMod q) :
    blockOpWeight u = 0 ↔ u = 0 := by
  simp [blockOpWeight, blockOpSupport, Finset.filter_eq_empty_iff, funext_iff]

/-- Full $n$-qudit ($n = s N$) tensor-product basis operator
$E_{\boldsymbol{u}} = \bigotimes_{\ell=1}^s E_{u_\ell}^{(\ell)}$ on `BlockCfg s N q`. -/
def errorBasisOp {s N q : ℕ} [NeZero q]
    (u : Fin s → Fin N → ZMod q × ZMod q) :
    Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ :=
  piKronecker (fun ℓ ↦ blockBasisOp (u ℓ))

/-- Definitional expansion of `errorBasisOp`. -/
theorem errorBasisOp_def {s N q : ℕ} [NeZero q] (u : Fin s → Fin N → ZMod q × ZMod q) :
    errorBasisOp u = piKronecker (fun ℓ ↦ blockBasisOp (u ℓ)) := by rfl

/-- At `u = 0`, `errorBasisOp 0 = 1`. -/
@[simp]
theorem errorBasisOp_zero {s N q : ℕ} [NeZero q] :
    errorBasisOp (0 : Fin s → Fin N → ZMod q × ZMod q) = 1 := by
  simp [errorBasisOp, piKronecker_one]

/-- Unitarity of `errorBasisOp`: $E_{\boldsymbol{u}}^\dagger E_{\boldsymbol{u}} = 1$. -/
@[simp]
theorem errorBasisOp_conjTranspose_mul_self {s N q : ℕ} [NeZero q]
    (u : Fin s → Fin N → ZMod q × ZMod q) :
    (errorBasisOp u)ᴴ * errorBasisOp u = 1 := by
  simp [errorBasisOp, piKronecker_conjTranspose, piKronecker_mul, piKronecker_one]

/-- Unitarity of `errorBasisOp`: $E_{\boldsymbol{u}} E_{\boldsymbol{u}}^\dagger = 1$. -/
@[simp]
theorem errorBasisOp_mul_conjTranspose_self {s N q : ℕ} [NeZero q]
    (u : Fin s → Fin N → ZMod q × ZMod q) :
    errorBasisOp u * (errorBasisOp u)ᴴ = 1 := by
  simp [errorBasisOp, piKronecker_conjTranspose, piKronecker_mul, piKronecker_one]

/-- Full $n$-qudit trace orthogonality
$\mathrm{Tr}(E_{\boldsymbol{u}}^\dagger E_{\boldsymbol{v}}) = q^{sN}
\delta_{\boldsymbol{u}, \boldsymbol{v}}$. -/
theorem trace_conjTranspose_errorBasisOp_mul {s N q : ℕ} [NeZero q]
    (u v : Fin s → Fin N → ZMod q × ZMod q) :
    ((errorBasisOp u)ᴴ * errorBasisOp v).trace =
      if u = v then (q : ℂ) ^ (s * N) else 0 := by
  dsimp [errorBasisOp]
  rw [piKronecker_conjTranspose, piKronecker_mul, trace_piKronecker]
  simp_rw [trace_conjTranspose_blockBasisOp_mul]
  by_cases huv : u = v
  · subst huv
    simp [prod_const, ← pow_mul, mul_comm]
  · simp only [huv, ↓reduceIte]
    obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp huv
    exact prod_eq_zero (mem_univ ℓ) (by simp [hℓ])

/-- Blockwise weight profile $\boldsymbol{i} = (\mathrm{wt}(E^{(1)}), \dots,
\mathrm{wt}(E^{(s)})) \in \mathcal{I}_N^s$ of a basis operator. -/
def errorBlockWeight {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) :
    Fin s → Fin (N + 1) :=
  fun ℓ ↦ ⟨blockOpWeight (u ℓ),
    Nat.lt_succ_of_le (le_trans (card_filter_le _ _) (by simp))⟩

/-- Definitional evaluation of `errorBlockWeight`. -/
@[simp]
theorem errorBlockWeight_coe {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) (ℓ : Fin s) :
    (errorBlockWeight u ℓ).1 = blockOpWeight (u ℓ) := by rfl

/-- `errorBlockWeight u = 0` iff `u = 0`. -/
@[simp]
theorem errorBlockWeight_eq_zero_iff {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) :
    errorBlockWeight u = 0 ↔ u = 0 := by
  simp [errorBlockWeight, funext_iff, Fin.ext_iff]

/-- Global support $\mathrm{supp}(E) = \{(\ell, r) \in [s] \times [N] \mid
E_{u_{\ell, r}} \neq \mathbb{I}\}$. -/
def errorOpSupport {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) :
    Finset (Fin s × Fin N) :=
  univ.filter (fun p ↦ u p.1 p.2 ≠ 0)

/-- Definitional expansion of `errorOpSupport`. -/
theorem errorOpSupport_def {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) :
    errorOpSupport u = univ.filter (fun p ↦ u p.1 p.2 ≠ 0) := by rfl

/-- Global weight $\mathrm{wt}(E) = \sum_{\ell=1}^s \mathrm{wt}(E^{(\ell)})$. -/
def errorTotalWeight {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) : ℕ :=
  ∑ ℓ : Fin s, blockOpWeight (u ℓ)

/-- Definitional expansion of `errorTotalWeight`. -/
theorem errorTotalWeight_def {s N q : ℕ} (u : Fin s → Fin N → ZMod q × ZMod q) :
    errorTotalWeight u = ∑ ℓ : Fin s, blockOpWeight (u ℓ) := by rfl

/-- Global detectability of an operator $E$ on a projector $P$: $P E P = C_E P$ for some
$C_E \in \mathbb{C}$. -/
def IsDetectable {Ω : Type*} [Fintype Ω] (P E : Matrix Ω Ω ℂ) : Prop :=
  ∃ c : ℂ, P * E * P = c • P

/-- Definitional characterization of `IsDetectable`. -/
theorem isDetectable_def {Ω : Type*} [Fintype Ω] (P E : Matrix Ω Ω ℂ) :
    IsDetectable P E ↔ ∃ c : ℂ, P * E * P = c • P := by rfl

/-- Global minimum distance condition $d$: every basis operator of weight strictly less than $d$
is detectable on $\mathcal{Q}$. -/
def HasGlobalDistanceAtLeast {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (d : ℕ) : Prop :=
  ∀ u : Fin s → Fin N → ZMod q × ZMod q,
    errorTotalWeight u < d → IsDetectable P (errorBasisOp u)

/-- Definitional characterization of `HasGlobalDistanceAtLeast`. -/
theorem hasGlobalDistanceAtLeast_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ) (d : ℕ) :
    HasGlobalDistanceAtLeast P d ↔
      ∀ u : Fin s → Fin N → ZMod q × ZMod q,
        errorTotalWeight u < d → IsDetectable P (errorBasisOp u) := by rfl

/-- Local block minimum distance condition $\delta^{(\ell)}$ on recovery block $J_\ell$. -/
def HasLocalBlockDistanceAtLeast {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef)
    (ℓ : Fin s) (δℓ : ℕ) : Prop :=
  ∀ uℓ : Fin N → ZMod q × ZMod q,
    blockOpWeight uℓ < δℓ → IsDetectable (localProjector hP ℓ) (blockBasisOp uℓ)

/-- Definitional characterization of `HasLocalBlockDistanceAtLeast`. -/
theorem hasLocalBlockDistanceAtLeast_def {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef)
    (ℓ : Fin s) (δℓ : ℕ) :
    HasLocalBlockDistanceAtLeast hP ℓ δℓ ↔
      ∀ uℓ : Fin N → ZMod q × ZMod q,
        blockOpWeight uℓ < δℓ → IsDetectable (localProjector hP ℓ) (blockBasisOp uℓ) := by rfl

/-- Local distance condition $\delta = \min_\ell \delta^{(\ell)}$: every recovery block $J_\ell$
has local minimum distance at least $\delta$. -/
def HasLocalDistanceAtLeast {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) (δ : ℕ) : Prop :=
  ∀ ℓ : Fin s, HasLocalBlockDistanceAtLeast hP ℓ δ

/-- Definitional characterization of `HasLocalDistanceAtLeast`. -/
theorem hasLocalDistanceAtLeast_def {s N q : ℕ} [NeZero q]
    {P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ} (hP : P.PosSemidef) (δ : ℕ) :
    HasLocalDistanceAtLeast hP δ ↔ ∀ ℓ : Fin s, HasLocalBlockDistanceAtLeast hP ℓ δ := by rfl

/-- Operational erasure correctability on a coordinate subset
$S \subseteq \mathrm{Fin}\; s \times \mathrm{Fin}\; N$: there exists a global CPTP recovery
channel correcting every trace-preserving Kraus channel supported on $S$ on all code states
$\rho \in \mathcal{D}(P)$. -/
def IsErasureCorrectable {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ)
    (S : Finset (Fin s × Fin N)) : Prop :=
  ∃ (m' : ℕ) (Rec : Fin m' → Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ),
    IsKrausFamily Rec ∧
    ∀ (m : ℕ) (K : Fin m → Matrix (S → ZMod q) (S → ZMod q) ℂ),
      IsKrausFamily K →
      ∀ ρ ∈ CodeDensityStates P,
        krausApply Rec (krausApply (fun a ↦ blockSubsetLift S (K a)) ρ) = ρ

/-- Definitional characterization of `IsErasureCorrectable`. -/
theorem isErasureCorrectable_def {s N q : ℕ} [NeZero q]
    (P : Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ)
    (S : Finset (Fin s × Fin N)) :
    IsErasureCorrectable P S ↔
      ∃ (m' : ℕ) (Rec : Fin m' → Matrix (BlockCfg s N q) (BlockCfg s N q) ℂ),
        IsKrausFamily Rec ∧
        ∀ (m : ℕ) (K : Fin m → Matrix (S → ZMod q) (S → ZMod q) ℂ),
          IsKrausFamily K →
          ∀ ρ ∈ CodeDensityStates P,
            krausApply Rec (krausApply (fun a ↦ blockSubsetLift S (K a)) ρ) = ρ := by rfl

end Papers.arxiv_2608_10922

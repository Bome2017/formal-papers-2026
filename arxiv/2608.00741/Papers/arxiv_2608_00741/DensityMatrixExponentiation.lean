module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2608_00741.QuantumOracle

import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled Density Matrix Exponentiation for Quantum Oracle Simulation

This module establishes the self-contained Controlled Density Matrix Exponentiation (DME)
simulation machinery used to prove the sample-to-query lifting theorem for `arXiv:2608.00741`:

1. **Controlled-DME single-step error (`traceDistance_dmeStep_le`)**: for any rank-1 state
   `σ = pureState u`, the controlled partial-swap unitary
   `W_δ = 1 + (cos δ - 1) Π_Q - i sin δ SWAP_Q` approximates `exp(-i δ (σ ⊗ Q))` to trace
   distance at most `3 δ²`.
2. **Full circuit DME simulation (`exists_dme_circuit_sim`)**: repeating
   `L = ⌈36 π² T⌉ + 1` steps per oracle call simulates any `T`-query circuit `C` on
   `householderRefl u hu` to acceptance-probability error `≤ 1 / 12` using
   `K = T * L ≤ 362 T²` copies of `σ = pureState u`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators Kronecker Matrix ComplexConjugate
open Matrix Cslib.Quantum

/-! ### Unitary-to-Matrix Bridge and Projection Trace-Norm Contraction -/

/-- Matrix representation of a linear isometry equivalence `V` on `EuclideanSpace ℂ ι`
in the computational basis `ket`. -/
private noncomputable def unitaryToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (V (ket j)).ofLp i

private theorem unitaryToMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (unitaryToMatrix V *ᵥ ψ.ofLp) i = (V ψ).ofLp i := by
  have h1 : V ψ = ∑ j : ι, ψ.ofLp j • V (ket j) := by
    conv_lhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
  rw [h1, ofLp_sum]
  simp only [Matrix.mulVec, dotProduct, unitaryToMatrix, Matrix.of_apply, ofLp_smul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem unitaryToMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    unitaryToMatrix V ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryToMatrix, Matrix.of_apply,
    Matrix.one_apply]
  have hinner : ∑ x : ι, star ((V (ket j)).ofLp x) * (V (ket k)).ofLp x =
      inner ℂ (V (ket j)) (V (ket k)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change _ = ∑ x : ι, (V (ket k)).ofLp x * star ((V (ket j)).ofLp x)
    refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hinner, V.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ x : ι, (ket k).ofLp x * star ((ket j).ofLp x) = _
  rw [Finset.sum_eq_single k]
  · by_cases hjk : j = k
    · subst hjk; simp [ket_apply]
    · simp [ket_apply, Ne.symm hjk, hjk]
  · intro x _ hxk; simp [ket_apply, hxk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pureState_map_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    pureState (V ψ) = unitaryToMatrix V * pureState ψ * (unitaryToMatrix V)ᴴ := by
  ext i j
  rw [pureState_apply, Matrix.mul_apply]
  have h1 : ∀ k, (unitaryToMatrix V * pureState ψ) i k = (V ψ).ofLp i * star (ψ.ofLp k) := by
    intro k
    rw [Matrix.mul_apply]
    have hmul : ∑ l : ι, unitaryToMatrix V i l * pureState ψ l k =
        (∑ l : ι, unitaryToMatrix V i l * ψ.ofLp l) * star (ψ.ofLp k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [pureState_apply]; ring
    rw [hmul]
    congr 1
    exact unitaryToMatrix_mulVec V ψ i
  simp_rw [h1, Matrix.conjTranspose_apply, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have h2 : ∑ k : ι, star (ψ.ofLp k) * star (unitaryToMatrix V j k) =
      star (∑ k : ι, unitaryToMatrix V j k * ψ.ofLp k) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, mul_comm]
  rw [h2, ← unitaryToMatrix_mulVec V ψ j]; rfl

private theorem traceNorm_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  have hH : ρ.IsHermitian := hρ.posSemidef.1
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have habs : ∀ i, |hH.eigenvalues i| = hH.eigenvalues i := fun i ↦
    abs_of_nonneg (hρ.posSemidef.eigenvalues_nonneg i)
  simp_rw [habs]
  have htr := congrArg Complex.re hH.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at htr
  exact (Finset.sum_congr rfl fun i _ ↦ (Complex.ofReal_re (hH.eigenvalues i)).symm).trans htr.symm

/-- For any unitary matrix `R`, right multiplication preserves `traceNorm`. -/
private theorem traceNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (A * R).traceNorm = A.traceNorm := by
  have h1 : Rᴴ * R = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hR
  have h2 : R * Rᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hR
  have heq : A * R = R * (Rᴴ * A * R) := by
    calc A * R = (R * Rᴴ) * A * R := by rw [h2, Matrix.one_mul]
      _ = R * (Rᴴ * A * R) := by simp only [Matrix.mul_assoc]
  rw [heq, Matrix.traceNorm_isometry_mul h1]
  have hR' : (Rᴴ)ᴴ * Rᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have heq2 : Rᴴ * A * R = Rᴴ * A * (Rᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [heq2, Matrix.traceNorm_isometry_conj hR']

/-- Reflection `2 • P - 1` associated to an orthogonal projection `P` is Hermitian and unitary. -/
private theorem proj_refl_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP_idem : P * P = P) (hP_herm : Pᴴ = P) :
    ((2 : ℂ) • P - 1)ᴴ * ((2 : ℂ) • P - 1) = 1 := by
  have hRh : ((2 : ℂ) • P - 1)ᴴ = (2 : ℂ) • P - 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hP_herm]
    norm_num
  rw [hRh]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP_idem]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Left multiplication by an orthogonal projection contracts `traceNorm`. -/
private theorem traceNorm_proj_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP_idem : P * P = P) (hP_herm : Pᴴ = P) (A : Matrix ι ι ℂ) :
    (P * A).traceNorm ≤ A.traceNorm := by
  let R : Matrix ι ι ℂ := (2 : ℂ) • P - 1
  have hR : Rᴴ * R = 1 := proj_refl_unitary hP_idem hP_herm
  have hPA : P * A = (1 / 2 : ℂ) • (A + R * A) := by
    ext i j
    simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [hPA, Matrix.traceNorm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  have hadd := Matrix.traceNorm_add_le A (R * A)
  rw [Matrix.traceNorm_isometry_mul hR] at hadd
  linarith

/-- Right multiplication by an orthogonal projection contracts `traceNorm`. -/
private theorem traceNorm_mul_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP_idem : P * P = P) (hP_herm : Pᴴ = P) (A : Matrix ι ι ℂ) :
    (A * P).traceNorm ≤ A.traceNorm := by
  let R : Matrix ι ι ℂ := (2 : ℂ) • P - 1
  have hR_mem : R ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact proj_refl_unitary hP_idem hP_herm
  have hAP : A * P = (1 / 2 : ℂ) • (A + A * R) := by
    ext i j
    simp only [R, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [hAP, Matrix.traceNorm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  have hadd := Matrix.traceNorm_add_le A (A * R)
  rw [traceNorm_mul_unitary hR_mem] at hadd
  linarith

/-- Isometry lifting `A ↦ A ⊗ₖ pureState u`. -/
private theorem kronecker_pureState_eq_conj_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {u : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) (A : Matrix ι ι ℂ) :
    ∃ V : Matrix (ι × κ) ι ℂ, Vᴴ * V = 1 ∧ V * A * Vᴴ = A ⊗ₖ pureState u := by
  let V : Matrix (ι × κ) ι ℂ := Matrix.of fun p i' ↦ if p.1 = i' then u.ofLp p.2 else 0
  refine ⟨V, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        have h1 : ∑ k : κ, star (u.ofLp k) * u.ofLp k = inner ℂ u u := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          change _ = ∑ k : κ, u.ofLp k * star (u.ofLp k)
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [h1, inner_self_eq_norm_sq_to_K, hu]; simp
      · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ite_false]
      exact Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        by_cases h1 : i' = i
        · subst h1; simp [hij]
        · simp [h1]
  · ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Matrix.kroneckerMap_apply, pureState_apply]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]; ring
      · intro i' _ hi'; simp [hi'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j' _ hj'; simp [hj'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Tensoring on the right with a pure density matrix `pureState u` preserves `traceNorm`. -/
private theorem traceNorm_kronecker_pureState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {u : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) (A : Matrix ι ι ℂ) :
    (A ⊗ₖ pureState u).traceNorm = A.traceNorm := by
  obtain ⟨V, hV, hconj⟩ := kronecker_pureState_eq_conj_isometry hu A
  rw [← hconj, Matrix.traceNorm_isometry_conj hV]

/-- Tensoring on the right with `pureState u` preserves `traceDistance`. -/
private theorem traceDistance_kronecker_pureState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {u : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (ρ ⊗ₖ pureState u) (σ ⊗ₖ pureState u) = traceDistance ρ σ := by
  unfold traceDistance
  have hsub : ρ ⊗ₖ pureState u - σ ⊗ₖ pureState u = (ρ - σ) ⊗ₖ pureState u := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
  rw [hsub, traceNorm_kronecker_pureState hu]

/-- Reindexing a density matrix preserves `IsDensityMatrix`. -/
private theorem isDensityMatrix_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) := by
  classical
  let U : Matrix κ ι ℂ := Matrix.of fun k i ↦ if e i = k then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h ↦ hij (e.injective h).symm
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : U * ρ * Uᴴ = Matrix.reindex e e ρ := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e.symm l)]
    · simp only [Equiv.apply_symm_apply, ite_true, star_one, mul_one]
      rw [Finset.sum_eq_single (e.symm k)]
      · simp
      · intro i _ hi
        have hne : e i ≠ k := fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have hne : e j ≠ l := fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hconj]
  exact hρ.conj_isometry hU

/-- Kronecker product of density matrices `ρ` and `pureState u` is a density matrix. -/
private theorem isDensityMatrix_kronecker_pureState {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {u : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) :
    IsDensityMatrix (ρ ⊗ₖ pureState u) := by
  classical
  obtain ⟨V, hV, hconj⟩ := kronecker_pureState_eq_conj_isometry hu ρ
  rw [← hconj]
  exact hρ.conj_isometry hV

/-! ### Controlled Density Matrix Exponentiation (1-Step Error `≤ 3 δ²`) -/

/-- Diagonal projection on `OracleMode × W` selecting active oracle calls (`mode ≠ .id`). -/
private def activeModeProj (W : Type*) [DecidableEq W] :
    Matrix (OracleMode × W) (OracleMode × W) ℂ :=
  Matrix.diagonal fun r ↦ if r.1 = OracleMode.id then 0 else 1

private theorem activeModeProj_idem (W : Type*) [Fintype W] [DecidableEq W] :
    activeModeProj W * activeModeProj W = activeModeProj W := by
  simp only [activeModeProj, Matrix.diagonal_mul_diagonal]
  congr 1; funext r; split_ifs <;> simp

private theorem activeModeProj_herm (W : Type*) [DecidableEq W] :
    (activeModeProj W)ᴴ = activeModeProj W := by
  simp only [activeModeProj, Matrix.diagonal_conjTranspose]
  congr 1; funext r; simp only [Pi.star_apply]; split_ifs <;> simp

/-- For a Householder oracle `householderRefl u hu`, `oracleCall` has matrix `1 - 2 (σ ⊗ Q)`. -/
private theorem unitaryToMatrix_oracleCall_householder {S W : Type*}
    [Fintype S] [DecidableEq S] [Fintype W] [DecidableEq W]
    (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1) :
    unitaryToMatrix (oracleCall (W := W) (householderRefl u hu)) =
      (1 : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ) -
        (2 : ℂ) • (pureState u ⊗ₖ activeModeProj W) := by
  ext ⟨s₁, m₁, w₁⟩ ⟨s₂, m₂, w₂⟩
  simp only [unitaryToMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, pureState_apply, activeModeProj,
    Matrix.diagonal_apply, smul_eq_mul, Prod.mk.injEq]
  rw [show ket (s₂, m₂, w₂) = prodState (ket s₂) (ket (m₂, w₂)) from (prodState_ket _ _).symm,
    oracleCall_prodState_ket]
  have hinner : inner ℂ u (ket s₂) = star (u.ofLp s₂) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ x : S, (ket s₂).ofLp x * star (u.ofLp x) = _
    rw [Finset.sum_eq_single s₂]
    · simp [ket_apply]
    · intro x _ hx; simp [ket_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  cases m₂
  · simp only [prodState_apply, ket_apply, Prod.mk.injEq, mul_zero, mul_ite, mul_one]
    by_cases h1 : s₁ = s₂ <;> by_cases h2 : m₁ = OracleMode.id <;> by_cases h3 : w₁ = w₂ <;>
      simp [h1, h2, h3]
  · simp only [prodState_apply, ket_apply, Prod.mk.injEq, householderRefl_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hinner]
    by_cases h2 : m₁ = OracleMode.fwd <;> by_cases h3 : w₁ = w₂ <;> by_cases h1 : s₁ = s₂ <;>
      simp [h1, h2, h3] <;> ring
  · rw [householderRefl_symm]
    simp only [prodState_apply, ket_apply, Prod.mk.injEq, householderRefl_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hinner]
    by_cases h2 : m₁ = OracleMode.inv <;> by_cases h3 : w₁ = w₂ <;> by_cases h1 : s₁ = s₂ <;>
      simp [h1, h2, h3] <;> ring

/-- Controlled SWAP matrix on `(S × (OracleMode × W)) × S`: swaps the two `S` factors whenever
`mode ≠ .id`, and vanishes when `mode = .id`. -/
private def dmeSwap (S W : Type*) [DecidableEq S] [DecidableEq W] :
    Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ :=
  Matrix.of fun ⟨⟨s₁, r⟩, s₂⟩ ⟨⟨s₁', r'⟩, s₂'⟩ ↦
    if r = r' ∧ r.1 ≠ OracleMode.id ∧ s₁ = s₂' ∧ s₂ = s₁' then 1 else 0

/-- Active-mode projection `Π_Q = (1_S ⊗ Q) ⊗ 1_S` on `(S × (OracleMode × W)) × S`. -/
private def dmeProj (S W : Type*) [DecidableEq S] [DecidableEq W] :
    Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ :=
  ((1 : Matrix S S ℂ) ⊗ₖ activeModeProj W) ⊗ₖ (1 : Matrix S S ℂ)

/-- Controlled-DME unitary `W_δ = 1 + (cos δ - 1) Π_Q - i sin δ SWAP_Q`. -/
private noncomputable def dmeUnitary (S W : Type*) [DecidableEq S] [DecidableEq W] (δ : ℝ) :
    Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ :=
  1 + ((Real.cos δ - 1 : ℝ) : ℂ) • dmeProj S W -
    (((Real.sin δ : ℝ) : ℂ) * Complex.I) • dmeSwap S W

private theorem dmeProj_apply {S W : Type*} [DecidableEq S] [DecidableEq W]
    (a b : (S × OracleMode × W) × S) :
    dmeProj S W a b =
      if a.1.2 = b.1.2 ∧ a.1.2.1 ≠ OracleMode.id ∧ a.1.1 = b.1.1 ∧ a.2 = b.2 then 1 else 0 := by
  rcases a with ⟨⟨s₁, r₁⟩, s₂⟩
  rcases b with ⟨⟨s₁', r₁'⟩, s₂'⟩
  simp only [dmeProj, Matrix.kroneckerMap_apply, Matrix.one_apply, activeModeProj,
    Matrix.diagonal_apply]
  by_cases hr : r₁ = r₁' <;> by_cases hm : r₁.1 = OracleMode.id <;>
    by_cases h1 : s₁ = s₁' <;> by_cases h2 : s₂ = s₂' <;> simp [hr, hm, h1, h2]

private theorem dmeProj_idem {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] : dmeProj S W * dmeProj S W = dmeProj S W := by
  ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
  rw [Matrix.mul_apply, dmeProj_apply]
  rw [Finset.sum_eq_single ((s₁, r₁), s₂)]
  · simp only [dmeProj_apply]
    by_cases h : r₁ = r₁' ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = s₁' ∧ s₂ = s₂'
    · rcases h with ⟨rfl, hm, rfl, rfl⟩; simp [hm]
    · by_cases hm : r₁.1 = OracleMode.id <;> simp [hm]
  · intro ⟨⟨t₁, rt⟩, t₂⟩ _ hne
    simp only [dmeProj_apply]
    by_cases h : r₁ = rt ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = t₁ ∧ s₂ = t₂
    · exfalso; apply hne; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem dmeProj_herm {S W : Type*} [DecidableEq S] [DecidableEq W] :
    (dmeProj S W)ᴴ = dmeProj S W := by
  ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
  simp only [Matrix.conjTranspose_apply, dmeProj_apply]
  by_cases h : r₁' = r₁ ∧ r₁'.1 ≠ OracleMode.id ∧ s₁' = s₁ ∧ s₂' = s₂
  · rcases h with ⟨rfl, hm, rfl, rfl⟩; simp [hm]
  · have h' : ¬ (r₁ = r₁' ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = s₁' ∧ s₂ = s₂') := by
      intro ⟨h1, h2, h3, h4⟩; exact h ⟨h1.symm, h1 ▸ h2, h3.symm, h4.symm⟩
    simp [h, h']

private theorem dmeSwap_herm {S W : Type*} [DecidableEq S] [DecidableEq W] :
    (dmeSwap S W)ᴴ = dmeSwap S W := by
  ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
  simp only [Matrix.conjTranspose_apply, dmeSwap, Matrix.of_apply]
  by_cases h : r₁' = r₁ ∧ r₁'.1 ≠ OracleMode.id ∧ s₁' = s₂ ∧ s₂' = s₁
  · rcases h with ⟨rfl, hm, rfl, rfl⟩; simp [hm]
  · have h' : ¬ (r₁ = r₁' ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = s₂' ∧ s₂ = s₁') := by
      intro ⟨h1, h2, h3, h4⟩; exact h ⟨h1.symm, h1 ▸ h2, h4.symm, h3.symm⟩
    simp [h, h']

private theorem dmeSwap_mul_dmeSwap {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] : dmeSwap S W * dmeSwap S W = dmeProj S W := by
  ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
  rw [Matrix.mul_apply, dmeProj_apply]
  rw [Finset.sum_eq_single ((s₂, r₁), s₁)]
  · simp only [dmeSwap, Matrix.of_apply]
    by_cases h1 : r₁ = r₁' <;> by_cases h2 : r₁.1 = OracleMode.id <;>
      by_cases h3 : s₁ = s₁' <;> by_cases h4 : s₂ = s₂' <;> simp [h1, h2, h3, h4]
  · intro ⟨⟨t₁, rt⟩, t₂⟩ _ hne
    simp only [dmeSwap, Matrix.of_apply]
    by_cases h : r₁ = rt ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = t₂ ∧ s₂ = t₁
    · exfalso; apply hne; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem dmeProj_mul_dmeSwap {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] : dmeProj S W * dmeSwap S W = dmeSwap S W := by
  ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ((s₁, r₁), s₂)]
  · simp only [dmeProj_apply, dmeSwap, Matrix.of_apply]
    by_cases h : r₁ = r₁' ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = s₂' ∧ s₂ = s₁'
    · rcases h with ⟨rfl, hm, rfl, rfl⟩; simp [hm]
    · by_cases hm : r₁.1 = OracleMode.id <;> simp [hm]
  · intro ⟨⟨t₁, rt⟩, t₂⟩ _ hne
    simp only [dmeProj_apply]
    by_cases h : r₁ = rt ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = t₁ ∧ s₂ = t₂
    · exfalso; apply hne; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl
    · simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem dmeSwap_mul_dmeProj {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] : dmeSwap S W * dmeProj S W = dmeSwap S W := by
  have h := congrArg Matrix.conjTranspose (dmeProj_mul_dmeSwap (S := S) (W := W))
  rwa [Matrix.conjTranspose_mul, dmeSwap_herm, dmeProj_herm] at h

private theorem dmeUnitary_mem_unitaryGroup {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) :
    dmeUnitary S W δ ∈ Matrix.unitaryGroup ((S × OracleMode × W) × S) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hWh : (dmeUnitary S W δ)ᴴ =
      1 + ((Real.cos δ - 1 : ℝ) : ℂ) • dmeProj S W +
        (((Real.sin δ : ℝ) : ℂ) * Complex.I) • dmeSwap S W := by
    simp only [dmeUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, dmeProj_herm, dmeSwap_herm,
      Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hWh]
  set c : ℂ := ((Real.cos δ - 1 : ℝ) : ℂ)
  set s : ℂ := ((Real.sin δ : ℝ) : ℂ) * Complex.I
  have hcs : 2 * c + c * c - s * s = 0 := by
    have hsc : (Real.cos δ : ℂ) ^ 2 + (Real.sin δ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq δ
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [c, s, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination hsc - (Real.sin δ : ℂ) ^ 2 * hI2
  simp only [dmeUnitary, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    dmeProj_idem, dmeSwap_mul_dmeSwap, dmeProj_mul_dmeSwap, dmeSwap_mul_dmeProj]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination dmeProj S W a b * hcs

/-- Single-step controlled-DME channel on `H × S → H` (`H = S × OracleMode × W`). -/
private noncomputable def dmeStep {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ)
    (τ : Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ) :
    Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ :=
  partialTraceRight (dmeUnitary S W δ * τ * (dmeUnitary S W δ)ᴴ)

private theorem isDensityMatrix_dmeStep {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ)
    {τ : Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ}
    (hτ : IsDensityMatrix τ) : IsDensityMatrix (dmeStep δ τ) :=
  (hτ.conj_unitary (dmeUnitary_mem_unitaryGroup δ)).partialTraceRight

private theorem traceDistance_dmeStep_le_input {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ)
    (τ₁ τ₂ : Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ) :
    traceDistance (dmeStep δ τ₁) (dmeStep δ τ₂) ≤ traceDistance τ₁ τ₂ :=
  (traceDistance_partialTraceRight_le _ _).trans_eq
    (traceDistance_conj_unitary (dmeUnitary_mem_unitaryGroup δ) τ₁ τ₂)

/-- Target small-angle unitary `U_δ = 1 + (exp(-i δ) - 1) (σ ⊗ Q)` on `H = S × OracleMode × W`. -/
private noncomputable def dmeTargetUnitary {S W : Type*} [DecidableEq S] [DecidableEq W]
    (u : EuclideanSpace ℂ S) (δ : ℝ) :
    Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ :=
  1 + (Complex.exp (-((δ : ℂ) * Complex.I)) - 1) • (pureState u ⊗ₖ activeModeProj W)

private theorem sigmaProj_idem {S W : Type*} [Fintype S] [Fintype W] [DecidableEq W]
    {u : EuclideanSpace ℂ S} (hu : ‖u‖ = 1) :
    (pureState u ⊗ₖ activeModeProj W) * (pureState u ⊗ₖ activeModeProj W) =
      pureState u ⊗ₖ activeModeProj W := by
  rw [← Matrix.mul_kronecker_mul, activeModeProj_idem]
  congr 1
  ext s₁ s₂
  rw [Matrix.mul_apply, pureState_apply]
  have h1 : ∑ k : S, pureState u s₁ k * pureState u k s₂ =
      u.ofLp s₁ * (∑ k : S, star (u.ofLp k) * u.ofLp k) * star (u.ofLp s₂) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pureState_apply, pureState_apply]; ring
  rw [h1]
  have hnorm : ∑ k : S, star (u.ofLp k) * u.ofLp k = 1 := by
    have h2 : ∑ k : S, star (u.ofLp k) * u.ofLp k = inner ℂ u u := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change _ = ∑ k : S, u.ofLp k * star (u.ofLp k)
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [h2, inner_self_eq_norm_sq_to_K, hu]; simp
  rw [hnorm, mul_one]

private theorem sigmaProj_herm {S W : Type*} [DecidableEq W]
    (u : EuclideanSpace ℂ S) :
    (pureState u ⊗ₖ activeModeProj W)ᴴ = pureState u ⊗ₖ activeModeProj W := by
  ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, pureState_apply,
    activeModeProj, Matrix.diagonal_apply, star_mul, star_star]
  by_cases hr : r₁ = r₂
  · subst hr; split_ifs <;> simp [mul_comm]
  · simp [hr, Ne.symm hr]

private theorem dmeTargetUnitary_mul {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {u : EuclideanSpace ℂ S} (hu : ‖u‖ = 1) (δ₁ δ₂ : ℝ) :
    dmeTargetUnitary (W := W) u δ₁ * dmeTargetUnitary u δ₂ = dmeTargetUnitary u (δ₁ + δ₂) := by
  simp only [dmeTargetUnitary, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, sigmaProj_idem hu]
  have h1 : Complex.exp (-(((δ₁ + δ₂ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((δ₁ : ℂ) * Complex.I)) * Complex.exp (-((δ₂ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1]
  ring

private theorem dmeTargetUnitary_pow {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {u : EuclideanSpace ℂ S} (hu : ‖u‖ = 1) (δ : ℝ) (L : ℕ) :
    (dmeTargetUnitary (W := W) u δ) ^ L = dmeTargetUnitary u ((L : ℝ) * δ) := by
  induction L with
  | zero =>
    simp [dmeTargetUnitary]
  | succ L ih =>
    rw [pow_succ, ih, dmeTargetUnitary_mul hu]
    congr 1; push_cast; ring

private theorem dmeTargetUnitary_mem_unitaryGroup {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {u : EuclideanSpace ℂ S} (hu : ‖u‖ = 1) (δ : ℝ) :
    dmeTargetUnitary (W := W) u δ ∈ Matrix.unitaryGroup (S × OracleMode × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hconj : (dmeTargetUnitary (W := W) u δ)ᴴ = dmeTargetUnitary u (-δ) := by
    simp only [dmeTargetUnitary, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, sigmaProj_herm]
    congr 2
    rw [Complex.star_def, map_sub, map_one, ← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [hconj, dmeTargetUnitary_mul hu, neg_add_cancel]
  simp [dmeTargetUnitary]

private theorem dmeTargetUnitary_pi {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1) :
    dmeTargetUnitary (W := W) u Real.pi =
      unitaryToMatrix (oracleCall (W := W) (householderRefl u hu)) := by
  rw [unitaryToMatrix_oracleCall_householder, dmeTargetUnitary]
  have hpi : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hpi]
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Key partial-trace identities for the controlled-SWAP DME expansion. -/
private theorem partialTraceRight_dmeSwap_mul {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {u : EuclideanSpace ℂ S} (ρ : Matrix (S × OracleMode × W)
      (S × OracleMode × W) ℂ) :
    partialTraceRight (dmeSwap S W * (ρ ⊗ₖ pureState u)) =
      (pureState u ⊗ₖ activeModeProj W) * ρ := by
  ext ⟨s₁, r₁⟩ ⟨s₁', r₁'⟩
  rw [partialTraceRight_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, dmeSwap, Matrix.of_apply, Matrix.kroneckerMap_apply,
    pureState_apply, activeModeProj, Matrix.diagonal_apply]
  have hL : ∀ s₂ : S,
      ∑ x : (S × OracleMode × W) × S,
        (if r₁ = x.1.2 ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = x.2 ∧ s₂ = x.1.1 then (1 : ℂ) else 0) *
          (ρ x.1 (s₁', r₁') * (u.ofLp x.2 * star (u.ofLp s₂))) =
      if r₁.1 ≠ OracleMode.id then
        (u.ofLp s₁ * star (u.ofLp s₂)) * ρ (s₂, r₁) (s₁', r₁') else 0 := fun s₂ ↦ by
    rw [Finset.sum_eq_single ((s₂, r₁), s₁)]
    · by_cases hm : r₁.1 = OracleMode.id
      · simp [hm]
      · simp [hm]; ring
    · intro ⟨⟨t₁, rt⟩, t₂⟩ _ hne
      by_cases h : r₁ = rt ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = t₂ ∧ s₂ = t₁
      · exfalso; apply hne; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl
      · simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hL]
  rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext s₂
    rw [Finset.sum_eq_single r₁
      (fun r _ hr ↦ by simp [Ne.symm hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  by_cases hm : r₁.1 = OracleMode.id <;> simp [hm]

private theorem partialTraceRight_mul_dmeSwap {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {u : EuclideanSpace ℂ S} (ρ : Matrix (S × OracleMode × W)
      (S × OracleMode × W) ℂ) :
    partialTraceRight ((ρ ⊗ₖ pureState u) * dmeSwap S W) =
      ρ * (pureState u ⊗ₖ activeModeProj W) := by
  ext ⟨s₁, r₁⟩ ⟨s₁', r₁'⟩
  rw [partialTraceRight_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, dmeSwap, Matrix.of_apply, Matrix.kroneckerMap_apply,
    pureState_apply, activeModeProj, Matrix.diagonal_apply]
  have hL : ∀ s₂ : S,
      ∑ x : (S × OracleMode × W) × S,
        (ρ (s₁, r₁) x.1 * (u.ofLp s₂ * star (u.ofLp x.2))) *
          (if x.1.2 = r₁' ∧ x.1.2.1 ≠ OracleMode.id ∧ x.1.1 = s₂ ∧ x.2 = s₁'
           then (1 : ℂ) else 0) =
      if r₁'.1 ≠ OracleMode.id then
        ρ (s₁, r₁) (s₂, r₁') * (u.ofLp s₂ * star (u.ofLp s₁')) else 0 := fun s₂ ↦ by
    rw [Finset.sum_eq_single ((s₂, r₁'), s₁')]
    · by_cases hm : r₁'.1 = OracleMode.id
      · simp [hm]
      · simp [hm]
    · intro ⟨⟨t₁, rt⟩, t₂⟩ _ hne
      by_cases h : rt = r₁' ∧ rt.1 ≠ OracleMode.id ∧ t₁ = s₂ ∧ t₂ = s₁'
      · exfalso; apply hne; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl
      · simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hL]
  rw [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext s₂
    rw [Finset.sum_eq_single r₁'
      (fun r _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  by_cases hm : r₁'.1 = OracleMode.id <;> simp [hm]

/-- **Core Controlled-DME Error Bound**: for every density matrix `ρ`, unit vector `u`, and
angle `δ ∈ ℝ`, `traceDistance (dmeStep δ (ρ ⊗ₖ pureState u)) (U_δ ρ U_δᴴ) ≤ 3 δ²`. -/
private theorem traceDistance_dmeStep_le {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {ρ : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ}
    (hρ : IsDensityMatrix ρ) {u : EuclideanSpace ℂ S} (hu : ‖u‖ = 1) (δ : ℝ) :
    traceDistance (dmeStep δ (ρ ⊗ₖ pureState u))
      (dmeTargetUnitary u δ * ρ * (dmeTargetUnitary u δ)ᴴ) ≤ 3 * δ ^ 2 := by
  let B : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ :=
    (1 : Matrix S S ℂ) ⊗ₖ activeModeProj W
  let Pσ : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ :=
    pureState u ⊗ₖ activeModeProj W
  have hB_idem : B * B = B := by
    simp only [B, ← Matrix.mul_kronecker_mul, Matrix.one_mul, activeModeProj_idem]
  have hB_herm : Bᴴ = B := by
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    simp only [B, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      activeModeProj, Matrix.diagonal_apply]
    by_cases hs : s₁ = s₂ <;> by_cases hr : r₁ = r₂
    · subst hs hr; split_ifs <;> simp
    · simp [hr, Ne.symm hr]
    · simp [hs, Ne.symm hs]
    · simp [hs, Ne.symm hs]
  have hPσ_idem : Pσ * Pσ = Pσ := sigmaProj_idem hu
  have hPσ_herm : Pσᴴ = Pσ := sigmaProj_herm u
  have hσ_tr : (pureState u).trace = 1 := by rw [trace_pureState, hu]; simp
  have hpt_id : partialTraceRight (ρ ⊗ₖ pureState u) = ρ := by
    rw [partialTraceRight_kronecker, hσ_tr, one_smul]
  have hpt_P_left : partialTraceRight (dmeProj S W * (ρ ⊗ₖ pureState u)) = B * ρ := by
    rw [dmeProj, partialTraceRight_kronecker_one_mul, hpt_id]
  have hpt_P_right : partialTraceRight ((ρ ⊗ₖ pureState u) * dmeProj S W) = ρ * B := by
    rw [dmeProj, partialTraceRight_mul_kronecker_one, hpt_id]
  have hpt_PP : partialTraceRight (dmeProj S W * (ρ ⊗ₖ pureState u) * dmeProj S W) = B * ρ * B := by
    rw [dmeProj, partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul, hpt_id]
  have hpt_SP :
      partialTraceRight (dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeProj S W) = Pσ * ρ * B := by
    rw [dmeProj, partialTraceRight_mul_kronecker_one, partialTraceRight_dmeSwap_mul]
  have hpt_PS :
      partialTraceRight (dmeProj S W * (ρ ⊗ₖ pureState u) * dmeSwap S W) = B * ρ * Pσ := by
    rw [dmeProj, Matrix.mul_assoc, partialTraceRight_kronecker_one_mul,
      partialTraceRight_mul_dmeSwap, Matrix.mul_assoc]
  set c : ℂ := ((Real.cos δ - 1 : ℝ) : ℂ)
  set s : ℂ := ((Real.sin δ : ℝ) : ℂ) * Complex.I
  set τ_sw : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ :=
    partialTraceRight (dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeSwap S W)
  have hWh : (dmeUnitary S W δ)ᴴ = 1 + c • dmeProj S W + s • dmeSwap S W := by
    simp only [dmeUnitary, c, s, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, dmeProj_herm, dmeSwap_herm,
      Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hLHS : dmeStep δ (ρ ⊗ₖ pureState u) =
      ρ + c • (B * ρ + ρ * B) + (c * c) • (B * ρ * B) -
        s • (Pσ * ρ - ρ * Pσ) - (s * c) • (Pσ * ρ * B - B * ρ * Pσ) -
        (s * s) • τ_sw := by
    unfold dmeStep
    rw [hWh]
    have hexp : dmeUnitary S W δ * (ρ ⊗ₖ pureState u) *
          (1 + c • dmeProj S W + s • dmeSwap S W) =
        (ρ ⊗ₖ pureState u) +
          c • (dmeProj S W * (ρ ⊗ₖ pureState u) + (ρ ⊗ₖ pureState u) * dmeProj S W) +
          (c * c) • (dmeProj S W * (ρ ⊗ₖ pureState u) * dmeProj S W) -
          s • (dmeSwap S W * (ρ ⊗ₖ pureState u) - (ρ ⊗ₖ pureState u) * dmeSwap S W) -
          (s * c) • (dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeProj S W -
            dmeProj S W * (ρ ⊗ₖ pureState u) * dmeSwap S W) -
          (s * s) • (dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeSwap S W) := by
      simp only [dmeUnitary, c, s, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hpt_neg : ∀ A : Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ,
        partialTraceRight (-A) = -partialTraceRight A := fun A ↦ by
      rw [← neg_one_smul ℂ A, partialTraceRight_smul, neg_one_smul]
    rw [hexp]
    simp only [sub_eq_add_neg, ← neg_smul, partialTraceRight_add, partialTraceRight_smul, hpt_neg,
      hpt_id, hpt_P_left, hpt_P_right, hpt_PP, hpt_SP, hpt_PS,
      partialTraceRight_dmeSwap_mul, partialTraceRight_mul_dmeSwap, τ_sw, Pσ]
  have hRHS : dmeTargetUnitary u δ * ρ * (dmeTargetUnitary u δ)ᴴ =
      ρ - s • (Pσ * ρ - ρ * Pσ) + c • (Pσ * ρ + ρ * Pσ - (2 : ℂ) • (Pσ * ρ * Pσ)) := by
    have hexp1 : Complex.exp (-((δ : ℂ) * Complex.I)) - 1 = c - s := by
      rw [show -((δ : ℂ) * Complex.I) = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [c, s, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]; ring
    have hexp2 : star (Complex.exp (-((δ : ℂ) * Complex.I)) - 1) = c + s := by
      rw [hexp1, Complex.star_def, map_sub]
      simp only [c, s, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hUh : (dmeTargetUnitary (W := W) u δ)ᴴ = 1 + (c + s) • Pσ := by
      simp only [dmeTargetUnitary, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, hPσ_herm, hexp2, Pσ]
    have hU : dmeTargetUnitary (W := W) u δ = 1 + (c - s) • Pσ := by
      simp only [dmeTargetUnitary, hexp1, Pσ]
    have hcs2 : (c - s) * (c + s) = -(2 : ℂ) * c := by
      have hsc : (Real.cos δ : ℂ) ^ 2 + (Real.sin δ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq δ
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [c, s, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination hsc - (Real.sin δ : ℂ) ^ 2 * hI2
    rw [hUh, hU]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (Pσ * ρ * Pσ) a b * hcs2
  have hdiff : dmeStep δ (ρ ⊗ₖ pureState u) -
        dmeTargetUnitary u δ * ρ * (dmeTargetUnitary u δ)ᴴ =
      c • (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)) +
        (c * c) • (B * ρ * B) + (-(s * c)) • (Pσ * ρ * B - B * ρ * Pσ) +
        (-(s * s)) • τ_sw := by
    rw [hLHS, hRHS]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hρ1 : ρ.traceNorm = 1 := traceNorm_of_isDensityMatrix hρ
  have hBρ : (B * ρ).traceNorm ≤ 1 := (traceNorm_proj_mul_le hB_idem hB_herm ρ).trans_eq hρ1
  have hρB : (ρ * B).traceNorm ≤ 1 := (traceNorm_mul_proj_le hB_idem hB_herm ρ).trans_eq hρ1
  have hPσρ : (Pσ * ρ).traceNorm ≤ 1 := (traceNorm_proj_mul_le hPσ_idem hPσ_herm ρ).trans_eq hρ1
  have hρPσ : (ρ * Pσ).traceNorm ≤ 1 := (traceNorm_mul_proj_le hPσ_idem hPσ_herm ρ).trans_eq hρ1
  have hPσρPσ : (Pσ * ρ * Pσ).traceNorm ≤ 1 :=
    (traceNorm_mul_proj_le hPσ_idem hPσ_herm (Pσ * ρ)).trans hPσρ
  have hBρB : (B * ρ * B).traceNorm ≤ 1 :=
    (traceNorm_mul_proj_le hB_idem hB_herm (B * ρ)).trans hBρ
  have hPσρB : (Pσ * ρ * B).traceNorm ≤ 1 :=
    (traceNorm_mul_proj_le hB_idem hB_herm (Pσ * ρ)).trans hPσρ
  have hBρPσ : (B * ρ * Pσ).traceNorm ≤ 1 :=
    (traceNorm_mul_proj_le hPσ_idem hPσ_herm (B * ρ)).trans hBρ
  have hτ_sw : τ_sw.traceNorm ≤ 1 := by
    let eSwap : ((S × OracleMode × W) × S) ≃ ((S × OracleMode × W) × S) :=
      { toFun := fun ⟨⟨s₁, r⟩, s₂⟩ ↦ ((s₂, r), s₁)
        invFun := fun ⟨⟨s₁, r⟩, s₂⟩ ↦ ((s₂, r), s₁)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let Sfull : Matrix ((S × OracleMode × W) × S) ((S × OracleMode × W) × S) ℂ :=
      Matrix.of fun a b ↦ if eSwap a = b then 1 else 0
    have hSfull_unit : Sfullᴴ * Sfull = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Sfull, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (eSwap a)]
      · by_cases hab : a = b
        · subst hab; simp [eSwap]
        · simp [hab, eSwap]
      · intro x _ hx
        have hne : eSwap x ≠ a := fun h ↦ hx (by rw [← h]; rcases x with ⟨⟨_, _⟩, _⟩; rfl)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hSfull_herm : Sfullᴴ = Sfull := by
      ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
      simp only [Matrix.conjTranspose_apply, Sfull, Matrix.of_apply, eSwap, Equiv.coe_fn_mk,
        Prod.mk.injEq, and_assoc]
      by_cases h : s₂' = s₁ ∧ r₁' = r₁ ∧ s₁' = s₂
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · have h' : ¬ (s₂ = s₁' ∧ r₁ = r₁' ∧ s₁ = s₂') := by
          intro ⟨h1, h2, h3⟩; exact h ⟨h3.symm, h2.symm, h1.symm⟩
        simp [h, h']
    have hsw_fac : dmeSwap S W = dmeProj S W * Sfull := by
      ext ⟨⟨s₁, r₁⟩, s₂⟩ ⟨⟨s₁', r₁'⟩, s₂'⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single ((s₁, r₁), s₂)]
      · simp only [dmeSwap, dmeProj_apply, Sfull, Matrix.of_apply, eSwap, Equiv.coe_fn_mk,
          Prod.mk.injEq]
        by_cases h1 : r₁ = r₁' <;> by_cases h2 : r₁.1 = OracleMode.id <;>
          by_cases h3 : s₁ = s₂' <;> by_cases h4 : s₂ = s₁' <;> simp [h1, h2, h3, h4]
      · intro ⟨⟨t₁, rt⟩, t₂⟩ _ hne
        simp only [dmeProj_apply]
        by_cases h : r₁ = rt ∧ r₁.1 ≠ OracleMode.id ∧ s₁ = t₁ ∧ s₂ = t₂
        · exfalso; apply hne; rcases h with ⟨rfl, _, rfl, rfl⟩; rfl
        · simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsw_fac' : dmeSwap S W = Sfull * dmeProj S W := by
      have h := congrArg Matrix.conjTranspose hsw_fac
      rwa [dmeSwap_herm, Matrix.conjTranspose_mul, hSfull_herm, dmeProj_herm] at h
    calc τ_sw.traceNorm
        ≤ (dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeSwap S W).traceNorm :=
          traceNorm_partialTraceRight_le _
      _ = (dmeProj S W * (Sfull * (ρ ⊗ₖ pureState u) * Sfullᴴ) * dmeProj S W).traceNorm := by
          have heq : dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeSwap S W =
              dmeProj S W * (Sfull * (ρ ⊗ₖ pureState u) * Sfullᴴ) * dmeProj S W := by
            calc dmeSwap S W * (ρ ⊗ₖ pureState u) * dmeSwap S W
                = (dmeProj S W * Sfull) * (ρ ⊗ₖ pureState u) * (Sfull * dmeProj S W) := by
                  rw [← hsw_fac, ← hsw_fac']
              _ = dmeProj S W * (Sfull * (ρ ⊗ₖ pureState u) * Sfullᴴ) * dmeProj S W := by
                  rw [hSfull_herm]; simp only [Matrix.mul_assoc]
          rw [heq]
      _ ≤ (Sfull * (ρ ⊗ₖ pureState u) * Sfullᴴ).traceNorm :=
          (traceNorm_mul_proj_le dmeProj_idem dmeProj_herm _).trans
            (traceNorm_proj_mul_le dmeProj_idem dmeProj_herm _)
      _ = (ρ ⊗ₖ pureState u).traceNorm := Matrix.traceNorm_isometry_conj hSfull_unit _
      _ = ρ.traceNorm := traceNorm_kronecker_pureState hu ρ
      _ = 1 := hρ1
  have hc_le_sq : ‖c‖ ≤ δ ^ 2 / 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
    have h2 : Real.cos δ ≤ 1 := Real.cos_le_one δ
    rw [abs_le]; constructor <;> linarith
  have hc_le_two : ‖c‖ ≤ 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos δ, Real.cos_le_one δ]
  have hs_le_abs : ‖s‖ ≤ |δ| := by
    simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Real.abs_sin_le_abs
  have hs_le_one : ‖s‖ ≤ 1 := by
    simp only [s, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Real.abs_sin_le_one δ
  have ht1 : (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)).traceNorm ≤ 6 := by
    have hsub1 : (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ).traceNorm ≤ 4 := by
      have ha := Matrix.traceNorm_add_le (B * ρ + ρ * B + -(Pσ * ρ)) (-(ρ * Pσ))
      have hb := Matrix.traceNorm_add_le (B * ρ + ρ * B) (-(Pσ * ρ))
      have hc := Matrix.traceNorm_add_le (B * ρ) (ρ * B)
      rw [Matrix.traceNorm_neg] at ha hb
      have h1 : B * ρ + ρ * B - Pσ * ρ - ρ * Pσ =
          (B * ρ + ρ * B + -(Pσ * ρ)) + -(ρ * Pσ) := by abel
      rw [h1]; linarith
    have h2Pσ : ((2 : ℂ) • (Pσ * ρ * Pσ)).traceNorm ≤ 2 := by
      rw [Matrix.traceNorm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    exact (Matrix.traceNorm_add_le _ _).trans (by linarith)
  have ht3 : (Pσ * ρ * B - B * ρ * Pσ).traceNorm ≤ 2 := by
    rw [sub_eq_add_neg]
    exact (Matrix.traceNorm_add_le _ _).trans (by rw [Matrix.traceNorm_neg]; linarith)
  unfold traceDistance
  rw [hdiff]
  have hnorm_sum : (c • (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)) +
        (c * c) • (B * ρ * B) + (-(s * c)) • (Pσ * ρ * B - B * ρ * Pσ) +
        (-(s * s)) • τ_sw).traceNorm ≤ 6 * δ ^ 2 := by
    have h1 := Matrix.traceNorm_add_le
      (c • (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)) +
        (c * c) • (B * ρ * B) + (-(s * c)) • (Pσ * ρ * B - B * ρ * Pσ))
      ((-(s * s)) • τ_sw)
    have h2 := Matrix.traceNorm_add_le
      (c • (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)) + (c * c) • (B * ρ * B))
      ((-(s * c)) • (Pσ * ρ * B - B * ρ * Pσ))
    have h3 := Matrix.traceNorm_add_le
      (c • (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)))
      ((c * c) • (B * ρ * B))
    simp only [Matrix.traceNorm_smul, norm_neg, norm_mul] at h1 h2 h3
    have hb1 : ‖c‖ * (B * ρ + ρ * B - Pσ * ρ - ρ * Pσ + (2 : ℂ) • (Pσ * ρ * Pσ)).traceNorm ≤
        3 * δ ^ 2 := by
      calc ‖c‖ * _ ≤ (δ ^ 2 / 2) * 6 :=
            mul_le_mul hc_le_sq ht1 (Matrix.traceNorm_nonneg _) (by positivity)
        _ = 3 * δ ^ 2 := by ring
    have hb2 : ‖c‖ * ‖c‖ * (B * ρ * B).traceNorm ≤ δ ^ 2 := by
      have hcc : ‖c‖ * ‖c‖ ≤ 2 * (δ ^ 2 / 2) :=
        mul_le_mul hc_le_two hc_le_sq (norm_nonneg _) (by norm_num)
      calc ‖c‖ * ‖c‖ * (B * ρ * B).traceNorm ≤ (2 * (δ ^ 2 / 2)) * 1 :=
            mul_le_mul hcc hBρB (Matrix.traceNorm_nonneg _) (by positivity)
        _ = δ ^ 2 := by ring
    have hb3 : ‖s‖ * ‖c‖ * (Pσ * ρ * B - B * ρ * Pσ).traceNorm ≤ δ ^ 2 := by
      have hsc : ‖s‖ * ‖c‖ ≤ 1 * (δ ^ 2 / 2) :=
        mul_le_mul hs_le_one hc_le_sq (norm_nonneg _) zero_le_one
      calc ‖s‖ * ‖c‖ * (Pσ * ρ * B - B * ρ * Pσ).traceNorm ≤ (1 * (δ ^ 2 / 2)) * 2 :=
            mul_le_mul hsc ht3 (Matrix.traceNorm_nonneg _) (by positivity)
        _ = δ ^ 2 := by ring
    have hb4 : ‖s‖ * ‖s‖ * τ_sw.traceNorm ≤ δ ^ 2 := by
      have hss : ‖s‖ * ‖s‖ ≤ δ ^ 2 := by nlinarith [sq_abs δ, norm_nonneg s]
      calc ‖s‖ * ‖s‖ * τ_sw.traceNorm ≤ δ ^ 2 * 1 :=
            mul_le_mul hss hτ_sw (Matrix.traceNorm_nonneg _) (sq_nonneg δ)
        _ = δ ^ 2 := mul_one _
    linarith
  linarith

/-! ### Multi-Step Recursive DME Channel & Full Circuit Approximation -/

/-- `k`-fold tensor power vector `u^{⊗ k}` in `EuclideanSpace ℂ (Fin k → S)`. -/
noncomputable def tensorPowVec {S : Type*} (u : EuclideanSpace ℂ S) (k : ℕ) :
    EuclideanSpace ℂ (Fin k → S) :=
  WithLp.toLp 2 fun f ↦ ∏ t : Fin k, u.ofLp (f t)

/-- Coordinate formula for `tensorPowVec`. -/
theorem tensorPowVec_apply {S : Type*} (u : EuclideanSpace ℂ S) (k : ℕ)
    (f : Fin k → S) :
    (tensorPowVec u k).ofLp f = ∏ t : Fin k, u.ofLp (f t) := by
  rfl

/-- `tensorPowVec u k` is a unit vector whenever `u` is a unit vector. -/
theorem tensorPowVec_norm {S : Type*} [Fintype S] {u : EuclideanSpace ℂ S} (hu : ‖u‖ = 1)
    (k : ℕ) : ‖tensorPowVec u k‖ = 1 := by
  have hsq : ‖tensorPowVec u k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hprod : ∀ f : Fin k → S,
        ‖(tensorPowVec u k).ofLp f‖ ^ 2 = ∏ t : Fin k, ‖u.ofLp (f t)‖ ^ 2 :=
      fun f ↦ by simp only [tensorPowVec_apply, norm_prod, Finset.prod_pow]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (s : S) ↦ ‖u.ofLp s‖ ^ 2)]
    have h1 : ∑ s : S, ‖u.ofLp s‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
    simp [h1]
  nlinarith [norm_nonneg (tensorPowVec u k)]

/-- Single-copy consumption step on `H × (Fin (k + 1) → S) → H × (Fin k → S)`. -/
private noncomputable def dmeConsumeHead {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) (k : ℕ)
    (V : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ)
    (τ : Matrix ((S × OracleMode × W) × (Fin (k + 1) → S))
      ((S × OracleMode × W) × (Fin (k + 1) → S)) ℂ) :
    Matrix ((S × OracleMode × W) × (Fin k → S)) ((S × OracleMode × W) × (Fin k → S)) ℂ :=
  let H := S × OracleMode × W
  let e1 : (H × (Fin (k + 1) → S)) ≃ ((H × S) × (Fin k → S)) :=
    { toFun := fun ⟨h, f⟩ ↦ ((h, f 0), Fin.tail f)
      invFun := fun ⟨⟨h, s⟩, g⟩ ↦ (h, Fin.cons s g)
      left_inv := fun ⟨_, f⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  let e2 : ((H × S) × (Fin k → S)) ≃ ((H × (Fin k → S)) × S) :=
    { toFun := fun ⟨⟨h, s⟩, g⟩ ↦ ((h, g), s)
      invFun := fun ⟨⟨h, g⟩, s⟩ ↦ ((h, s), g)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let τ1 := Matrix.reindex e1 e1 τ
  let Wext := dmeUnitary S W δ ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ)
  let τ2 := partialTraceRight (Matrix.reindex e2 e2 (Wext * τ1 * Wextᴴ))
  let Vext := V ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ)
  Vext * τ2 * Vextᴴ

/-- Recursive `k`-step DME channel consuming `k` copies of `S` and applying post-step unitaries
`V : Fin k → Matrix H H ℂ`. -/
private noncomputable def dmeIter {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) :
    (k : ℕ) → (Fin k → Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ) →
      Matrix ((S × OracleMode × W) × (Fin k → S)) ((S × OracleMode × W) × (Fin k → S)) ℂ →
      Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ
  | 0, _, τ => partialTraceRight τ
  | k + 1, V, τ => dmeIter δ k (fun j ↦ V j.succ) (dmeConsumeHead δ k (V 0) τ)

private theorem reindex_add {ι κ : Type*} (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := by
  ext i j; simp

private theorem reindex_smul {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (A : Matrix ι ι ℂ) :
    Matrix.reindex e e (c • A) = c • Matrix.reindex e e A := by
  ext i j; simp

private theorem dmeConsumeHead_add {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) (k : ℕ)
    (V : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ)
    (τ₁ τ₂ : Matrix ((S × OracleMode × W) × (Fin (k + 1) → S))
      ((S × OracleMode × W) × (Fin (k + 1) → S)) ℂ) :
    dmeConsumeHead δ k V (τ₁ + τ₂) = dmeConsumeHead δ k V τ₁ + dmeConsumeHead δ k V τ₂ := by
  dsimp only [dmeConsumeHead]
  rw [reindex_add, Matrix.mul_add, Matrix.add_mul, reindex_add, partialTraceRight_add,
    Matrix.mul_add, Matrix.add_mul]

private theorem dmeConsumeHead_smul {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) (k : ℕ)
    (V : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ) (c : ℂ)
    (τ : Matrix ((S × OracleMode × W) × (Fin (k + 1) → S))
      ((S × OracleMode × W) × (Fin (k + 1) → S)) ℂ) :
    dmeConsumeHead δ k V (c • τ) = c • dmeConsumeHead δ k V τ := by
  dsimp only [dmeConsumeHead]
  rw [reindex_smul, Matrix.mul_smul, Matrix.smul_mul, reindex_smul, partialTraceRight_smul,
    Matrix.mul_smul, Matrix.smul_mul]

private theorem dmeIter_add {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) :
    ∀ (k : ℕ) (V : Fin k → Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ) (τ₁ τ₂),
      dmeIter δ k V (τ₁ + τ₂) = dmeIter δ k V τ₁ + dmeIter δ k V τ₂
  | 0, _, τ₁, τ₂ => partialTraceRight_add τ₁ τ₂
  | k + 1, V, τ₁, τ₂ => by simp only [dmeIter, dmeConsumeHead_add, dmeIter_add δ k]

private theorem dmeIter_smul {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) :
    ∀ (k : ℕ) (V : Fin k → Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ) (c : ℂ) (τ),
      dmeIter δ k V (c • τ) = c • dmeIter δ k V τ
  | 0, _, c, τ => partialTraceRight_smul c τ
  | k + 1, V, c, τ => by simp only [dmeIter, dmeConsumeHead_smul, dmeIter_smul δ k]

private theorem kronecker_one_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (U ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU,
    Matrix.one_mul, Matrix.one_kronecker_one]

private theorem isDensityMatrix_dmeConsumeHead {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) (k : ℕ)
    {V : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (S × OracleMode × W) ℂ)
    {τ : Matrix ((S × OracleMode × W) × (Fin (k + 1) → S))
      ((S × OracleMode × W) × (Fin (k + 1) → S)) ℂ}
    (hτ : IsDensityMatrix τ) : IsDensityMatrix (dmeConsumeHead δ k V τ) := by
  dsimp only [dmeConsumeHead]
  let H := S × OracleMode × W
  let e1 : (H × (Fin (k + 1) → S)) ≃ ((H × S) × (Fin k → S)) :=
    { toFun := fun ⟨h, f⟩ ↦ ((h, f 0), Fin.tail f)
      invFun := fun ⟨⟨h, s⟩, g⟩ ↦ (h, Fin.cons s g)
      left_inv := fun ⟨_, f⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  let e2 : ((H × S) × (Fin k → S)) ≃ ((H × (Fin k → S)) × S) :=
    { toFun := fun ⟨⟨h, s⟩, g⟩ ↦ ((h, g), s)
      invFun := fun ⟨⟨h, g⟩, s⟩ ↦ ((h, s), g)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have h1 : IsDensityMatrix (Matrix.reindex e1 e1 τ) := isDensityMatrix_reindex e1 hτ
  have h2 := h1.conj_unitary (kronecker_one_mem_unitaryGroup (dmeUnitary_mem_unitaryGroup δ))
  have h3 := (isDensityMatrix_reindex e2 h2).partialTraceRight
  exact h3.conj_unitary (kronecker_one_mem_unitaryGroup hV)

private theorem isDensityMatrix_dmeIter {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) :
    ∀ (k : ℕ) (V : Fin k → Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ)
      (_ : ∀ j, V j ∈ Matrix.unitaryGroup (S × OracleMode × W) ℂ) {τ},
      IsDensityMatrix τ → IsDensityMatrix (dmeIter δ k V τ)
  | 0, _, _, _, hτ => hτ.partialTraceRight
  | k + 1, V, hV, _, hτ =>
      isDensityMatrix_dmeIter δ k (fun j ↦ V j.succ) (fun j ↦ hV j.succ)
        (isDensityMatrix_dmeConsumeHead δ k (hV 0) hτ)

/-- On a product state `ρ ⊗ₖ pureState (u^{⊗ (k + 1)})`, `dmeConsumeHead` factors cleanly into
`(V * dmeStep δ (ρ ⊗ₖ pureState u) * Vᴴ) ⊗ₖ pureState (u^{⊗ k})`. -/
private theorem dmeConsumeHead_kronecker_tensorPow {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) (k : ℕ)
    (V : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ)
    (ρ : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ) (u : EuclideanSpace ℂ S) :
    dmeConsumeHead δ k V (ρ ⊗ₖ pureState (tensorPowVec u (k + 1))) =
      (V * dmeStep δ (ρ ⊗ₖ pureState u) * Vᴴ) ⊗ₖ pureState (tensorPowVec u k) := by
  dsimp only [dmeConsumeHead, dmeStep]
  let H := S × OracleMode × W
  let e1 : (H × (Fin (k + 1) → S)) ≃ ((H × S) × (Fin k → S)) :=
    { toFun := fun ⟨h, f⟩ ↦ ((h, f 0), Fin.tail f)
      invFun := fun ⟨⟨h, s⟩, g⟩ ↦ (h, Fin.cons s g)
      left_inv := fun ⟨_, f⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  let e2 : ((H × S) × (Fin k → S)) ≃ ((H × (Fin k → S)) × S) :=
    { toFun := fun ⟨⟨h, s⟩, g⟩ ↦ ((h, g), s)
      invFun := fun ⟨⟨h, g⟩, s⟩ ↦ ((h, s), g)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hτ1 : Matrix.reindex e1 e1 (ρ ⊗ₖ pureState (tensorPowVec u (k + 1))) =
      (ρ ⊗ₖ pureState u) ⊗ₖ pureState (tensorPowVec u k) := by
    ext ⟨⟨h₁, s₁⟩, g₁⟩ ⟨⟨h₂, s₂⟩, g₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e1, Equiv.coe_fn_symm_mk,
      Matrix.kroneckerMap_apply, pureState_apply, tensorPowVec_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, star_mul]
    ring
  change (V ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ)) *
      partialTraceRight (Matrix.reindex e2 e2
        ((dmeUnitary S W δ ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ)) *
          Matrix.reindex e1 e1 (ρ ⊗ₖ pureState (tensorPowVec u (k + 1))) *
          (dmeUnitary S W δ ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ))ᴴ)) *
      (V ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ))ᴴ = _
  rw [hτ1]
  have hW : (dmeUnitary S W δ ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ)) *
        ((ρ ⊗ₖ pureState u) ⊗ₖ pureState (tensorPowVec u k)) *
        (dmeUnitary S W δ ⊗ₖ (1 : Matrix (Fin k → S) (Fin k → S) ℂ))ᴴ =
      (dmeUnitary S W δ * (ρ ⊗ₖ pureState u) * (dmeUnitary S W δ)ᴴ) ⊗ₖ
        pureState (tensorPowVec u k) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hW]
  have hpt : partialTraceRight (Matrix.reindex e2 e2
        ((dmeUnitary S W δ * (ρ ⊗ₖ pureState u) * (dmeUnitary S W δ)ᴴ) ⊗ₖ
          pureState (tensorPowVec u k))) =
      partialTraceRight (dmeUnitary S W δ * (ρ ⊗ₖ pureState u) * (dmeUnitary S W δ)ᴴ) ⊗ₖ
        pureState (tensorPowVec u k) := by
    ext ⟨h₁, g₁⟩ ⟨h₂, g₂⟩
    simp only [partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e2,
      Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hpt, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Exact 1D trace-distance accumulation for `dmeIter` vs ideal unitary `dmeTargetUnitary u δ`. -/
private theorem traceDistance_dmeIter_le {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] (δ : ℝ) :
    ∀ (k : ℕ) (V : Fin k → Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ)
      (_ : ∀ j, V j ∈ Matrix.unitaryGroup (S × OracleMode × W) ℂ)
      {u : EuclideanSpace ℂ S} (_ : ‖u‖ = 1)
      {ρ_sim ρ_id : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ}
      (_ : IsDensityMatrix ρ_sim) (_ : IsDensityMatrix ρ_id),
      let idealRun : Matrix (S × OracleMode × W) (S × OracleMode × W) ℂ :=
        Fin.foldl k (fun acc j ↦
            V j * (dmeTargetUnitary u δ * acc * (dmeTargetUnitary u δ)ᴴ) * (V j)ᴴ) ρ_id
      traceDistance (dmeIter δ k V (ρ_sim ⊗ₖ pureState (tensorPowVec u k))) idealRun ≤
        traceDistance ρ_sim ρ_id + (k : ℝ) * (3 * δ ^ 2)
  | 0, _, _, u, hu, ρ_sim, ρ_id, _, _ => by
      simp only [dmeIter, Fin.foldl_zero, Nat.cast_zero, zero_mul, add_zero]
      rw [partialTraceRight_kronecker, trace_pureState, tensorPowVec_norm hu 0]
      simp
  | k + 1, V, hV, u, hu, ρ_sim, ρ_id, hsim, hid => by
      simp only [dmeIter, dmeConsumeHead_kronecker_tensorPow, Fin.foldl_succ]
      set ρ_sim' := V 0 * dmeStep δ (ρ_sim ⊗ₖ pureState u) * (V 0)ᴴ
      set ρ_id' := V 0 * (dmeTargetUnitary u δ * ρ_id * (dmeTargetUnitary u δ)ᴴ) * (V 0)ᴴ
      have hsim' : IsDensityMatrix ρ_sim' :=
        (isDensityMatrix_dmeStep δ (isDensityMatrix_kronecker_pureState hsim hu)).conj_unitary
          (hV 0)
      have hid' : IsDensityMatrix ρ_id' :=
        (hid.conj_unitary (dmeTargetUnitary_mem_unitaryGroup hu δ)).conj_unitary (hV 0)
      have ih := traceDistance_dmeIter_le δ k (fun j ↦ V j.succ) (fun j ↦ hV j.succ)
        hu hsim' hid'
      have hstep_dist : traceDistance ρ_sim' ρ_id' ≤ traceDistance ρ_sim ρ_id + 3 * δ ^ 2 := by
        rw [traceDistance_conj_unitary (hV 0)]
        have htri := traceDistance_triangle
          (dmeStep δ (ρ_sim ⊗ₖ pureState u))
          (dmeStep δ (ρ_id ⊗ₖ pureState u))
          (dmeTargetUnitary u δ * ρ_id * (dmeTargetUnitary u δ)ᴴ)
        have h1 : traceDistance (dmeStep δ (ρ_sim ⊗ₖ pureState u))
            (dmeStep δ (ρ_id ⊗ₖ pureState u)) ≤ traceDistance ρ_sim ρ_id :=
          (traceDistance_dmeStep_le_input δ _ _).trans_eq
            (traceDistance_kronecker_pureState hu ρ_sim ρ_id)
        have h2 := traceDistance_dmeStep_le hid hu δ
        linarith
      push_cast
      linarith

/-- **Full Circuit DME Simulation**: for any `T`-query circuit `C` (`1 ≤ T`) and acceptance set
`acc`, setting `L = ⌈36 π² T⌉ + 1` and `K = T * L ≤ 362 * T²`, there exists an oracle-independent
real-linear functional `simAcc` on `Matrix (Fin K → S) (Fin K → S) ℂ` mapping density matrices into
`[0, 1]` that approximates `C.acceptProb acc (householderRefl u hu)` within `1 / 12` on every
`K`-copy product state `pureState (tensorPowVec u K)`. -/
theorem exists_dme_circuit_sim {S W : Type*} [Fintype S] [Fintype W]
    (C : QuantumOracleCircuit S W) (hT : 1 ≤ C.queries)
    (acc : Finset (S × OracleMode × W)) :
    let L : ℕ := Nat.ceil (36 * Real.pi ^ 2 * (C.queries : ℝ)) + 1
    let K : ℕ := C.queries * L
    ∃ simAcc : Matrix (Fin K → S) (Fin K → S) ℂ → ℝ,
      K ≤ 362 * C.queries ^ 2 ∧
      (∀ τ₁ τ₂, simAcc (τ₁ + τ₂) = simAcc τ₁ + simAcc τ₂) ∧
      (∀ (c : ℝ) (τ : Matrix (Fin K → S) (Fin K → S) ℂ),
        simAcc ((c : ℂ) • τ) = c * simAcc τ) ∧
      (∀ τ, IsDensityMatrix τ → 0 ≤ simAcc τ ∧ simAcc τ ≤ 1) ∧
      (∀ (u : EuclideanSpace ℂ S) (hu : ‖u‖ = 1),
        |simAcc (pureState (tensorPowVec u K)) -
          C.acceptProb acc (householderRefl u hu)| ≤ 1 / 12) := by
  classical
  intro L K
  have hL_pos : 1 ≤ L := Nat.le_add_left 1 _
  have hL_ge : 36 * Real.pi ^ 2 * (C.queries : ℝ) ≤ (L : ℝ) := by
    have := Nat.le_ceil (36 * Real.pi ^ 2 * (C.queries : ℝ))
    dsimp [L]; push_cast; linarith
  have hL_le : L ≤ 362 * C.queries := by
    have hlt : (Nat.ceil (36 * Real.pi ^ 2 * (C.queries : ℝ)) : ℝ) <
        36 * Real.pi ^ 2 * (C.queries : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
    have hT1 : (1 : ℝ) ≤ C.queries := Nat.one_le_cast.mpr hT
    have hLlt : (L : ℝ) < ((362 * C.queries : ℕ) : ℝ) := by
      dsimp [L]; push_cast; nlinarith
    exact (Nat.cast_lt.mp hLlt).le
  have hK_le : K ≤ 362 * C.queries ^ 2 := by
    dsimp [K]
    calc C.queries * L ≤ C.queries * (362 * C.queries) := Nat.mul_le_mul_left _ hL_le
      _ = 362 * C.queries ^ 2 := by ring
  let H := S × OracleMode × W
  let δ : ℝ := Real.pi / (L : ℝ)
  let U0 : Matrix H H ℂ := unitaryToMatrix (C.step ⟨0, hT⟩)
  let ρ0 : Matrix H H ℂ := U0 * pureState C.init * U0ᴴ
  have hρ0 : IsDensityMatrix ρ0 :=
    (isDensityMatrix_pureState C.init_norm).conj_unitary (unitaryToMatrix_mem_unitaryGroup _)
  let V : Fin K → Matrix H H ℂ := fun idx ↦
    if h1 : (idx.1 + 1) % L = 0 then
      if h2 : (idx.1 + 1) / L < C.queries then unitaryToMatrix (C.step ⟨(idx.1 + 1) / L, h2⟩)
      else unitaryToMatrix C.final
    else 1
  have hV_unit : ∀ idx : Fin K, V idx ∈ Matrix.unitaryGroup H ℂ := fun idx ↦ by
    dsimp [V]
    split_ifs
    · exact unitaryToMatrix_mem_unitaryGroup _
    · exact unitaryToMatrix_mem_unitaryGroup _
    · exact one_mem _
  let Φ : Matrix (Fin K → S) (Fin K → S) ℂ → Matrix H H ℂ :=
    fun τ ↦ dmeIter δ K V (ρ0 ⊗ₖ τ)
  let simAcc : Matrix (Fin K → S) (Fin K → S) ℂ → ℝ :=
    fun τ ↦ ∑ x ∈ acc, POVM.basis.densityProb (Φ τ) x
  have hΦ_add : ∀ τ₁ τ₂, Φ (τ₁ + τ₂) = Φ τ₁ + Φ τ₂ := fun τ₁ τ₂ ↦ by
    have hkron : ρ0 ⊗ₖ (τ₁ + τ₂) = ρ0 ⊗ₖ τ₁ + ρ0 ⊗ₖ τ₂ := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    dsimp only [Φ]; rw [hkron, dmeIter_add]
  have hΦ_smul : ∀ (c : ℝ) τ, Φ ((c : ℂ) • τ) = (c : ℂ) • Φ τ := fun c τ ↦ by
    have hkron : ρ0 ⊗ₖ ((c : ℂ) • τ) = (c : ℂ) • (ρ0 ⊗ₖ τ) := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply]; ring
    dsimp only [Φ]; rw [hkron, dmeIter_smul]
  refine ⟨simAcc, hK_le, ?_, ?_, ?_, ?_⟩
  · -- Additivity
    intro τ₁ τ₂
    dsimp only [simAcc]
    rw [hΦ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by
      simp [POVM.densityProb_basis]
  · -- Real scaling
    intro c τ
    dsimp only [simAcc]
    rw [hΦ_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by
      simp [POVM.densityProb_basis]
  · -- Maps density matrices into `[0, 1]`
    intro τ hτ
    have hρ0τ : IsDensityMatrix (ρ0 ⊗ₖ τ) := by
      have hρ0_pure : ρ0 = pureState (C.step ⟨0, hT⟩ C.init) :=
        (pureState_map_unitary (C.step ⟨0, hT⟩) C.init).symm
      have hnorm : ‖C.step ⟨0, hT⟩ C.init‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, C.init_norm]
      rw [hρ0_pure]
      have hcomm : pureState (C.step ⟨0, hT⟩ C.init) ⊗ₖ τ =
          Matrix.reindex (Equiv.prodComm (Fin K → S) H) (Equiv.prodComm (Fin K → S) H)
            (τ ⊗ₖ pureState (C.step ⟨0, hT⟩ C.init)) := by
        ext ⟨h₁, f₁⟩ ⟨h₂, f₂⟩
        simp [Matrix.kroneckerMap_apply, Matrix.reindex_apply, mul_comm]
      rw [hcomm]
      exact isDensityMatrix_reindex _ (isDensityMatrix_kronecker_pureState hτ hnorm)
    have hΦτ : IsDensityMatrix (Φ τ) := isDensityMatrix_dmeIter δ K V hV_unit hρ0τ
    constructor
    · exact Finset.sum_nonneg fun x _ ↦ POVM.basis.densityProb_nonneg hΦτ.posSemidef x
    · calc ∑ x ∈ acc, POVM.basis.densityProb (Φ τ) x
          ≤ ∑ x : H, POVM.basis.densityProb (Φ τ) x :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦ POVM.basis.densityProb_nonneg hΦτ.posSemidef x
        _ = (Φ τ).trace.re := POVM.basis.sum_densityProb (Φ τ)
        _ = 1 := by rw [hΦτ.trace_eq_one, Complex.one_re]
  · -- `≤ 1 / 12` approximation on `pureState (tensorPowVec u K)`
    intro u hu
    let U := householderRefl u hu
    have htd := traceDistance_dmeIter_le δ K V hV_unit hu hρ0 hρ0
    rw [traceDistance_self, zero_add] at htd
    let stepF : Matrix H H ℂ → Fin K → Matrix H H ℂ := fun acc j ↦
      V j * (dmeTargetUnitary u δ * acc * (dmeTargetUnitary u δ)ᴴ) * (V j)ᴴ
    have hfold_split : ∀ (q : ℕ) (hq : q < C.queries) (M₀ : Matrix H H ℂ),
        Fin.foldl ((q + 1) * L) (fun acc j ↦ stepF acc ⟨j.1, by
            change j.1 < C.queries * L
            exact lt_of_lt_of_le j.2 (Nat.mul_le_mul_right L hq)⟩) M₀ =
        (if h2 : q + 1 < C.queries then unitaryToMatrix (C.step ⟨q + 1, h2⟩)
         else unitaryToMatrix C.final) *
          (unitaryToMatrix (oracleCall U) *
            Fin.foldl (q * L) (fun acc j ↦ stepF acc ⟨j.1, by
              change j.1 < C.queries * L
              exact lt_of_lt_of_le j.2 (Nat.mul_le_mul_right L hq.le)⟩) M₀ *
            (unitaryToMatrix (oracleCall U))ᴴ) *
          (if h2 : q + 1 < C.queries then unitaryToMatrix (C.step ⟨q + 1, h2⟩)
           else unitaryToMatrix C.final)ᴴ := by
      intro q hq M₀
      have hsuccL : (q + 1) * L = q * L + L := by rw [Nat.add_mul, Nat.one_mul]
      set startM := Fin.foldl (q * L) (fun acc j ↦ stepF acc ⟨j.1, by
        change j.1 < C.queries * L
        exact lt_of_lt_of_le j.2 (Nat.mul_le_mul_right L hq.le)⟩) M₀
      have hrec : ∀ (a b : ℕ) (heq : a = b) (hb : b ≤ C.queries * L),
          Fin.foldl a (fun acc j ↦ stepF acc ⟨j.1, lt_of_lt_of_le j.2 (heq ▸ hb)⟩) M₀ =
            Fin.foldl b (fun acc j ↦ stepF acc ⟨j.1, lt_of_lt_of_le j.2 hb⟩) M₀ := by
        intro a b heq _; subst heq; rfl
      have hinner : ∀ (s : ℕ) (hs : s < L),
          Fin.foldl (q * L + s) (fun acc j ↦ stepF acc ⟨j.1, by
            change j.1 < C.queries * L
            have h1 : (q + 1) * L ≤ C.queries * L := Nat.mul_le_mul_right L hq
            omega⟩) M₀ =
          (dmeTargetUnitary u δ) ^ s * startM * ((dmeTargetUnitary u δ) ^ s)ᴴ := by
        intro s
        induction s with
        | zero => intro _; simp [startM]
        | succ s ih =>
          intro hs
          have h1 : (q + 1) * L ≤ C.queries * L := Nat.mul_le_mul_right L hq
          have hfold_step : Fin.foldl (q * L + (s + 1)) (fun acc j ↦ stepF acc ⟨j.1, by
                change j.1 < C.queries * L; omega⟩) M₀ =
              Fin.foldl ((q * L + s) + 1) (fun acc j ↦ stepF acc ⟨j.1, by
                change j.1 < C.queries * L; omega⟩) M₀ :=
            hrec (q * L + (s + 1)) ((q * L + s) + 1) (by omega) (by omega)
          rw [hfold_step, Fin.foldl_succ_last]
          dsimp [stepF]
          have hih := ih (by omega)
          have hfold_eq : Fin.foldl (q * L + s) (fun acc j ↦ stepF acc ⟨j.1, by
              change j.1 < C.queries * L
              omega⟩) M₀ =
              (dmeTargetUnitary u δ) ^ s * startM * ((dmeTargetUnitary u δ) ^ s)ᴴ := hih
          rw [hfold_eq]
          have hmod_ne : (q * L + s + 1) % L ≠ 0 := by
            have : q * L + s + 1 = q * L + (s + 1) := by omega
            rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
            omega
          have hV1 : V ⟨q * L + s, by
              change q * L + s < C.queries * L
              omega⟩ = 1 := by
            simp only [V, hmod_ne, dite_false]
          rw [hV1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
          rw [pow_succ', Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      have htop : (q + 1) * L = (q * L + (L - 1)) + 1 := by omega
      have hfold_top : Fin.foldl ((q + 1) * L) (fun acc j ↦ stepF acc ⟨j.1, by
          change j.1 < C.queries * L
          exact lt_of_lt_of_le j.2 (Nat.mul_le_mul_right L hq)⟩) M₀ =
        Fin.foldl ((q * L + (L - 1)) + 1) (fun acc j ↦ stepF acc ⟨j.1, by
          change j.1 < C.queries * L
          have h1 : (q + 1) * L ≤ C.queries * L := Nat.mul_le_mul_right L hq
          omega⟩) M₀ :=
        hrec _ _ htop (by rw [← htop]; exact Nat.mul_le_mul_right L hq)
      rw [hfold_top, Fin.foldl_succ_last]
      dsimp [stepF]
      rw [hinner (L - 1) (by omega)]
      have hmod0 : (q * L + (L - 1) + 1) % L = 0 := by
        rw [show q * L + (L - 1) + 1 = (q + 1) * L by omega, Nat.mul_mod_left]
      have hdiv : (q * L + (L - 1) + 1) / L = q + 1 := by
        rw [show q * L + (L - 1) + 1 = (q + 1) * L by omega, Nat.mul_div_left _ (by omega)]
      have hV_end : V ⟨q * L + (L - 1), by
          change q * L + (L - 1) < C.queries * L
          have h1 : (q + 1) * L ≤ C.queries * L := Nat.mul_le_mul_right L hq
          omega⟩ =
        if h2 : q + 1 < C.queries then unitaryToMatrix (C.step ⟨q + 1, h2⟩)
        else unitaryToMatrix C.final := by
        simp only [V, hmod0, dite_true, hdiv]
      rw [hV_end]
      have hpowL : dmeTargetUnitary (W := W) u δ * (dmeTargetUnitary u δ) ^ (L - 1) =
          unitaryToMatrix (oracleCall U) := by
        rw [← pow_succ', show L - 1 + 1 = L by omega, dmeTargetUnitary_pow hu,
          show (L : ℝ) * δ = Real.pi by dsimp [δ]; field_simp, dmeTargetUnitary_pi u hu]
      have hmid : dmeTargetUnitary u δ *
            ((dmeTargetUnitary u δ) ^ (L - 1) * startM * ((dmeTargetUnitary u δ) ^ (L - 1))ᴴ) *
            (dmeTargetUnitary u δ)ᴴ =
          unitaryToMatrix (oracleCall U) * startM * (unitaryToMatrix (oracleCall U))ᴴ := by
        rw [← hpowL, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hmid]
    have houter : ∀ (q : ℕ) (hq : q ≤ C.queries),
        Fin.foldl (q * L) (fun acc j ↦ stepF acc ⟨j.1, by
          change j.1 < C.queries * L
          exact lt_of_lt_of_le j.2 (Nat.mul_le_mul_right L hq)⟩) ρ0 =
        pureState (if hlt : q < C.queries then C.step ⟨q, hlt⟩ (C.runPrefix U q hq)
          else C.final (C.runPrefix U q hq)) := by
      intro q
      induction q with
      | zero =>
        intro _
        have hT0 : 0 < C.queries := by omega
        simp only [Nat.zero_mul, Fin.foldl_zero, hT0, dite_true,
          QuantumOracleCircuit.runPrefix_zero]
        exact (pureState_map_unitary (C.step ⟨0, hT0⟩) C.init).symm
      | succ q ih =>
        intro hq
        have hqlt : q < C.queries := by omega
        rw [hfold_split q hqlt ρ0, ih (by omega)]
        simp only [hqlt, dite_true]
        rw [← pureState_map_unitary (oracleCall U), ← C.runPrefix_succ U q hqlt]
        by_cases hlt : q + 1 < C.queries
        · simp only [hlt, dite_true]; exact (pureState_map_unitary _ _).symm
        · simp only [hlt, dite_false]; exact (pureState_map_unitary _ _).symm
    have hideal_eq : Fin.foldl K stepF ρ0 = pureState (C.run U) := by
      have htop := houter C.queries le_rfl
      simp only [lt_irrefl, dite_false] at htop
      rw [QuantumOracleCircuit.run_eq]
      exact htop
    rw [hideal_eq] at htd
    have hsim_dm : IsDensityMatrix (Φ (pureState (tensorPowVec u K))) :=
      isDensityMatrix_dmeIter δ K V hV_unit
        (isDensityMatrix_kronecker_pureState hρ0 (tensorPowVec_norm hu K))
    have hrun_dm : IsDensityMatrix (pureState (C.run U)) :=
      isDensityMatrix_pureState (C.norm_run U)
    have hprob_diff := POVM.abs_sum_densityProb_sub_le_traceDistance POVM.basis acc hsim_dm hrun_dm
    have hacc_eq : ∑ x ∈ acc, POVM.basis.densityProb (pureState (C.run U)) x =
        C.acceptProb acc U := by
      rw [QuantumOracleCircuit.acceptProb_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by
        rw [POVM.densityProb_pureState, POVM.prob_basis]
    have herr_le : (K : ℝ) * (3 * δ ^ 2) ≤ 1 / 12 := by
      have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
      have heq : (K : ℝ) * (3 * δ ^ 2) = 3 * Real.pi ^ 2 * (C.queries : ℝ) / (L : ℝ) := by
        dsimp [K, δ]; push_cast; field_simp
      rw [heq, div_le_iff₀ hLpos]
      linarith
    rw [hacc_eq] at hprob_diff
    exact hprob_diff.trans (htd.trans herr_le)

end Papers.arxiv_2608_00741

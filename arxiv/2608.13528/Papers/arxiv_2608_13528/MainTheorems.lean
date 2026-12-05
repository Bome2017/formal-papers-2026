module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Lindelof

/-!
# Main Theorems and Structural Results (Section 2 of `arXiv:2608.13528`)

This module proves the general diamond-distance lower bounds from Section 2 ("Results") of Maxwell
West, M. Cerezo, and Martin Larocca, *"Ambient unitaries don't enable shallow group designs"*
(`arXiv:2608.13528`), together with Remark 1 (ancillas), the vectorization / local enlargement
construction `J_Ψ` and `Π_L(|Ψ⟩⟨Ψ|)`, the Pauli-OTOC reformulation (Eq. (14)), and the
unitary-intertwiner remark from Section 4 (Discussion).

## Main definitions

* `Papers.arxiv_2608_13528.ancillaMomentChannel`: effective `k`-th moment channel on `H^{⊗k}`
  obtained from an ensemble acting on `H ⊗ H_anc` with ancillas initialised in `ρ_anc` (Remark 1).
* `Papers.arxiv_2608_13528.vecMap`: vectorization isometry `J_Ψ(O) = (O ⊗ I)|Ψ⟩` associated to
  a maximally entangled state `|Ψ⟩ ∈ H^{⊗2}`.
* `Papers.arxiv_2608_13528.maxEntangledEnlargementProj`: the canonical local enlargement
  projector `Π_L(|Ψ⟩⟨Ψ|) = J_Ψ P_L J_Ψ⁻¹` on `H^{⊗2}`.

## Main results

* `Papers.arxiv_2608_13528.two_mul_abs_prob_sub_le_diamondNorm`: Eq. (4) (`eq:dd`), operational
  one-shot POVM distinguishability lower bound on the diamond distance.
* `Papers.arxiv_2608_13528.diamondNorm_momentChannel_sub_ge`: **Theorem 1** (`thm:main`,
  `eq:bound`).
* `Papers.arxiv_2608_13528.diamondNorm_ancillaMomentChannel_sub_ge`: **Remark 1** (extension of
  Theorem 1 to ensembles employing ancilla qubits).
* `Papers.arxiv_2608_13528.diamondNorm_momentChannel_two_ge_one_sub_qGroup`: **Theorem 2**
  (`thm:thm2`, `eq:thm2`).
* `Papers.arxiv_2608_13528.diamondNorm_momentChannel_two_ge_one_sub_otoc`: Eq. (14)
  (`eq:otocbound`), Pauli-averaged OTOC reformulation of Theorem 2 on qubit systems.
* `Papers.arxiv_2608_13528.diamondNorm_momentChannel_conj_unitary`: Discussion remark on
  unitary intertwiners preserving diamond distance between moment channels.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Helper identities -/

private theorem secondCountableTopology_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] :
    SecondCountableTopology (unitaryGroup α ℂ) := by
  have : SecondCountableTopology (Matrix α α ℂ) :=
    (inferInstance : SecondCountableTopology (α → α → ℂ))
  exact (Topology.IsInducing.subtypeVal (Y := Matrix α α ℂ)).secondCountableTopology

private theorem trace_adMatrix_mul_adMatrix_of_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : B ∈ unitaryGroup α ℂ) (X Y : Matrix α α ℂ) :
    (adMatrix B X * adMatrix B Y).trace = (X * Y).trace := by
  have hBB : Bᴴ * B = 1 := (mem_unitaryGroup_iff').mp hB
  calc
    (adMatrix B X * adMatrix B Y).trace
      = (B * X * Bᴴ * (B * Y * Bᴴ)).trace := by rw [adMatrix_apply, adMatrix_apply]
    _ = (B * X * (Bᴴ * B) * Y * Bᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (B * X * Y * Bᴴ).trace := by rw [hBB, Matrix.mul_one]
    _ = (Bᴴ * (B * X * Y)).trace := trace_mul_comm _ _
    _ = ((Bᴴ * B) * (X * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = (X * Y).trace := by rw [hBB, Matrix.one_mul]

private theorem isDensityMatrix_kroneckerPow {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) (k : ℕ) :
    IsDensityMatrix (kroneckerPow ρ k) := by
  classical
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [kroneckerPow_zero]; exact PosSemidef.one
    · rw [kroneckerPow_zero, trace_one]; simp
  | succ k ih =>
    rw [kroneckerPow_succ_eq_submatrix]
    refine ⟨(hρ.posSemidef.kronecker ih.posSemidef).submatrix _, ?_⟩
    have htr : ((ρ ⊗ₖ kroneckerPow ρ k).submatrix
        (Fin.consEquiv fun _ ↦ α).symm (Fin.consEquiv fun _ ↦ α).symm).trace =
        (ρ ⊗ₖ kroneckerPow ρ k).trace :=
      Fintype.sum_equiv (Fin.consEquiv fun _ ↦ α).symm _ _ fun _ ↦ rfl
    rw [htr, trace_kronecker, hρ.trace_eq_one, ih.trace_eq_one, mul_one]

/-! ### Eq. (4) and Theorem 1 (`thm:main`, `eq:bound`) -/

section Theorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Eq. (4) (`eq:dd`)**: operational one-shot POVM lower bound on the diamond distance between
two `k`-th moment channels. For any density matrix `ρ` and orthogonal projector `P`,
`2 * |Tr(P Φ_μ^(k)(ρ)) - Tr(P Φ_ν^(k)(ρ))| ≤ ‖Φ_μ^(k) - Φ_ν^(k)‖_◇`. -/
theorem two_mul_abs_prob_sub_le_diamondNorm
    (μ ν : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hρ : IsDensityMatrix ρ)
    {P : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hP : IsOrthogonalProjector P) :
    2 * |(P * momentChannel μ k ρ).trace.re - (P * momentChannel ν k ρ).trace.re| ≤
      diamondNorm (momentChannel μ k - momentChannel ν k) := by
  have hμρ := isDensityMatrix_momentChannel μ k hρ
  have hνρ := isDensityMatrix_momentChannel ν k hρ
  have hpovm := (povmOfProjector hP).abs_sum_densityProb_sub_le_traceDistance {false} hμρ hνρ
  simp only [Finset.sum_singleton, povmOfProjector_densityProb_false] at hpovm
  have htd : traceDistance (momentChannel μ k ρ) (momentChannel ν k ρ) =
      ((momentChannel μ k - momentChannel ν k) ρ).traceNorm / 2 := rfl
  rw [htd] at hpovm
  have hdn := traceNorm_le_diamondNorm (momentChannel μ k - momentChannel ν k) hρ
  linarith

/-- **Theorem 1 (`thm:main`, `eq:bound`)**: Let `μ, ν` be probability ensembles of unitaries on
`H`, `Q` a nonzero `μ`-invariant orthogonal projector on `H^{⊗k}` with normalized state
`ρ_Q = Q / Tr(Q)`, and `A ∈ U(H^{⊗k})` a probe unitary. For any orthogonal projector `P` such that
`Ad_{Ad_{U^{⊗k}}(A)}(Q) ≤ P` for all `U ∈ supp(ν)`,
`‖Φ_μ^(k) - Φ_ν^(k)‖_◇ ≥ 1 - Re Tr[P Φ_μ^(k)(Ad_A(ρ_Q))]`. -/
theorem diamondNorm_momentChannel_sub_ge
    (μ ν : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) {Q P : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hQ : IsOrthogonalProjector Q) (hQne : Q ≠ 0) (hQinv : IsEnsembleInvariant μ k Q)
    (hP : IsOrthogonalProjector P)
    {A : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hA : A ∈ unitaryGroup (Fin k → ι) ℂ)
    (hsupp : ∀ U ∈ ν.support,
      adMatrix (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) A) Q ≤ P) :
    1 - (P * momentChannel μ k (adMatrix A (rhoQ Q))).trace.re ≤
      diamondNorm (momentChannel μ k - momentChannel ν k) := by
  let δ := diamondNorm (momentChannel μ k - momentChannel ν k)
  let f := (Q * momentChannel ν k (rhoQ Q)).trace.re
  let f' := (P * momentChannel μ k (adMatrix A (rhoQ Q))).trace.re
  have hρQ : IsDensityMatrix (rhoQ Q) := isDensityMatrix_rhoQ hQ hQne
  have hAρQ : IsDensityMatrix (adMatrix A (rhoQ Q)) := isDensityMatrix_adMatrix hA hρQ
  have hμρQ : momentChannel μ k (rhoQ Q) = rhoQ Q := by
    rw [rhoQ_eq_smul, map_smul, hQinv.eq]
  have hprobμ1 : (Q * momentChannel μ k (rhoQ Q)).trace.re = 1 := by
    rw [hμρQ, mul_rhoQ_self hQ, hρQ.trace_eq_one, Complex.one_re]
  have hbound1 : 2 * (1 - f) ≤ δ := by
    have h4 := two_mul_abs_prob_sub_le_diamondNorm μ ν k hρQ hQ
    rw [hprobμ1] at h4
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans h4
  have hpt : ∀ U ∈ ν.support,
      (Q * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) (rhoQ Q)).trace.re ≤
        (P * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) (adMatrix A (rhoQ Q))).trace.re := by
    intro U hU
    let W := kroneckerPow (U : Matrix ι ι ℂ) k
    have hW : W ∈ unitaryGroup (Fin k → ι) ℂ := kroneckerPow_mem_unitaryGroup U.prop k
    let B := adMatrix W A
    have hB : B ∈ unitaryGroup (Fin k → ι) ℂ := adMatrix_mem_unitaryGroup hW hA
    have hBW : B * W = W * A := by
      have hWW : Wᴴ * W = 1 := (mem_unitaryGroup_iff').mp hW
      simp only [B, adMatrix_apply, Matrix.mul_assoc, hWW, Matrix.mul_one]
    have hσ_eq : adMatrix W (adMatrix A (rhoQ Q)) = adMatrix B (adMatrix W (rhoQ Q)) := by
      rw [← adMatrix_mul, ← adMatrix_mul, hBW]
    have hσ_psd : (adMatrix W (adMatrix A (rhoQ Q))).PosSemidef :=
      posSemidef_adMatrix W (posSemidef_adMatrix A hρQ.posSemidef)
    have hdiff_psd : (P - adMatrix B Q).PosSemidef := Matrix.le_iff.mp (hsupp U hU)
    have hnonneg : 0 ≤ ((P - adMatrix B Q) * adMatrix W (adMatrix A (rhoQ Q))).trace.re :=
      (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg hσ_psd)).1
    have hcyc : (adMatrix B Q * adMatrix W (adMatrix A (rhoQ Q))).trace =
        (Q * adMatrix W (rhoQ Q)).trace := by
      rw [hσ_eq]
      exact trace_adMatrix_mul_adMatrix_of_unitary hB Q (adMatrix W (rhoQ Q))
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, hcyc] at hnonneg
    linarith
  have : SecondCountableTopology (unitaryGroup ι ℂ) := secondCountableTopology_unitaryGroup
  have hae : ∀ᵐ (U : unitaryGroup ι ℂ) ∂ν,
      (Q * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) (rhoQ Q)).trace.re ≤
        (P * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) (adMatrix A (rhoQ Q))).trace.re := by
    filter_upwards [ν.support_mem_ae] with U hU using hpt U hU
  have hint_fn : ∀ (M X : Matrix (Fin k → ι) (Fin k → ι) ℂ),
      Integrable (fun U : unitaryGroup ι ℂ ↦
        (M * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X).trace.re) ν := fun M X ↦ by
    have hcont : Continuous (fun U : unitaryGroup ι ℂ ↦
        (M * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) X).trace.re) := by
      simp only [trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact Complex.continuous_re.comp
        (continuous_const.mul (continuous_adMatrix_kroneckerPow_entry k X j i))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprobν2 : f ≤ (P * momentChannel ν k (adMatrix A (rhoQ Q))).trace.re := by
    dsimp only [f]
    rw [re_trace_mul_momentChannel, re_trace_mul_momentChannel]
    exact integral_mono_ae (hint_fn Q (rhoQ Q)) (hint_fn P (adMatrix A (rhoQ Q))) hae
  have hbound2 : 2 * (f - f') ≤ δ := by
    have h4 := two_mul_abs_prob_sub_le_diamondNorm μ ν k hAρQ hP
    have habs : (P * momentChannel ν k (adMatrix A (rhoQ Q))).trace.re - f' ≤
        |f' - (P * momentChannel ν k (adMatrix A (rhoQ Q))).trace.re| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  linarith

end Theorem1

/-! ### Remark 1: Extension to ensembles acting on ancilla qubits -/

section Ancillas

variable {ι ιAnc : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιAnc] [DecidableEq ιAnc]

/-- Canonical equivalence regrouping `k` copies of `H ⊗ H_anc` into `H^{⊗k} ⊗ H_anc^{⊗k}`. -/
def ancillaSplitEquiv (k : ℕ) (ι ιAnc : Type*) :
    (Fin k → ι × ιAnc) ≃ (Fin k → ι) × (Fin k → ιAnc) where
  toFun f := (fun r ↦ (f r).1, fun r ↦ (f r).2)
  invFun p r := (p.1 r, p.2 r)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The effective `k`-th moment channel on `H^{⊗k}` obtained from an ensemble `ν` of unitaries
acting on `H ⊗ H_anc` with ancillas initialized in `ρAnc` (Remark 1 of `arXiv:2608.13528`). -/
noncomputable def ancillaMomentChannel
    (ν : Measure (unitaryGroup (ι × ιAnc) ℂ)) [IsFiniteMeasure ν]
    (ρAnc : Matrix ιAnc ιAnc ℂ) (k : ℕ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ →ₗ[ℂ] Matrix (Fin k → ι) (Fin k → ι) ℂ where
  toFun X :=
    let e := ancillaSplitEquiv k ι ιAnc
    partialTraceRight ((momentChannel ν k
      ((X ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).submatrix e.symm e.symm)
  map_add' X Y := by
    dsimp only
    rw [add_kronecker]
    have hsub : ∀ A B : Matrix ((Fin k → ι) × (Fin k → ιAnc)) ((Fin k → ι) × (Fin k → ιAnc)) ℂ,
        (A + B).submatrix (ancillaSplitEquiv k ι ιAnc) (ancillaSplitEquiv k ι ιAnc) =
          A.submatrix (ancillaSplitEquiv k ι ιAnc) (ancillaSplitEquiv k ι ιAnc) +
          B.submatrix (ancillaSplitEquiv k ι ιAnc) (ancillaSplitEquiv k ι ιAnc) := fun _ _ ↦ rfl
    rw [hsub, map_add]
    exact partialTraceRight_add _ _
  map_smul' c X := by
    dsimp only
    rw [smul_kronecker]
    have hsub : ∀ (A : Matrix ((Fin k → ι) × (Fin k → ιAnc)) ((Fin k → ι) × (Fin k → ιAnc)) ℂ),
        (c • A).submatrix (ancillaSplitEquiv k ι ιAnc) (ancillaSplitEquiv k ι ιAnc) =
          c • A.submatrix (ancillaSplitEquiv k ι ιAnc) (ancillaSplitEquiv k ι ιAnc) := fun _ ↦ rfl
    rw [hsub, map_smul]
    exact partialTraceRight_smul c _

theorem isDensityMatrix_ancillaMomentChannel
    (ν : Measure (unitaryGroup (ι × ιAnc) ℂ)) [IsProbabilityMeasure ν]
    {ρAnc : Matrix ιAnc ιAnc ℂ} (hAnc : IsDensityMatrix ρAnc) (k : ℕ)
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ancillaMomentChannel ν ρAnc k ρ) := by
  let e := ancillaSplitEquiv k ι ιAnc
  have hρAncPow : IsDensityMatrix (kroneckerPow ρAnc k) := isDensityMatrix_kroneckerPow hAnc k
  have hprod : IsDensityMatrix ((ρ ⊗ₖ kroneckerPow ρAnc k).submatrix e e) := by
    refine ⟨(hρ.posSemidef.kronecker hρAncPow.posSemidef).submatrix e, ?_⟩
    have htr : ((ρ ⊗ₖ kroneckerPow ρAnc k).submatrix e e).trace =
        (ρ ⊗ₖ kroneckerPow ρAnc k).trace :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [htr, trace_kronecker, hρ.trace_eq_one, hρAncPow.trace_eq_one, mul_one]
  have hmom := isDensityMatrix_momentChannel ν k hprod
  have hre : IsDensityMatrix
      ((momentChannel ν k ((ρ ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).submatrix e.symm e.symm) := by
    refine ⟨hmom.posSemidef.submatrix e.symm, ?_⟩
    have htr : ((momentChannel ν k ((ρ ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).submatrix
        e.symm e.symm).trace =
        (momentChannel ν k ((ρ ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).trace :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [htr, hmom.trace_eq_one]
  exact ⟨posSemidef_partialTraceRight hre.posSemidef,
    (trace_partialTraceRight _).trans hre.trace_eq_one⟩

/-- **Remark 1** (ancillas, `main.tex:832–836`): Theorem 1 extends verbatim when the approximating
ensemble `ν` acts on `H ⊗ H_anc` with ancillas initialized in any fixed state `ρAnc`, upon
extending `Q`, `P`, and `A` by the identity on `H_anc^{⊗k}`. -/
theorem diamondNorm_ancillaMomentChannel_sub_ge
    (μ : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ]
    (ν : Measure (unitaryGroup (ι × ιAnc) ℂ)) [IsProbabilityMeasure ν]
    {ρAnc : Matrix ιAnc ιAnc ℂ} (hAnc : IsDensityMatrix ρAnc) (k : ℕ)
    {Q P : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hQ : IsOrthogonalProjector Q) (hQne : Q ≠ 0) (hQinv : IsEnsembleInvariant μ k Q)
    (hP : IsOrthogonalProjector P)
    {A : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hA : A ∈ unitaryGroup (Fin k → ι) ℂ)
    (hsupp : ∀ W ∈ ν.support,
      let e := ancillaSplitEquiv k ι ιAnc
      let Qt := (Q ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e
      let Pt := (P ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e
      let At := (A ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e
      adMatrix (adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k) At) Qt ≤ Pt) :
    1 - (P * momentChannel μ k (adMatrix A (rhoQ Q))).trace.re ≤
      diamondNorm (momentChannel μ k - ancillaMomentChannel ν ρAnc k) := by
  let e := ancillaSplitEquiv k ι ιAnc
  let Qt := (Q ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e
  let Pt := (P ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e
  let At := (A ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e
  have hAt : At ∈ unitaryGroup (Fin k → ι × ιAnc) ℂ := by
    have hAA : Aᴴ * A = 1 := (mem_unitaryGroup_iff').mp hA
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    dsimp only [At]
    rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ e e e, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hAA, Matrix.one_mul, one_kronecker_one,
      submatrix_one_equiv]
  have hpair : ∀ (M X : Matrix (Fin k → ι) (Fin k → ι) ℂ),
      (M * ancillaMomentChannel ν ρAnc k X).trace =
        ((M ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)).submatrix e e *
          momentChannel ν k ((X ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).trace := by
    intro M X
    change (M * partialTraceRight ((momentChannel ν k
      ((X ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).submatrix e.symm e.symm)).trace = _
    rw [← trace_kronecker_one_mul]
    have htr : ((M ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)) *
        (momentChannel ν k ((X ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).submatrix
          e.symm e.symm).trace =
        (((M ⊗ₖ (1 : Matrix (Fin k → ιAnc) (Fin k → ιAnc) ℂ)) *
          (momentChannel ν k ((X ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).submatrix
            e.symm e.symm).submatrix e e).trace :=
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    rw [htr, ← submatrix_mul_equiv _ _ e e e]
    congr 2
  have hpovm_bound : ∀ {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hρ : IsDensityMatrix ρ)
      {M : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hM : IsOrthogonalProjector M),
      2 * |(M * momentChannel μ k ρ).trace.re -
          (M * ancillaMomentChannel ν ρAnc k ρ).trace.re| ≤
        diamondNorm (momentChannel μ k - ancillaMomentChannel ν ρAnc k) := by
    intro ρ hρ M hM
    have hμρ := isDensityMatrix_momentChannel μ k hρ
    have hνρ := isDensityMatrix_ancillaMomentChannel ν hAnc k hρ
    have hp := (povmOfProjector hM).abs_sum_densityProb_sub_le_traceDistance {false} hμρ hνρ
    simp only [Finset.sum_singleton, povmOfProjector_densityProb_false] at hp
    have htd : traceDistance (momentChannel μ k ρ) (ancillaMomentChannel ν ρAnc k ρ) =
        ((momentChannel μ k - ancillaMomentChannel ν ρAnc k) ρ).traceNorm / 2 := rfl
    rw [htd] at hp
    have hdn := traceNorm_le_diamondNorm (momentChannel μ k - ancillaMomentChannel ν ρAnc k) hρ
    linarith
  let δ := diamondNorm (momentChannel μ k - ancillaMomentChannel ν ρAnc k)
  let f := (Q * ancillaMomentChannel ν ρAnc k (rhoQ Q)).trace.re
  let f' := (P * momentChannel μ k (adMatrix A (rhoQ Q))).trace.re
  have hρQ : IsDensityMatrix (rhoQ Q) := isDensityMatrix_rhoQ hQ hQne
  have hAρQ : IsDensityMatrix (adMatrix A (rhoQ Q)) := isDensityMatrix_adMatrix hA hρQ
  have hμρQ : momentChannel μ k (rhoQ Q) = rhoQ Q := by
    rw [rhoQ_eq_smul, map_smul, hQinv.eq]
  have hprobμ1 : (Q * momentChannel μ k (rhoQ Q)).trace.re = 1 := by
    rw [hμρQ, mul_rhoQ_self hQ, hρQ.trace_eq_one, Complex.one_re]
  have hbound1 : 2 * (1 - f) ≤ δ := by
    have h4 := hpovm_bound hρQ hQ
    rw [hprobμ1] at h4
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans h4
  have hρAncPow_psd : (kroneckerPow ρAnc k).PosSemidef :=
    (isDensityMatrix_kroneckerPow hAnc k).posSemidef
  have hAd_init : (adMatrix A (rhoQ Q) ⊗ₖ kroneckerPow ρAnc k).submatrix e e =
      adMatrix At ((rhoQ Q ⊗ₖ kroneckerPow ρAnc k).submatrix e e) := by
    rw [← submatrix_adMatrix e]
    congr 1
    simp only [adMatrix_apply, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hpt : ∀ W ∈ ν.support,
      (Qt * adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k)
          ((rhoQ Q ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).trace.re ≤
        (Pt * adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k)
          ((adMatrix A (rhoQ Q) ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).trace.re := by
    intro W hW
    let U := kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k
    have hU : U ∈ unitaryGroup (Fin k → ι × ιAnc) ℂ := kroneckerPow_mem_unitaryGroup W.prop k
    let B := adMatrix U At
    have hB : B ∈ unitaryGroup (Fin k → ι × ιAnc) ℂ := adMatrix_mem_unitaryGroup hU hAt
    have hBU : B * U = U * At := by
      have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      simp only [B, adMatrix_apply, Matrix.mul_assoc, hUU, Matrix.mul_one]
    let σ₀ := (rhoQ Q ⊗ₖ kroneckerPow ρAnc k).submatrix e e
    have hσ₀_psd : σ₀.PosSemidef := (hρQ.posSemidef.kronecker hρAncPow_psd).submatrix e
    have hσ_eq : adMatrix U (adMatrix At σ₀) = adMatrix B (adMatrix U σ₀) := by
      rw [← adMatrix_mul, ← adMatrix_mul, hBU]
    have hdiff_psd : (Pt - adMatrix B Qt).PosSemidef := Matrix.le_iff.mp (hsupp W hW)
    have hnonneg : 0 ≤ ((Pt - adMatrix B Qt) * adMatrix U (adMatrix At σ₀)).trace.re :=
      (Complex.nonneg_iff.mp
        (hdiff_psd.trace_mul_nonneg (posSemidef_adMatrix U (posSemidef_adMatrix At hσ₀_psd)))).1
    have hcyc : (adMatrix B Qt * adMatrix U (adMatrix At σ₀)).trace =
        (Qt * adMatrix U σ₀).trace := by
      rw [hσ_eq]
      exact trace_adMatrix_mul_adMatrix_of_unitary hB Qt (adMatrix U σ₀)
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, hcyc] at hnonneg
    rw [hAd_init]
    linarith
  have : SecondCountableTopology (unitaryGroup (ι × ιAnc) ℂ) :=
    secondCountableTopology_unitaryGroup
  have hae : ∀ᵐ (W : unitaryGroup (ι × ιAnc) ℂ) ∂ν,
      (Qt * adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k)
          ((rhoQ Q ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).trace.re ≤
        (Pt * adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k)
          ((adMatrix A (rhoQ Q) ⊗ₖ kroneckerPow ρAnc k).submatrix e e)).trace.re := by
    filter_upwards [ν.support_mem_ae] with W hW using hpt W hW
  have hint_fn : ∀ (M X : Matrix (Fin k → ι × ιAnc) (Fin k → ι × ιAnc) ℂ),
      Integrable (fun W : unitaryGroup (ι × ιAnc) ℂ ↦
        (M * adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k) X).trace.re) ν := by
    intro M X
    have hcont : Continuous (fun W : unitaryGroup (ι × ιAnc) ℂ ↦
        (M * adMatrix (kroneckerPow (W : Matrix (ι × ιAnc) (ι × ιAnc) ℂ) k) X).trace.re) := by
      simp only [trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact Complex.continuous_re.comp
        (continuous_const.mul (continuous_adMatrix_kroneckerPow_entry k X j i))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprobν2 : f ≤ (P * ancillaMomentChannel ν ρAnc k (adMatrix A (rhoQ Q))).trace.re := by
    dsimp only [f]
    rw [hpair Q (rhoQ Q), hpair P (adMatrix A (rhoQ Q)), re_trace_mul_momentChannel,
      re_trace_mul_momentChannel]
    exact integral_mono_ae (hint_fn Qt _) (hint_fn Pt _) hae
  have hbound2 : 2 * (f - f') ≤ δ := by
    have h4 := hpovm_bound hAρQ hP
    have habs : (P * ancillaMomentChannel ν ρAnc k (adMatrix A (rhoQ Q))).trace.re - f' ≤
        |f' - (P * ancillaMomentChannel ν ρAnc k (adMatrix A (rhoQ Q))).trace.re| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  linarith

end Ancillas

/-! ### Vectorization isometry, local enlargement, and Theorem 2 (`thm:thm2`) -/

section Theorem2

variable {ι ιL ιR : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ιL] [DecidableEq ιL] [Fintype ιR] [DecidableEq ιR]

/-- Vectorization map `J_Ψ(O) = (O ⊗ I)|Ψ⟩` sending an operator `O` on `ℂ^ι` to a bipartite vector
in `ℂ^{ι × ι}`. -/
noncomputable def vecMap (ψ : EuclideanSpace ℂ (ι × ι)) :
    Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun O := WithLp.toLp 2 ((O ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp)
  map_add' O₁ O₂ := by
    ext p
    simp [add_kronecker, add_mulVec]
  map_smul' c O := by
    ext p
    simp [smul_kronecker, smul_mulVec]

theorem vecMap_apply (ψ : EuclideanSpace ℂ (ι × ι)) (O : Matrix ι ι ℂ) :
    (vecMap ψ O).ofLp = (O ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp := by
  rfl

/-- For a maximally entangled state `|Ψ⟩`, `J_Ψ` is an isometry from the normalized
Hilbert–Schmidt inner product `d⁻¹ Tr(O₁ᴴ O₂)` to `ℂ^{ι × ι}`. -/
theorem inner_vecMap {ψ : EuclideanSpace ℂ (ι × ι)} (hψ : IsMaximallyEntangled ψ)
    (O₁ O₂ : Matrix ι ι ℂ) :
    inner ℂ (vecMap ψ O₁) (vecMap ψ O₂) =
      ((Fintype.card ι : ℂ)⁻¹) * (O₁ᴴ * O₂).trace := by
  have htr : (((O₁ᴴ * O₂) ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState ψ).trace =
      ((Fintype.card ι : ℂ)⁻¹) * (O₁ᴴ * O₂).trace := by
    rw [trace_kronecker_one_mul, hψ.partialTraceRight_eq, Matrix.mul_smul, Matrix.mul_one,
      trace_smul, smul_eq_mul]
  rw [← htr]
  have hmul : ((O₁ᴴ * O₂) ⊗ₖ (1 : Matrix ι ι ℂ)) =
      (O₁ ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ * (O₂ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [hmul, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [vecMap_apply, dotProduct, mulVec, trace, Matrix.diag, Matrix.mul_apply,
    pureState_apply, conjTranspose_apply, Pi.star_apply, star_sum, star_mul']
  calc
    ∑ p : ι × ι,
        (∑ r : ι × ι, (O₂ ⊗ₖ (1 : Matrix ι ι ℂ)) p r * ψ.ofLp r) *
          ∑ q : ι × ι, star ((O₁ ⊗ₖ (1 : Matrix ι ι ℂ)) p q) * star (ψ.ofLp q)
      = ∑ p : ι × ι, ∑ q : ι × ι, ∑ r : ι × ι,
          star ((O₁ ⊗ₖ (1 : Matrix ι ι ℂ)) p q) * (O₂ ⊗ₖ (1 : Matrix ι ι ℂ)) p r *
            (ψ.ofLp r * star (ψ.ofLp q)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ q : ι × ι, ∑ r : ι × ι,
          (∑ p : ι × ι, star ((O₁ ⊗ₖ (1 : Matrix ι ι ℂ)) p q) *
            (O₂ ⊗ₖ (1 : Matrix ι ι ℂ)) p r) *
          (ψ.ofLp r * star (ψ.ofLp q)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm

/-- For a maximally entangled state `|Ψ⟩`, `J_Ψ : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι)` is
a linear isomorphism. -/
theorem vecMap_bijective [Nonempty ι] {ψ : EuclideanSpace ℂ (ι × ι)}
    (hψ : IsMaximallyEntangled ψ) : Function.Bijective (vecMap ψ) := by
  have hinj : Function.Injective (vecMap ψ) := by
    rw [injective_iff_map_eq_zero]
    intro O hO
    have h0 := inner_vecMap hψ O O
    rw [hO, inner_zero_right] at h0
    have hd : ((Fintype.card ι : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have htr0 : (Oᴴ * O).trace = 0 := (mul_eq_zero.mp h0.symm).resolve_left hd
    have hsum : ∑ i : ι, ∑ j : ι, ‖O i j‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re htr0
      simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        Complex.zero_re] at hre
      rw [Finset.sum_comm, ← hre]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    ext i j
    have hle1 : ‖O i j‖ ^ 2 ≤ ∑ k : ι, ‖O i k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖O i k‖ ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hle2 : ∑ k : ι, ‖O i k‖ ^ 2 ≤ ∑ r : ι, ∑ k : ι, ‖O r k‖ ^ 2 :=
      Finset.single_le_sum (f := fun r ↦ ∑ k : ι, ‖O r k‖ ^ 2)
        (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsq0 : ‖O i j‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hdim : Module.finrank ℂ (Matrix ι ι ℂ) = Module.finrank ℂ (EuclideanSpace ℂ (ι × ι)) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, finrank_euclideanSpace,
      Fintype.card_prod]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The canonical local enlargement orthogonal projector `Π_L(|Ψ⟩⟨Ψ|) = J_Ψ P_L J_Ψ⁻¹` on
`(ιL × ιR) × (ιL × ιR)` (Eq. (8)–(9) of `arXiv:2608.13528`). -/
noncomputable def maxEntangledEnlargementProj [Nonempty ιL] [Nonempty ιR]
    {ψ : EuclideanSpace ℂ ((ιL × ιR) × (ιL × ιR))} (hψ : IsMaximallyEntangled ψ) :
    Matrix ((ιL × ιR) × (ιL × ιR)) ((ιL × ιR) × (ιL × ιR)) ℂ :=
  let J := LinearEquiv.ofBijective (vecMap ψ) (vecMap_bijective hψ)
  Matrix.toEuclideanLin.symm (J.toLinearMap.comp ((hsProjLeft ιL ιR).comp J.symm.toLinearMap))

theorem maxEntangledEnlargementProj_mulVec [Nonempty ιL] [Nonempty ιR]
    {ψ : EuclideanSpace ℂ ((ιL × ιR) × (ιL × ιR))} (hψ : IsMaximallyEntangled ψ)
    (O : Matrix (ιL × ιR) (ιL × ιR) ℂ) :
    maxEntangledEnlargementProj hψ *ᵥ (vecMap ψ O).ofLp =
      (vecMap ψ (hsProjLeft ιL ιR O)).ofLp := by
  let J := LinearEquiv.ofBijective (vecMap ψ) (vecMap_bijective hψ)
  have h1 : (maxEntangledEnlargementProj hψ).toEuclideanLin (vecMap ψ O) =
      vecMap ψ (hsProjLeft ιL ιR O) := by
    unfold maxEntangledEnlargementProj
    rw [LinearEquiv.apply_symm_apply]
    change J (hsProjLeft ιL ιR (J.symm (J O))) = J (hsProjLeft ιL ιR O)
    rw [J.symm_apply_apply]
  exact congrArg WithLp.ofLp h1

theorem isOrthogonalProjector_maxEntangledEnlargementProj [Nonempty ιL] [Nonempty ιR]
    {ψ : EuclideanSpace ℂ ((ιL × ιR) × (ιL × ιR))} (hψ : IsMaximallyEntangled ψ) :
    IsOrthogonalProjector (maxEntangledEnlargementProj hψ) := by
  let P := maxEntangledEnlargementProj hψ
  let J := LinearEquiv.ofBijective (vecMap ψ) (vecMap_bijective hψ)
  have hP_lin : ∀ O, P.toEuclideanLin (vecMap ψ O) = vecMap ψ (hsProjLeft ιL ιR O) := fun O ↦ by
    ext p
    exact congr_fun (maxEntangledEnlargementProj_mulVec hψ O) p
  have hHerm : P.IsHermitian := by
    have hsym : ∀ u v : EuclideanSpace ℂ ((ιL × ιR) × (ιL × ιR)),
        inner ℂ (P.toEuclideanLin u) v = inner ℂ u (P.toEuclideanLin v) := by
      intro u v
      obtain ⟨O₁, rfl⟩ := J.surjective u
      obtain ⟨O₂, rfl⟩ := J.surjective v
      change inner ℂ (P.toEuclideanLin (vecMap ψ O₁)) (vecMap ψ O₂) =
        inner ℂ (vecMap ψ O₁) (P.toEuclideanLin (vecMap ψ O₂))
      rw [hP_lin O₁, hP_lin O₂, inner_vecMap hψ, inner_vecMap hψ]
      congr 1
      have h1 : ((hsProjLeft ιL ιR O₁)ᴴ * O₂).trace =
          ((Fintype.card ιR : ℂ)⁻¹) * ((partialTraceRight O₁)ᴴ * partialTraceRight O₂).trace := by
        rw [← conjTranspose_conjTranspose O₂, ← conjTranspose_mul, trace_conjTranspose,
          trace_conjTranspose_mul_hsProjLeft]
        simp only [star_mul', star_inv₀, star_natCast, ← trace_conjTranspose, conjTranspose_mul,
          conjTranspose_conjTranspose]
      rw [h1, trace_conjTranspose_mul_hsProjLeft]
    ext i j
    have h := hsym (ket i) (ket j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
    have hL : (ket j).ofLp ⬝ᵥ star (P.toEuclideanLin (ket i)).ofLp = star (P j i) := by
      simp only [dotProduct, ket_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      change star ((P *ᵥ (ket i).ofLp) j) = star (P j i)
      simp [mulVec, dotProduct, ket_apply]
    have hR : (P.toEuclideanLin (ket j)).ofLp ⬝ᵥ star (ket i).ofLp = P i j := by
      simp only [dotProduct, Pi.star_apply, ket_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_one, mul_one]
        change (P *ᵥ (ket j).ofLp) i = P i j
        simp [mulVec, dotProduct, ket_apply]
      · intro k _ hk; simp [hk]
      · simp
    rw [hL, hR] at h
    rw [conjTranspose_apply]
    exact h
  have hidem : P * P = P := by
    apply Matrix.toEuclideanLin.injective
    ext u : 1
    obtain ⟨O, rfl⟩ := J.surjective u
    change (P * P).toEuclideanLin (vecMap ψ O) = P.toEuclideanLin (vecMap ψ O)
    have hmul : (P * P).toEuclideanLin (vecMap ψ O) =
        P.toEuclideanLin (P.toEuclideanLin (vecMap ψ O)) := by
      ext p
      change ((P * P) *ᵥ (vecMap ψ O).ofLp) p = (P *ᵥ (P *ᵥ (vecMap ψ O).ofLp)) p
      rw [Matrix.mulVec_mulVec]
    rw [hmul, hP_lin O, hP_lin (hsProjLeft ιL ιR O), hsProjLeft_idem]
  exact isOrthogonalProjector_iff.mpr ⟨hHerm, hidem⟩

/-- **Theorem 2 (`thm:thm2`, `eq:q-group`, `eq:thm2`)**: Let `G ≤ U(H_L ⊗ H_{\bar L})` be compact
and possess a maximally entangled `G`-invariant state `Q = |Ψ⟩⟨Ψ|`. Let `V ∈ U(H_L ⊗ H_{\bar L})`
and let `μE` be any probability ensemble on `U(H_L ⊗ H_{\bar L})` such that
`Ad_U(V) ∈ U(H_L) ⊗ I_{\bar L}` for every `U ∈ supp(μE)`. Then
`‖Φ_{μE}^(2) - Φ_{μ_G}^(2)‖_◇ ≥ 1 - q_G(V, L)`. -/
theorem diamondNorm_momentChannel_two_ge_one_sub_qGroup [Nonempty ιL] [Nonempty ιR]
    (G : Subgroup (unitaryGroup (ιL × ιR) ℂ)) [CompactSpace G]
    {ψ : EuclideanSpace ℂ ((ιL × ιR) × (ιL × ιR))}
    (hψ_ent : IsMaximallyEntangled ψ)
    (hψ_inv : ∀ g : G, adMatrix ((g : Matrix (ιL × ιR) (ιL × ιR) ℂ) ⊗ₖ
      (g : Matrix (ιL × ιR) (ιL × ιR) ℂ)) (pureState ψ) = pureState ψ)
    {V : Matrix (ιL × ιR) (ιL × ιR) ℂ} (hV : V ∈ unitaryGroup (ιL × ιR) ℂ)
    (μE : Measure (unitaryGroup (ιL × ιR) ℂ)) [IsProbabilityMeasure μE]
    (hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup ιL ℂ,
      adMatrix (U : Matrix (ιL × ιR) (ιL × ιR) ℂ) V = U_L ⊗ₖ (1 : Matrix ιR ιR ℂ)) :
    1 - qGroup G V ≤
      diamondNorm (momentChannel μE 2 - momentChannel (haarMeasureOn G) 2) := by
  let ι := ιL × ιR
  let e := pairEquiv ι
  let Q : Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ := (pureState ψ).submatrix e e
  let P : Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ := (maxEntangledEnlargementProj hψ_ent).submatrix e e
  let A : Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ := (V ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix e e
  have hQ_proj : IsOrthogonalProjector Q := hψ_ent.isOrthogonalProjector_pureState.submatrix e
  have hQ_tr : Q.trace = 1 := by
    have : Q.trace = (pureState ψ).trace := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [this, trace_pureState, hψ_ent.norm_eq_one, one_pow, Complex.ofReal_one]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, trace_zero] at hQ_tr
    exact zero_ne_one hQ_tr
  have hρQ_eq : rhoQ Q = Q := by
    rw [rhoQ_eq_smul, hQ_tr, inv_one, one_smul]
  have hQ_inv : IsEnsembleInvariant (haarMeasureOn G) 2 Q := by
    refine isEnsembleInvariant_haarMeasureOn_of_forall G 2 fun g ↦ ?_
    rw [← reindex_kronecker_eq_kroneckerPow_two, ← submatrix_adMatrix e, hψ_inv g]
  have hP_proj : IsOrthogonalProjector P :=
    (isOrthogonalProjector_maxEntangledEnlargementProj hψ_ent).submatrix e
  have hA_unit : A ∈ unitaryGroup (Fin 2 → ι) ℂ := by
    have hVV : Vᴴ * V = 1 := (mem_unitaryGroup_iff').mp hV
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    dsimp only [A]
    rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ e e e, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hVV, Matrix.one_mul, one_kronecker_one,
      submatrix_one_equiv]
  have hsupp1 : ∀ U ∈ μE.support,
      adMatrix (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) 2) A) Q ≤ P := by
    intro U hU
    obtain ⟨U_L, _, hUV⟩ := hsupp U hU
    have hAdA : adMatrix (kroneckerPow (U : Matrix ι ι ℂ) 2) A =
        ((U_L ⊗ₖ (1 : Matrix ιR ιR ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix e e := by
      rw [← reindex_kronecker_eq_kroneckerPow_two, ← submatrix_adMatrix e]
      congr 1
      have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (mem_unitaryGroup_iff).mp U.prop
      simp only [adMatrix_apply, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_one, hUU]
      rw [← adMatrix_apply, hUV]
    let B : Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ :=
      adMatrix (kroneckerPow (U : Matrix ι ι ℂ) 2) A
    have hB_unit : B ∈ unitaryGroup (Fin 2 → ι) ℂ :=
      adMatrix_mem_unitaryGroup (kroneckerPow_mem_unitaryGroup U.prop 2) hA_unit
    apply (hQ_proj.adMatrix hB_unit).le_of_mul_eq hP_proj
    change P * adMatrix B Q = adMatrix B Q
    dsimp only [B]
    rw [hAdA, ← submatrix_adMatrix e, submatrix_mul_equiv _ _ e e e]
    congr 1
    have hAd_pure : adMatrix ((U_L ⊗ₖ (1 : Matrix ιR ιR ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) (pureState ψ) =
        pureState (vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))) := by
      rw [adMatrix_apply, ← densityConj_apply, densityConj_pureState]
      rfl
    rw [hAd_pure]
    have hfix : maxEntangledEnlargementProj hψ_ent *ᵥ
        (vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))).ofLp =
        (vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))).ofLp := by
      rw [maxEntangledEnlargementProj_mulVec, hsProjLeft_kronecker_one]
    ext p q
    simp only [Matrix.mul_apply, pureState_apply]
    have hsum : ∑ r, maxEntangledEnlargementProj hψ_ent p r *
        ((vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))).ofLp r *
          star ((vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))).ofLp q)) =
        (maxEntangledEnlargementProj hψ_ent *ᵥ
          (vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))).ofLp) p *
          star ((vecMap ψ (U_L ⊗ₖ (1 : Matrix ιR ιR ℂ))).ofLp q) := by
      rw [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum, hfix]
  have hthm1 := diamondNorm_momentChannel_sub_ge (haarMeasureOn G) μE 2
    hQ_proj hQ_ne hQ_inv hP_proj hA_unit hsupp1
  rw [diamondNorm_sub_comm] at hthm1
  have hacc : (P * momentChannel (haarMeasureOn G) 2 (adMatrix A (rhoQ Q))).trace.re =
      qGroup G V := by
    rw [hρQ_eq, re_trace_mul_momentChannel]
    have hcont : Continuous (fun U : unitaryGroup ι ℂ ↦
        (P * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) 2) (adMatrix A Q)).trace.re) := by
      simp only [trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      exact Complex.continuous_re.comp
        (continuous_const.mul (continuous_adMatrix_kroneckerPow_entry 2 (adMatrix A Q) j i))
    rw [integral_haarMeasureOn G hcont, qGroup_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    let Wm : Matrix ι ι ℂ := (W : Matrix ι ι ℂ)
    have hW_mem : Wm ∈ unitaryGroup ι ℂ := (W : unitaryGroup ι ℂ).prop
    have h1 : (P * adMatrix (kroneckerPow Wm 2) (adMatrix A Q)).trace =
        (maxEntangledEnlargementProj hψ_ent *
          adMatrix (adMatrix Wm V ⊗ₖ (1 : Matrix ι ι ℂ)) (pureState ψ)).trace := by
      rw [← reindex_kronecker_eq_kroneckerPow_two, ← submatrix_adMatrix e, ← submatrix_adMatrix e,
        submatrix_mul_equiv _ _ e e e]
      have htr_eq : ((maxEntangledEnlargementProj hψ_ent *
          adMatrix (Wm ⊗ₖ Wm) (adMatrix (V ⊗ₖ 1) (pureState ψ))).submatrix e e).trace =
          (maxEntangledEnlargementProj hψ_ent *
          adMatrix (Wm ⊗ₖ Wm) (adMatrix (V ⊗ₖ 1) (pureState ψ))).trace :=
        Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [htr_eq]
      congr 2
      have hWW : Wmᴴ * Wm = 1 := (mem_unitaryGroup_iff').mp hW_mem
      have hcomm : (Wm ⊗ₖ Wm) * (V ⊗ₖ (1 : Matrix ι ι ℂ)) =
          (adMatrix Wm V ⊗ₖ (1 : Matrix ι ι ℂ)) * (Wm ⊗ₖ Wm) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          adMatrix_apply, Matrix.mul_assoc (Wm * V) Wmᴴ Wm, hWW, Matrix.mul_one]
      rw [← adMatrix_mul, hcomm, adMatrix_mul, hψ_inv W]
    rw [h1]
    have hAd_pure : adMatrix (adMatrix Wm V ⊗ₖ (1 : Matrix ι ι ℂ)) (pureState ψ) =
        pureState (vecMap ψ (adMatrix Wm V)) := by
      rw [adMatrix_apply, ← densityConj_apply, densityConj_pureState]
      rfl
    rw [hAd_pure]
    have htr_inner : (maxEntangledEnlargementProj hψ_ent *
        pureState (vecMap ψ (adMatrix Wm V))).trace =
        inner ℂ (vecMap ψ (adMatrix Wm V)) (vecMap ψ (hsProjLeft ιL ιR (adMatrix Wm V))) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, ← maxEntangledEnlargementProj_mulVec hψ_ent]
      simp only [trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [htr_inner, inner_vecMap hψ_ent]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-- **Eq. (14) (`eq:otocbound`)**: Pauli-averaged OTOC reformulation of Theorem 2 when the
complement subsystem consists of `mR` qubits. -/
theorem diamondNorm_momentChannel_two_ge_one_sub_otoc [Nonempty ιL] {mR : ℕ}
    (G : Subgroup (unitaryGroup (ιL × (Fin mR → Bool)) ℂ)) [CompactSpace G]
    {ψ : EuclideanSpace ℂ ((ιL × (Fin mR → Bool)) × (ιL × (Fin mR → Bool)))}
    (hψ_ent : IsMaximallyEntangled ψ)
    (hψ_inv : ∀ g : G, adMatrix ((g : Matrix _ _ ℂ) ⊗ₖ (g : Matrix _ _ ℂ)) (pureState ψ) =
      pureState ψ)
    {V : Matrix (ιL × (Fin mR → Bool)) (ιL × (Fin mR → Bool)) ℂ}
    (hV : V ∈ unitaryGroup (ιL × (Fin mR → Bool)) ℂ)
    (μE : Measure (unitaryGroup (ιL × (Fin mR → Bool)) ℂ)) [IsProbabilityMeasure μE]
    (hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup ιL ℂ,
      adMatrix (U : Matrix _ _ ℂ) V = U_L ⊗ₖ (1 : Matrix (Fin mR → Bool) (Fin mR → Bool) ℂ)) :
    1 - ∫ W : G, pauliOTOC (adMatrix (W : Matrix _ _ ℂ) V) ∂(TauCeti.haarProb G) ≤
      diamondNorm (momentChannel μE 2 - momentChannel (haarMeasureOn G) 2) := by
  have h := diamondNorm_momentChannel_two_ge_one_sub_qGroup G hψ_ent hψ_inv hV μE hsupp
  have hq : qGroup G V =
      ∫ W : G, pauliOTOC (adMatrix (W : Matrix _ _ ℂ) V) ∂(TauCeti.haarProb G) := by
    rw [qGroup_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    exact (pauliOTOC_eq_hsProjLeft _).symm
  rwa [← hq]

end Theorem2

/-! ### Reindexing moment channels and unitary intertwiners (Discussion, `main.tex:1064`) -/

section ReindexAndIntertwiner

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Group isomorphism `unitaryGroup ι ℂ ≃* unitaryGroup ι' ℂ` induced by a basis
equivalence `e : ι' ≃ ι`. -/
def unitaryGroupCongr (e : ι' ≃ ι) : unitaryGroup ι ℂ ≃* unitaryGroup ι' ℂ where
  toFun U := ⟨(U : Matrix ι ι ℂ).submatrix e e, by
    have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := (mem_unitaryGroup_iff').mp U.prop
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv _ _ e e e, hUU, submatrix_one_equiv]⟩
  invFun U := ⟨(U : Matrix ι' ι' ℂ).submatrix e.symm e.symm, by
    have hUU : (U : Matrix ι' ι' ℂ)ᴴ * (U : Matrix ι' ι' ℂ) = 1 := (mem_unitaryGroup_iff').mp U.prop
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv _ _ e.symm e.symm e.symm, hUU, submatrix_one_equiv]⟩
  left_inv U := by ext i j; simp
  right_inv U := by ext i j; simp
  map_mul' U V := by
    ext i j
    change ((U : Matrix ι ι ℂ) * V).submatrix e e i j =
      ((U : Matrix ι ι ℂ).submatrix e e * (V : Matrix ι ι ℂ).submatrix e e) i j
    rw [submatrix_mul_equiv _ _ e e e]

theorem unitaryGroupCongr_apply (e : ι' ≃ ι) (U : unitaryGroup ι ℂ) :
    ((unitaryGroupCongr e U : unitaryGroup ι' ℂ) : Matrix ι' ι' ℂ) =
      (U : Matrix ι ι ℂ).submatrix e e := by rfl

theorem continuous_unitaryGroupCongr (e : ι' ≃ ι) : Continuous (unitaryGroupCongr e) := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  exact ((continuous_apply (e j)).comp
    (continuous_apply (e i) : Continuous fun M : Matrix ι ι ℂ ↦ M (e i))).comp
    continuous_subtype_val

/-- Reindexing the underlying Hilbert space basis `e : ι' ≃ ι` preserves the diamond distance
between `k`-th moment channels of pushed-forward ensembles. -/
theorem diamondNorm_momentChannel_map_congr (e : ι' ≃ ι)
    (μ ν : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    let μ' := Measure.map (unitaryGroupCongr e) μ
    let ν' := Measure.map (unitaryGroupCongr e) ν
    have : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff (continuous_unitaryGroupCongr e).aemeasurable).mpr
        inferInstance
    have : IsProbabilityMeasure ν' :=
      (Measure.isProbabilityMeasure_map_iff (continuous_unitaryGroupCongr e).aemeasurable).mpr
        inferInstance
    diamondNorm (momentChannel μ' k - momentChannel ν' k) =
      diamondNorm (momentChannel μ k - momentChannel ν k) := by
  intro μ' ν' _ _
  let ek : (Fin k → ι') ≃ (Fin k → ι) := Equiv.piCongrRight fun _ ↦ e
  have hch : ∀ (η : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure η],
      let η' := Measure.map (unitaryGroupCongr e) η
      have : IsProbabilityMeasure η' :=
        (Measure.isProbabilityMeasure_map_iff (continuous_unitaryGroupCongr e).aemeasurable).mpr
          inferInstance
      ∀ X : Matrix (Fin k → ι') (Fin k → ι') ℂ,
        momentChannel η' k X =
          (momentChannel η k (X.submatrix ek.symm ek.symm)).submatrix ek ek := by
    intro η _ η' _ X
    ext i j
    rw [momentChannel_apply, submatrix_apply, momentChannel_apply]
    rw [integral_map (continuous_unitaryGroupCongr e).aemeasurable
      (continuous_adMatrix_kroneckerPow_entry k X i j).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hpow : kroneckerPow ((unitaryGroupCongr e U : Matrix ι' ι' ℂ)) k =
        (kroneckerPow (U : Matrix ι ι ℂ) k).submatrix ek ek := by
      ext x y; simp [kroneckerPow_apply, unitaryGroupCongr, ek]
    have hsub : (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k)
        (X.submatrix ek.symm ek.symm)).submatrix ek ek =
        adMatrix ((kroneckerPow (U : Matrix ι ι ℂ) k).submatrix ek ek) X := by
      rw [submatrix_adMatrix ek]
      congr 1
      ext x y; simp
    rw [hpow, ← hsub, submatrix_apply]
  have hsub_eq : momentChannel μ' k - momentChannel ν' k =
      let reind : Matrix (Fin k → ι) (Fin k → ι) ℂ ≃ₗ[ℂ] Matrix (Fin k → ι') (Fin k → ι') ℂ :=
        { toFun := fun M ↦ M.submatrix ek ek
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun M ↦ M.submatrix ek.symm ek.symm
          left_inv := fun M ↦ by ext i j; simp
          right_inv := fun M ↦ by ext i j; simp }
      reind.toLinearMap.comp
        ((momentChannel μ k - momentChannel ν k).comp reind.symm.toLinearMap) := by
    ext X i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.sub_apply]
    rw [hch μ X, hch ν X]
    rfl
  rw [hsub_eq]
  exact diamondNorm_reindex ek (momentChannel μ k - momentChannel ν k)

/-- **Unitary intertwiner invariance (Discussion, `main.tex:1064`)**: conjugating ensembles
`μ, ν` by a fixed unitary intertwiner `Λ ∈ U(H)` preserves the diamond distance between their
`k`-th moment channels, immediately transferring depth lower bounds `d_π ≥ d_σ - 2 depth(Λ)`
between unitarily equivalent representations. -/
theorem diamondNorm_momentChannel_conj_unitary
    (Λ : unitaryGroup ι ℂ)
    (μ ν : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    let conjΛ : unitaryGroup ι ℂ → unitaryGroup ι ℂ := fun U ↦ Λ * U * Λ⁻¹
    have hcont : Continuous conjΛ :=
      (continuous_const.mul continuous_id).mul continuous_const
    let μ' := Measure.map conjΛ μ
    let ν' := Measure.map conjΛ ν
    have : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff hcont.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ν' :=
      (Measure.isProbabilityMeasure_map_iff hcont.aemeasurable).mpr inferInstance
    diamondNorm (momentChannel μ' k - momentChannel ν' k) =
      diamondNorm (momentChannel μ k - momentChannel ν k) := by
  intro conjΛ hcont μ' ν' _ _
  let Λk := kroneckerPow (Λ : Matrix ι ι ℂ) k
  have hΛk : Λk ∈ unitaryGroup (Fin k → ι) ℂ := kroneckerPow_mem_unitaryGroup Λ.prop k
  have hch : ∀ (η : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure η],
      let η' := Measure.map conjΛ η
      have : IsProbabilityMeasure η' :=
        (Measure.isProbabilityMeasure_map_iff hcont.aemeasurable).mpr inferInstance
      ∀ X : Matrix (Fin k → ι) (Fin k → ι) ℂ,
        momentChannel η' k X = adMatrix Λk (momentChannel η k (adMatrix Λkᴴ X)) := by
    intro η _ η' _ X
    ext i j
    rw [momentChannel_apply,
      integral_map hcont.aemeasurable
        (continuous_adMatrix_kroneckerPow_entry k X i j).aestronglyMeasurable]
    let Y := adMatrix Λkᴴ X
    have hlin : adMatrix Λk (momentChannel η k Y) i j =
        ∫ U, adMatrix Λk (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y) i j ∂η := by
      have hLHS : adMatrix Λk (momentChannel η k Y) i j =
          ∑ a, (∑ b, Λk i b *
            ∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a ∂η) * Λkᴴ a j := by
        rw [adMatrix_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mul_apply]
        simp only [momentChannel_apply]
      have hRHS : ∀ U : unitaryGroup ι ℂ,
          adMatrix Λk (adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y) i j =
            ∑ a, (∑ b, Λk i b * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a) * Λkᴴ a j :=
        fun U ↦ by
          rw [adMatrix_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.mul_apply]
      have hint : ∀ a b, Integrable (fun U : unitaryGroup ι ℂ ↦
          Λk i b * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a * Λkᴴ a j) η := fun a b ↦
        ((integrable_adMatrix_kroneckerPow_entry η k Y b a).const_mul _).mul_const _
      rw [hLHS]
      simp_rw [hRHS]
      calc
        ∑ a, (∑ b, Λk i b * ∫ U, adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a ∂η) * Λkᴴ a j
          = ∑ a, ∑ b, ∫ U, Λk i b * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a *
              Λkᴴ a j ∂η := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← integral_const_mul, ← integral_mul_const]
        _ = ∑ a, ∫ U, ∑ b, Λk i b * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a *
              Λkᴴ a j ∂η := by
            refine Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum _ fun b _ ↦ hint a b).symm
        _ = ∫ U, ∑ a, ∑ b, Λk i b * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a *
              Λkᴴ a j ∂η :=
            (integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b).symm
        _ = ∫ U, ∑ a, (∑ b, Λk i b * adMatrix (kroneckerPow (U : Matrix ι ι ℂ) k) Y b a) *
              Λkᴴ a j ∂η := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
            refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hlin]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only [Y]
    have hconj_eq : kroneckerPow ((conjΛ U : unitaryGroup ι ℂ) : Matrix ι ι ℂ) k =
        Λk * kroneckerPow (U : Matrix ι ι ℂ) k * Λkᴴ := by
      have hinv : ((Λ⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (Λ : Matrix ι ι ℂ)ᴴ := rfl
      simp only [conjΛ, Submonoid.coe_mul, hinv, kroneckerPow_mul, Λk, conjTranspose_kroneckerPow]
    rw [hconj_eq, adMatrix_mul, adMatrix_mul]
  have hsub_eq : momentChannel μ' k - momentChannel ν' k =
      (adMatrix Λk).comp ((momentChannel μ k - momentChannel ν k).comp (adMatrix Λkᴴ)) := by
    ext X i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Matrix.sub_apply]
    rw [hch μ X, hch ν X, map_sub, Matrix.sub_apply]
  rw [hsub_eq]
  exact diamondNorm_conj_unitary (momentChannel μ k - momentChannel ν k) hΛk

/-- Transporting a maximally entangled bipartite state along a basis equivalence `e : ι' ≃ ι`
preserves maximal entanglement. -/
theorem isMaximallyEntangled_reindex (e : ι' ≃ ι) {ψ : EuclideanSpace ℂ (ι × ι)}
    (hψ : IsMaximallyEntangled ψ) :
    IsMaximallyEntangled (WithLp.toLp 2 (fun p : ι' × ι' ↦ ψ.ofLp (e p.1, e p.2))) := by
  let ψ' : EuclideanSpace ℂ (ι' × ι') := WithLp.toLp 2 (fun p : ι' × ι' ↦ ψ.ofLp (e p.1, e p.2))
  rw [isMaximallyEntangled_iff]
  ext i j
  have hcard : Fintype.card ι' = Fintype.card ι := Fintype.card_congr e
  simp only [partialTraceRight_apply, pureState_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hsum : ∑ k : ι', ψ'.ofLp (i, k) * star (ψ'.ofLp (j, k)) =
      ∑ k : ι, ψ.ofLp (e i, k) * star (ψ.ofLp (e j, k)) :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hsum]
  have hent := congr_fun (congr_fun hψ.partialTraceRight_eq (e i)) (e j)
  simp only [partialTraceRight_apply, pureState_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hent
  simp only [hent, hcard, e.injective.eq_iff]

/-- **Eq. (14) (`eq:otocbound`) on an arbitrary basis equivalence `e : ι ≃ ιL × (Fin mR → Bool)`**:
convenience wrapper applying Theorem 2 / Eq. (14) after splitting an index set `ι` (such as
`Fin n → Bool`) into a lightcone subsystem `ιL` and complement `mR` qubits. -/
theorem diamondNorm_momentChannel_two_ge_one_sub_otoc_of_equiv {ιL : Type*} [Fintype ιL]
    [DecidableEq ιL] [Nonempty ιL] {mR : ℕ}
    (e : ι ≃ ιL × (Fin mR → Bool))
    (G : Subgroup (unitaryGroup ι ℂ)) [CompactSpace G]
    {ψ : EuclideanSpace ℂ (ι × ι)}
    (hψ_ent : IsMaximallyEntangled ψ)
    (hψ_inv : ∀ g : G, adMatrix ((g : Matrix ι ι ℂ) ⊗ₖ (g : Matrix ι ι ℂ)) (pureState ψ) =
      pureState ψ)
    {V : Matrix ι ι ℂ} (hV : V ∈ unitaryGroup ι ℂ)
    (μE : Measure (unitaryGroup ι ℂ)) [IsProbabilityMeasure μE]
    (hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup ιL ℂ,
      (adMatrix (U : Matrix ι ι ℂ) V).submatrix e.symm e.symm =
        U_L ⊗ₖ (1 : Matrix (Fin mR → Bool) (Fin mR → Bool) ℂ)) :
    1 - ∫ W : G, pauliOTOC ((adMatrix (W : Matrix ι ι ℂ) V).submatrix e.symm e.symm)
        ∂(TauCeti.haarProb G) ≤
      diamondNorm (momentChannel μE 2 - momentChannel (haarMeasureOn G) 2) := by
  let eU : unitaryGroup ι ℂ ≃* unitaryGroup (ιL × (Fin mR → Bool)) ℂ := unitaryGroupCongr e.symm
  have heU_cont : Continuous eU := continuous_unitaryGroupCongr e.symm
  have heU_symm_cont : Continuous eU.symm := by
    have : (eU.symm : unitaryGroup (ιL × (Fin mR → Bool)) ℂ → unitaryGroup ι ℂ) =
        unitaryGroupCongr e := by
      ext U i j; rfl
    rw [this]
    exact continuous_unitaryGroupCongr e
  let G' : Subgroup (unitaryGroup (ιL × (Fin mR → Bool)) ℂ) := G.map eU.toMonoidHom
  let φ : G →* G' :=
    { toFun := fun g ↦ ⟨eU g.1, ⟨g.1, g.2, rfl⟩⟩
      map_one' := by ext i j; simp [eU]
      map_mul' := fun g₁ g₂ ↦ by
        apply Subtype.ext
        exact eU.map_mul g₁.1 g₂.1 }
  have hφ_cont : Continuous φ :=
    continuous_induced_rng.mpr (heU_cont.comp continuous_subtype_val)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  have hG'_compact : CompactSpace G' :=
    ⟨by
      rw [← Set.range_eq_univ.mpr hφ_surj]
      exact isCompact_range hφ_cont⟩
  have hhaar_map : Measure.map φ (TauCeti.haarProb G) = TauCeti.haarProb G' := by
    have : IsProbabilityMeasure (Measure.map φ (TauCeti.haarProb G)) :=
      (Measure.isProbabilityMeasure_map_iff hφ_cont.aemeasurable).mpr inferInstance
    have : (Measure.map φ (TauCeti.haarProb G)).IsHaarMeasure :=
      Measure.isHaarMeasure_map_of_isFiniteMeasure (TauCeti.haarProb G) φ hφ_cont hφ_surj
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hhaarOn_map : Measure.map eU (haarMeasureOn G) = haarMeasureOn G' := by
    rw [haarMeasureOn_eq_map, haarMeasureOn_eq_map,
      Measure.map_map heU_cont.measurable continuous_subtype_val.measurable, ← hhaar_map,
      Measure.map_map continuous_subtype_val.measurable hφ_cont.measurable]
    rfl
  let μE' := Measure.map eU μE
  have hμE'_prob : IsProbabilityMeasure μE' :=
    (Measure.isProbabilityMeasure_map_iff heU_cont.aemeasurable).mpr inferInstance
  let ψ' : EuclideanSpace ℂ ((ιL × (Fin mR → Bool)) × (ιL × (Fin mR → Bool))) :=
    WithLp.toLp 2 (fun p ↦ ψ.ofLp (e.symm p.1, e.symm p.2))
  have hψ'_ent : IsMaximallyEntangled ψ' := isMaximallyEntangled_reindex e.symm hψ_ent
  have hpure' : pureState ψ' = (pureState ψ).submatrix (Equiv.prodCongr e.symm e.symm)
      (Equiv.prodCongr e.symm e.symm) := by
    ext p q
    simp only [pureState_apply, submatrix_apply]
    rfl
  have hψ'_inv : ∀ g' : G',
      adMatrix ((g' : Matrix _ _ ℂ) ⊗ₖ (g' : Matrix _ _ ℂ)) (pureState ψ') = pureState ψ' := by
    intro g'
    obtain ⟨g, rfl⟩ := hφ_surj g'
    have hgm : ((φ g : G') : Matrix _ _ ℂ) = (g : Matrix ι ι ℂ).submatrix e.symm e.symm := rfl
    have hkron : ((g : Matrix ι ι ℂ).submatrix e.symm e.symm ⊗ₖ
        (g : Matrix ι ι ℂ).submatrix e.symm e.symm) =
        ((g : Matrix ι ι ℂ) ⊗ₖ (g : Matrix ι ι ℂ)).submatrix
          (Equiv.prodCongr e.symm e.symm) (Equiv.prodCongr e.symm e.symm) := by
      ext ⟨a, b⟩ ⟨c, d⟩; rfl
    rw [hgm, hpure', hkron, ← submatrix_adMatrix (Equiv.prodCongr e.symm e.symm), hψ_inv g]
  let V' : Matrix (ιL × (Fin mR → Bool)) (ιL × (Fin mR → Bool)) ℂ := V.submatrix e.symm e.symm
  have hV' : V' ∈ unitaryGroup (ιL × (Fin mR → Bool)) ℂ := (eU ⟨V, hV⟩).prop
  have hsupp' : ∀ U' ∈ μE'.support, ∃ U_L ∈ unitaryGroup ιL ℂ,
      adMatrix (U' : Matrix _ _ ℂ) V' =
        U_L ⊗ₖ (1 : Matrix (Fin mR → Bool) (Fin mR → Bool) ℂ) := by
    intro U' hU'
    have hmem : eU.symm U' ∈ μE.support := by
      by_contra hnot
      obtain ⟨U₀, hU₀_nhds, hU₀_zero⟩ := Measure.notMem_support_iff_exists.mp hnot
      obtain ⟨s, hs_sub, hs_open, hs_mem⟩ := mem_nhds_iff.mp hU₀_nhds
      have hopen : IsOpen (eU.symm ⁻¹' s) := hs_open.preimage heU_symm_cont
      have hnhds' : eU.symm ⁻¹' s ∈ nhds U' := hopen.mem_nhds hs_mem
      have hzero' : μE' (eU.symm ⁻¹' s) = 0 := by
        rw [Measure.map_apply heU_cont.measurable hopen.measurableSet]
        have hpre : eU ⁻¹' (eU.symm ⁻¹' s) = s := by ext x; simp
        rw [hpre]
        exact measure_mono_null hs_sub hU₀_zero
      exact (Measure.notMem_support_iff_exists.mpr ⟨eU.symm ⁻¹' s, hnhds', hzero'⟩) hU'
    obtain ⟨U_L, hUL, hUV⟩ := hsupp (eU.symm U') hmem
    refine ⟨U_L, hUL, ?_⟩
    have hU'_eq : (U' : Matrix _ _ ℂ) = ((eU.symm U' : unitaryGroup ι ℂ) : Matrix ι ι ℂ).submatrix
        e.symm e.symm := by
      ext i j; simp [eU, unitaryGroupCongr]
    rw [hU'_eq, ← submatrix_adMatrix e.symm, hUV]
  have hbound := diamondNorm_momentChannel_two_ge_one_sub_otoc G' hψ'_ent hψ'_inv hV' μE' hsupp'
  have hdn_eq := diamondNorm_momentChannel_map_congr e.symm μE (haarMeasureOn G) 2
  dsimp only at hdn_eq
  have hmom_eq : momentChannel (Measure.map eU (haarMeasureOn G)) 2 =
      momentChannel (haarMeasureOn G') 2 := by
    ext X i j
    simp only [momentChannel_apply, hhaarOn_map]
  rw [hmom_eq] at hdn_eq
  rw [← hdn_eq]
  have hint_eq : ∫ W' : G', pauliOTOC (adMatrix (W' : Matrix _ _ ℂ) V') ∂(TauCeti.haarProb G') =
      ∫ W : G, pauliOTOC ((adMatrix (W : Matrix ι ι ℂ) V).submatrix e.symm e.symm)
        ∂(TauCeti.haarProb G) := by
    rw [← hhaar_map]
    have hcont : Continuous fun W' : G' ↦ pauliOTOC (adMatrix (W' : Matrix _ _ ℂ) V') := by
      simp only [pauliOTOC_eq_hsProjLeft]
      have h1 : Continuous fun W' : G' ↦
          ((adMatrix (W' : Matrix _ _ ℂ) V')ᴴ *
            hsProjLeft ιL (Fin mR → Bool) (adMatrix (W' : Matrix _ _ ℂ) V')).trace.re := by
        have hval_cont : Continuous fun W' : G' ↦
            ((W' : unitaryGroup (ιL × (Fin mR → Bool)) ℂ) :
              Matrix (ιL × (Fin mR → Bool)) (ιL × (Fin mR → Bool)) ℂ) :=
          continuous_subtype_val.comp continuous_subtype_val
        have hW_cont : ∀ i j, Continuous fun W' : G' ↦ adMatrix (W' : Matrix _ _ ℂ) V' i j := by
          intro i j
          simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
          refine continuous_finsetSum _ fun a _ ↦ ?_
          refine (continuous_finsetSum _ fun b _ ↦ ?_).mul ?_
          · exact (((continuous_apply b).comp
              ((continuous_apply i : Continuous fun M : Matrix _ _ ℂ ↦ M i).comp
                hval_cont))).mul continuous_const
          · exact continuous_star.comp ((continuous_apply a).comp
              ((continuous_apply j : Continuous fun M : Matrix _ _ ℂ ↦ M j).comp
                hval_cont))
        simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
        refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          Complex.continuous_re.comp ((continuous_star.comp (hW_cont j i)).mul ?_)
        have hhs : ∀ W' : G', hsProjLeft ιL (Fin mR → Bool) (adMatrix (W' : Matrix _ _ ℂ) V') j i =
            ((Fintype.card (Fin mR → Bool) : ℂ)⁻¹) *
              ((∑ k : Fin mR → Bool, adMatrix (W' : Matrix _ _ ℂ) V' (j.1, k) (i.1, k)) *
                (1 : Matrix (Fin mR → Bool) (Fin mR → Bool) ℂ) j.2 i.2) := fun W' ↦ by
          rw [hsProjLeft_apply, Matrix.smul_apply, kroneckerMap_apply, partialTraceRight_apply,
            smul_eq_mul]
        simp_rw [hhs]
        exact continuous_const.mul ((continuous_finsetSum _ fun k _ ↦
          hW_cont (j.1, k) (i.1, k)).mul continuous_const)
      exact continuous_const.mul h1
    rw [integral_map hφ_cont.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    have hWm : ((φ W : G') : Matrix _ _ ℂ) = (W : Matrix ι ι ℂ).submatrix e.symm e.symm := rfl
    rw [hWm, ← submatrix_adMatrix e.symm]
  rwa [← hint_eq]

end ReindexAndIntertwiner

end Papers.arxiv_2608_13528

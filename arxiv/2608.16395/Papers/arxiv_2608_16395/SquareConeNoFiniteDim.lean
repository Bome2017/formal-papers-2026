module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.SquareConeCounterexample

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# No Finite-Dimensional Realization for the Dual Square-Cone Operator System

Formalization of the infinite-dimensionality of every `C^*`-cover / `C^*`-envelope of the minimal
operator system `squareDualMinOpSys` on `C^\vee` and the dual-pair incompatibility of the
`C^*`-envelopes in Section 3.6 (`duality.tex` lines 847–855) from Markus Dannemüller and
Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- `Papers.arxiv_2608_16395.not_exists_completeOrderEmbedding_squareDualMinOpSys_herMat`,
  `not_exists_completeOrderEmbedding_squareDualMinOpSys_boundedOperators_finiteDim`, and
  `Papers.arxiv_2608_16395.not_exists_completeOrderEmbedding_squareDualMinOpSys_finiteDim_cstar`:
  `squareDualMinOpSys` admits no unital complete order embedding into `herMatOperatorSystem N`,
  into `boundedOperatorsOpSys H` for finite-dimensional `H`, or into `cstarOpSys A` for any unital
  `C^*`-algebra `A` with `FiniteDimensional ℝ (selfAdjoint A)` (Fritz, Netzer, and Thom 2014,
  used in Section 3.6, lines 847–853).
- `Papers.arxiv_2608_16395.infiniteDimensional_of_isCStarCover_squareDualMinOpSys` and
  `Papers.arxiv_2608_16395.infiniteDimensional_of_isCStarEnvelope_squareDualMinOpSys`:
  every `C^*`-cover (and in particular every `C^*`-envelope) of `squareDualMinOpSys` is
  infinite-dimensional.
- `Papers.arxiv_2608_16395.not_isDualPair_cstarEnvelopes_squareCone`:
  although `squareMaxOpSys` and `squareDualMinOpSys` stand in operator system duality, no
  `C^*`-envelope of `squareMaxOpSys` and `C^*`-cover / `C^*`-envelope of `squareDualMinOpSys` can
  form a dual pair over `ℝ` or stand in operator system duality (lines 853–855).

## Source correspondence

- `duality.tex`, Section 3.6 (lines 847–855).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Kronecker Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2608_16395

section NoFiniteDimRealizationOfSquareDual

private def pauliZHerMat : HerMat 2 :=
  ⟨!![(1 : ℂ), 0; 0, -1], by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def rotPauliHerMat (c : ℝ) : HerMat 2 :=
  let s := Real.sqrt (1 - c ^ 2)
  ⟨!![(c : ℂ), (s : ℂ); (s : ℂ), -(c : ℂ)], by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def squareTestElem (c : ℝ) : HerSpace 2 (Fin 3 → ℝ) :=
  (1 : HerMat 2) ⊗ₜ[ℝ] ![1, 0, 0] + pauliZHerMat ⊗ₜ[ℝ] ![0, 1, 0] +
    rotPauliHerMat c ⊗ₜ[ℝ] ![0, 0, 1]

private lemma squareTestElem_mem_cone {c : ℝ} (hc : c ^ 2 ≤ 1) :
    squareTestElem c ∈ squareMaxOpSys.cone 2 := by
  have hc_abs : |c| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc_abs
  let s := Real.sqrt (1 - c ^ 2)
  change (0 : CStarMatrix (Fin 2) (Fin 2) (Fin 4 → ℂ)) ≤
    (herSpaceEquivSelfAdjointMatrix 2 (Fin 4 → ℂ) (ampMap 2 squareMaxToFin4 (squareTestElem c)) : _)
  rw [cstarMatrix_fin4_nonneg_iff]
  have hentry : ∀ j : Fin 4,
      (Matrix.of fun p q : Fin 2 ↦
        (herSpaceEquivSelfAdjointMatrix 2 (Fin 4 → ℂ)
          (ampMap 2 squareMaxToFin4 (squareTestElem c)) :
            CStarMatrix (Fin 2) (Fin 2) (Fin 4 → ℂ)) p q j) =
      match j with
      | 0 => Matrix.vecMulVec ![(Real.sqrt 2 : ℂ), 0] (star ![(Real.sqrt 2 : ℂ), 0])
      | 1 => Matrix.vecMulVec ![0, (Real.sqrt 2 : ℂ)] (star ![0, (Real.sqrt 2 : ℂ)])
      | 2 => Matrix.vecMulVec ![(Real.sqrt (1 + c) : ℂ), (Real.sqrt (1 - c) : ℂ)]
              (star ![(Real.sqrt (1 + c) : ℂ), (Real.sqrt (1 - c) : ℂ)])
      | 3 => Matrix.vecMulVec ![(Real.sqrt (1 - c) : ℂ), -(Real.sqrt (1 + c) : ℂ)]
              (star ![(Real.sqrt (1 - c) : ℂ), -(Real.sqrt (1 + c) : ℂ)]) := by
    have hprod : Real.sqrt (1 + c) * Real.sqrt (1 - c) = s := by
      dsimp [s]
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; ring
    have hsq2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hsqp : ((Real.sqrt (1 + c) : ℂ) * (Real.sqrt (1 + c) : ℂ)) = 1 + (c : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (by linarith)
    have hsqm : ((Real.sqrt (1 - c) : ℂ) * (Real.sqrt (1 - c) : ℂ)) = 1 - (c : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (by linarith)
    have hprC : ((Real.sqrt (1 + c) : ℂ) * (Real.sqrt (1 - c) : ℂ)) = (s : ℂ) := by
      norm_cast
    have hprC' : ((Real.sqrt (1 - c) : ℂ) * (Real.sqrt (1 + c) : ℂ)) = (s : ℂ) := by
      rw [mul_comm]; exact hprC
    intro j
    ext p q
    fin_cases j <;> fin_cases p <;> fin_cases q <;>
      simp only [squareTestElem, map_add, ampMap_tmul, herSpaceEquivSelfAdjointMatrix_tmul,
        AddSubgroup.coe_add, CStarMatrix.add_apply, Matrix.of_apply, selfAdjoint.val_one,
        Matrix.one_apply, pauliZHerMat, rotPauliHerMat, squareMaxToFin4_val,
        Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.star_def]
    all_goals norm_num
    all_goals (try rw [hsq2])
    all_goals (try rw [hsqp])
    all_goals (try rw [hsqm])
    all_goals (try rw [hprC])
    all_goals (try rw [hprC'])
    all_goals rw [← sub_eq_add_neg]
  intro j
  rw [hentry j]
  fin_cases j <;> exact Matrix.posSemidef_vecMulVec_self_star _

private lemma posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) {v : Fin N → ℂ}
    (hv : (star v ⬝ᵥ (Q *ᵥ v)).re = 0) :
    Q *ᵥ v = 0 := by
  have hH := hQ.isHermitian
  let U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  have hspec : Q = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let w : Fin N → ℂ := Uᴴ *ᵥ v
  have hquad : (star v ⬝ᵥ (Q *ᵥ v)).re =
      ∑ j : Fin N, hH.eigenvalues j * ((w j).re ^ 2 + (w j).im ^ 2) := by
    have h1 : star v ⬝ᵥ (Q *ᵥ v) =
        star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      dsimp [w]
      rw [star_mulVec, conjTranspose_conjTranspose]
    rw [h1]
    simp only [dotProduct, mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (star (w j)), mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hquad] at hv
  have hterm0 : ∀ j : Fin N, hH.eigenvalues j * ((w j).re ^ 2 + (w j).im ^ 2) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hQ.eigenvalues_nonneg k) (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hv j
      (Finset.mem_univ j)
  have hdw : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w = 0 := by
    ext j
    simp only [mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.zero_apply]
    rcases mul_eq_zero.mp (hterm0 j) with h0 | h0
    · simp [h0]
    · have hre : (w j).re = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w j).im]) (sq_nonneg _))
      have him : (w j).im = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w j).re]) (sq_nonneg _))
      have hwj0 : w j = 0 := Complex.ext (by simpa using hre) (by simpa using him)
      rw [hwj0, mul_zero]
  rw [hspec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  change U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w) = 0
  rw [hdw, mulVec_zero]

private lemma isRoot_charpoly_of_eigenvector {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    {v : Fin N → ℂ} (hv : v ≠ 0) {μ : ℂ} (heig : M *ᵥ v = μ • v) :
    M.charpoly.IsRoot μ := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  have hsmul1 : (μ • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v = μ • v := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have h0 : ((u : Matrix (Fin N) (Fin N) ℂ)) *ᵥ v = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, hsmul1, heig, sub_self]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) * ↑u) *ᵥ v := by rw [Units.inv_mul]
      _ = (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ ((↑u : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact hv hv0

private lemma re_trace_mul_eq_sum_eigenvalues {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hH : M.IsHermitian) (Q : Matrix d d ℂ) :
    (Matrix.trace (M * Q)).re =
      ∑ l : d, hH.eigenvalues l *
        (star (fun pq ↦ (hH.eigenvectorUnitary : Matrix d d ℂ) pq l) ⬝ᵥ
          (Q *ᵥ fun pq ↦ (hH.eigenvectorUnitary : Matrix d d ℂ) pq l)).re := by
  let U : Matrix d d ℂ := (hH.eigenvectorUnitary : Matrix d d ℂ)
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  rw [Matrix.trace_mul_comm M Q]
  conv_lhs => rw [hspec]
  have hsum_eq : Matrix.trace (Q * (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ)) =
      ∑ l : d, (hH.eigenvalues l : ℂ) *
        (star (fun pq ↦ U pq l) ⬝ᵥ (Q *ᵥ fun pq ↦ U pq l)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext pq
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun pq _ ↦
      Finset.sum_congr rfl fun rs _ ↦ ?_
    ring
  rw [hsum_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma map_cone_eq_squareMax_cone (N : ℕ)
    (Φ : (Fin 3 → ℝ) →ₗ[ℝ] HerMat N)
    (hunital : squareDualMinOpSys.IsUnital (herMatOperatorSystem N) Φ)
    (hemb : squareDualMinOpSys.IsCompleteOrderEmbedding (herMatOperatorSystem N) Φ)
    (ψ : HerMat N →ₗ[ℝ] (Fin 3 → ℝ))
    (hpair2 : ∀ (z : HerSpace 2 (HerMat N)) (b : HerSpace 2 (Fin 3 → ℝ)),
      matrixDualPairing fin3DotPairing 2 (ampMap 2 ψ z) b =
        matrixDualPairing (herTracePairing N) 2 z (ampMap 2 Φ b)) :
    ((herMatOperatorSystem N).cone 2).map (ampMap 2 ψ) = squareMaxOpSys.cone 2 := by
  let B₂ := matrixDualPairing fin3DotPairing 2
  have hB₂ : IsDualPair B₂ := isDualPair_matrixDualPairing isDualPair_fin3DotPairing 2
  have : T2Space (WeakBilin B₂) := hB₂.t2Space_left
  let K₂ : PointedCone ℝ (HerSpace 2 (Fin 3 → ℝ)) := ((herMatOperatorSystem N).cone 2).map
    (ampMap 2 ψ)
  have hdual_K₂ : PointedCone.dual B₂ (K₂ : Set _) = squareDualMinOpSys.cone 2 := by
    ext b
    change (∀ a ∈ K₂, 0 ≤ B₂ a b) ↔ b ∈ squareDualMinOpSys.cone 2
    rw [← hemb.2 2, PointedCone.mem_comap,
      ((operatorSystemDuality_herMatOperatorSystem_self N).levelwise_conic 2).1]
    refine ⟨fun hb ↦ PointedCone.mem_dual.mpr fun {z} hz ↦ ?_, fun hb a ⟨z, hz, hza⟩ ↦ ?_⟩
    · change 0 ≤ matrixDualPairing (herTracePairing N) 2 z (ampMap 2 Φ b)
      rw [← hpair2]; exact hb (ampMap 2 ψ z) ⟨z, hz, rfl⟩
    · rw [← hza]
      change 0 ≤ B₂ (ampMap 2 ψ z) b
      rw [hpair2]; exact PointedCone.mem_dual.mp hb hz
  have hcl_K₂ : IsClosed (X := WeakBilin B₂) ((toWeakBilin B₂) '' (K₂ : Set _)) := by
    have : FiniteDimensional ℝ (HerMat 2) := finiteDim_herMat 2
    have : FiniteDimensional ℝ (HerMat N) := finiteDim_herMat N
    have : FiniteDimensional ℝ (HerSpace 2 (HerMat N)) :=
      Module.Finite.tensorProduct ℝ (HerMat 2) (HerMat N)
    have : FiniteDimensional ℝ (HerSpace 2 (Fin 3 → ℝ)) :=
      Module.Finite.tensorProduct ℝ (HerMat 2) (Fin 3 → ℝ)
    have : FiniteDimensional ℝ (WeakBilin B₂) := Module.Finite.equiv (toWeakBilin B₂)
    let bZ := Module.finBasis ℝ (HerSpace 2 (HerMat N))
    let dZ := Module.finrank ℝ (HerSpace 2 (HerMat N))
    let C_pi : Set (Fin dZ → ℝ) :=
      ((((herMatOperatorSystem N).aous 2).cone.comap bZ.equivFun.symm.toLinearMap :
        PointedCone ℝ (Fin dZ → ℝ)) : Set (Fin dZ → ℝ))
    have hC_closed : IsClosed C_pi :=
      isClosed_cone_piFin ((herMatOperatorSystem N).aous 2) bZ.equivFun
    let g : (Fin dZ → ℝ) →ₗ[ℝ] ℝ :=
      (matrixDualPairing (herTracePairing N) 2).flip (herUnit 2 1) ∘ₗ bZ.equivFun.symm.toLinearMap
    have hg_cont : Continuous g := g.continuous_of_finiteDimensional
    have hg_pos : ∀ y ∈ C_pi, y ≠ 0 → 0 < g y := fun y hy hy0 ↦ by
      let z := bZ.equivFun.symm y
      have hz_mem : z ∈ (herMatOperatorSystem N).cone 2 := hy
      have hz_ne0 : z ≠ 0 := fun h0 ↦ hy0 (bZ.equivFun.symm.injective (h0.trans (map_zero _).symm))
      have hPSD : (kronToMatrix 2 N z).PosSemidef := hz_mem
      have hH := hPSD.isHermitian
      have hgy : g y = ∑ pq : Fin 2 × Fin N, hH.eigenvalues pq := by
        change matrixDualPairing (herTracePairing N) 2 z (herUnit 2 1) = _
        have h1 : kronToMatrix 2 N (herUnit 2 1) = 1 := by
          rw [herUnit_def, kronToMatrix_tmul, selfAdjoint.val_one, selfAdjoint.val_one,
            Matrix.one_kronecker_one]
        rw [matrixDualPairing_herTrace_eq_trace_kron, h1, Matrix.mul_one,
          hH.trace_eq_sum_eigenvalues]
        simp [Complex.re_sum]
      rw [hgy]
      have hnn : 0 ≤ ∑ pq : Fin 2 × Fin N, hH.eigenvalues pq :=
        Finset.sum_nonneg fun pq _ ↦ hPSD.eigenvalues_nonneg pq
      refine lt_of_le_of_ne hnn fun hsum0 ↦ hz_ne0 ?_
      have heig0 : hH.eigenvalues = 0 := funext fun pq ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hPSD.eigenvalues_nonneg k).mp hsum0.symm pq
          (Finset.mem_univ pq)
      have hspec : kronToMatrix 2 N z =
          (hH.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
      apply kronToMatrix_injective 2 N
      rw [map_zero, hspec, heig0]
      simp
    let S_sph : Set (Fin dZ → ℝ) := C_pi ∩ Metric.sphere 0 1
    have hS_comp : IsCompact S_sph := (isCompact_sphere 0 1).inter_left hC_closed
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ C_pi, δ * ‖y‖ ≤ g y := by
      by_cases hSne : S_sph.Nonempty
      · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_comp.exists_isMinOn hSne hg_cont.continuousOn
        have hy₀_ne : y₀ ≠ 0 := by
          have h1 : ‖y₀‖ = 1 := by simpa using hy₀_mem.2
          intro h0; simp [h0] at h1
        refine ⟨g y₀, hg_pos y₀ hy₀_mem.1 hy₀_ne, fun y hy ↦ ?_⟩
        by_cases hy_ne : y = 0
        · subst hy_ne; simp
        · have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
          let u := ‖y‖⁻¹ • y
          have hu_mem : u ∈ S_sph := ⟨Submodule.smul_mem
            (((herMatOperatorSystem N).aous 2).cone.comap bZ.equivFun.symm.toLinearMap)
            (NNReal.mk ‖y‖⁻¹ (inv_nonneg.mpr hny_pos.le)) hy,
            by simp [u, norm_smul, inv_mul_cancel₀ hny_pos.ne']⟩
          have hle : g y₀ ≤ g u := hy₀_min hu_mem
          simp only [u, map_smul, smul_eq_mul] at hle
          exact mul_comm ‖y‖ (g y₀) ▸ (le_inv_mul_iff₀ hny_pos).mp hle
      · refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
        by_cases hy_ne : y = 0
        · subst hy_ne; simp
        · have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
          exfalso; exact hSne ⟨‖y‖⁻¹ • y, Submodule.smul_mem
            (((herMatOperatorSystem N).aous 2).cone.comap bZ.equivFun.symm.toLinearMap)
            (NNReal.mk ‖y‖⁻¹ (inv_nonneg.mpr hny_pos.le)) hy,
            by simp [norm_smul, inv_mul_cancel₀ hny_pos.ne']⟩
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hδ_ex
    let F_map : (Fin dZ → ℝ) →ₗ[ℝ] WeakBilin B₂ :=
      (toWeakBilin B₂).toLinearMap ∘ₗ ampMap 2 ψ ∘ₗ bZ.equivFun.symm.toLinearMap
    have hF_cont : Continuous F_map := F_map.continuous_of_finiteDimensional
    rw [← closure_subset_iff_isClosed]
    intro w₀ hw₀
    let evalUnit : WeakBilin B₂ → ℝ := fun w ↦ B₂ ((toWeakBilin B₂).symm w) (herUnit 2 squareUnit)
    have heval_cont : Continuous evalUnit := WeakBilin.eval_continuous B₂ (herUnit 2 squareUnit)
    let M_bound : ℝ := |evalUnit w₀| + 1
    let U : Set (WeakBilin B₂) := {w | evalUnit w < M_bound}
    have hU_open : IsOpen U := isOpen_lt heval_cont continuous_const
    have hw₀_U : w₀ ∈ U := by
      change evalUnit w₀ < |evalUnit w₀| + 1
      linarith [le_abs_self (evalUnit w₀)]
    let K_slice : Set (Fin dZ → ℝ) := C_pi ∩ Metric.closedBall 0 (M_bound / δ)
    have hK_comp : IsCompact K_slice :=
      (isCompact_closedBall 0 (M_bound / δ)).inter_left hC_closed
    have hsub_slice : ((toWeakBilin B₂) '' (K₂ : Set _)) ∩ U ⊆ F_map '' K_slice := by
      rintro w ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hwU⟩
      let y := bZ.equivFun z
      have hy_C : y ∈ C_pi := by
        have hz' : z ∈ ((herMatOperatorSystem N).aous 2).cone := hz
        change bZ.equivFun.symm y ∈ ((herMatOperatorSystem N).aous 2).cone
        simpa [y] using hz'
      have hgy_eq : g y = evalUnit (toWeakBilin B₂ (ampMap 2 ψ z)) := by
        change matrixDualPairing (herTracePairing N) 2 (bZ.equivFun.symm y) (herUnit 2 1) =
          B₂ (ampMap 2 ψ z) (herUnit 2 squareUnit)
        have hunit_amp : ampMap 2 Φ (herUnit 2 squareUnit) = herUnit 2 1 := by
          rw [herUnit_def, ampMap_tmul, show Φ squareUnit = 1 from hunital, ← herUnit_def]
        rw [bZ.equivFun.symm_apply_apply, hpair2, hunit_amp]
      have hnorm_le : ‖y‖ ≤ M_bound / δ := by
        rw [le_div_iff₀' hδ_pos]
        exact (hδ_bound y hy_C).trans (by rw [hgy_eq]; exact le_of_lt hwU)
      refine ⟨y, ⟨hy_C, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le⟩, ?_⟩
      simp [F_map, y]
    have hw₀_cl_inter : w₀ ∈ closure (((toWeakBilin B₂) '' (K₂ : Set _)) ∩ U) := by
      rw [mem_closure_iff] at hw₀ ⊢
      intro V hV hwV
      obtain ⟨x, hxVU, hxS⟩ := hw₀ (V ∩ U) (hV.inter hU_open) ⟨hwV, hw₀_U⟩
      exact ⟨x, hxVU.1, hxS, hxVU.2⟩
    have hclosed_slice : IsClosed (F_map '' K_slice) := (hK_comp.image hF_cont).isClosed
    have hw₀_in : w₀ ∈ F_map '' K_slice :=
      (closure_minimal hsub_slice hclosed_slice) hw₀_cl_inter
    rcases hw₀_in with ⟨y, ⟨hy_C, _⟩, rfl⟩
    exact ⟨ampMap 2 ψ (bZ.equivFun.symm y), ⟨bZ.equivFun.symm y, hy_C, rfl⟩, rfl⟩
  have hbipolar := dual_dual_flip_eq_closure hB₂ K₂
  ext a
  have h1 : a ∈ PointedCone.dual B₂.flip (squareDualMinOpSys.cone 2 : Set _) ↔
      a ∈ squareMaxOpSys.cone 2 := ((squareConeDuality.levelwise_conic 2).2).symm ▸ Iff.rfl
  rw [← h1, ← hdual_K₂]
  change a ∈ K₂ ↔
    a ∈ (PointedCone.dual B₂.flip (PointedCone.dual B₂ (K₂ : Set _) : Set _) : Set _)
  rw [hbipolar, mem_preimage, hcl_K₂.closure_eq]
  exact ⟨fun ha ↦ ⟨a, ha, rfl⟩,
    by rintro ⟨w, hw, hweq⟩; exact (toWeakBilin B₂).injective hweq ▸ hw⟩

/-- **Section 3.6 (lines 847–850, matrix case)**: `squareDualMinOpSys` admits no unital complete
order embedding into `herMatOperatorSystem N` for any `N : ℕ`. -/
theorem not_exists_completeOrderEmbedding_squareDualMinOpSys_herMat (N : ℕ)
    (Φ : (Fin 3 → ℝ) →ₗ[ℝ] HerMat N)
    (hunital : squareDualMinOpSys.IsUnital (herMatOperatorSystem N) Φ)
    (hemb : squareDualMinOpSys.IsCompleteOrderEmbedding (herMatOperatorSystem N) Φ) :
    False := by
  have hN_pos : 0 < N := by
    by_contra hN0; push Not at hN0; interval_cases N
    have hsub : Subsingleton (HerMat 0) :=
      ⟨fun a b ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    have h10 : squareUnit = 0 := hemb.1 (hsub.elim (Φ squareUnit) (Φ 0))
    have h := congrFun h10 0; simp [squareUnit_eq] at h
  let ψ : HerMat N →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun X ↦ ![herTracePairing N X (Φ ![1, 0, 0]),
        herTracePairing N X (Φ ![0, 1, 0]), herTracePairing N X (Φ ![0, 0, 1])]
      map_add' := fun X₁ X₂ ↦ by ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun r X ↦ by ext i; fin_cases i <;> simp [map_smul] }
  have hpair_adj : ∀ (X : HerMat N) (y : Fin 3 → ℝ),
      fin3DotPairing (ψ X) y = herTracePairing N X (Φ y) := fun X y ↦ by
    have hy : y = y 0 • ![1, 0, 0] + y 1 • ![0, 1, 0] + y 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hy]
    simp only [map_add, map_smul, smul_eq_mul, fin3DotPairing_apply, ψ, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have hpair2 : ∀ (z : HerSpace 2 (HerMat N)) (b : HerSpace 2 (Fin 3 → ℝ)),
      matrixDualPairing fin3DotPairing 2 (ampMap 2 ψ z) b =
        matrixDualPairing (herTracePairing N) 2 z (ampMap 2 Φ b) := fun z b ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul A X =>
      induction b using TensorProduct.inductionOn with
      | tmul B y => simp [ampMap_tmul, matrixDualPairing_tmul, hpair_adj]
      | add b₁ b₂ hb₁ hb₂ => rw [map_add, map_add, map_add, hb₁, hb₂]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hz₁, hz₂]
  let B₂ := matrixDualPairing fin3DotPairing 2
  let K₂ : PointedCone ℝ (HerSpace 2 (Fin 3 → ℝ)) := ((herMatOperatorSystem N).cone 2).map
    (ampMap 2 ψ)
  have hK₂_eq : K₂ = squareMaxOpSys.cone 2 :=
    map_cone_eq_squareMax_cone N Φ hunital hemb ψ hpair2
  have hlevel1_psd : ∀ y : Fin 3 → ℝ, y ∈ squareDualCone →
      ((Φ y : HerMat N) : Matrix (Fin N) (Fin N) ℂ).PosSemidef := fun y hy ↦ by
    have hmem : herUnit 1 y ∈ squareDualMinOpSys.cone 1 :=
      (mem_squareDualMinOpSys_levelOne_iff y).mpr hy
    rw [← hemb.2 1] at hmem
    have hpsd : (kronToMatrix 1 N (ampMap 1 Φ (herUnit 1 y))).PosSemidef := hmem
    have hsub : (kronToMatrix 1 N (ampMap 1 Φ (herUnit 1 y))).submatrix (fun i ↦ (0, i))
        (fun i ↦ (0, i)) = ((Φ y : HerMat N) : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j
      simp [herUnit_def, ampMap_tmul, kronToMatrix_tmul, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
    exact hsub ▸ hpsd.submatrix (fun i ↦ (0, i))
  let A₁ : Matrix (Fin N) (Fin N) ℂ := (Φ ![0, 1, 0] : Matrix (Fin N) (Fin N) ℂ)
  let A₂ : Matrix (Fin N) (Fin N) ℂ := (Φ ![0, 0, 1] : Matrix (Fin N) (Fin N) ℂ)
  have h1_sub_A₁ : ((1 : Matrix (Fin N) (Fin N) ℂ) - A₁).PosSemidef := by
    have h := hlevel1_psd (squareUnit - ![0, 1, 0])
      (by simp [mem_squareDualCone_iff, squareUnit_eq])
    rwa [map_sub, show Φ squareUnit = 1 from hunital, AddSubgroup.coe_sub, selfAdjoint.val_one] at h
  have h1_add_A₁ : ((1 : Matrix (Fin N) (Fin N) ℂ) + A₁).PosSemidef := by
    have h := hlevel1_psd (squareUnit + ![0, 1, 0])
      (by simp [mem_squareDualCone_iff, squareUnit_eq])
    rwa [map_add, show Φ squareUnit = 1 from hunital, AddSubgroup.coe_add, selfAdjoint.val_one] at h
  have h1_sub_A₂ : ((1 : Matrix (Fin N) (Fin N) ℂ) - A₂).PosSemidef := by
    have h := hlevel1_psd (squareUnit - ![0, 0, 1])
      (by simp [mem_squareDualCone_iff, squareUnit_eq])
    rwa [map_sub, show Φ squareUnit = 1 from hunital, AddSubgroup.coe_sub, selfAdjoint.val_one] at h
  have h1_add_A₂ : ((1 : Matrix (Fin N) (Fin N) ℂ) + A₂).PosSemidef := by
    have h := hlevel1_psd (squareUnit + ![0, 0, 1])
      (by simp [mem_squareDualCone_iff, squareUnit_eq])
    rwa [map_add, show Φ squareUnit = 1 from hunital, AddSubgroup.coe_add, selfAdjoint.val_one] at h
  have hroot_of_sq_le_one : ∀ c : ℝ, c ^ 2 ≤ 1 →
      (A₁ * A₂ + A₂ * A₁).charpoly.IsRoot (2 * (c : ℂ)) := fun c hc ↦ by
    have hc_abs : |c| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
    have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc_abs
    let s : ℝ := Real.sqrt (1 - c ^ 2)
    have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    have htest_mem : squareTestElem c ∈ K₂ := hK₂_eq ▸ squareTestElem_mem_cone hc
    obtain ⟨z, hz, hψz⟩ := htest_mem
    have hψz' : ampMap 2 ψ z = squareTestElem c := hψz
    let M : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ := kronToMatrix 2 N z
    have hPSD : M.PosSemidef := hz
    have hH := hPSD.isHermitian
    let u : Fin 2 × Fin N → Fin 2 × Fin N → ℂ :=
      fun l pq ↦ (hH.eigenvectorUnitary : Matrix _ _ ℂ) pq l
    have htrace_b : ∀ b : HerSpace 2 (Fin 3 → ℝ),
        ∑ l : Fin 2 × Fin N, hH.eigenvalues l *
          (star (u l) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b) *ᵥ u l)).re =
        B₂ (squareTestElem c) b := fun b ↦ by
      rw [← re_trace_mul_eq_sum_eigenvalues hH, ← matrixDualPairing_herTrace_eq_trace_kron,
        ← hpair2, hψz']
    have hb₀_val : B₂ (squareTestElem c) ((1 : HerMat 2) ⊗ₜ[ℝ] squareUnit) = 2 := by
      simp [B₂, squareTestElem, squareUnit_eq, matrixDualPairing_tmul, fin3DotPairing_apply,
        herTracePairing_apply, Matrix.trace, Fin.sum_univ_two]
    obtain ⟨l₀, hl₀_pos, hu_ne0⟩ : ∃ l₀ : Fin 2 × Fin N, 0 < hH.eigenvalues l₀ ∧ u l₀ ≠ 0 := by
      by_contra hno
      have hall : ∀ l : Fin 2 × Fin N,
          hH.eigenvalues l *
            (star (u l) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ ((1 : HerMat 2) ⊗ₜ[ℝ] squareUnit)) *ᵥ
              u l)).re ≤ 0 := fun l ↦ by
        by_cases heig : hH.eigenvalues l = 0
        · simp [heig]
        · have heig_pos : 0 < hH.eigenvalues l :=
            lt_of_le_of_ne (hPSD.eigenvalues_nonneg l) (Ne.symm heig)
          have hu0 : u l = 0 := by
            by_contra hul; exact hno ⟨l, heig_pos, hul⟩
          simp [hu0]
      have hle0 : ∑ l : Fin 2 × Fin N,
          hH.eigenvalues l *
            (star (u l) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ ((1 : HerMat 2) ⊗ₜ[ℝ] squareUnit)) *ᵥ
              u l)).re ≤ 0 := Finset.sum_nonpos fun l _ ↦ hall l
      rw [htrace_b, hb₀_val] at hle0
      linarith
    let b_Z : HerSpace 2 (Fin 3 → ℝ) :=
      (1 : HerMat 2) ⊗ₜ[ℝ] squareUnit - pauliZHerMat ⊗ₜ[ℝ] ![0, 1, 0]
    have hbZ_val : B₂ (squareTestElem c) b_Z = 0 := by
      simp [B₂, b_Z, squareTestElem, squareUnit_eq, pauliZHerMat, matrixDualPairing_tmul,
        fin3DotPairing_apply, herTracePairing_apply, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two]
      norm_num
    have hQZ_apply : ∀ (w : Fin 2 × Fin N → ℂ) (i : Fin N),
        (kronToMatrix 2 N (ampMap 2 Φ b_Z) *ᵥ w) (0, i) =
          (((1 : Matrix (Fin N) (Fin N) ℂ) - A₁) *ᵥ fun j ↦ w (0, j)) i ∧
        (kronToMatrix 2 N (ampMap 2 Φ b_Z) *ᵥ w) (1, i) =
          (((1 : Matrix (Fin N) (Fin N) ℂ) + A₁) *ᵥ fun j ↦ w (1, j)) i := fun w i ↦ by
      constructor <;>
      · simp only [b_Z, map_sub, ampMap_tmul, show Φ squareUnit = 1 from hunital,
          kronToMatrix_tmul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, selfAdjoint.val_one,
          Matrix.one_apply, pauliZHerMat, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, A₁, one_mul,
          zero_mul, neg_one_mul, sub_zero, sub_neg_eq_add, Finset.sum_const_zero, add_zero,
          zero_add]
    have hquad_Z : ∀ w : Fin 2 × Fin N → ℂ,
        star w ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b_Z) *ᵥ w) =
          star (fun i ↦ w (0, i)) ⬝ᵥ
              (((1 : Matrix (Fin N) (Fin N) ℂ) - A₁) *ᵥ fun i ↦ w (0, i)) +
            star (fun i ↦ w (1, i)) ⬝ᵥ
              (((1 : Matrix (Fin N) (Fin N) ℂ) + A₁) *ᵥ fun i ↦ w (1, i)) := fun w ↦ by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · rw [(hQZ_apply w i).1]
      · rw [(hQZ_apply w i).2]
    let v₀ : Fin N → ℂ := fun i ↦ u l₀ (0, i)
    let v₁ : Fin N → ℂ := fun i ↦ u l₀ (1, i)
    have hZ_sum0 := (htrace_b b_Z).trans hbZ_val
    have hZ_l₀ : (star (u l₀) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b_Z) *ᵥ u l₀)).re = 0 := by
      have hterm_nn : ∀ l : Fin 2 × Fin N,
          0 ≤ (star (u l) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b_Z) *ᵥ u l)).re := fun l ↦ by
        rw [hquad_Z, Complex.add_re]
        exact add_nonneg
          (Complex.nonneg_iff.mp (h1_sub_A₁.dotProduct_mulVec_nonneg _)).1
          (Complex.nonneg_iff.mp (h1_add_A₁.dotProduct_mulVec_nonneg _)).1
      have hl₀_prod0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (hPSD.eigenvalues_nonneg l) (hterm_nn l)).mp hZ_sum0 l₀ (Finset.mem_univ l₀)
      exact (mul_eq_zero.mp hl₀_prod0).resolve_left hl₀_pos.ne'
    rw [hquad_Z, Complex.add_re] at hZ_l₀
    change (star v₀ ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℂ) - A₁) *ᵥ v₀)).re +
      (star v₁ ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℂ) + A₁) *ᵥ v₁)).re = 0 at hZ_l₀
    have hA₁_v₀ : A₁ *ᵥ v₀ = v₀ := by
      have hnn0 := (Complex.nonneg_iff.mp (h1_sub_A₁.dotProduct_mulVec_nonneg v₀)).1
      have hnn1 := (Complex.nonneg_iff.mp (h1_add_A₁.dotProduct_mulVec_nonneg v₁)).1
      have h0 := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero h1_sub_A₁
        ((add_eq_zero_iff_of_nonneg hnn0 hnn1).mp hZ_l₀).1
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      exact h0.symm
    have hA₁_v₁ : A₁ *ᵥ v₁ = -v₁ := by
      have hnn0 := (Complex.nonneg_iff.mp (h1_sub_A₁.dotProduct_mulVec_nonneg v₀)).1
      have hnn1 := (Complex.nonneg_iff.mp (h1_add_A₁.dotProduct_mulVec_nonneg v₁)).1
      have h0 := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero h1_add_A₁
        ((add_eq_zero_iff_of_nonneg hnn0 hnn1).mp hZ_l₀).2
      ext i
      have hi := congrFun h0 i
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply] at hi ⊢
      linear_combination hi
    let b_R : HerSpace 2 (Fin 3 → ℝ) :=
      (1 : HerMat 2) ⊗ₜ[ℝ] squareUnit - rotPauliHerMat c ⊗ₜ[ℝ] ![0, 0, 1]
    have hbR_val : B₂ (squareTestElem c) b_R = 0 := by
      simp only [B₂, b_R, squareTestElem, squareUnit_eq, rotPauliHerMat, matrixDualPairing_tmul,
        map_add, map_sub, LinearMap.add_apply, fin3DotPairing_apply, herTracePairing_apply,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, selfAdjoint.val_one, Matrix.one_apply, Fin.isValue, zero_ne_one,
        one_ne_zero, ↓reduceIte]
      norm_num
      have htr2 : (((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ)) +
          ((s : ℂ) * (s : ℂ) + -(c : ℂ) * -(c : ℂ))).re = 2 := by
        have hcs : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
          norm_cast; linarith [hs_sq]
        have heq : ((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ)) +
            ((s : ℂ) * (s : ℂ) + -(c : ℂ) * -(c : ℂ)) = 2 := by
          linear_combination 2 * hcs
        rw [heq]; norm_num
      linarith
    have hQR_apply : ∀ (w : Fin 2 × Fin N → ℂ) (i : Fin N),
        (kronToMatrix 2 N (ampMap 2 Φ b_R) *ᵥ w) (0, i) =
          w (0, i) - (c : ℂ) * (A₂ *ᵥ fun j ↦ w (0, j)) i -
            (s : ℂ) * (A₂ *ᵥ fun j ↦ w (1, j)) i ∧
        (kronToMatrix 2 N (ampMap 2 Φ b_R) *ᵥ w) (1, i) =
          w (1, i) - (s : ℂ) * (A₂ *ᵥ fun j ↦ w (0, j)) i +
            (c : ℂ) * (A₂ *ᵥ fun j ↦ w (1, j)) i := fun w i ↦ by
      have h1 : (∑ x : Fin N, (if i = x then (1 : ℂ) else 0) * w (0, x)) = w (0, i) := by simp
      have h2 : (∑ x : Fin N, (if i = x then (1 : ℂ) else 0) * w (1, x)) = w (1, i) := by simp
      constructor
      · simp only [b_R, map_sub, ampMap_tmul, show Φ squareUnit = 1 from hunital,
          kronToMatrix_tmul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.kroneckerMap_apply, selfAdjoint.val_one, Matrix.one_apply,
          rotPauliHerMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, zero_ne_one, ↓reduceIte, A₂, one_mul, zero_mul, sub_mul, mul_assoc,
          Finset.sum_sub_distrib, Finset.mul_sum, h1]
        rw [Finset.sum_const_zero]
        ring
      · simp only [b_R, map_sub, ampMap_tmul, show Φ squareUnit = 1 from hunital,
          kronToMatrix_tmul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.kroneckerMap_apply, selfAdjoint.val_one, Matrix.one_apply,
          rotPauliHerMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, one_ne_zero, ↓reduceIte, A₂, one_mul, zero_mul, zero_sub, sub_neg_eq_add,
          sub_mul, neg_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.mul_sum, h2]
        ring
    let α : ℝ := Real.sqrt ((1 + c) / 2)
    let β : ℝ := Real.sqrt ((1 - c) / 2)
    have hα_sq : α ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
    have hβ_sq : β ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
    have hαβ_prodR : 2 * α * β = s := by
      rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)]
      calc (2 * α * β) ^ 2
          = 4 * α ^ 2 * β ^ 2 := by ring
        _ = 4 * ((1 + c) / 2) * ((1 - c) / 2) := by rw [hα_sq, hβ_sq]
        _ = 1 - c ^ 2 := by ring
        _ = s ^ 2 := hs_sq.symm
    have hαβ_sum : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by norm_cast; linarith
    have hαβ_diff : (α : ℂ) ^ 2 - (β : ℂ) ^ 2 = (c : ℂ) := by norm_cast; linarith
    have hαβ_prod : 2 * (α : ℂ) * (β : ℂ) = (s : ℂ) := by norm_cast
    have hquad_R : ∀ w : Fin 2 × Fin N → ℂ,
        star w ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b_R) *ᵥ w) =
          star ((α : ℂ) • (fun i ↦ w (0, i)) + (β : ℂ) • (fun i ↦ w (1, i))) ⬝ᵥ
              (((1 : Matrix (Fin N) (Fin N) ℂ) - A₂) *ᵥ
                ((α : ℂ) • (fun i ↦ w (0, i)) + (β : ℂ) • (fun i ↦ w (1, i)))) +
            star ((β : ℂ) • (fun i ↦ w (0, i)) - (α : ℂ) • (fun i ↦ w (1, i))) ⬝ᵥ
              (((1 : Matrix (Fin N) (Fin N) ℂ) + A₂) *ᵥ
                ((β : ℂ) • (fun i ↦ w (0, i)) - (α : ℂ) • (fun i ↦ w (1, i)))) := fun w ↦ by
      set w₀ : Fin N → ℂ := fun i ↦ w (0, i)
      set w₁ : Fin N → ℂ := fun i ↦ w (1, i)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hQR_apply w i).1, (hQR_apply w i).2]
      simp only [Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_sub, star_mul', RCLike.star_def, Complex.conj_ofReal]
      change (starRingEnd ℂ) (w₀ i) * (w₀ i - (c : ℂ) * (A₂ *ᵥ w₀) i - (s : ℂ) * (A₂ *ᵥ w₁) i) +
          (starRingEnd ℂ) (w₁ i) * (w₁ i - (s : ℂ) * (A₂ *ᵥ w₀) i + (c : ℂ) * (A₂ *ᵥ w₁) i) = _
      linear_combination
        -((starRingEnd ℂ) (w₀ i) * w₀ i + (starRingEnd ℂ) (w₁ i) * w₁ i) * hαβ_sum +
          ((starRingEnd ℂ) (w₀ i) * (A₂ *ᵥ w₀) i - (starRingEnd ℂ) (w₁ i) * (A₂ *ᵥ w₁) i) *
            hαβ_diff +
          ((starRingEnd ℂ) (w₀ i) * (A₂ *ᵥ w₁) i + (starRingEnd ℂ) (w₁ i) * (A₂ *ᵥ w₀) i) *
            hαβ_prod
    let yp : Fin N → ℂ := (α : ℂ) • v₀ + (β : ℂ) • v₁
    let ym : Fin N → ℂ := (β : ℂ) • v₀ - (α : ℂ) • v₁
    have hR_sum0 := (htrace_b b_R).trans hbR_val
    have hR_l₀ : (star (u l₀) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b_R) *ᵥ u l₀)).re = 0 := by
      have hterm_nn : ∀ l : Fin 2 × Fin N,
          0 ≤ (star (u l) ⬝ᵥ (kronToMatrix 2 N (ampMap 2 Φ b_R) *ᵥ u l)).re := fun l ↦ by
        rw [hquad_R, Complex.add_re]
        exact add_nonneg
          (Complex.nonneg_iff.mp (h1_sub_A₂.dotProduct_mulVec_nonneg _)).1
          (Complex.nonneg_iff.mp (h1_add_A₂.dotProduct_mulVec_nonneg _)).1
      have hl₀_prod0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (hPSD.eigenvalues_nonneg l) (hterm_nn l)).mp hR_sum0 l₀ (Finset.mem_univ l₀)
      exact (mul_eq_zero.mp hl₀_prod0).resolve_left hl₀_pos.ne'
    rw [hquad_R, Complex.add_re] at hR_l₀
    change (star yp ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℂ) - A₂) *ᵥ yp)).re +
      (star ym ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℂ) + A₂) *ᵥ ym)).re = 0 at hR_l₀
    have hA₂_yp : A₂ *ᵥ yp = yp := by
      have hnn0 := (Complex.nonneg_iff.mp (h1_sub_A₂.dotProduct_mulVec_nonneg yp)).1
      have hnn1 := (Complex.nonneg_iff.mp (h1_add_A₂.dotProduct_mulVec_nonneg ym)).1
      have h0 := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero h1_sub_A₂
        ((add_eq_zero_iff_of_nonneg hnn0 hnn1).mp hR_l₀).1
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      exact h0.symm
    have hA₂_ym : A₂ *ᵥ ym = -ym := by
      have hnn0 := (Complex.nonneg_iff.mp (h1_sub_A₂.dotProduct_mulVec_nonneg yp)).1
      have hnn1 := (Complex.nonneg_iff.mp (h1_add_A₂.dotProduct_mulVec_nonneg ym)).1
      have h0 := posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero h1_add_A₂
        ((add_eq_zero_iff_of_nonneg hnn0 hnn1).mp hR_l₀).2
      ext i
      have hi := congrFun h0 i
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply] at hi ⊢
      linear_combination hi
    have hv₀_eq : v₀ = (α : ℂ) • yp + (β : ℂ) • ym := by
      ext i; simp only [yp, ym, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -v₀ i * hαβ_sum
    have hv₁_eq : v₁ = (β : ℂ) • yp - (α : ℂ) • ym := by
      ext i; simp only [yp, ym, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -v₁ i * hαβ_sum
    have hA₂_v₀ : A₂ *ᵥ v₀ = (c : ℂ) • v₀ + (s : ℂ) • v₁ := by
      conv_lhs => rw [hv₀_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA₂_yp, hA₂_ym]
      ext i
      simp only [yp, ym, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination v₀ i * hαβ_diff + v₁ i * hαβ_prod
    have hA₂_v₁ : A₂ *ᵥ v₁ = (s : ℂ) • v₀ - (c : ℂ) • v₁ := by
      conv_lhs => rw [hv₁_eq]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA₂_yp, hA₂_ym]
      ext i
      simp only [yp, ym, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination v₀ i * hαβ_prod - v₁ i * hαβ_diff
    have hanticomm_v₀ : (A₁ * A₂ + A₂ * A₁) *ᵥ v₀ = (2 * (c : ℂ)) • v₀ := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA₂_v₀, hA₁_v₀,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA₁_v₀, hA₁_v₁, hA₂_v₀]
      ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hanticomm_v₁ : (A₁ * A₂ + A₂ * A₁) *ᵥ v₁ = (2 * (c : ℂ)) • v₁ := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA₂_v₁, hA₁_v₁,
        Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA₁_v₀, hA₁_v₁,
        Matrix.mulVec_neg, hA₂_v₁]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv_or : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hu_ne0 (funext fun ⟨p, i⟩ ↦ by
        fin_cases p
        · exact congrFun hboth.1 i
        · exact congrFun hboth.2 i)
    rcases hv_or with hv₀_ne | hv₁_ne
    · exact isRoot_charpoly_of_eigenvector (A₁ * A₂ + A₂ * A₁) hv₀_ne hanticomm_v₀
    · exact isRoot_charpoly_of_eigenvector (A₁ * A₂ + A₂ * A₁) hv₁_ne hanticomm_v₁
  let P := (A₁ * A₂ + A₂ * A₁).charpoly
  have hP_ne0 : P ≠ 0 := (Matrix.charpoly_monic (A₁ * A₂ + A₂ * A₁)).ne_zero
  let f : Fin (N + 1) → ℂ := fun k ↦ (((2 * ((k : ℝ) / ((N : ℝ) + 1)) : ℝ)) : ℂ)
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hre : (2 : ℝ) * ((k₁ : ℝ) / ((N : ℝ) + 1)) = 2 * ((k₂ : ℝ) / ((N : ℝ) + 1)) :=
      Complex.ofReal_injective hk
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdiv : (k₁ : ℝ) / ((N : ℝ) + 1) = (k₂ : ℝ) / ((N : ℝ) + 1) := by linarith
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := (div_left_inj₀ hpos.ne').mp hdiv
    exact Fin.ext (Nat.cast_injective hcast)
  have hf_mem : ∀ k : Fin (N + 1), f k ∈ P.roots.toFinset := fun k ↦ by
    let c : ℝ := (k : ℝ) / ((N : ℝ) + 1)
    have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg k) (by positivity)
    have hc1 : c ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk_le : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.2
      linarith
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    have hfk : f k = 2 * (c : ℂ) := by simp [f, c]
    have hroot : P.IsRoot (f k) := by rw [hfk]; exact hroot_of_sq_le_one c hcsq
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne0).mpr hroot)
  have hsub_fin : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem k
  have hcard1 : (Finset.univ.image f).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hcard2 : P.roots.toFinset.card ≤ N :=
    calc P.roots.toFinset.card
        ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = N := by simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hle := Finset.card_le_card hsub_fin
  omega

/-- **Section 3.6 (lines 847–853, finite-dimensional `B(H)` case)**: `squareDualMinOpSys` admits no
unital complete order embedding into `boundedOperatorsOpSys H` for any finite-dimensional complex
Hilbert space `H`. -/
theorem not_exists_completeOrderEmbedding_squareDualMinOpSys_boundedOperators_finiteDim
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H]
    (Φ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint (H →L[ℂ] H))
    (hunital : squareDualMinOpSys.IsUnital (boundedOperatorsOpSys H) Φ)
    (hemb : squareDualMinOpSys.IsCompleteOrderEmbedding (boundedOperatorsOpSys H) Φ) :
    False := by
  obtain ⟨Ψ, hΨ_unit, hΨ_emb⟩ :=
    exists_embed_herMat_of_embed_boundedOperators_finiteDim squareDualMinOpSys H Φ hunital hemb
  exact not_exists_completeOrderEmbedding_squareDualMinOpSys_herMat
    (Module.finrank ℂ H) Ψ hΨ_unit hΨ_emb

/-- **Section 3.6 (lines 847–853, finite-dimensional `C^*`-algebra case)**: `squareDualMinOpSys`
admits no unital complete order embedding into `cstarOpSys A` for any unital `C^*`-algebra `A` with
`FiniteDimensional ℝ (selfAdjoint A)`. -/
theorem not_exists_completeOrderEmbedding_squareDualMinOpSys_finiteDim_cstar
    (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℝ (selfAdjoint A)]
    (Φ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint A)
    (hunital : squareDualMinOpSys.IsUnital (cstarOpSys A) Φ)
    (hemb : squareDualMinOpSys.IsCompleteOrderEmbedding (cstarOpSys A) Φ) :
    False := by
  obtain ⟨N, Ψ, hΨ_unit, hΨ_emb⟩ :=
    exists_embed_herMat_of_embed_finiteDim_cstarAlgebra squareDualMinOpSys A Φ hunital hemb
  exact not_exists_completeOrderEmbedding_squareDualMinOpSys_herMat N Ψ hΨ_unit hΨ_emb

/-- **Section 3.6 (lines 847–853)**: every `C^*`-cover `(E₂, j₂)` of `squareDualMinOpSys` is
infinite-dimensional over `ℂ`, over `ℝ`, and on `selfAdjoint E₂`. -/
theorem infiniteDimensional_of_isCStarCover_squareDualMinOpSys
    {E₂ : Type*} [CStarAlgebra E₂] [PartialOrder E₂] [StarOrderedRing E₂]
    {j₂ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint E₂} (hcov : squareDualMinOpSys.IsCStarCover E₂ j₂) :
    ¬ FiniteDimensional ℂ E₂ ∧ ¬ FiniteDimensional ℝ E₂ ∧
      ¬ FiniteDimensional ℝ (selfAdjoint E₂) := by
  have hnot_sa : ¬ FiniteDimensional ℝ (selfAdjoint E₂) := fun hfin ↦
    not_exists_completeOrderEmbedding_squareDualMinOpSys_finiteDim_cstar E₂ j₂ hcov.1 hcov.2.1
  have hnot_R : ¬ FiniteDimensional ℝ E₂ := fun hfin ↦
    hnot_sa (FiniteDimensional.of_injective
      ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        selfAdjoint E₂ →ₗ[ℝ] E₂) Subtype.val_injective)
  have hnot_C : ¬ FiniteDimensional ℂ E₂ := fun hfin ↦
    hnot_R (FiniteDimensional.trans ℝ ℂ E₂)
  exact ⟨hnot_C, hnot_R, hnot_sa⟩

/-- **Section 3.6 (lines 847–853)**: every `C^*`-envelope `(E₂, j₂)` of `squareDualMinOpSys` is
infinite-dimensional over `ℂ`, over `ℝ`, and on `selfAdjoint E₂`. -/
theorem infiniteDimensional_of_isCStarEnvelope_squareDualMinOpSys
    {E₂ : Type*} [CStarAlgebra E₂] [PartialOrder E₂] [StarOrderedRing E₂]
    {j₂ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint E₂} (henv : squareDualMinOpSys.IsCStarEnvelope E₂ j₂) :
    ¬ FiniteDimensional ℂ E₂ ∧ ¬ FiniteDimensional ℝ E₂ ∧
      ¬ FiniteDimensional ℝ (selfAdjoint E₂) :=
  infiniteDimensional_of_isCStarCover_squareDualMinOpSys henv.1

/-- **Section 3.6 (lines 853–855, main counterexample conclusion)**: although `squareMaxOpSys` and
`squareDualMinOpSys` stand in operator system duality (`squareConeDuality`), for any `C^*`-envelope
`(E₁, j₁)` of `squareMaxOpSys` and any `C^*`-cover (in particular any `C^*`-envelope) `(E₂, j₂)`
of `squareDualMinOpSys`, neither `(selfAdjoint E₁, selfAdjoint E₂)` nor `(E₁, E₂)` can form a dual
pair over `ℝ`, and `cstarOpSys E₁` and `cstarOpSys E₂` admit no operator system duality. -/
theorem not_isDualPair_cstarEnvelopes_squareCone
    {E₁ : Type} [CStarAlgebra E₁] [PartialOrder E₁] [StarOrderedRing E₁]
    {j₁ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint E₁} (henv₁ : squareMaxOpSys.IsCStarEnvelope E₁ j₁)
    {E₂ : Type*} [CStarAlgebra E₂] [PartialOrder E₂] [StarOrderedRing E₂]
    {j₂ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint E₂} (hcov₂ : squareDualMinOpSys.IsCStarCover E₂ j₂) :
    (∀ B : selfAdjoint E₁ →ₗ[ℝ] selfAdjoint E₂ →ₗ[ℝ] ℝ, ¬ IsDualPair B) ∧
      (∀ B : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ, ¬ IsDualPair B) ∧
      IsEmpty (OperatorSystemDuality (cstarOpSys E₁) (cstarOpSys E₂)) := by
  obtain ⟨_, hfinR, hfinSA⟩ := finiteDimensional_of_isCStarEnvelope_squareMaxOpSys henv₁
  obtain ⟨_, hinfR, hinfSA⟩ := infiniteDimensional_of_isCStarCover_squareDualMinOpSys hcov₂
  refine ⟨fun B hB ↦ hinfSA (finiteDimensional_right_of_isDualPair hB),
    fun B hB ↦ hinfR (finiteDimensional_right_of_isDualPair hB),
    ⟨fun d ↦ hinfSA (finiteDimensional_right_of_isDualPair d.isDualPair)⟩⟩

end NoFiniteDimRealizationOfSquareDual

end Papers.arxiv_2608_16395

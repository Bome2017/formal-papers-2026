module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Guide, Alaa El Ichi, Khalide
   Jbilou, Lothar Reichel, Hessah Alqahtani, "A Unified Trace-Optimization Framework for
   Multidimensionality Reduction", arXiv:2601.00729, https://arxiv.org/abs/2601.00729. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2601.00729/README.md.
-/

public import Papers.arxiv_2601_00729.TraceOptimization

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Nontrivial-Mode Ky Fan Trace Minimization (`arXiv:2601.00729`, Section 7 Support)

Matrix and generalized Ky Fan trace minimization restricted to the orthogonal complement of a
zero-eigenvalue vector `u₀ ≠ 0` (`A *ᵥ u₀ = 0`), supporting the nontrivial-mode formulations of
Multidimensional Locally Linear Embedding (MLLE) and Multidimensional Laplacian Eigenmaps (MLE) in
Section 7 (`\label{sec:MNRM}`, `\eqref{lle3}`, `\eqref{lap5}`–`\eqref{lap6}`) of Mohamed El Guide,
Alaa El Ichi, Khalide Jbilou, Lothar Reichel, and Hessah Alqahtani, *A Unified Trace-Optimization
Framework for Multidimensionality Reduction* (`arXiv:2601.00729v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `sum_smallest_nontrivial_eigenvalues₀_le_re_trace_of_mulVec_zero` and
  `exists_isUnitaryCols_orth_re_trace_eq_sum_smallest_nontrivial_eigenvalues₀`: lower bound and
  attainment for `Re tr(Vᴴ A V)` over `V.IsUnitaryCols` with `Vᴴ *ᵥ u₀ = 0`.
* `sum_smallest_nontrivial_genEigenvalues₀_le_re_trace_of_mulVec_zero` and
  `exists_genOrth_re_trace_eq_sum_smallest_nontrivial_genEigenvalues₀`: generalized lower bound and
  attainment for `Re tr(Vᴴ A V)` over `Vᴴ * B * V = 1` with `Vᴴ *ᵥ (B *ᵥ u₀) = 0`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2601_00729

open Matrix

private lemma posSemidef_whitenedMatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosDef) :
    (hA.isHermitian.whitenedMatrix hB).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.isHermitian_whitenedMatrix hB) ?_
  intro v
  let S := hB.spectralInvSqrt
  have hS : Sᴴ = S := hB.isHermitian_spectralInvSqrt.eq
  have hquad :
      star v ⬝ᵥ (hA.isHermitian.whitenedMatrix hB *ᵥ v) =
        star (S *ᵥ v) ⬝ᵥ (A *ᵥ (S *ᵥ v)) := by
    rw [IsHermitian.whitenedMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      star_mulVec, hS]
  rw [hquad]
  exact (posSemidef_iff_dotProduct_mulVec.mp hA).2 (S *ᵥ v)

private lemma toEuclideanLin_apply_eq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) :=
  Matrix.toLpLin_apply 2 2 A x

private lemma re_inner_toEuclideanLin_self_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (x : Fin n → 𝕜) :
    RCLike.re (inner 𝕜 (A.toEuclideanLin (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) =
      RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have h1 :
      inner 𝕜 (A.toEuclideanLin (WithLp.toLp 2 x)) (WithLp.toLp 2 x) =
        inner 𝕜 (WithLp.toLp 2 x) (A.toEuclideanLin (WithLp.toLp 2 x)) :=
    hsymm (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply_eq, dotProduct_comm]

private lemma eigenvalues₀_diagonal_antitone {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {μ : Fin m → ℝ} (hμ : Antitone μ) :
    (Matrix.isHermitian_diagonal_of_self_adjoint
        (fun k : Fin m ↦ (RCLike.ofReal (K := 𝕜) (μ k)))
        (by ext k; simp [RCLike.star_def])).eigenvalues₀ ∘
      Fin.cast (Fintype.card_fin m).symm = μ := by
  set D : Matrix (Fin m) (Fin m) 𝕜 := Matrix.diagonal fun k ↦ RCLike.ofReal (K := 𝕜) (μ k)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp [RCLike.star_def])
  have hT_symm : D.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let b := EuclideanSpace.basisFun (Fin m) 𝕜
  have hwb : ∀ k : Fin m, D.toEuclideanLin (b k) = (RCLike.ofReal (K := 𝕜) (μ k)) • b k := by
    intro k
    ext i
    rw [toEuclideanLin_apply_eq]
    simp only [D, b, mulVec_diagonal, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      WithLp.ofLp_smul, PiLp.ofLp_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have heig : hT_symm.eigenvalues finrank_euclideanSpace_fin = μ :=
    hT_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b hμ hwb
  ext k
  change hD.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k) = μ k
  have hcast :
      hD.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm k) =
        hT_symm.eigenvalues finrank_euclideanSpace_fin k := by
    dsimp only [Matrix.IsHermitian.eigenvalues₀]
    symm
    exact hT_symm.eigenvalues_cast finrank_euclideanSpace_fin finrank_euclideanSpace
      (Fintype.card_fin m).symm k
  rw [hcast, heig]

private lemma nontrivial_spectral_decomposition {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {u₀ : Fin n → 𝕜} (hu₀ : u₀ ≠ 0) (hAu₀ : A *ᵥ u₀ = 0) :
    let x₀ : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 u₀
    let e₀ : EuclideanSpace 𝕜 (Fin n) := (RCLike.ofReal (K := 𝕜) ‖x₀‖⁻¹) • x₀
    let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := (𝕜 ∙ e₀)ᗮ
    ∃ (_hn_pos : 0 < n) (hnS : Module.finrank 𝕜 S = n - 1)
      (hS_inv : ∀ v ∈ S, A.toEuclideanLin v ∈ S)
      (hTS : (A.toEuclideanLin.restrict hS_inv).IsSymmetric),
      e₀ ≠ 0 ∧ ‖e₀‖ = 1 ∧
      (∀ k : Fin (n - 1), 0 ≤ hTS.eigenvalues hnS k) ∧
      ∀ k : Fin n,
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) =
          if hk : k.1 < n - 1 then hTS.eigenvalues hnS ⟨k.1, hk⟩ else 0 := by
  have hn_pos : 0 < n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0
    exact hu₀ (Subsingleton.elim _ _)
  let E := EuclideanSpace 𝕜 (Fin n)
  let x₀ : E := WithLp.toLp 2 u₀
  have hx₀ : x₀ ≠ 0 := by
    intro h
    apply hu₀
    ext i
    exact congrArg (fun z : E ↦ z.ofLp i) h
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hnorm_ne : (‖x₀‖ : 𝕜) ≠ 0 := by
    rw [ne_eq, RCLike.ofReal_eq_zero]
    exact hnorm_pos.ne'
  let e₀ : E := (RCLike.ofReal (K := 𝕜) ‖x₀‖⁻¹) • x₀
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hTe₀ : A.toEuclideanLin e₀ = 0 := by
    rw [LinearMap.map_smul, toEuclideanLin_apply_eq]
    have hx0_lp : (WithLp.toLp 2 (A *ᵥ x₀.ofLp) : E) = 0 := by
      change (WithLp.toLp 2 (A *ᵥ u₀) : E) = 0
      rw [hAu₀]
      rfl
    rw [hx0_lp, smul_zero]
  let S : Submodule 𝕜 E := (𝕜 ∙ e₀)ᗮ
  have hnS : Module.finrank 𝕜 S = n - 1 := by
    have h : Module.finrank 𝕜 (𝕜 ∙ e₀)ᗮ = Module.finrank 𝕜 E - 1 :=
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he₀_ne
    simpa only [E, finrank_euclideanSpace_fin] using h
  have hT_symm : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hS_inv : ∀ v ∈ S, A.toEuclideanLin v ∈ S := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv ⊢
    rw [← hT_symm e₀ v, hTe₀, inner_zero_left]
  let TS : S →ₗ[𝕜] S := A.toEuclideanLin.restrict hS_inv
  have hTS : TS.IsSymmetric := hT_symm.restrict_invariant hS_inv
  let wS := hTS.eigenvectorBasis hnS
  let μ := hTS.eigenvalues hnS
  have hμ_nonneg : ∀ k : Fin (n - 1), 0 ≤ μ k := by
    intro k
    have h1 : TS (wS k) = (RCLike.ofReal (K := 𝕜) (μ k)) • wS k :=
      hTS.apply_eigenvectorBasis hnS k
    have h2 : A.toEuclideanLin (wS k : E) = (RCLike.ofReal (K := 𝕜) (μ k)) • (wS k : E) := by
      have hcoe := congrArg Subtype.val h1
      simpa [TS] using hcoe
    have hwnorm : ‖(wS k : E)‖ = 1 := wS.orthonormal.1 k
    have hinner :
        RCLike.re (inner 𝕜 (A.toEuclideanLin (wS k : E)) (wS k : E)) = μ k := by
      rw [h2, inner_smul_left, inner_self_eq_norm_sq_to_K, hwnorm, RCLike.ofReal_one, one_pow,
        mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]
    rw [← hinner]
    have heq := re_inner_toEuclideanLin_self_eq hA.isHermitian ((wS k : E).ofLp)
    have hlp : WithLp.toLp 2 ((wS k : E).ofLp) = (wS k : E) := rfl
    rw [hlp] at heq
    rw [heq]
    have hq := (posSemidef_iff_dotProduct_mulVec.mp hA).2 ((wS k : E).ofLp)
    exact RCLike.nonneg_iff.mp hq |>.1
  let μ_ext : Fin n → ℝ := fun k ↦ if hk : k.1 < n - 1 then μ ⟨k.1, hk⟩ else 0
  have hμ_anti : Antitone μ_ext := by
    intro i j hij
    by_cases hj : j.1 < n - 1
    · have hi : i.1 < n - 1 := lt_of_le_of_lt hij hj
      simp only [μ_ext, hi, hj, ↓reduceDIte]
      exact hTS.eigenvalues_antitone hnS hij
    · by_cases hi : i.1 < n - 1
      · simp only [μ_ext, hi, hj, ↓reduceDIte]
        exact hμ_nonneg ⟨i.1, hi⟩
      · simp only [μ_ext, hi, hj, ↓reduceDIte, le_refl]
  let w_ext : Fin n → E := fun k ↦ if hk : k.1 < n - 1 then (wS ⟨k.1, hk⟩ : E) else e₀
  have hw_orth : Orthonormal 𝕜 w_ext := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
    · simp only [w_ext, hi, hj, ↓reduceDIte]
      have hinner : inner 𝕜 (wS ⟨i.1, hi⟩ : E) (wS ⟨j.1, hj⟩ : E) =
          inner 𝕜 (wS ⟨i.1, hi⟩) (wS ⟨j.1, hj⟩) := rfl
      have hij_iff : (⟨i.1, hi⟩ : Fin (n - 1)) = ⟨j.1, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      rw [hinner, orthonormal_iff_ite.mp wS.orthonormal]
      simp only [hij_iff]
    · have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
      simp only [w_ext, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (wS ⟨i.1, hi⟩ : E) ∈ S := (wS ⟨i.1, hi⟩).2
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem)
    · have hij : i ≠ j := fun h ↦ by subst h; exact hi hj
      simp only [w_ext, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (wS ⟨j.1, hj⟩ : E) ∈ S := (wS ⟨j.1, hj⟩).2
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem)
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      simp only [w_ext, hi, ↓reduceDIte, ↓reduceIte]
      rw [inner_self_eq_norm_sq_to_K, he₀_norm, RCLike.ofReal_one, one_pow]
  have h_nonempty : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have h_span : ⊤ ≤ Submodule.span 𝕜 (Set.range w_ext) := by
    have hli : LinearIndependent 𝕜 w_ext := hw_orth.linearIndependent
    have hcard : Fintype.card (Fin n) = Module.finrank 𝕜 E := by
      simp [E]
    exact (hli.span_eq_top_of_card_eq_finrank hcard).ge
  let b_ext : OrthonormalBasis (Fin n) 𝕜 E := OrthonormalBasis.mk hw_orth h_span
  have hwb_ext : ∀ k : Fin n, A.toEuclideanLin (b_ext k) = (RCLike.ofReal (K := 𝕜) (μ_ext k)) •
      b_ext k := by
    intro k
    have hb_eq : b_ext k = w_ext k := congrFun (OrthonormalBasis.coe_mk hw_orth h_span) k
    rw [hb_eq]
    by_cases hk : k.1 < n - 1
    · simp only [w_ext, μ_ext, hk, ↓reduceDIte]
      have h1 : TS (wS ⟨k.1, hk⟩) = (RCLike.ofReal (K := 𝕜) (μ ⟨k.1, hk⟩)) • wS ⟨k.1, hk⟩ :=
        hTS.apply_eigenvectorBasis hnS ⟨k.1, hk⟩
      simpa [TS] using congrArg Subtype.val h1
    · simp only [w_ext, μ_ext, hk, ↓reduceDIte, hTe₀, RCLike.ofReal_zero, zero_smul]
  have heig : hT_symm.eigenvalues finrank_euclideanSpace_fin = μ_ext :=
    hT_symm.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b_ext hμ_anti hwb_ext
  refine ⟨hn_pos, hnS, hS_inv, hTS, he₀_ne, he₀_norm, hμ_nonneg, fun k ↦ ?_⟩
  have hcast :
      hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) =
        hT_symm.eigenvalues finrank_euclideanSpace_fin k := by
    dsimp only [Matrix.IsHermitian.eigenvalues₀]
    symm
    exact hT_symm.eigenvalues_cast finrank_euclideanSpace_fin finrank_euclideanSpace
      (Fintype.card_fin n).symm k
  rw [hcast, heig]

/-- **Nontrivial-mode matrix Ky Fan trace lower bound**: for a positive-semidefinite matrix
`A : Matrix (Fin n) (Fin n) 𝕜` annihilating a nonzero vector `u₀ ≠ 0` (`A *ᵥ u₀ = 0`), any
column-unitary matrix `V : Matrix (Fin n) (Fin d) 𝕜` orthogonal to `u₀` (`Vᴴ *ᵥ u₀ = 0`)
satisfies `∑_{j ∈ [n-1-d, n-1)} λ_j(A) ≤ Re tr(Vᴴ A V)` (summing the `d` smallest nontrivial
eigenvalues `λ_2 ≤ ⋯ ≤ λ_{d+1}`, excluding the zero mode `λ_1 = 0`). -/
theorem sum_smallest_nontrivial_eigenvalues₀_le_re_trace_of_mulVec_zero {𝕜 : Type*} [RCLike 𝕜]
    {n d : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {u₀ : Fin n → 𝕜} (hu₀ : u₀ ≠ 0) (hAu₀ : A *ᵥ u₀ = 0)
    {V : Matrix (Fin n) (Fin d) 𝕜} (hV : V.IsUnitaryCols) (hVorth : Vᴴ *ᵥ u₀ = 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
        hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) ≤
      RCLike.re ((Vᴴ * A * V).trace) := by
  obtain ⟨hn_pos, hnS, hS_inv, hTS, _, _, _, heig⟩ :=
    nontrivial_spectral_decomposition hA hu₀ hAu₀
  let E := EuclideanSpace 𝕜 (Fin n)
  let x₀ : E := WithLp.toLp 2 u₀
  let e₀ : E := (RCLike.ofReal (K := 𝕜) ‖x₀‖⁻¹) • x₀
  let S : Submodule 𝕜 E := (𝕜 ∙ e₀)ᗮ
  let wS := hTS.eigenvectorBasis hnS
  let μ := hTS.eigenvalues hnS
  have hvS : ∀ j : Fin d, WithLp.toLp 2 (V.col j) ∈ S := by
    intro j
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hx_inner : inner 𝕜 x₀ (WithLp.toLp 2 (V.col j)) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hV0 := congrFun hVorth j
      simp only [mulVec, dotProduct, conjTranspose_apply, Pi.zero_apply] at hV0
      have hconj : (WithLp.toLp 2 (V.col j)).ofLp ⬝ᵥ star x₀.ofLp =
          star (∑ i : Fin n, star (V i j) * u₀ i) := by
        simp only [dotProduct, col_apply, star_sum, star_mul', star_star, x₀, Pi.star_apply]
      rw [hconj, hV0, star_zero]
    rw [inner_smul_left, hx_inner, mul_zero]
  let vS : Fin d → S := fun j ↦ ⟨WithLp.toLp 2 (V.col j), hvS j⟩
  let M : Matrix (Fin (n - 1)) (Fin d) 𝕜 := Matrix.of fun k j ↦ (wS.repr (vS j)).ofLp k
  have hM_unit : M.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext j₁ j₂
    have hV_entry := congrFun (congrFun (isUnitaryCols_iff.mp hV) j₁) j₂
    have hinner :
        (Mᴴ * M) j₁ j₂ = inner 𝕜 (wS.repr (vS j₁)) (wS.repr (vS j₂)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.mul_apply, conjTranspose_apply, M, Matrix.of_apply, dotProduct,
        Pi.star_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hinner, wS.repr.inner_map_map]
    have hinner_v : inner 𝕜 (vS j₁) (vS j₂) = inner 𝕜 (vS j₁ : E) (vS j₂ : E) := rfl
    rw [hinner_v, EuclideanSpace.inner_eq_star_dotProduct]
    have hdot :
        (vS j₂ : E).ofLp ⬝ᵥ star (vS j₁ : E).ofLp = (Vᴴ * V) j₁ j₂ := by
      simp only [dotProduct, vS, col_apply, Matrix.mul_apply, conjTranspose_apply,
        Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, hV_entry]
  let D : Matrix (Fin (n - 1)) (Fin (n - 1)) 𝕜 :=
    Matrix.diagonal fun k ↦ RCLike.ofReal (K := 𝕜) (μ k)
  have hD : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp [RCLike.star_def])
  have htr_V :
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j : Fin d, RCLike.re (inner 𝕜 (A.toEuclideanLin (vS j : E)) (vS j : E)) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq := re_inner_toEuclideanLin_self_eq hA.isHermitian (V.col j)
    have hquad : star (V.col j) ⬝ᵥ (A *ᵥ V.col j) = (Vᴴ * A * V) j j := by
      simp only [dotProduct, mulVec, col_apply, Matrix.mul_apply, conjTranspose_apply,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    simpa [vS, hquad] using heq.symm
  have htr_M :
      RCLike.re ((Mᴴ * D * M).trace) =
        ∑ j : Fin d, RCLike.re (inner 𝕜 (A.toEuclideanLin (vS j : E)) (vS j : E)) := by
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hD_quad : star (M.col j) ⬝ᵥ (D *ᵥ M.col j) = (Mᴴ * D * M) j j := by
      simp only [dotProduct, mulVec, col_apply, Matrix.mul_apply, conjTranspose_apply,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    have heqD := re_inner_toEuclideanLin_self_eq hD (M.col j)
    rw [← hD_quad, ← heqD]
    have hcol : WithLp.toLp 2 (M.col j) = wS.repr (vS j) := by
      ext k; simp [M, col_apply]
    rw [hcol]
    have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self μ (wS.repr (vS j))
    have hD_eq : Matrix.diagonal (fun i ↦ (μ i : 𝕜)) = D := rfl
    rw [hD_eq] at hdiag
    have hTS_eq := hTS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hnS (vS j)
    have hinner_S : inner 𝕜 (A.toEuclideanLin.restrict hS_inv (vS j)) (vS j) =
        inner 𝕜 (A.toEuclideanLin (vS j : E)) (vS j : E) := rfl
    rw [← hinner_S, hdiag, hTS_eq]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hky := hD.sum_smallest_eigenvalues₀_le_re_trace_conjTranspose_mul_mul hM_unit
  rw [htr_M, ← htr_V] at hky
  have hDeig := eigenvalues₀_diagonal_antitone (𝕜 := 𝕜) (hTS.eigenvalues_antitone hnS)
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ n - 1 - d ≤ k.1),
          hD.eigenvalues₀ (Fin.cast (Fintype.card_fin (n - 1)).symm k) := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2.2⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h))
      (fun k hk ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2, k.2⟩, rfl⟩)
      (fun j hj ↦ ?_)
    have hjn : j.1 < n - 1 := (Finset.mem_filter.mp hj).2.2
    rw [heig j]
    simp only [hjn, ↓reduceDIte]
    exact (congrFun hDeig ⟨j.1, hjn⟩).symm
  rw [hsum_eq]
  exact hky

/-- **Nontrivial-mode matrix Ky Fan attainment**: when `d + 1 ≤ n`, `A.PosSemidef`, and
`A *ᵥ u₀ = 0` (`u₀ ≠ 0`), there exists a column-unitary `V : Matrix (Fin n) (Fin d) 𝕜` orthogonal
to `u₀` (`Vᴴ *ᵥ u₀ = 0`) attaining the sum of the `d` smallest nontrivial eigenvalues. -/
theorem exists_isUnitaryCols_orth_re_trace_eq_sum_smallest_nontrivial_eigenvalues₀
    {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {u₀ : Fin n → 𝕜} (hu₀ : u₀ ≠ 0) (hAu₀ : A *ᵥ u₀ = 0) (hd : d + 1 ≤ n) :
    ∃ V : Matrix (Fin n) (Fin d) 𝕜, V.IsUnitaryCols ∧ Vᴴ *ᵥ u₀ = 0 ∧
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) := by
  obtain ⟨_, hnS, hS_inv, hTS, _, _, _, heig⟩ :=
    nontrivial_spectral_decomposition hA hu₀ hAu₀
  let E := EuclideanSpace 𝕜 (Fin n)
  let wS := hTS.eigenvectorBasis hnS
  let μ := hTS.eigenvalues hnS
  let idx (j : Fin d) : Fin (n - 1) := ⟨n - 1 - d + j.1, by omega⟩
  let V : Matrix (Fin n) (Fin d) 𝕜 := Matrix.of fun r j ↦ (wS (idx j) : E).ofLp r
  have hV_unit : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext j₁ j₂
    have hinner :
        (Vᴴ * V) j₁ j₂ = inner 𝕜 (wS (idx j₁)) (wS (idx j₂)) := by
      have hinner_E :
          inner 𝕜 (wS (idx j₁) : E) (wS (idx j₂) : E) = (Vᴴ * V) j₁ j₂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, V, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
          Pi.star_apply]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      exact hinner_E.symm
    have hidx_iff : idx j₁ = idx j₂ ↔ j₁ = j₂ := by
      simp only [idx, Fin.ext_iff]
      omega
    rw [hinner, orthonormal_iff_ite.mp wS.orthonormal, Matrix.one_apply]
    simp only [hidx_iff]
  have hVorth : Vᴴ *ᵥ u₀ = 0 := by
    ext j
    have hmem : (wS (idx j) : E) ∈ (𝕜 ∙ ((RCLike.ofReal (K := 𝕜)
        ‖(WithLp.toLp 2 u₀ : E)‖⁻¹) • (WithLp.toLp 2 u₀ : E)))ᗮ := (wS (idx j)).2
    have hnorm_pos : 0 < ‖(WithLp.toLp 2 u₀ : E)‖ := norm_pos_iff.mpr (by
      intro h; apply hu₀; ext i; exact congrArg (fun z : E ↦ z.ofLp i) h)
    have hx_inner : inner 𝕜 (wS (idx j) : E) (WithLp.toLp 2 u₀ : E) = 0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      rw [inner_smul_right] at hmem
      have hc : (RCLike.ofReal (K := 𝕜) ‖(WithLp.toLp 2 u₀ : E)‖⁻¹) ≠ 0 := by
        rw [ne_eq, RCLike.ofReal_eq_zero]
        exact (inv_pos.mpr hnorm_pos).ne'
      exact (mul_eq_zero.mp hmem).resolve_left hc
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hx_inner
    have hsum : (Vᴴ *ᵥ u₀) j = (WithLp.toLp 2 u₀ : E).ofLp ⬝ᵥ star (wS (idx j) : E).ofLp := by
      simp only [mulVec, dotProduct, conjTranspose_apply, V, Matrix.of_apply, Pi.star_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hsum, hx_inner, Pi.zero_apply]
  have htr :
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          hA.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) := by
    have htr_sum :
        RCLike.re ((Vᴴ * A * V).trace) = ∑ j : Fin d, μ (idx j) := by
      simp only [Matrix.trace, Matrix.diag_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq := re_inner_toEuclideanLin_self_eq hA.isHermitian (V.col j)
      have hquad : star (V.col j) ⬝ᵥ (A *ᵥ V.col j) = (Vᴴ * A * V) j j := by
        simp only [dotProduct, mulVec, col_apply, Matrix.mul_apply, conjTranspose_apply,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      have hcol : WithLp.toLp 2 (V.col j) = (wS (idx j) : E) := by
        ext i; simp [V, col_apply]
      have hT : A.toEuclideanLin (wS (idx j) : E) =
          (RCLike.ofReal (K := 𝕜) (μ (idx j))) • (wS (idx j) : E) := by
        have h1 : A.toEuclideanLin.restrict hS_inv (wS (idx j)) =
            (RCLike.ofReal (K := 𝕜) (μ (idx j))) • wS (idx j) :=
          hTS.apply_eigenvectorBasis hnS (idx j)
        simpa using congrArg Subtype.val h1
      rw [← hquad, ← heq, hcol, hT, inner_smul_left, inner_self_eq_norm_sq_to_K,
        show ‖(wS (idx j) : E)‖ = 1 from wS.orthonormal.1 _, RCLike.ofReal_one, one_pow,
        mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]
    rw [htr_sum]
    symm
    refine Finset.sum_bij (fun k _ ↦ ⟨k.1 - (n - 1 - d), by
        have hk := (Finset.mem_filter.mp ‹_›).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega))
      (fun j _ ↦ ⟨⟨n - 1 - d + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun k hk ↦ ?_)
    have hk' := (Finset.mem_filter.mp hk).2
    rw [heig k]
    simp only [hk'.2, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp [idx]; omega)
  exact ⟨V, hV_unit, hVorth, htr⟩

/-- **Nontrivial-mode generalized Ky Fan lower bound**: for `(A, B)` with `A.PosSemidef`,
`B.PosDef`, and `A *ᵥ u₀ = 0` (`u₀ ≠ 0`), any `V` satisfying `Vᴴ * B * V = 1` and
`Vᴴ *ᵥ (B *ᵥ u₀) = 0` obeys `∑_{j ∈ [n-1-d, n-1)} genEigenvalues₀ (A, B) j ≤ Re tr(Vᴴ A V)`. -/
theorem sum_smallest_nontrivial_genEigenvalues₀_le_re_trace_of_mulVec_zero {𝕜 : Type*} [RCLike 𝕜]
    {n d : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosDef)
    {u₀ : Fin n → 𝕜} (hu₀ : u₀ ≠ 0) (hAu₀ : A *ᵥ u₀ = 0)
    {V : Matrix (Fin n) (Fin d) 𝕜} (hVB : Vᴴ * B * V = 1) (hVorth : Vᴴ *ᵥ (B *ᵥ u₀) = 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
        hA.isHermitian.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin n).symm j) ≤
      RCLike.re ((Vᴴ * A * V).trace) := by
  let S_sqrt := hB.spectralSqrt
  let S_inv := hB.spectralInvSqrt
  let M := hA.isHermitian.whitenedMatrix hB
  have hM : M.PosSemidef := posSemidef_whitenedMatrix hA hB
  let w₀ : Fin n → 𝕜 := S_sqrt *ᵥ u₀
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    apply hu₀
    calc u₀ = 1 *ᵥ u₀ := (one_mulVec u₀).symm
      _ = (S_inv * S_sqrt) *ᵥ u₀ := by rw [hB.spectralInvSqrt_mul_spectralSqrt]
      _ = S_inv *ᵥ w₀ := by rw [← mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  have hMw₀ : M *ᵥ w₀ = 0 := by
    calc M *ᵥ w₀
        = (S_inv * A * S_inv * S_sqrt) *ᵥ u₀ := by
            simp only [M, w₀, IsHermitian.whitenedMatrix_def, S_inv, S_sqrt, mulVec_mulVec,
              Matrix.mul_assoc]
      _ = (S_inv * A * (S_inv * S_sqrt)) *ᵥ u₀ := by simp only [Matrix.mul_assoc]
      _ = (S_inv * A) *ᵥ u₀ := by rw [hB.spectralInvSqrt_mul_spectralSqrt, Matrix.mul_one]
      _ = S_inv *ᵥ (A *ᵥ u₀) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hAu₀, mulVec_zero]
  let W : Matrix (Fin n) (Fin d) 𝕜 := S_sqrt * V
  have hW_unit : W.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_mul, hB.isHermitian_spectralSqrt.eq]
    calc Vᴴ * S_sqrt * (S_sqrt * V)
        = Vᴴ * (S_sqrt * S_sqrt) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * B * V := by rw [hB.spectralSqrt_mul_spectralSqrt]
      _ = 1 := hVB
  have hWorth : Wᴴ *ᵥ w₀ = 0 := by
    dsimp only [W, w₀]
    rw [conjTranspose_mul, hB.isHermitian_spectralSqrt.eq, mulVec_mulVec, Matrix.mul_assoc,
      hB.spectralSqrt_mul_spectralSqrt, ← mulVec_mulVec]
    exact hVorth
  have htr : Wᴴ * M * W = Vᴴ * A * V := by
    dsimp only [W, M]
    rw [conjTranspose_mul, hB.isHermitian_spectralSqrt.eq, IsHermitian.whitenedMatrix_def]
    calc Vᴴ * S_sqrt * (S_inv * A * S_inv) * (S_sqrt * V)
        = Vᴴ * (S_sqrt * S_inv) * A * (S_inv * S_sqrt) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * A * V := by
          rw [hB.spectralSqrt_mul_spectralInvSqrt, hB.spectralInvSqrt_mul_spectralSqrt,
            Matrix.mul_one, Matrix.mul_one]
  have hky := sum_smallest_nontrivial_eigenvalues₀_le_re_trace_of_mulVec_zero hM hw₀ hMw₀
    hW_unit hWorth
  rw [htr] at hky
  rw [IsHermitian.genEigenvalues₀_def]
  exact hky

/-- **Nontrivial-mode generalized Ky Fan attainment**: when `d + 1 ≤ n`, `A.PosSemidef`,
`B.PosDef`, and `A *ᵥ u₀ = 0` (`u₀ ≠ 0`), there exists `V : Matrix (Fin n) (Fin d) 𝕜` satisfying
`Vᴴ * B * V = 1`, `Vᴴ *ᵥ (B *ᵥ u₀) = 0`, and attaining the sum of the `d` smallest nontrivial
generalized eigenvalues. -/
theorem exists_genOrth_re_trace_eq_sum_smallest_nontrivial_genEigenvalues₀
    {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosDef)
    {u₀ : Fin n → 𝕜} (hu₀ : u₀ ≠ 0) (hAu₀ : A *ᵥ u₀ = 0) (hd : d + 1 ≤ n) :
    ∃ V : Matrix (Fin n) (Fin d) 𝕜, Vᴴ * B * V = 1 ∧ Vᴴ *ᵥ (B *ᵥ u₀) = 0 ∧
      RCLike.re ((Vᴴ * A * V).trace) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - 1 - d ≤ j.1 ∧ j.1 < n - 1),
          hA.isHermitian.genEigenvalues₀ hB (Fin.cast (Fintype.card_fin n).symm j) := by
  let S_sqrt := hB.spectralSqrt
  let S_inv := hB.spectralInvSqrt
  let M := hA.isHermitian.whitenedMatrix hB
  have hM : M.PosSemidef := posSemidef_whitenedMatrix hA hB
  let w₀ : Fin n → 𝕜 := S_sqrt *ᵥ u₀
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    apply hu₀
    calc u₀ = 1 *ᵥ u₀ := (one_mulVec u₀).symm
      _ = (S_inv * S_sqrt) *ᵥ u₀ := by rw [hB.spectralInvSqrt_mul_spectralSqrt]
      _ = S_inv *ᵥ w₀ := by rw [← mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  have hMw₀ : M *ᵥ w₀ = 0 := by
    calc M *ᵥ w₀
        = (S_inv * A * S_inv * S_sqrt) *ᵥ u₀ := by
            simp only [M, w₀, IsHermitian.whitenedMatrix_def, S_inv, S_sqrt, mulVec_mulVec,
              Matrix.mul_assoc]
      _ = (S_inv * A * (S_inv * S_sqrt)) *ᵥ u₀ := by simp only [Matrix.mul_assoc]
      _ = (S_inv * A) *ᵥ u₀ := by rw [hB.spectralInvSqrt_mul_spectralSqrt, Matrix.mul_one]
      _ = S_inv *ᵥ (A *ᵥ u₀) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hAu₀, mulVec_zero]
  obtain ⟨W, hW_unit, hWorth, htr⟩ :=
    exists_isUnitaryCols_orth_re_trace_eq_sum_smallest_nontrivial_eigenvalues₀ hM hw₀ hMw₀ hd
  let V : Matrix (Fin n) (Fin d) 𝕜 := S_inv * W
  have hSV : S_sqrt * V = W := by
    rw [← Matrix.mul_assoc, hB.spectralSqrt_mul_spectralInvSqrt, Matrix.one_mul]
  have hSV_H : (S_sqrt * V)ᴴ = Vᴴ * S_sqrt := by
    rw [conjTranspose_mul, hB.isHermitian_spectralSqrt.eq]
  have hVB : Vᴴ * B * V = 1 := by
    calc Vᴴ * B * V
        = Vᴴ * (S_sqrt * S_sqrt) * V := by rw [hB.spectralSqrt_mul_spectralSqrt]
      _ = (S_sqrt * V)ᴴ * (S_sqrt * V) := by
          rw [hSV_H]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hSV]
      _ = 1 := isUnitaryCols_iff.mp hW_unit
  have hVorth : Vᴴ *ᵥ (B *ᵥ u₀) = 0 := by
    calc Vᴴ *ᵥ (B *ᵥ u₀)
        = (Vᴴ * (S_sqrt * S_sqrt)) *ᵥ u₀ := by
            rw [hB.spectralSqrt_mul_spectralSqrt, mulVec_mulVec]
      _ = ((S_sqrt * V)ᴴ * S_sqrt) *ᵥ u₀ := by
            rw [hSV_H, Matrix.mul_assoc]
      _ = Wᴴ *ᵥ w₀ := by rw [hSV, ← mulVec_mulVec]
      _ = 0 := hWorth
  have hquad : Wᴴ * M * W = Vᴴ * A * V := by
    calc Wᴴ * M * W
        = (S_sqrt * V)ᴴ * (S_inv * A * S_inv) * (S_sqrt * V) := by
            dsimp only [M]; rw [← hSV, IsHermitian.whitenedMatrix_def]
      _ = Vᴴ * S_sqrt * (S_inv * A * S_inv) * (S_sqrt * V) := by rw [hSV_H]
      _ = Vᴴ * (S_sqrt * S_inv) * A * (S_inv * S_sqrt) * V := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * A * V := by
          rw [hB.spectralSqrt_mul_spectralInvSqrt, hB.spectralInvSqrt_mul_spectralSqrt,
            Matrix.mul_one, Matrix.mul_one]
  refine ⟨V, hVB, hVorth, ?_⟩
  rw [← hquad, IsHermitian.genEigenvalues₀_def]
  exact htr

end Papers.arxiv_2601_00729

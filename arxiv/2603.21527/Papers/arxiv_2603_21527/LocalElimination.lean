module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21527.MechanicalElimination

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Local Nonlinear Elimination on the Constraint Manifold

Formalization of the local `C^r` (`1 ≤ r`) implicit-function elimination of pivot `π`-variables
in terms of the `d_eff` free `π`-variables on the constraint manifold `ℳ = ψ⁻¹(0) ∩ U` and the
resulting local reduction of `C^r` scaling-invariant physical laws `G(x)` to `F_eff(π_free(x))`
(`arXiv:2603.21527v2`, Section 3.1 and Section 3.3 Step 4), both under full row rank `rank J = l`
and under general locally constant Jacobian rank `rank J = k ≤ l`.

## Main declarations

- `Papers.arxiv_2603_21527.exists_local_free_pi_elimination`,
  `Papers.arxiv_2603_21527.exists_local_reduced_law`: local `C^r` elimination of the `l` pivot
  `π`-variables in terms of the `d_eff = d - l` free `π`-variables when `rank J(logVec x₀) = l`,
  and local reduction of `C^r` scaling-invariant observables to `F_eff(π_free)`.
- `Papers.arxiv_2603_21527.exists_local_free_pi_elimination_of_locallyConstantRank`,
  `Papers.arxiv_2603_21527.exists_local_reduced_law_of_locallyConstantRank`: general local `C^r`
  elimination of the `k` pivot `π`-variables in terms of the `d_eff = d - k` free `π`-variables
  when `rank J(z) = k` is constant on an ambient open neighborhood `V ⊆ U` of `logVec x₀`, and
  the corresponding local reduction of `C^r` scaling-invariant observables to `F_eff(π_free)`.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2603.21527v2`, §§3.1, 3.3):
  - Full-rank local elimination: `exists_local_free_pi_elimination`, `exists_local_reduced_law`.
  - Locally constant rank (`rank J = k ≤ l` on an ambient open neighborhood `V ⊆ U`):
    `exists_local_free_pi_elimination_of_locallyConstantRank`,
    `exists_local_reduced_law_of_locallyConstantRank`.

## Formalization notes

None in this module; see `Papers/arxiv_2603_21527/README.md` (`## Formalization Notes`) for the
Section 3.1 ambient open-neighborhood rank-constancy clarification (`arxiv_v2.tex:329`,
originally `constraint_arXiv_v1.tex:260`).
-/

public section

namespace Papers.arxiv_2603_21527

open Function Matrix Module Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

section LocalNonlinearElimination

/-- Auxiliary scale-invariant reduction lemma: on a small open ball `ball y₀ ε ⊆ U`, orthogonal
decomposition `y - y₀ = Aᵀ λ + E η` keeps `y₀ + E η` inside `ball y₀ ε`, allowing finite scaling
elimination `ψ y = ψ (y₀ + E (Eᵀ E)⁻¹ Eᵀ (y - y₀))`. -/
private theorem exists_ball_scaleInvariant_eq_lift {m n d l : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀U : y₀ ∈ U) :
    ∃ ε > 0, Metric.ball y₀ ε ⊆ U ∧
      ∀ y ∈ Metric.ball y₀ ε,
        let z := y₀ + Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)
          (Matrix.toEuclideanLin Eᵀ y - Matrix.toEuclideanLin Eᵀ y₀)
        z ∈ U ∧ ψ y = ψ z := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hy₀U)
  refine ⟨ε, hε, hball, fun y hy ↦ ?_⟩
  obtain ⟨lam, eta, hy_eq, heta_eq, _⟩ := hE.existsUnique_decomp (y - y₀)
  have horth : ⟪Matrix.toEuclideanLin Aᵀ lam, Matrix.toEuclideanLin E eta⟫ = 0 :=
    hE.inner_toEuclideanLin_transpose_kernelBasis_eq_zero lam eta
  have hnorm_sq : ‖y - y₀‖ ^ 2 =
      ‖Matrix.toEuclideanLin Aᵀ lam‖ ^ 2 + ‖Matrix.toEuclideanLin E eta‖ ^ 2 := by
    rw [hy_eq, norm_add_sq_real, horth, mul_zero, add_zero]
  have hle_sq : ‖Matrix.toEuclideanLin E eta‖ ^ 2 ≤ ‖y - y₀‖ ^ 2 := by
    linarith [sq_nonneg ‖Matrix.toEuclideanLin Aᵀ lam‖]
  have hle : ‖Matrix.toEuclideanLin E eta‖ ≤ ‖y - y₀‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanLin E eta), norm_nonneg (y - y₀)]
  have hy_dist : ‖y - y₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hz_eq : y₀ + Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)
      (Matrix.toEuclideanLin Eᵀ y - Matrix.toEuclideanLin Eᵀ y₀) =
      y₀ + Matrix.toEuclideanLin E eta := by
    congr 1
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    have heta_diff : eta = Matrix.toEuclideanLin ((Eᵀ * E)⁻¹ * Eᵀ) (y - y₀) := heta_eq
    rw [heta_diff, ← map_sub]
    change (E * (Eᵀ * E)⁻¹) *ᵥ (Eᵀ *ᵥ WithLp.ofLp (y - y₀)) =
      E *ᵥ (((Eᵀ * E)⁻¹ * Eᵀ) *ᵥ WithLp.ofLp (y - y₀))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hz_ball : y₀ + Matrix.toEuclideanLin E eta ∈ Metric.ball y₀ ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hle hy_dist
  have hz_add : (y₀ + Matrix.toEuclideanLin E eta) + Matrix.toEuclideanLin Aᵀ lam = y := by
    calc (y₀ + Matrix.toEuclideanLin E eta) + Matrix.toEuclideanLin Aᵀ lam
        = y₀ + (Matrix.toEuclideanLin Aᵀ lam + Matrix.toEuclideanLin E eta) := by abel
      _ = y₀ + (y - y₀) := by rw [← hy_eq]
      _ = y := add_sub_cancel y₀ y
  have hy_add_ball :
      (y₀ + Matrix.toEuclideanLin E eta) + Matrix.toEuclideanLin Aᵀ lam ∈ Metric.ball y₀ ε := by
    rwa [hz_add]
  have hdiff : DifferentiableOn ℝ ψ (Metric.ball y₀ ε) :=
    (hψ.mono hball).differentiableOn (zero_lt_one.trans_le hr).ne'
  have hinv := eq_of_scaleInvariantJacobian_on_convex A Metric.isOpen_ball (convex_ball y₀ ε)
    hdiff (fun z hz ↦ hscale z (hball hz)) hz_ball lam hy_add_ball
  rw [hz_add] at hinv
  refine ⟨?_, ?_⟩
  · rw [hz_eq]; exact hball hz_ball
  · rw [hz_eq]; exact hinv

/-- Construct the coordinate permutation equivalence `Fin k ⊕ Fin l ≃ Fin d` from two disjoint
injective index selections covering `Fin d`. -/
private noncomputable def sumEquivFinOfDisjointRange {k l d : ℕ}
    {freeIdx : Fin k → Fin d} {pivIdx : Fin l → Fin d}
    (hfree : Function.Injective freeIdx) (hpiv : Function.Injective pivIdx)
    (hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx))
    (hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ) :
    Fin k ⊕ Fin l ≃ Fin d := by
  refine Equiv.ofBijective (Sum.elim freeIdx pivIdx) ⟨?_, ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (hfree h)
    · exfalso
      exact (Set.disjoint_left.1 hdisj) ⟨i₁, rfl⟩ ⟨j₂, h.symm⟩
    · exfalso
      exact (Set.disjoint_left.1 hdisj) ⟨i₂, rfl⟩ ⟨j₁, h⟩
    · exact congrArg Sum.inr (hpiv h)
  · intro c
    have hc : c ∈ Set.range freeIdx ∪ Set.range pivIdx := hunion ▸ Set.mem_univ c
    rcases hc with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

/-- Canonical continuous linear isomorphism
`(Fin k → ℝ) × (Fin l → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)` induced by disjoint injective index
maps `freeIdx` and `pivIdx` covering `Fin d`. -/
private noncomputable def splitEquivOfDisjointRange {k l d : ℕ}
    {freeIdx : Fin k → Fin d} {pivIdx : Fin l → Fin d}
    (hfree : Function.Injective freeIdx) (hpiv : Function.Injective pivIdx)
    (hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx))
    (hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ) :
    ((Fin k → ℝ) × (Fin l → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let idxEquiv := sumEquivFinOfDisjointRange hfree hpiv hdisj hunion
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ WithLp.toLp 2 (fun c ↦ Sum.elim q.1 q.2 (idxEquiv.symm c))
      invFun := fun p ↦ (fun i ↦ p (freeIdx i), fun j ↦ p (pivIdx j))
      left_inv := fun q ↦ by
        ext i
        · change Sum.elim q.1 q.2 (idxEquiv.symm (freeIdx i)) = q.1 i
          have hfi : freeIdx i = idxEquiv (Sum.inl i) := rfl
          rw [hfi, idxEquiv.symm_apply_apply]
          rfl
        · change Sum.elim q.1 q.2 (idxEquiv.symm (pivIdx i)) = q.2 i
          have hpi : pivIdx i = idxEquiv (Sum.inr i) := rfl
          rw [hpi, idxEquiv.symm_apply_apply]
          rfl
      right_inv := fun p ↦ by
        ext c
        have hc : idxEquiv (idxEquiv.symm c) = c := idxEquiv.apply_symm_apply c
        change Sum.elim (fun i ↦ p (freeIdx i)) (fun j ↦ p (pivIdx j)) (idxEquiv.symm c) = p c
        rcases h : idxEquiv.symm c with i | j
        · rw [h] at hc; change freeIdx i = c at hc; simp [hc]
        · rw [h] at hc; change pivIdx j = c at hc; simp [hc]
      map_add' := fun _ _ ↦ by
        ext c
        simp only [PiLp.add_apply]
        cases idxEquiv.symm c <;> rfl
      map_smul' := fun _ _ ↦ by
        ext c
        simp only [PiLp.smul_apply, RingHom.id_apply]
        cases idxEquiv.symm c <;> rfl }

/-- Core Implicit Function Theorem elimination on logarithmic coordinates `y ∈ U` for a `C^r`
(`1 ≤ r`) scale-invariant constraint `ψ` when `C = reducedConstraintMatrix J₀ E` has a prescribed
partition of `Fin d` into `k` free columns and `l` pivot columns with `C.submatrix id pivIdx`
invertible. -/
private theorem exists_log_implicit_elimination_of_isUnit_submatrix {m n d l k : ℕ} {r : ℕ∞ω}
    (hr : 1 ≤ r) {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀U : y₀ ∈ U) (hψ₀ : ψ y₀ = 0)
    (freeIdx : Fin k → Fin d) (pivIdx : Fin l → Fin d)
    (hfree_inj : Function.Injective freeIdx) (hpiv_inj : Function.Injective pivIdx)
    (hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx))
    (hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ)
    (hM_unit : IsUnit ((reducedConstraintMatrix (jacobianMatrix ψ y₀) E).submatrix id pivIdx)) :
    let splitEquiv := splitEquivOfDisjointRange hfree_inj hpiv_inj hdisj hunion
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)).toContinuousLinearMap
    let p₀ : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin Eᵀ y₀
    let aff : ((Fin k → ℝ) × (Fin l → ℝ)) → EuclideanSpace ℝ (Fin n) :=
      fun q ↦ y₀ + L (splitEquiv q - p₀)
    ∃ (U_y : Set (EuclideanSpace ℝ (Fin n))) (W_free : Set (Fin k → ℝ))
      (g_log : (Fin k → ℝ) → Fin l → ℝ),
      IsOpen U_y ∧ y₀ ∈ U_y ∧ U_y ⊆ U ∧
      IsOpen W_free ∧ (fun i ↦ (Matrix.toEuclideanLin Eᵀ y₀) (freeIdx i)) ∈ W_free ∧
      ContDiffOn ℝ r g_log W_free ∧
      g_log (fun i ↦ (Matrix.toEuclideanLin Eᵀ y₀) (freeIdx i)) =
        (fun j ↦ (Matrix.toEuclideanLin Eᵀ y₀) (pivIdx j)) ∧
      (∀ u ∈ W_free, aff (u, g_log u) ∈ U ∧ ψ (aff (u, g_log u)) = 0) ∧
      (∀ y ∈ U_y, (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) ∈ W_free ∧
        (ψ y = 0 ↔
          g_log (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) =
            (fun j ↦ (Matrix.toEuclideanLin Eᵀ y) (pivIdx j)))) := by
  classical
  intro splitEquiv L p₀ aff
  let idxEquiv := sumEquivFinOfDisjointRange hfree_inj hpiv_inj hdisj hunion
  let J₀ := jacobianMatrix ψ y₀
  let C := reducedConstraintMatrix J₀ E
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  let q₀ : (Fin k → ℝ) × (Fin l → ℝ) := splitEquiv.symm p₀
  let F_split : ((Fin k → ℝ) × (Fin l → ℝ)) → EuclideanSpace ℝ (Fin l) := fun q ↦ ψ (aff q)
  let S : Set ((Fin k → ℝ) × (Fin l → ℝ)) := aff ⁻¹' U
  have haff_cont : Continuous aff :=
    continuous_const.add (L.continuous.comp (splitEquiv.continuous.sub continuous_const))
  have hS : IsOpen S := hU.preimage haff_cont
  have haff_q₀ : aff q₀ = y₀ := by
    simp [aff, q₀]
  have hq₀S : q₀ ∈ S := by
    simpa [S, haff_q₀] using hy₀U
  have haff_smooth : ContDiff ℝ r aff :=
    contDiff_const.add (L.contDiff.comp (splitEquiv.contDiff.sub contDiff_const))
  have hF_smooth : ContDiffOn ℝ r F_split S :=
    hψ.comp haff_smooth.contDiffOn fun _ hq ↦ hq
  have haff_deriv : HasFDerivAt aff (L.comp splitEquiv.toContinuousLinearMap) q₀ := by
    have hfun : aff = fun q ↦ (y₀ - L p₀) + (L.comp splitEquiv.toContinuousLinearMap) q := by
      ext q c
      simp [aff, map_sub]
      ring
    rw [hfun]
    simpa using ((L.comp splitEquiv.toContinuousLinearMap).hasFDerivAt (x := q₀)).const_add
      (y₀ - L p₀)
  have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ y₀) y₀ :=
    ((hψ.contDiffAt (hU.mem_nhds hy₀U)).differentiableAt hr0).hasFDerivAt
  have hF_deriv : HasFDerivAt F_split
      ((fderiv ℝ ψ y₀).comp (L.comp splitEquiv.toContinuousLinearMap)) q₀ := by
    have hψ_at' : HasFDerivAt ψ (fderiv ℝ ψ y₀) (aff q₀) := by
      rw [haff_q₀]
      exact hψ_at
    exact hψ_at'.comp q₀ haff_deriv
  let M_piv : Matrix (Fin l) (Fin l) ℝ := C.submatrix id pivIdx
  have hM_mul1 : M_piv * M_piv⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M_piv (Matrix.isUnit_iff_isUnit_det M_piv |>.1 hM_unit)
  have hM_mul2 : M_piv⁻¹ * M_piv = 1 :=
    Matrix.nonsing_inv_mul M_piv (Matrix.isUnit_iff_isUnit_det M_piv |>.1 hM_unit)
  let M_equiv : (Fin l → ℝ) ≃ₗ[ℝ] (Fin l → ℝ) :=
    { toFun := fun v ↦ M_piv *ᵥ v
      invFun := fun w ↦ M_piv⁻¹ *ᵥ w
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hM_mul2, Matrix.one_mulVec]
      right_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hM_mul1, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add M_piv u v
      map_smul' := fun a v ↦ Matrix.mulVec_smul M_piv a v }
  let eL : EuclideanSpace ℝ (Fin l) ≃L[ℝ] (Fin l → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)
  let e_piv : (Fin l → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin l) :=
    M_equiv.toContinuousLinearEquiv.trans eL.symm
  have hinr_eq : fderiv ℝ F_split q₀ ∘L ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin l → ℝ) =
      (e_piv : (Fin l → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l)) := by
    rw [hF_deriv.fderiv]
    ext v i
    have hlinJ := congrArg
      (fun T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) ↦
        (T (L (splitEquiv (0, v)))) i)
      (toEuclideanLin_jacobianMatrix ψ y₀).symm
    change ((fderiv ℝ ψ y₀).toLinearMap (L (splitEquiv (0, v)))) i = (e_piv v) i
    rw [hlinJ]
    have hCE : Matrix.toEuclideanLin J₀ (L (splitEquiv (0, v))) =
        Matrix.toEuclideanLin C (splitEquiv (0, v)) := by
      apply (WithLp.equiv 2 (Fin l → ℝ)).injective
      change J₀ *ᵥ ((E * (Eᵀ * E)⁻¹) *ᵥ WithLp.ofLp (splitEquiv (0, v))) =
        C *ᵥ WithLp.ofLp (splitEquiv (0, v))
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← reducedConstraintMatrix_def]
    rw [hCE]
    change ∑ c : Fin d, C i c * (splitEquiv (0, v)) c = ∑ j : Fin l, C i (pivIdx j) * v j
    have hsum : ∑ c : Fin d, C i c * (splitEquiv (0, v)) c =
        ∑ s : Fin k ⊕ Fin l, C i (idxEquiv s) * Sum.elim (0 : Fin k → ℝ) v s :=
      (Fintype.sum_equiv idxEquiv
        (fun s ↦ C i (idxEquiv s) * Sum.elim (0 : Fin k → ℝ) v s)
        (fun c ↦ C i c * (splitEquiv (0, v)) c) fun s ↦ by
        change C i (idxEquiv s) * Sum.elim (0 : Fin k → ℝ) v s =
          C i (idxEquiv s) * Sum.elim (0 : Fin k → ℝ) v (idxEquiv.symm (idxEquiv s))
        rw [idxEquiv.symm_apply_apply]).symm
    rw [hsum, Fintype.sum_sum_type]
    have hpiv_idx : ∀ j : Fin l, idxEquiv (Sum.inr j) = pivIdx j := fun _ ↦ rfl
    simp [hpiv_idx]
  have hi :
      (fderiv ℝ F_split q₀ ∘L ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin l → ℝ)).IsInvertible :=
    ⟨e_piv, hinr_eq.symm⟩
  obtain ⟨W_free0, hW_free0_open, hq₀_W0, hg_smooth0⟩ :=
    hF_smooth.exists_isOpen_contDiffOn_implicitFunction hS hq₀S hr0 hi
  let hF_at := hF_smooth.contDiffAt (hS.mem_nhds hq₀S)
  let g_log := hF_at.implicitFunction hr0 hi
  have hev_iff := hF_at.eventually_apply_eq_iff_implicitFunction hr0 hi
  have hev_apply := hF_at.eventually_apply_implicitFunction hr0 hi
  have hFq₀ : F_split q₀ = 0 := by
    simpa [F_split, haff_q₀] using hψ₀
  have hgraph_cont : ContinuousOn (fun u : Fin k → ℝ ↦ (u, g_log u)) W_free0 :=
    continuousOn_id.prodMk hg_smooth0.continuousOn
  have hgraph_q₀ : (q₀.1, g_log q₀.1) = q₀ :=
    Prod.ext rfl (hF_at.implicitFunction_apply_self hr0 hi)
  have hW_free_nhds : W_free0 ∩
      ((fun u ↦ (u, g_log u)) ⁻¹' S) ∩
      {u | F_split (u, g_log u) = F_split q₀} ∈ 𝓝 q₀.1 := by
    refine Filter.inter_mem (Filter.inter_mem (hW_free0_open.mem_nhds hq₀_W0) ?_) hev_apply
    refine (hgraph_cont.continuousAt (hW_free0_open.mem_nhds hq₀_W0)).preimage_mem_nhds ?_
    rw [hgraph_q₀]
    exact hS.mem_nhds hq₀S
  obtain ⟨W_free, hW_free_sub, hW_free_open, hq₀_W⟩ := mem_nhds_iff.1 hW_free_nhds
  obtain ⟨ε, hε, hballU, hball_inv⟩ :=
    exists_ball_scaleInvariant_eq_lift hr hE hU hψ hscale hy₀U
  let qMap : EuclideanSpace ℝ (Fin n) → (Fin k → ℝ) × (Fin l → ℝ) :=
    fun y ↦ splitEquiv.symm (Matrix.toEuclideanLin Eᵀ y)
  have hqMap_cont : Continuous qMap :=
    splitEquiv.symm.continuous.comp (Matrix.toEuclideanLin Eᵀ).toContinuousLinearMap.continuous
  have hqMap_y₀ : qMap y₀ = q₀ := rfl
  have hV_y_nhds : Metric.ball y₀ ε ∩
      (qMap ⁻¹' {q | F_split q = F_split q₀ ↔ g_log q.1 = q.2}) ∩
      (fun y ↦ (qMap y).1) ⁻¹' W_free ∈ 𝓝 y₀ := by
    refine Filter.inter_mem (Filter.inter_mem (Metric.ball_mem_nhds y₀ hε) ?_) ?_
    · refine hqMap_cont.continuousAt.preimage_mem_nhds ?_
      rw [hqMap_y₀]
      exact hev_iff
    · exact (continuous_fst.comp hqMap_cont).continuousAt.preimage_mem_nhds
        (hW_free_open.mem_nhds hq₀_W)
  obtain ⟨U_y, hU_y_sub, hU_y_open, hy₀_Uy⟩ := mem_nhds_iff.1 hV_y_nhds
  refine ⟨U_y, W_free, g_log, hU_y_open, hy₀_Uy, fun y hy ↦ hballU (hU_y_sub hy).1.1,
    hW_free_open, hq₀_W, hg_smooth0.mono fun u hu ↦ (hW_free_sub hu).1.1,
    hF_at.implicitFunction_apply_self hr0 hi, fun u hu ↦ ?_, fun y hy ↦ ?_⟩
  · refine ⟨(hW_free_sub hu).1.2, ?_⟩
    exact (hW_free_sub hu).2.trans hFq₀
  · have hUy := hU_y_sub hy
    refine ⟨hUy.2, ?_⟩
    have hball_eq := (hball_inv y hUy.1.1).2
    have hF_eq : ψ y = F_split (qMap y) := by
      rw [hball_eq]
      dsimp only [F_split, aff, qMap, L, p₀]
      rw [splitEquiv.apply_symm_apply]
      rfl
    rw [hF_eq, ← hFq₀]
    exact hUy.1.2

/-- Translate logarithmic-coordinate elimination `(U_y, W_free, g_log)` into positive physical
coordinates `(V_x, W_pos, g_pi)` via `x ↦ ln x` and `u ↦ exp ∘ u`. -/
private theorem exists_pos_pi_elimination_of_log_elimination {n d l k_piv k_free : ℕ} {r : ℕ∞ω}
    (E : Matrix (Fin n) (Fin d) ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U U_y : Set (EuclideanSpace ℝ (Fin n))} (hU_y_open : IsOpen U_y) (hU_y_sub : U_y ⊆ U)
    {x₀ : Fin n → ℝ} (hx₀ : IsPosVec x₀) (hy₀_Uy : logVec x₀ ∈ U_y)
    (freeIdx : Fin k_free → Fin d) (pivIdx : Fin k_piv → Fin d)
    {W_free : Set (Fin k_free → ℝ)} (hW_free_open : IsOpen W_free)
    {g_log : (Fin k_free → ℝ) → Fin k_piv → ℝ} (hg_smooth : ContDiffOn ℝ r g_log W_free)
    (hUy_elim : ∀ y ∈ U_y, (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) ∈ W_free ∧
      (ψ y = 0 ↔
        g_log (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) =
          (fun j ↦ (Matrix.toEuclideanLin Eᵀ y) (pivIdx j)))) :
    ∃ (V_x : Set (Fin n → ℝ)) (W_pos : Set (Fin k_free → ℝ))
      (g_pi : (Fin k_free → ℝ) → Fin k_piv → ℝ),
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ U) ∧
      IsOpen W_pos ∧ (fun i ↦ piVec E x₀ (freeIdx i)) ∈ W_pos ∧
      (∀ u ∈ W_pos, IsPosVec u ∧ IsPosVec (g_pi u)) ∧
      ContDiffOn ℝ r g_pi W_pos ∧
      (∀ x ∈ V_x, (fun i ↦ piVec E x (freeIdx i)) ∈ W_pos ∧
        (ψ (logVec x) = 0 ↔
          (fun j ↦ piVec E x (pivIdx j)) = g_pi (fun i ↦ piVec E x (freeIdx i)))) := by
  let V_x : Set (Fin n → ℝ) := {x | IsPosVec x} ∩ (logVec ⁻¹' U_y)
  have hlog_cont : ContinuousOn (logVec (n := n)) {x | IsPosVec x} :=
    (contDiffOn_logVec (n := n) (r := (0 : ℕ∞ω))).continuousOn
  have hV_x_open : IsOpen V_x := hlog_cont.isOpen_inter_preimage (isOpen_isPosVec n) hU_y_open
  have hx₀_Vx : x₀ ∈ V_x := ⟨hx₀, hy₀_Uy⟩
  let W_pos : Set (Fin k_free → ℝ) :=
    {u : Fin k_free → ℝ | IsPosVec u} ∩
      ((fun u : Fin k_free → ℝ ↦ fun i ↦ Real.log (u i)) ⁻¹' W_free)
  have hlogk_cont : ContinuousOn (fun u : Fin k_free → ℝ ↦ fun i ↦ Real.log (u i))
      {u : Fin k_free → ℝ | IsPosVec u} := by
    refine continuousOn_pi.2 fun i u hu ↦ ?_
    exact ((continuous_apply i : Continuous fun u : Fin k_free → ℝ ↦ u i).continuousAt.log
      (hu i).ne').continuousWithinAt
  have hW_pos_open : IsOpen W_pos :=
    hlogk_cont.isOpen_inter_preimage (isOpen_isPosVec k_free) hW_free_open
  let g_pi : (Fin k_free → ℝ) → Fin k_piv → ℝ :=
    fun u j ↦ Real.exp (g_log (fun i ↦ Real.log (u i)) j)
  have hg_pi_smooth : ContDiffOn ℝ r g_pi W_pos := by
    refine contDiffOn_pi.2 fun j ↦ ?_
    have hlogk_smooth :
        ContDiffOn ℝ r (fun u : Fin k_free → ℝ ↦ fun i ↦ Real.log (u i)) W_pos := by
      refine contDiffOn_pi.2 fun i ↦ ?_
      intro u hu
      exact (ContDiffAt.log
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k_free ↦ ℝ) i).contDiff.contDiffAt
        (hu.1 i).ne').contDiffWithinAt
    have hcomp : ContDiffOn ℝ r (fun u : Fin k_free → ℝ ↦ g_log (fun i ↦ Real.log (u i))) W_pos :=
      hg_smooth.comp hlogk_smooth fun _ hu ↦ hu.2
    have hcoord :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k_piv ↦ ℝ) j).contDiff.comp_contDiffOn
        hcomp
    exact Real.contDiff_exp.comp_contDiffOn hcoord
  have hpi_free_W : ∀ x ∈ V_x, (fun i ↦ piVec E x (freeIdx i)) ∈ W_pos := fun x hx ↦ by
    refine ⟨fun i ↦ (isPosVec_piVec E hx.1) (freeIdx i), ?_⟩
    have hlog_eq : (fun i ↦ Real.log (piVec E x (freeIdx i))) =
        (fun i ↦ (Matrix.toEuclideanLin Eᵀ (logVec x)) (freeIdx i)) := by
      ext i
      change Real.log (monomial x (Eᵀ (freeIdx i))) =
        (Matrix.toEuclideanLin Eᵀ (logVec x)) (freeIdx i)
      rw [← logVec_piVec E hx.1]
      rfl
    rw [Set.mem_preimage, hlog_eq]
    exact (hUy_elim (logVec x) hx.2).1
  refine ⟨V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, fun x hx ↦ ⟨hx.1, hU_y_sub hx.2⟩,
    hW_pos_open, hpi_free_W x₀ hx₀_Vx, fun u hu ↦ ⟨hu.1, fun _ ↦ Real.exp_pos _⟩,
    hg_pi_smooth, fun x hx ↦ ⟨hpi_free_W x hx, ?_⟩⟩
  have hiff := (hUy_elim (logVec x) hx.2).2
  have hq1 : (fun i ↦ (Matrix.toEuclideanLin Eᵀ (logVec x)) (freeIdx i)) =
      fun i ↦ Real.log (piVec E x (freeIdx i)) := by
    ext i
    change (Matrix.toEuclideanLin Eᵀ (logVec x)) (freeIdx i) =
      Real.log (monomial x (Eᵀ (freeIdx i)))
    rw [← logVec_piVec E hx.1]
    rfl
  have hq2 : (fun j ↦ (Matrix.toEuclideanLin Eᵀ (logVec x)) (pivIdx j)) =
      fun j ↦ Real.log (piVec E x (pivIdx j)) := by
    ext j
    change (Matrix.toEuclideanLin Eᵀ (logVec x)) (pivIdx j) =
      Real.log (monomial x (Eᵀ (pivIdx j)))
    rw [← logVec_piVec E hx.1]
    rfl
  rw [hq1, hq2] at hiff
  rw [hiff]
  constructor
  · intro hg
    ext j
    have hj := congrFun hg j
    have hpos := isPosVec_piVec E hx.1 (pivIdx j)
    change piVec E x (pivIdx j) = Real.exp (g_log (fun i ↦ Real.log (piVec E x (freeIdx i))) j)
    rw [hj, Real.exp_log hpos]
  · intro hpi
    ext j
    have hj := congrFun hpi j
    change piVec E x (pivIdx j) =
      Real.exp (g_log (fun i ↦ Real.log (piVec E x (freeIdx i))) j) at hj
    change g_log (fun i ↦ Real.log (piVec E x (freeIdx i))) j =
      Real.log (piVec E x (pivIdx j))
    rw [hj, Real.log_exp]

/-- Assemble the `C^r` reduced physical law `F_eff` on `W_pos` from
`exists_local_free_pi_elimination` (or its locally-constant-rank variant) and the smooth
Buckingham `π`-theorem. -/
private theorem exists_reduced_law_of_pi_elimination {m n d l k_piv k_free : ℕ} {E_cod : Type*}
    [NormedAddCommGroup E_cod] [NormedSpace ℝ E_cod] {r : ℕ∞ω}
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : Fin n → ℝ}
    (freeIdx : Fin k_free → Fin d) (pivIdx : Fin k_piv → Fin d)
    (hfree_inj : Function.Injective freeIdx) (hpiv_inj : Function.Injective pivIdx)
    (hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx))
    (hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ)
    (V_x : Set (Fin n → ℝ)) (W_pos : Set (Fin k_free → ℝ))
    (g_pi : (Fin k_free → ℝ) → Fin k_piv → ℝ)
    (hV_x_open : IsOpen V_x) (hx₀_Vx : x₀ ∈ V_x) (hV_pos : ∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ U)
    (hW_pos_open : IsOpen W_pos) (hW₀ : (fun i ↦ piVec E x₀ (freeIdx i)) ∈ W_pos)
    (hg_pos : ∀ u ∈ W_pos, IsPosVec u ∧ IsPosVec (g_pi u)) (hg_smooth : ContDiffOn ℝ r g_pi W_pos)
    (hV_elim : ∀ x ∈ V_x, (fun i ↦ piVec E x (freeIdx i)) ∈ W_pos ∧
      (ψ (logVec x) = 0 ↔
        (fun j ↦ piVec E x (pivIdx j)) = g_pi (fun i ↦ piVec E x (freeIdx i))))
    {G : (Fin n → ℝ) → E_cod} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      G (scaleQuantities A lam x) = G x) :
    ∃ (freeIdx' : Fin k_free → Fin d)
      (V_x' : Set (Fin n → ℝ)) (W_pos' : Set (Fin k_free → ℝ))
      (F_eff : (Fin k_free → ℝ) → E_cod),
      Function.Injective freeIdx' ∧
      IsOpen V_x' ∧ x₀ ∈ V_x' ∧ (∀ x ∈ V_x', IsPosVec x ∧ logVec x ∈ U) ∧
      IsOpen W_pos' ∧ (fun i ↦ piVec E x₀ (freeIdx' i)) ∈ W_pos' ∧
      ContDiffOn ℝ r F_eff W_pos' ∧
      (∀ x ∈ V_x', ψ (logVec x) = 0 →
        G x = F_eff (fun i ↦ piVec E x (freeIdx' i))) := by
  let idxEquiv := sumEquivFinOfDisjointRange hfree_inj hpiv_inj hdisj hunion
  let combine : (Fin k_free → ℝ) → Fin d → ℝ :=
    fun u c ↦ Sum.elim u (g_pi u) (idxEquiv.symm c)
  let F_eff : (Fin k_free → ℝ) → E_cod :=
    fun u ↦ G (piLift E (combine u))
  have hcombine_pos : ∀ u ∈ W_pos, IsPosVec (combine u) := fun u hu c ↦ by
    dsimp only [combine]
    rcases idxEquiv.symm c with i | j
    · exact (hg_pos u hu).1 i
    · exact (hg_pos u hu).2 j
  have hcombine_smooth : ContDiffOn ℝ r combine W_pos := by
    refine contDiffOn_pi.2 fun c ↦ ?_
    rcases hc : idxEquiv.symm c with i | j
    · have hfun : (fun u ↦ combine u c) =
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k_free ↦ ℝ) i) := by
        ext u
        simp [combine, hc]
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k_free ↦ ℝ) i).contDiff.contDiffOn
    · have hfun : (fun u ↦ combine u c) =
          ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k_piv ↦ ℝ) j) ∘ g_pi := by
        ext u
        simp [combine, hc]
      rw [hfun]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k_piv ↦ ℝ)
        j).contDiff.comp_contDiffOn hg_smooth
  have hbuck := buckingham_pi_theorem_contDiffOn hE hG hGinv
  have hF_smooth : ContDiffOn ℝ r F_eff W_pos :=
    hbuck.1.comp hcombine_smooth hcombine_pos
  refine ⟨freeIdx, V_x, W_pos, F_eff, hfree_inj, hV_x_open, hx₀_Vx, hV_pos,
    hW_pos_open, hW₀, hF_smooth, fun x hx hψx ↦ ?_⟩
  have hgx := ((hV_elim x hx).2).1 hψx
  have hcomb_eq : combine (fun i ↦ piVec E x (freeIdx i)) = piVec E x := by
    ext c
    have hc := idxEquiv.apply_symm_apply c
    rcases h : idxEquiv.symm c with i | j
    · rw [h] at hc
      change freeIdx i = c at hc
      simp [combine, h, hc]
    · rw [h] at hc
      change pivIdx j = c at hc
      have hj := congrFun hgx j
      simpa [combine, h, hc] using hj.symm
  dsimp only [F_eff]
  rw [hcomb_eq]
  exact hbuck.2 x (hV_pos x hx).1

/-- **Local `C^r` elimination on the constraint manifold (`§3.3`)**: given a `C^r` (`1 ≤ r`)
scale-invariant constraint `ψ` on an open set `U` around `y₀ = ln x₀ ∈ ψ⁻¹(0) ∩ U` with full
row rank `rank J(y₀) = l`, Gauss-Jordan reduction of `C = J(y₀) E (Eᵀ E)⁻¹` partitions the `d`
dimensionless quantities `π(x)` into `k = d_eff = d - l` free variables `π_free` and `l` pivot
variables `π_piv` such that, on an open neighborhood `V_x` of `x₀` in `ℝ_{>0}^n` and an open
neighborhood `W_pos` of `π_free(x₀)` in `ℝ_{>0}^k`, the constraint `ψ(ln x) = 0` holds if and
only if `π_piv(x) = g_pi(π_free(x))` for a `C^r` map `g_pi`. -/
theorem exists_local_free_pi_elimination {m n d l : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {x₀ : Fin n → ℝ} (hx₀ : IsPosVec x₀) (hy₀U : logVec x₀ ∈ U)
    (hψ₀ : ψ (logVec x₀) = 0)
    (hJrank : (jacobianMatrix ψ (logVec x₀)).rank = l) :
    let J₀ := jacobianMatrix ψ (logVec x₀)
    ∃ (freeIdx : Fin (effectiveDimlessCount J₀ E) → Fin d) (pivIdx : Fin l → Fin d),
      Function.Injective freeIdx ∧ Function.Injective pivIdx ∧
      Disjoint (Set.range freeIdx) (Set.range pivIdx) ∧
      Set.range freeIdx ∪ Set.range pivIdx = Set.univ ∧
      ∃ (V_x : Set (Fin n → ℝ)) (W_pos : Set (Fin (effectiveDimlessCount J₀ E) → ℝ))
        (g_pi : (Fin (effectiveDimlessCount J₀ E) → ℝ) → Fin l → ℝ),
        IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ U) ∧
        IsOpen W_pos ∧ (fun i ↦ piVec E x₀ (freeIdx i)) ∈ W_pos ∧
        (∀ u ∈ W_pos, IsPosVec u ∧ IsPosVec (g_pi u)) ∧
        ContDiffOn ℝ r g_pi W_pos ∧
        (∀ x ∈ V_x, (fun i ↦ piVec E x (freeIdx i)) ∈ W_pos ∧
          (ψ (logVec x) = 0 ↔
            (fun j ↦ piVec E x (pivIdx j)) = g_pi (fun i ↦ piVec E x (freeIdx i)))) := by
  classical
  let y₀ := logVec x₀
  let J₀ := jacobianMatrix ψ y₀
  let C := reducedConstraintMatrix J₀ E
  have hscale₀ : IsScaleInvariantJacobian A J₀ := hscale y₀ hy₀U
  have hCrank : C.rank = l := (rank_reducedConstraintMatrix hE hscale₀).trans hJrank
  have hlen : (TauCeti.rowReduce (List.ofFn C)).length = l :=
    (TauCeti.length_rowReduce_ofFn C).trans hCrank
  let pivIdx : Fin l → Fin d := fun i ↦ TauCeti.pivotColumn (List.ofFn C) (i.cast hlen.symm)
  obtain ⟨hpiv_inj, hM_unit⟩ := isUnit_submatrix_pivotColumns C hCrank
  have hcard : Fintype.card {j : Fin d // TauCeti.IsFreeColumn (List.ofFn C) j} =
      effectiveDimlessCount J₀ E := by
    rw [TauCeti.card_isFreeColumn C, effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix hE]
  let eFree : Fin (effectiveDimlessCount J₀ E) ≃
      {j : Fin d // TauCeti.IsFreeColumn (List.ofFn C) j} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let freeIdx : Fin (effectiveDimlessCount J₀ E) → Fin d := fun i ↦ (eFree i).1
  have hfree_inj : Function.Injective freeIdx := Subtype.val_injective.comp eFree.injective
  have hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hfree : TauCeti.IsFreeColumn (List.ofFn C) (freeIdx i) := (eFree i).2
    change TauCeti.pivotColumn (List.ofFn C) (j.cast hlen.symm) = freeIdx i at hj
    rw [← hj] at hfree
    exact TauCeti.not_isFreeColumn_pivotColumn (List.ofFn C) (j.cast hlen.symm) hfree
  have hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ := by
    ext c
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hc : TauCeti.IsFreeColumn (List.ofFn C) c
    · left; exact ⟨eFree.symm ⟨c, hc⟩, by simp [freeIdx]⟩
    · right
      obtain ⟨i, hi⟩ := (TauCeti.not_isFreeColumn_iff (List.ofFn C)).1 hc
      exact ⟨i.cast hlen, by simpa [pivIdx] using hi⟩
  obtain ⟨U_y, W_free, g_log, hU_y_open, hy₀_Uy, hU_y_sub, hW_free_open, _, hg_smooth,
      _, _, hUy_elim⟩ :=
    exists_log_implicit_elimination_of_isUnit_submatrix hr hE hU hψ hscale hy₀U hψ₀
      freeIdx pivIdx hfree_inj hpiv_inj hdisj hunion hM_unit
  obtain ⟨V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, hV_pos, hW_pos_open, hW₀, hg_pos,
      hg_pi_smooth, hV_elim⟩ :=
    exists_pos_pi_elimination_of_log_elimination E hU_y_open hU_y_sub hx₀ hy₀_Uy
      freeIdx pivIdx hW_free_open hg_smooth hUy_elim
  exact ⟨freeIdx, pivIdx, hfree_inj, hpiv_inj, hdisj, hunion,
    V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, hV_pos, hW_pos_open, hW₀,
    hg_pos, hg_pi_smooth, hV_elim⟩

/-- **Reduced physical law on the constraint manifold (`§3.3`)**: combining the smooth Buckingham
`π`-theorem with `exists_local_free_pi_elimination`, any `C^r` (`1 ≤ r`) scaling-invariant physical
observable `G : (Fin n → ℝ) → E_cod` restricts locally on `{x ∈ V_x | ψ(ln x) = 0}` to a `C^r`
function `F_eff` depending solely on the `d_eff = d - ℓ` free `π`-variables. -/
theorem exists_local_reduced_law {m n d l : ℕ} {E_cod : Type*}
    [NormedAddCommGroup E_cod] [NormedSpace ℝ E_cod] {r : ℕ∞ω} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {x₀ : Fin n → ℝ} (hx₀ : IsPosVec x₀) (hy₀U : logVec x₀ ∈ U)
    (hψ₀ : ψ (logVec x₀) = 0) (hJrank : (jacobianMatrix ψ (logVec x₀)).rank = l)
    {G : (Fin n → ℝ) → E_cod} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      G (scaleQuantities A lam x) = G x) :
    let J₀ := jacobianMatrix ψ (logVec x₀)
    ∃ (freeIdx : Fin (effectiveDimlessCount J₀ E) → Fin d)
      (V_x : Set (Fin n → ℝ)) (W_pos : Set (Fin (effectiveDimlessCount J₀ E) → ℝ))
      (F_eff : (Fin (effectiveDimlessCount J₀ E) → ℝ) → E_cod),
      Function.Injective freeIdx ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ U) ∧
      IsOpen W_pos ∧ (fun i ↦ piVec E x₀ (freeIdx i)) ∈ W_pos ∧
      ContDiffOn ℝ r F_eff W_pos ∧
      (∀ x ∈ V_x, ψ (logVec x) = 0 →
        G x = F_eff (fun i ↦ piVec E x (freeIdx i))) := by
  classical
  obtain ⟨freeIdx, pivIdx, hfree_inj, hpiv_inj, hdisj, hunion,
    V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, hV_pos, hW_pos_open, hW₀,
    hg_pos, hg_smooth, hV_elim⟩ :=
    exists_local_free_pi_elimination hr hE hU hψ hscale hx₀ hy₀U hψ₀ hJrank
  exact exists_reduced_law_of_pi_elimination hE freeIdx pivIdx hfree_inj hpiv_inj hdisj hunion
    V_x W_pos g_pi hV_x_open hx₀_Vx hV_pos hW_pos_open hW₀ hg_pos hg_smooth hV_elim hG hGinv

/-- For any real matrix `C : Matrix (Fin l) (Fin d) ℝ` of rank `k`, selecting its `k` Gauss-Jordan
pivot columns `pivIdx : Fin k → Fin d` yields an invertible `k × k` submatrix
`C.submatrix rowIdx pivIdx` for a suitable injective row selection `rowIdx : Fin k ↪ Fin l`. -/
private theorem exists_rowEmbedding_isUnit_submatrix_pivotColumns {l d k : ℕ}
    (C : Matrix (Fin l) (Fin d) ℝ) (hCrank : C.rank = k) :
    have hlen : (TauCeti.rowReduce (List.ofFn C)).length = k :=
      (TauCeti.length_rowReduce_ofFn C).trans hCrank
    let pivIdx : Fin k → Fin d := fun i ↦ TauCeti.pivotColumn (List.ofFn C) (i.cast hlen.symm)
    Function.Injective pivIdx ∧
      ∃ rowIdx : Fin k ↪ Fin l, IsUnit (C.submatrix rowIdx pivIdx) := by
  classical
  intro hlen pivIdx
  have hinj : Function.Injective pivIdx := by
    intro i j hij
    have hcast := TauCeti.pivotColumn_injective (List.ofFn C) hij
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  refine ⟨hinj, ?_⟩
  let C_piv : Matrix (Fin l) (Fin k) ℝ := C.submatrix id pivIdx
  have hC_piv_mulVec : Function.Injective C_piv.mulVec := by
    intro v₁ v₂ hv
    have hv0 : C_piv *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    let v := v₁ - v₂
    let w : Fin d → ℝ := fun c ↦
      if hc : ∃ i : Fin k, pivIdx i = c then v hc.choose else 0
    have hw_piv : ∀ i : Fin k, w (pivIdx i) = v i := fun i ↦ by
      change (if hc : ∃ j : Fin k, pivIdx j = pivIdx i then v hc.choose else 0) = v i
      split_ifs with hc
      · exact congrArg v (hinj hc.choose_spec)
      · exact absurd ⟨i, rfl⟩ hc
    have hw_free : ∀ c : Fin d, TauCeti.IsFreeColumn (List.ofFn C) c → w c = 0 := fun c hc ↦ by
      change (if h : ∃ i : Fin k, pivIdx i = c then v h.choose else 0) = 0
      split_ifs with h
      · exfalso
        obtain ⟨i, rfl⟩ := h
        exact TauCeti.not_isFreeColumn_pivotColumn (List.ofFn C) (i.cast hlen.symm) hc
      · rfl
    have himg : Finset.univ.filter (fun c : Fin d ↦ ¬ TauCeti.IsFreeColumn (List.ofFn C) c) =
        Finset.image pivIdx Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        TauCeti.not_isFreeColumn_iff]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i.cast hlen, ?_⟩
        simp [pivIdx]
      · rintro ⟨i, rfl⟩
        exact ⟨i.cast hlen.symm, rfl⟩
    have hCw : C *ᵥ w = 0 := by
      ext r
      change ∑ c : Fin d, C r c * w c = 0
      rw [← Finset.sum_filter_add_sum_filter_not
        (p := fun c ↦ TauCeti.IsFreeColumn (List.ofFn C) c)]
      have hs1 : ∑ c ∈ Finset.univ.filter (TauCeti.IsFreeColumn (List.ofFn C)),
          C r c * w c = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [hw_free c (Finset.mem_filter.1 hc).2, mul_zero]
      have hs2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ TauCeti.IsFreeColumn (List.ofFn C) c),
          C r c * w c = (C_piv *ᵥ v) r := by
        rw [himg, Finset.sum_image fun x _ y _ h ↦ hinj h]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hw_piv i]
        rfl
      rw [hs1, zero_add, hs2]
      exact congrFun hv0 r
    have hw0 : w = 0 := by
      rw [TauCeti.eq_sum_smul_kernelVector_of_mulVec_eq_zero C hCw]
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      rw [hw_free k'.1 k'.2, zero_smul]
    have hv_zero : v = 0 := by
      ext i
      have hi := congrFun hw0 (pivIdx i)
      rwa [hw_piv i] at hi
    exact sub_eq_zero.1 hv_zero
  have hC_piv_rank : C_piv.rank = k := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective C_piv).2 hC_piv_mulVec, Fintype.card_fin]
  have hC_pivT_rank : C_pivᵀ.rank = Fintype.card (Fin k) := by
    rw [Matrix.rank_transpose, hC_piv_rank, Fintype.card_fin]
  have hli : LinearIndependent ℝ C_pivᵀ.row :=
    (Matrix.rank_eq_card_iff_vecMul_injective C_pivᵀ).1 hC_pivT_rank |>
      fun hinjVec ↦ by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hvec : C_pivᵀ.vecMul c = 0 := by
          ext j
          simpa [Matrix.vecMul, dotProduct] using congrFun hc j
        have h0 : C_pivᵀ.vecMul c = C_pivᵀ.vecMul 0 := by
          rw [hvec, Matrix.zero_vecMul]
        exact congrFun (hinjVec h0)
  obtain ⟨rowIdx, hdet⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hli
  refine ⟨rowIdx, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hsubT : (C.submatrix rowIdx pivIdx)ᵀ = C_pivᵀ.submatrix id rowIdx := by
    ext i j
    rfl
  rw [← Matrix.det_transpose, hsubT]
  exact hdet

/-- Continuity of the Jacobian matrix `z ↦ jacobianMatrix ψ z` on an open set `U` when `ψ` is
`C^r` (`1 ≤ r`) on `U`. -/
private theorem continuousOn_jacobianMatrix {n l : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U) :
    ContinuousOn (jacobianMatrix ψ) U := by
  have hfderiv : ContinuousOn (fderiv ℝ ψ) U := hψ.continuousOn_fderiv_of_isOpen hU hr
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  let coord : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin l)) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)).toContinuousLinearMap).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin l))
        (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
  have hfun : (fun z ↦ jacobianMatrix ψ z i j) = coord ∘ fderiv ℝ ψ := rfl
  rw [hfun]
  exact coord.continuous.comp_continuousOn hfderiv

/-- **General local `C^r` elimination on the constraint manifold (`§§3.1, 3.3`)**: given a `C^r`
(`1 ≤ r`) scale-invariant constraint `ψ : ℝ^n → ℝ^l` on an open set `U` around
`y₀ = ln x₀ ∈ ψ⁻¹(0) ∩ U` whose Jacobian has constant rank `rank J(z) = k` (`k ≤ l`) on an ambient
open neighborhood `V ⊆ U` of `y₀`, Gauss-Jordan reduction of `C = J(y₀) E (Eᵀ E)⁻¹` partitions the
`d` dimensionless quantities `π(x)` into `d_eff = d - k` free variables `π_free` and `k` pivot
variables `π_piv` such that, on an open neighborhood `V_x` of `x₀` in `ℝ_{>0}^n` and an open
neighborhood `W_pos` of `π_free(x₀)` in `ℝ_{>0}^{d_eff}`, the full constraint system `ψ(ln x) = 0`
holds if and only if `π_piv(x) = g_pi(π_free(x))` for a `C^r` map `g_pi`. -/
theorem exists_local_free_pi_elimination_of_locallyConstantRank {m n d l k : ℕ} {r : ℕ∞ω}
    (hr : 1 ≤ r) {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {x₀ : Fin n → ℝ} (hx₀ : IsPosVec x₀) (hy₀U : logVec x₀ ∈ U)
    (hψ₀ : ψ (logVec x₀) = 0)
    (hV_open : IsOpen V) (hy₀V : logVec x₀ ∈ V) (hVU : V ⊆ U)
    (hJrank : ∀ z ∈ V, (jacobianMatrix ψ z).rank = k) :
    let J₀ := jacobianMatrix ψ (logVec x₀)
    ∃ (freeIdx : Fin (effectiveDimlessCount J₀ E) → Fin d) (pivIdx : Fin k → Fin d),
      Function.Injective freeIdx ∧ Function.Injective pivIdx ∧
      Disjoint (Set.range freeIdx) (Set.range pivIdx) ∧
      Set.range freeIdx ∪ Set.range pivIdx = Set.univ ∧
      ∃ (V_x : Set (Fin n → ℝ)) (W_pos : Set (Fin (effectiveDimlessCount J₀ E) → ℝ))
        (g_pi : (Fin (effectiveDimlessCount J₀ E) → ℝ) → Fin k → ℝ),
        IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ U) ∧
        IsOpen W_pos ∧ (fun i ↦ piVec E x₀ (freeIdx i)) ∈ W_pos ∧
        (∀ u ∈ W_pos, IsPosVec u ∧ IsPosVec (g_pi u)) ∧
        ContDiffOn ℝ r g_pi W_pos ∧
        (∀ x ∈ V_x, (fun i ↦ piVec E x (freeIdx i)) ∈ W_pos ∧
          (ψ (logVec x) = 0 ↔
            (fun j ↦ piVec E x (pivIdx j)) = g_pi (fun i ↦ piVec E x (freeIdx i)))) := by
  classical
  let y₀ := logVec x₀
  let J₀ := jacobianMatrix ψ y₀
  let C₀ := reducedConstraintMatrix J₀ E
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hscale₀ : IsScaleInvariantJacobian A J₀ := hscale y₀ hy₀U
  have hCrank : C₀.rank = k := (rank_reducedConstraintMatrix hE hscale₀).trans (hJrank y₀ hy₀V)
  have hlen : (TauCeti.rowReduce (List.ofFn C₀)).length = k :=
    (TauCeti.length_rowReduce_ofFn C₀).trans hCrank
  let pivIdx : Fin k → Fin d := fun i ↦ TauCeti.pivotColumn (List.ofFn C₀) (i.cast hlen.symm)
  obtain ⟨hpiv_inj, rowIdx, hM_unit⟩ :=
    exists_rowEmbedding_isUnit_submatrix_pivotColumns C₀ hCrank
  have hcard : Fintype.card {j : Fin d // TauCeti.IsFreeColumn (List.ofFn C₀) j} =
      effectiveDimlessCount J₀ E := by
    rw [TauCeti.card_isFreeColumn C₀, effectiveDimlessCount_eq_sub_rank_reducedConstraintMatrix hE]
  let eFree : Fin (effectiveDimlessCount J₀ E) ≃
      {j : Fin d // TauCeti.IsFreeColumn (List.ofFn C₀) j} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let freeIdx : Fin (effectiveDimlessCount J₀ E) → Fin d := fun i ↦ (eFree i).1
  have hfree_inj : Function.Injective freeIdx := Subtype.val_injective.comp eFree.injective
  have hdisj : Disjoint (Set.range freeIdx) (Set.range pivIdx) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hfree : TauCeti.IsFreeColumn (List.ofFn C₀) (freeIdx i) := (eFree i).2
    change TauCeti.pivotColumn (List.ofFn C₀) (j.cast hlen.symm) = freeIdx i at hj
    rw [← hj] at hfree
    exact TauCeti.not_isFreeColumn_pivotColumn (List.ofFn C₀) (j.cast hlen.symm) hfree
  have hunion : Set.range freeIdx ∪ Set.range pivIdx = Set.univ := by
    ext c
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    by_cases hc : TauCeti.IsFreeColumn (List.ofFn C₀) c
    · left; exact ⟨eFree.symm ⟨c, hc⟩, by simp [freeIdx]⟩
    · right
      obtain ⟨i, hi⟩ := (TauCeti.not_isFreeColumn_iff (List.ofFn C₀)).1 hc
      exact ⟨i.cast hlen, by simpa [pivIdx] using hi⟩
  let eL : EuclideanSpace ℝ (Fin l) ≃L[ℝ] (Fin l → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l ↦ ℝ)
  let eK : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  let projSub : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    eK.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun i : Fin k ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) (rowIdx i)).comp
        eL.toContinuousLinearMap)
  let ψ_sub : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) := projSub ∘ ψ
  have hψ_sub_apply : ∀ z i, ψ_sub z i = ψ z (rowIdx i) := fun _ _ ↦ rfl
  have hψ_sub_smooth : ContDiffOn ℝ r ψ_sub U := projSub.contDiff.comp_contDiffOn hψ
  have hψ_sub₀ : ψ_sub y₀ = 0 := by
    ext i
    rw [hψ_sub_apply, hψ₀]
    rfl
  have hJ_sub : ∀ z ∈ U, jacobianMatrix ψ_sub z = (jacobianMatrix ψ z).submatrix rowIdx id := by
    intro z hz
    have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
      ((hψ.contDiffAt (hU.mem_nhds hz)).differentiableAt hr0).hasFDerivAt
    have hsub_at : HasFDerivAt ψ_sub (projSub.comp (fderiv ℝ ψ z)) z :=
      projSub.hasFDerivAt.comp z hψ_at
    ext i j
    rw [jacobianMatrix_apply, hsub_at.fderiv]
    rfl
  have hC_sub : ∀ z ∈ U,
      reducedConstraintMatrix (jacobianMatrix ψ_sub z) E =
        (reducedConstraintMatrix (jacobianMatrix ψ z) E).submatrix rowIdx id := by
    intro z hz
    ext i j
    rw [reducedConstraintMatrix_def, hJ_sub z hz, reducedConstraintMatrix_def]
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  have hscale_sub : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ_sub z) := by
    intro z hz
    rw [isScaleInvariantJacobian_iff_mul_transpose_eq_zero, hJ_sub z hz]
    have hmul : jacobianMatrix ψ z * Aᵀ = 0 :=
      (isScaleInvariantJacobian_iff_mul_transpose_eq_zero A (jacobianMatrix ψ z)).1 (hscale z hz)
    ext i c
    have hij := congrFun (congrFun hmul (rowIdx i)) c
    simpa [Matrix.mul_apply] using hij
  have hM_sub_unit :
      IsUnit ((reducedConstraintMatrix (jacobianMatrix ψ_sub y₀) E).submatrix id pivIdx) := by
    rw [hC_sub y₀ hy₀U]
    have hsub_eq : (C₀.submatrix rowIdx id).submatrix id pivIdx = C₀.submatrix rowIdx pivIdx := by
      ext i j
      rfl
    rw [hsub_eq]
    exact hM_unit
  let detFn : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ((reducedConstraintMatrix (jacobianMatrix ψ z) E).submatrix rowIdx pivIdx).det
  have hdet_cont : ContinuousOn detFn U := by
    have hJ_cont : ContinuousOn (jacobianMatrix ψ) U := continuousOn_jacobianMatrix hr hU hψ
    have hC_cont : ContinuousOn (fun z ↦ reducedConstraintMatrix (jacobianMatrix ψ z) E) U := by
      refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
      simp only [reducedConstraintMatrix_def, Matrix.mul_apply]
      refine continuousOn_finsetSum _ fun s _ ↦ ContinuousOn.mul ?_ continuousOn_const
      refine continuousOn_finsetSum _ fun t _ ↦ ContinuousOn.mul ?_ continuousOn_const
      exact (continuous_apply t).comp_continuousOn ((continuous_apply i).comp_continuousOn hJ_cont)
    have hdet_eq : detFn = fun z ↦
        ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
          ∏ i : Fin k, reducedConstraintMatrix (jacobianMatrix ψ z) E (rowIdx (σ i)) (pivIdx i)
            := by
      ext z
      simp [detFn, Matrix.det_apply]
    rw [hdet_eq]
    refine continuousOn_finsetSum _ fun σ _ ↦ ContinuousOn.const_smul ?_ _
    refine continuousOn_finsetProd _ fun i _ ↦ ?_
    exact (continuous_apply (pivIdx i)).comp_continuousOn
      ((continuous_apply (rowIdx (σ i))).comp_continuousOn hC_cont)
  have hdet_y₀ : detFn y₀ ≠ 0 := by
    simpa [detFn, C₀] using (Matrix.isUnit_iff_isUnit_det _).1 hM_unit
  have hdet_nhds : {z | detFn z ≠ 0} ∈ 𝓝 y₀ :=
    (hdet_cont.continuousAt (hU.mem_nhds hy₀U)).preimage_mem_nhds (isOpen_ne.mem_nhds hdet_y₀)
  obtain ⟨ε_det, hε_det, hball_det⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem (hV_open.mem_nhds hy₀V) hdet_nhds)
  have hJsub_rank : ∀ z ∈ Metric.ball y₀ ε_det, (jacobianMatrix ψ_sub z).rank = k := by
    intro z hz
    have hzV : z ∈ V := (hball_det hz).1
    have hzU : z ∈ U := hVU hzV
    have hdet_z : detFn z ≠ 0 := (hball_det hz).2
    refine le_antisymm ?_ ?_
    · refine Matrix.rank_le_iff_forall_det_submatrix_eq_zero.2 fun rSub _ ↦ ?_
      exfalso
      have hcard := Fintype.card_le_of_injective rSub rSub.injective
      simp at hcard
    · have hle_C : k ≤ (reducedConstraintMatrix (jacobianMatrix ψ_sub z) E).rank := by
        refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
          ⟨Equiv.refl (Fin k), ⟨pivIdx, hpiv_inj⟩, ?_⟩
        rw [hC_sub z hzU]
        have hsub_eq :
            (((reducedConstraintMatrix (jacobianMatrix ψ z) E).submatrix rowIdx id).submatrix
              (Equiv.refl (Fin k)).toEmbedding (⟨pivIdx, hpiv_inj⟩ : Fin k ↪ Fin d)).det =
              detFn z := rfl
        rw [hsub_eq]
        exact hdet_z
      have hC_le_J : (reducedConstraintMatrix (jacobianMatrix ψ_sub z) E).rank ≤
          (jacobianMatrix ψ_sub z).rank := by
        rw [rank_reducedConstraintMatrix hE (hscale_sub z hzU)]
      exact hle_C.trans hC_le_J
  have hker_eq : ∀ z ∈ Metric.ball y₀ ε_det,
      LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ z)) =
        LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ_sub z)) := by
    intro z hz
    have hzV : z ∈ V := (hball_det hz).1
    have hzU : z ∈ U := hVU hzV
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      exact (WithLp.equiv 2 (Fin k → ℝ)).injective <| by
        ext i
        have hi := congrArg (fun w : EuclideanSpace ℝ (Fin l) ↦ w (rowIdx i)) hv
        rw [hJ_sub z hzU]
        simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using hi
    · rw [finrank_ker_toEuclideanLin, finrank_ker_toEuclideanLin, dimlessCount_eq, dimlessCount_eq,
        hJrank z hzV, hJsub_rank z hz]
  obtain ⟨U_y0, W_free0, g_log, hU_y0_open, hy₀_Uy0, _, hW_free0_open, hq₀_W0, hg_smooth0,
      hg_self, hW_free0_sol, hUy0_elim⟩ :=
    exists_log_implicit_elimination_of_isUnit_submatrix hr hE hU hψ_sub_smooth hscale_sub hy₀U
      hψ_sub₀ freeIdx pivIdx hfree_inj hpiv_inj hdisj hunion hM_sub_unit
  let splitEquiv := splitEquivOfDisjointRange hfree_inj hpiv_inj hdisj hunion
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)).toContinuousLinearMap
  let p₀ : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin Eᵀ y₀
  let q₀ : (Fin (effectiveDimlessCount J₀ E) → ℝ) × (Fin k → ℝ) := splitEquiv.symm p₀
  let aff : ((Fin (effectiveDimlessCount J₀ E) → ℝ) × (Fin k → ℝ)) →
      EuclideanSpace ℝ (Fin n) :=
    fun q ↦ y₀ + L (splitEquiv q - p₀)
  let σ : (Fin (effectiveDimlessCount J₀ E) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ aff (u, g_log u)
  have haff_cont : Continuous aff :=
    continuous_const.add (L.continuous.comp (splitEquiv.continuous.sub continuous_const))
  have haff_smooth : ContDiff ℝ r aff :=
    contDiff_const.add (L.contDiff.comp (splitEquiv.contDiff.sub contDiff_const))
  have hσ_cont : ContinuousOn σ W_free0 :=
    haff_cont.comp_continuousOn (continuousOn_id.prodMk hg_smooth0.continuousOn)
  have hσ_q₀ : σ q₀.1 = y₀ := by
    have hgq₀ : g_log q₀.1 = q₀.2 := hg_self
    change aff (q₀.1, g_log q₀.1) = y₀
    rw [hgq₀, Prod.mk.eta]
    simp [aff, q₀]
  have hσ_ball_nhds : W_free0 ∩ (σ ⁻¹' Metric.ball y₀ ε_det) ∈ 𝓝 q₀.1 := by
    refine Filter.inter_mem (hW_free0_open.mem_nhds hq₀_W0) ?_
    refine (hσ_cont.continuousAt (hW_free0_open.mem_nhds hq₀_W0)).preimage_mem_nhds ?_
    change Metric.ball y₀ ε_det ∈ 𝓝 (σ q₀.1)
    rw [hσ_q₀]
    exact Metric.ball_mem_nhds y₀ hε_det
  obtain ⟨δ, hδ, hball_free⟩ := Metric.mem_nhds_iff.1 hσ_ball_nhds
  let W_free := Metric.ball q₀.1 δ
  have hW_free_open : IsOpen W_free := Metric.isOpen_ball
  have hW_free_sub0 : W_free ⊆ W_free0 := fun u hu ↦ (hball_free hu).1
  have hσ_in_ball : ∀ u ∈ W_free, σ u ∈ Metric.ball y₀ ε_det := fun u hu ↦ (hball_free hu).2
  have hσ_smooth : ContDiffOn ℝ r σ W_free :=
    haff_smooth.comp_contDiffOn (contDiffOn_id.prodMk (hg_smooth0.mono hW_free_sub0))
  have hψ_σ_zero : ∀ u ∈ W_free, ψ (σ u) = 0 := by
    have hderiv_sub0 : ∀ u ∈ W_free,
        fderiv ℝ (fun v ↦ ψ_sub (σ v)) u = 0 := fun u hu ↦ by
      have hev : (fun v ↦ ψ_sub (σ v)) =ᶠ[𝓝 u] fun _ ↦ (0 : EuclideanSpace ℝ (Fin k)) := by
        filter_upwards [hW_free_open.mem_nhds hu] with v hv
        exact (hW_free0_sol v (hW_free_sub0 hv)).2
      rw [hev.fderiv_eq]
      exact fderiv_const_apply 0
    have hderiv0 : ∀ u ∈ W_free, fderiv ℝ (fun v ↦ ψ (σ v)) u = 0 := fun u hu ↦ by
      have hσ_mem : σ u ∈ Metric.ball y₀ ε_det := hσ_in_ball u hu
      have hσ_U : σ u ∈ U := hVU (hball_det hσ_mem).1
      have hσ_diff : DifferentiableAt ℝ σ u :=
        ((hσ_smooth.contDiffAt (hW_free_open.mem_nhds hu)).differentiableAt hr0)
      have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ (σ u)) (σ u) :=
        ((hψ.contDiffAt (hU.mem_nhds hσ_U)).differentiableAt hr0).hasFDerivAt
      have hψ_sub_at : HasFDerivAt ψ_sub (fderiv ℝ ψ_sub (σ u)) (σ u) :=
        ((hψ_sub_smooth.contDiffAt (hU.mem_nhds hσ_U)).differentiableAt hr0).hasFDerivAt
      have hcomp : HasFDerivAt (fun v ↦ ψ (σ v)) (fderiv ℝ ψ (σ u) ∘L fderiv ℝ σ u) u :=
        hψ_at.comp u hσ_diff.hasFDerivAt
      have hcomp_sub : HasFDerivAt (fun v ↦ ψ_sub (σ v))
          (fderiv ℝ ψ_sub (σ u) ∘L fderiv ℝ σ u) u :=
        hψ_sub_at.comp u hσ_diff.hasFDerivAt
      ext w i
      have hw_ker_sub : fderiv ℝ σ u w ∈
          LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ_sub (σ u))) := by
        rw [LinearMap.mem_ker, toEuclideanLin_jacobianMatrix]
        change fderiv ℝ ψ_sub (σ u) (fderiv ℝ σ u w) = 0
        have h0 := congrArg (fun T : (Fin (effectiveDimlessCount J₀ E) → ℝ) →L[ℝ]
            EuclideanSpace ℝ (Fin k) ↦ T w) (hderiv_sub0 u hu)
        rw [hcomp_sub.fderiv] at h0
        exact h0
      have hw_ker : fderiv ℝ σ u w ∈
          LinearMap.ker (Matrix.toEuclideanLin (jacobianMatrix ψ (σ u))) := by
        rw [hker_eq (σ u) hσ_mem]
        exact hw_ker_sub
      rw [LinearMap.mem_ker, toEuclideanLin_jacobianMatrix] at hw_ker
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin l) ↦ v i) hw_ker
      rw [hcomp.fderiv]
      exact h0
    have hdiff_on : DifferentiableOn ℝ (fun v ↦ ψ (σ v)) W_free :=
      (hψ.comp hσ_smooth fun u hu ↦ hVU (hball_det (hσ_in_ball u hu)).1).differentiableOn hr0
    intro u hu
    have hconst := hW_free_open.is_const_of_fderiv_eq_zero (convex_ball q₀.1 δ).isPreconnected
      hdiff_on (fun v hv ↦ hderiv0 v hv) hu (Metric.mem_ball_self hδ)
    rw [hconst, hσ_q₀, hψ₀]
  let qMap : EuclideanSpace ℝ (Fin n) → (Fin (effectiveDimlessCount J₀ E) → ℝ) × (Fin k → ℝ) :=
    fun y ↦ splitEquiv.symm (Matrix.toEuclideanLin Eᵀ y)
  have hqMap_cont : Continuous qMap :=
    splitEquiv.symm.continuous.comp (Matrix.toEuclideanLin Eᵀ).toContinuousLinearMap.continuous
  have hqMap_y₀ : qMap y₀ = q₀ := rfl
  obtain ⟨ε_sc, hε_sc, hball_sc, hball_inv⟩ :=
    exists_ball_scaleInvariant_eq_lift hr hE hU hψ hscale hy₀U
  have hU_y_nhds : U_y0 ∩ Metric.ball y₀ ε_sc ∩
      ((fun y ↦ (qMap y).1) ⁻¹' W_free) ∈ 𝓝 y₀ := by
    refine Filter.inter_mem (Filter.inter_mem (hU_y0_open.mem_nhds hy₀_Uy0)
      (Metric.ball_mem_nhds y₀ hε_sc)) ?_
    refine (continuous_fst.comp hqMap_cont).continuousAt.preimage_mem_nhds ?_
    change W_free ∈ 𝓝 (qMap y₀).1
    rw [hqMap_y₀]
    exact hW_free_open.mem_nhds (Metric.mem_ball_self hδ)
  obtain ⟨U_y, hU_y_sub, hU_y_open, hy₀_Uy⟩ := mem_nhds_iff.1 hU_y_nhds
  have hUy_elim : ∀ y ∈ U_y, (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) ∈ W_free ∧
      (ψ y = 0 ↔
        g_log (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) =
          (fun j ↦ (Matrix.toEuclideanLin Eᵀ y) (pivIdx j))) := by
    intro y hy
    have hy0 : y ∈ U_y0 := (hU_y_sub hy).1.1
    have hy_sc : y ∈ Metric.ball y₀ ε_sc := (hU_y_sub hy).1.2
    have hy_W : (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) ∈ W_free := (hU_y_sub hy).2
    refine ⟨hy_W, ?_⟩
    constructor
    · intro hψy
      have hsub : ψ_sub y = 0 := by
        ext i
        rw [hψ_sub_apply, hψy]
        rfl
      exact (hUy0_elim y hy0).2.1 hsub
    · intro hg_eq
      have hsc_eq : ψ y = ψ (y₀ + Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)
          (Matrix.toEuclideanLin Eᵀ y - Matrix.toEuclideanLin Eᵀ y₀)) :=
        (hball_inv y hy_sc).2
      have hq_pair : (qMap y).1 = fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i) := rfl
      have hq_eq_pair : qMap y = ((qMap y).1, g_log (qMap y).1) :=
        Prod.ext rfl hg_eq.symm
      have hz_σ : y₀ + Matrix.toEuclideanLin (E * (Eᵀ * E)⁻¹)
          (Matrix.toEuclideanLin Eᵀ y - Matrix.toEuclideanLin Eᵀ y₀) =
          σ (fun i ↦ (Matrix.toEuclideanLin Eᵀ y) (freeIdx i)) := by
        dsimp only [σ, aff, L, p₀]
        rw [← hq_pair, ← hq_eq_pair, splitEquiv.apply_symm_apply]
        rfl
      rw [hsc_eq, hz_σ]
      exact hψ_σ_zero _ hy_W
  obtain ⟨V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, hV_pos, hW_pos_open, hW₀, hg_pos,
      hg_pi_smooth, hV_elim⟩ :=
    exists_pos_pi_elimination_of_log_elimination E hU_y_open
      (fun y hy ↦ hball_sc (hU_y_sub hy).1.2) hx₀ hy₀_Uy
      freeIdx pivIdx hW_free_open (hg_smooth0.mono hW_free_sub0) hUy_elim
  exact ⟨freeIdx, pivIdx, hfree_inj, hpiv_inj, hdisj, hunion,
    V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, hV_pos, hW_pos_open, hW₀,
    hg_pos, hg_pi_smooth, hV_elim⟩

/-- **General reduced physical law on the constraint manifold (`§§3.1, 3.3`)**: under locally
constant Jacobian rank `rank J(z) = k` (`k ≤ l`) on an ambient open neighborhood `V ⊆ U` of
`logVec x₀`, any `C^r` (`1 ≤ r`) scaling-invariant physical observable `G : (Fin n → ℝ) → E_cod`
restricts locally on `{x ∈ V_x | ψ(ln x) = 0}` to a `C^r` function `F_eff` depending solely on
the `d_eff = d - k` free `π`-variables. -/
theorem exists_local_reduced_law_of_locallyConstantRank {m n d l k : ℕ} {E_cod : Type*}
    [NormedAddCommGroup E_cod] [NormedSpace ℝ E_cod] {r : ℕ∞ω} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} {E : Matrix (Fin n) (Fin d) ℝ}
    (hE : IsKernelBasisMatrix A E)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin l)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hψ : ContDiffOn ℝ r ψ U)
    (hscale : ∀ z ∈ U, IsScaleInvariantJacobian A (jacobianMatrix ψ z))
    {x₀ : Fin n → ℝ} (hx₀ : IsPosVec x₀) (hy₀U : logVec x₀ ∈ U)
    (hψ₀ : ψ (logVec x₀) = 0)
    (hV_open : IsOpen V) (hy₀V : logVec x₀ ∈ V) (hVU : V ⊆ U)
    (hJrank : ∀ z ∈ V, (jacobianMatrix ψ z).rank = k)
    {G : (Fin n → ℝ) → E_cod} (hG : ContDiffOn ℝ r G {x | IsPosVec x})
    (hGinv : ∀ (lam : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ), IsPosVec x →
      G (scaleQuantities A lam x) = G x) :
    let J₀ := jacobianMatrix ψ (logVec x₀)
    ∃ (freeIdx : Fin (effectiveDimlessCount J₀ E) → Fin d)
      (V_x : Set (Fin n → ℝ)) (W_pos : Set (Fin (effectiveDimlessCount J₀ E) → ℝ))
      (F_eff : (Fin (effectiveDimlessCount J₀ E) → ℝ) → E_cod),
      Function.Injective freeIdx ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ (∀ x ∈ V_x, IsPosVec x ∧ logVec x ∈ U) ∧
      IsOpen W_pos ∧ (fun i ↦ piVec E x₀ (freeIdx i)) ∈ W_pos ∧
      ContDiffOn ℝ r F_eff W_pos ∧
      (∀ x ∈ V_x, ψ (logVec x) = 0 →
        G x = F_eff (fun i ↦ piVec E x (freeIdx i))) := by
  classical
  obtain ⟨freeIdx, pivIdx, hfree_inj, hpiv_inj, hdisj, hunion,
    V_x, W_pos, g_pi, hV_x_open, hx₀_Vx, hV_pos, hW_pos_open, hW₀,
    hg_pos, hg_smooth, hV_elim⟩ :=
    exists_local_free_pi_elimination_of_locallyConstantRank hr hE hU hψ hscale hx₀ hy₀U hψ₀
      hV_open hy₀V hVU hJrank
  exact exists_reduced_law_of_pi_elimination hE freeIdx pivIdx hfree_inj hpiv_inj hdisj hunion
    V_x W_pos g_pi hV_x_open hx₀_Vx hV_pos hW_pos_open hW₀ hg_pos hg_smooth hV_elim hG hGinv

end LocalNonlinearElimination

end Papers.arxiv_2603_21527

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.RegularizationCompleteGraph
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Choice of the Regularization Parameter: Exact Conditional-Covariance Recovery

This module formalizes the exact identification of the entropic regularization parameter `ε`
from one conditional pair covariance (`prop:exact-epsilon` in Section 4.4 `subsec:choice-epsilon`
and Appendix `appendix.tex:602-617`), together with the empirical precision-average estimator
`empiricalEpsilon`, of *Graphical Modeling from Marginal Information via Optimal Transport*
(`arXiv:2610.40070v1`).

It re-exports `RegularizationCompleteGraph` (and transitively `RegularizationAR1`), which
contain joint homogeneity (`weightedSolution_smul_both`, `graphSolution_smul_both`), the AR(1)
path closed form, the complete-graph equicorrelated closed form, and `defaultRegularization`.

## Main declarations

* `pairCondCov`, `hasLaw_gaussian_pair_condDistrib`, `pairCondCov_inv_toBlocks₁₂`
* `exactEpsilon_matrix_eq`, `exactEpsilon_trace_pos`, `exactEpsilon_eq`, `exactEpsilon_dim_one`
* `empiricalEpsilon`, `empiricalEpsilon_graphSolution`

## Source correspondence

* Section 4.4 (`multimargins_main.tex:538-568`, `subsec:choice-epsilon`): `prop:exact-epsilon`,
  `empiricalEpsilon`.
* Appendix (`appendix.tex:602-617`): proof of `prop:exact-epsilon`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

public section

/-! ### Exact Regularization from Conditional Covariance (`prop:exact-epsilon`) -/

/-- Conditional covariance matrix `\Sigma^|` of `(X_i, X_j)` given the remaining variables
`X_{-ij}` (`prop:exact-epsilon`). -/
noncomputable def pairCondCov {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  (C.submatrix (pairRestEquiv hij) (pairRestEquiv hij)).gaussianCondCov

lemma pairCondCov_def {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    pairCondCov hij C =
      (C.submatrix (pairRestEquiv hij) (pairRestEquiv hij)).gaussianCondCov := by
  rfl

theorem pairCondCov_posDef {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) :
    (pairCondCov hij C).PosDef := by
  rw [pairCondCov_def]
  exact Matrix.PosDef.gaussianCondCov (hC.submatrix (pairRestEquiv hij).injective)

/-- For `X ~ N(m, C)` with `C.PosDef`, the regular conditional distribution of `(X_i, X_j)` given
`X_{-ij} = z` (via `EuclideanSpace.sumEquivProd.symm`)
is almost surely `N(m_e.gaussianCondMean M z, pairCondCov hij C)` (`prop:exact-epsilon`). -/
theorem hasLaw_gaussian_pair_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    {m : EuclideanSpace ℝ (Fin p × Fin d)}
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef)
    {X : Ω → EuclideanSpace ℝ (Fin p × Fin d)} (hXm : Measurable X)
    (hX : HasLaw X (multivariateGaussian m C) P) :
    let m_e : EuclideanSpace ℝ ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d)) :=
      WithLp.toLp 2 fun q ↦ m.ofLp (pairRestEquiv hij q)
    let M : Matrix ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d))
        ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d)) ℝ :=
      C.submatrix (pairRestEquiv hij) (pairRestEquiv hij)
    ∀ᵐ z ∂(P.map (coordRest i j ∘ X)),
      (condDistrib (fun ω ↦ (coordProj i (X ω), coordProj j (X ω)))
          (coordRest i j ∘ X) P z).map EuclideanSpace.sumEquivProd.symm =
        multivariateGaussian (m_e.gaussianCondMean M z) (pairCondCov hij C) := by
  intro m_e M
  let e := pairRestEquiv (d := d) hij
  let peFun : EuclideanSpace ℝ (Fin p × Fin d) →
      EuclideanSpace ℝ ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d)) :=
    fun x ↦ WithLp.toLp 2 fun q ↦ x.ofLp (e q)
  have hpe_meas : Measurable peFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)).measurable
  let Y : Ω → EuclideanSpace ℝ ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d)) := fun ω ↦ peFun (X ω)
  have hY_meas : Measurable Y := hpe_meas.comp hXm
  have hY : HasLaw Y (multivariateGaussian m_e M) P := by
    refine ⟨hY_meas.aemeasurable, ?_⟩
    change P.map (peFun ∘ X) = multivariateGaussian m_e M
    rw [← Measure.map_map hpe_meas hXm, hX.map_eq]
    simpa [peFun, m_e, M, e] using
      TauCeti.Probability.map_comp_multivariateGaussian m hC.posSemidef e
  have hM : M.PosDef := hC.submatrix e.injective
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian Y m_e hY hM.posSemidef
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (Y ω)).1) =
      EuclideanSpace.sumEquivProd.symm ∘
        fun ω ↦ (coordProj i (X ω), coordProj j (X ω)) := by
    funext ω
    apply EuclideanSpace.sumEquivProd.injective
    rw [Function.comp_apply, EuclideanSpace.sumEquivProd.apply_symm_apply]
    ext a
    · simp [Y, peFun, e, coordProj_apply, pairRestEquiv_inl_inl]
    · simp [Y, peFun, e, coordProj_apply, pairRestEquiv_inl_inr]
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (Y ω)).2) = coordRest i j ∘ X := by
    funext ω
    ext ⟨k, a⟩
    simp [Y, peFun, e, coordRest_apply, pairRestEquiv_inr]
  rw [hfst, hsnd] at hcd
  have hXpair : Measurable (fun ω ↦ (coordProj i (X ω), coordProj j (X ω))) :=
    ((measurable_coordProj i).comp hXm).prodMk ((measurable_coordProj j).comp hXm)
  have hZ : Measurable (coordRest i j ∘ X) := (measurable_coordRest i j).comp hXm
  have hsymm_meas : Measurable
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin d) (κ := Fin d)).symm :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable
  have hcomp := condDistrib_comp (μ := P) hZ.aemeasurable hXpair.aemeasurable
    (f := EuclideanSpace.sumEquivProd.symm) hsymm_meas
  have hmap_ae : ∀ᵐ z ∂(P.map (coordRest i j ∘ X)),
      (condDistrib (fun ω ↦ (coordProj i (X ω), coordProj j (X ω)))
          (coordRest i j ∘ X) P z).map EuclideanSpace.sumEquivProd.symm =
        (m_e.gaussianCondKernel M) z := by
    filter_upwards [hcomp, hcd] with z hz1 hz2
    simpa only [Kernel.map_apply _ hsymm_meas] using hz1.symm.trans hz2
  filter_upwards [hmap_ae] with z hz
  rw [hz, EuclideanSpace.gaussianCondKernel_apply]
  rfl

/-- Block precision identity for `pairCondCov hij C`: its off-diagonal inverse block equals both the
Schur-complement formula `-((\Sigma^|_{ii} - \Sigma^|_{ij} (\Sigma^|_{jj})^{-1}
(\Sigma^|_{ij})^\top)^{-1} \Sigma^|_{ij} (\Sigma^|_{jj})^{-1})` and `(C^{-1})_{ij}`
(`appendix.tex:603-610`). -/
theorem pairCondCov_inv_toBlocks₁₂ {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) :
    (pairCondCov hij C)⁻¹.toBlocks₁₂ =
      -(((pairCondCov hij C).toBlocks₁₁ -
          (pairCondCov hij C).toBlocks₁₂ * ((pairCondCov hij C).toBlocks₂₂)⁻¹ *
            ((pairCondCov hij C).toBlocks₁₂)ᵀ)⁻¹ *
        (pairCondCov hij C).toBlocks₁₂ * ((pairCondCov hij C).toBlocks₂₂)⁻¹) ∧
    (pairCondCov hij C)⁻¹.toBlocks₁₂ = blockOffDiag C⁻¹ i j := by
  let e := pairRestEquiv (d := d) hij
  let M := C.submatrix e e
  have hM : M.PosDef := hC.submatrix e.injective
  have hM₂₂ : (M.submatrix Sum.inr Sum.inr).PosDef := hM.submatrix Sum.inr_injective
  have hMinv : M⁻¹ = C⁻¹.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
    calc
      M * C⁻¹.submatrix e e = (C * C⁻¹).submatrix e e :=
        Matrix.submatrix_mul_equiv C C⁻¹ e e e
      _ = (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix e e := by
        rw [Matrix.mul_nonsing_inv C hdet]
      _ = 1 := by ext x y; simp [Matrix.one_apply]
  let Scond := pairCondCov hij C
  have hSc : Scond.PosDef := pairCondCov_posDef hij hC
  have hSc_eq : Scond = M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ := by
    simpa [Scond, pairCondCov_def, M, Matrix.toBlocks₁₁_eq_submatrix,
      Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₁_eq_submatrix,
      Matrix.toBlocks₂₂_eq_submatrix] using Matrix.gaussianCondCov_of_posDef hM₂₂
  have hMblocks : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M :=
    Matrix.fromBlocks_toBlocks M
  have hinv_blocks : (M⁻¹).toBlocks₁₁ = Scond⁻¹ := by
    let _ : Invertible M := hM.isUnit.invertible
    let _ : Invertible (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) :=
      Invertible.copy ‹Invertible M› _ hMblocks
    let _ : Invertible M.toBlocks₂₂ := hM₂₂.isUnit.invertible
    let _ : Invertible (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟M.toBlocks₂₂ * M.toBlocks₂₁) :=
      Invertible.copy hSc.isUnit.invertible _ (by rw [hSc_eq, Matrix.invOf_eq_nonsing_inv])
    have hinv := Matrix.invOf_fromBlocks₂₂_eq M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    have h11 := congrArg Matrix.toBlocks₁₁ hinv
    rw [Matrix.toBlocks_fromBlocks₁₁] at h11
    simpa only [Matrix.invOf_eq_nonsing_inv, hMblocks, hSc_eq] using h11
  have hblk : Scond⁻¹.toBlocks₁₂ = blockOffDiag C⁻¹ i j := by
    ext a b
    have hentry := congrFun (congrFun hinv_blocks (Sum.inl a)) (Sum.inr b)
    have hMinv_entry := congrFun (congrFun hMinv (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inr b))
    rw [blockOffDiag_apply]
    change Scond⁻¹ (Sum.inl a) (Sum.inr b) = C⁻¹ (i, a) (j, b)
    rw [← hentry]
    change M⁻¹ (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b)) = C⁻¹ (i, a) (j, b)
    rw [hMinv_entry]
    simp [e]
  have hScsymm : Scond.IsSymm := hSc.isHermitian.isSymm
  have h21 : Scond.toBlocks₂₁ = (Scond.toBlocks₁₂)ᵀ := by
    ext a b
    exact (congrFun (congrFun hScsymm.eq (Sum.inr a)) (Sum.inl b)).symm
  have hSc₂₂ : Scond.toBlocks₂₂.PosDef :=
    (show Scond.toBlocks₂₂ = Scond.submatrix Sum.inr Sum.inr from rfl) ▸
      hSc.submatrix Sum.inr_injective
  have hScblocks :
      Matrix.fromBlocks Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁ Scond.toBlocks₂₂ =
        Scond :=
    Matrix.fromBlocks_toBlocks Scond
  let _ : Invertible Scond := hSc.isUnit.invertible
  let _ : Invertible
      (Matrix.fromBlocks Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁ Scond.toBlocks₂₂) :=
    Invertible.copy ‹Invertible Scond› _ hScblocks
  let _ : Invertible Scond.toBlocks₂₂ := hSc₂₂.isUnit.invertible
  let _ : Invertible
      (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * ⅟Scond.toBlocks₂₂ * Scond.toBlocks₂₁) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁
      Scond.toBlocks₂₂
  have hinvSc := Matrix.invOf_fromBlocks₂₂_eq Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁
    Scond.toBlocks₂₂
  have h12 := congrArg Matrix.toBlocks₁₂ hinvSc
  rw [Matrix.toBlocks_fromBlocks₁₂] at h12
  simp only [Matrix.invOf_eq_nonsing_inv, hScblocks] at h12
  rw [h21] at h12
  exact ⟨h12, hblk⟩

private lemma pairCondCov_schur_posDef {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) :
    ((pairCondCov hij C).toBlocks₁₁ -
      (pairCondCov hij C).toBlocks₁₂ * ((pairCondCov hij C).toBlocks₂₂)⁻¹ *
        ((pairCondCov hij C).toBlocks₁₂)ᵀ).PosDef := by
  let Scond := pairCondCov hij C
  have hSc : Scond.PosDef := pairCondCov_posDef hij hC
  have hScsymm : Scond.IsSymm := hSc.isHermitian.isSymm
  have h21 : Scond.toBlocks₂₁ = (Scond.toBlocks₁₂)ᵀ := by
    ext a b
    exact (congrFun (congrFun hScsymm.eq (Sum.inr a)) (Sum.inl b)).symm
  have hSc₂₂ : Scond.toBlocks₂₂.PosDef :=
    (show Scond.toBlocks₂₂ = Scond.submatrix Sum.inr Sum.inr from rfl) ▸
      hSc.submatrix Sum.inr_injective
  have hScblocks :
      Matrix.fromBlocks Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁ Scond.toBlocks₂₂ =
        Scond :=
    Matrix.fromBlocks_toBlocks Scond
  let _ : Invertible Scond := hSc.isUnit.invertible
  let _ : Invertible
      (Matrix.fromBlocks Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁ Scond.toBlocks₂₂) :=
    Invertible.copy ‹Invertible Scond› _ hScblocks
  let _ : Invertible Scond.toBlocks₂₂ := hSc₂₂.isUnit.invertible
  let _ : Invertible
      (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * ⅟Scond.toBlocks₂₂ * Scond.toBlocks₂₁) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁
      Scond.toBlocks₂₂
  have hinvSc := Matrix.invOf_fromBlocks₂₂_eq Scond.toBlocks₁₁ Scond.toBlocks₁₂ Scond.toBlocks₂₁
    Scond.toBlocks₂₂
  have h11 := congrArg Matrix.toBlocks₁₁ hinvSc
  rw [Matrix.toBlocks_fromBlocks₁₁] at h11
  simp only [Matrix.invOf_eq_nonsing_inv, hScblocks] at h11
  rw [h21] at h11
  have hinv_pd : ((Scond⁻¹).toBlocks₁₁).PosDef :=
    (show (Scond⁻¹).toBlocks₁₁ = Scond⁻¹.submatrix Sum.inl Sum.inl from rfl) ▸
      hSc.inv.submatrix Sum.inl_injective
  rw [h11] at hinv_pd
  exact Matrix.posDef_inv_iff.mp hinv_pd

/-- Matrix equation relating `ε • Σ^|_{ij} (Σ^|_{jj})⁻¹` and the Schur complement
`Σ^|_{ii} - Σ^|_{ij} (Σ^|_{jj})⁻¹ (Σ^|_{ij})^\top` for an edge `{i, j} ∈ E`
(`appendix.tex:611-615`). -/
theorem exactEpsilon_matrix_eq {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ k, (S k).PosDef)
    {i j : Fin p} (hadj : G.Adj i j) :
    let Scond := pairCondCov (G.ne_of_adj hadj) (graphSolution G S ε)
    ε • (Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹) =
      Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ * (Scond.toBlocks₁₂)ᵀ := by
  intro Scond
  have hij : i ≠ j := G.ne_of_adj hadj
  have hC_pd : (graphSolution G S ε).PosDef := graphSolution_posDef G hε hS
  obtain ⟨hinv1, hinv2⟩ := pairCondCov_inv_toBlocks₁₂ hij hC_pd
  have hkkt : blockOffDiag (graphSolution G S ε)⁻¹ i j =
      (-ε⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [blockOffDiag_inv_graphSolution G hε hS hij, ite_eq_left hadj]
  have hK_pd := pairCondCov_schur_posDef hij hC_pd
  set K := Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ * (Scond.toBlocks₁₂)ᵀ
  have heq_neg : -(K⁻¹ * Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹) =
      (-ε⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← hinv1, hinv2, hkkt]
  have heq : K⁻¹ * (Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹) =
      ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have := congrArg Neg.neg heq_neg
    simpa [Matrix.mul_assoc, neg_smul] using this
  have hmul := congrArg (fun M ↦ K * M) heq
  simp only [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK_pd.det_pos.ne'),
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hmul
  have hsmul := congrArg (fun M ↦ ε • M) hmul
  simpa [smul_smul, mul_inv_cancel₀ hε.ne'] using hsmul

/-- Strict positivity of `\mathrm{tr}(\Sigma^|_{ij} (\Sigma^|_{jj})^{-1})` for `0 < d` and
an edge `{i, j} ∈ E` (`prop:exact-epsilon`). -/
theorem exactEpsilon_trace_pos {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (hd : 0 < d) {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ k, (S k).PosDef) {i j : Fin p} (hadj : G.Adj i j) :
    let Scond := pairCondCov (G.ne_of_adj hadj) (graphSolution G S ε)
    0 < (Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹).trace := by
  intro Scond
  have hij : i ≠ j := G.ne_of_adj hadj
  have hK_pd := pairCondCov_schur_posDef hij (graphSolution_posDef G hε hS)
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hK_tr : 0 <
      (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ * (Scond.toBlocks₁₂)ᵀ).trace :=
    hK_pd.trace_pos
  have hmeq := exactEpsilon_matrix_eq G hε hS hadj
  have htr := congrArg Matrix.trace hmeq
  simp only [Matrix.trace_smul, smul_eq_mul] at htr
  nlinarith

/-- Exact recovery of `ε` from one conditional covariance block (`prop:exact-epsilon`, general
dimension `0 < d`). -/
theorem exactEpsilon_eq {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (hd : 0 < d) {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ k, (S k).PosDef) {i j : Fin p} (hadj : G.Adj i j) :
    let Scond := pairCondCov (G.ne_of_adj hadj) (graphSolution G S ε)
    ε = (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ * (Scond.toBlocks₁₂)ᵀ).trace /
      (Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹).trace := by
  intro Scond
  have htr_pos := exactEpsilon_trace_pos G hd hε hS hadj
  have htr_eq := congrArg Matrix.trace (exactEpsilon_matrix_eq G hε hS hadj)
  simp only [Matrix.trace_smul, smul_eq_mul] at htr_eq
  exact eq_div_of_mul_eq htr_pos.ne' htr_eq

/-- Scalar (`d = 1`) specialization of `prop:exact-epsilon`: `ε = s_i s_j (1 - r^2) / r`, where
`s_i, s_j > 0` and `r ∈ (0, 1)` are the conditional standard deviations and conditional correlation
of `(X_i, X_j)` given `X_{-ij}`. -/
theorem exactEpsilon_dim_one {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin 1) (Fin 1) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ k, (S k).PosDef)
    {i j : Fin p} (hadj : G.Adj i j) :
    let Scond := pairCondCov (G.ne_of_adj hadj) (graphSolution G S ε)
    let s_i := Real.sqrt (Scond.toBlocks₁₁ 0 0)
    let s_j := Real.sqrt (Scond.toBlocks₂₂ 0 0)
    let r := Scond.toBlocks₁₂ 0 0 / (s_i * s_j)
    0 < s_i ∧ 0 < s_j ∧ 0 < r ∧ r < 1 ∧ ε = s_i * s_j * (1 - r ^ 2) / r := by
  intro Scond s_i s_j r
  have hij : i ≠ j := G.ne_of_adj hadj
  have hC_pd : (graphSolution G S ε).PosDef := graphSolution_posDef G hε hS
  have hSc_pd : Scond.PosDef := pairCondCov_posDef hij hC_pd
  have h11_pd : Scond.toBlocks₁₁.PosDef :=
    (show Scond.toBlocks₁₁ = Scond.submatrix Sum.inl Sum.inl from rfl) ▸
      hSc_pd.submatrix Sum.inl_injective
  have h22_pd : Scond.toBlocks₂₂.PosDef :=
    (show Scond.toBlocks₂₂ = Scond.submatrix Sum.inr Sum.inr from rfl) ▸
      hSc_pd.submatrix Sum.inr_injective
  have h11_pos : 0 < Scond.toBlocks₁₁ 0 0 := h11_pd.diag_pos
  have h22_pos : 0 < Scond.toBlocks₂₂ 0 0 := h22_pd.diag_pos
  have hsi_pos : 0 < s_i := Real.sqrt_pos.mpr h11_pos
  have hsj_pos : 0 < s_j := Real.sqrt_pos.mpr h22_pos
  have hsi_sq : s_i ^ 2 = Scond.toBlocks₁₁ 0 0 := Real.sq_sqrt h11_pos.le
  have hsj_sq : s_j ^ 2 = Scond.toBlocks₂₂ 0 0 := Real.sq_sqrt h22_pos.le
  have h22_inv : (Scond.toBlocks₂₂)⁻¹ 0 0 = (Scond.toBlocks₂₂ 0 0)⁻¹ := by
    have hmul : Scond.toBlocks₂₂ *
        Matrix.of (fun _ _ : Fin 1 ↦ (Scond.toBlocks₂₂ 0 0)⁻¹) = 1 := by
      ext a b
      fin_cases a; fin_cases b
      simp [Matrix.mul_apply, h22_pos.ne']
    rw [Matrix.inv_eq_right_inv hmul]
    rfl
  have htr_den : (Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹).trace =
      Scond.toBlocks₁₂ 0 0 * (Scond.toBlocks₂₂ 0 0)⁻¹ := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hden_pos : 0 < Scond.toBlocks₁₂ 0 0 * (Scond.toBlocks₂₂ 0 0)⁻¹ := by
    rw [← htr_den]
    exact exactEpsilon_trace_pos G zero_lt_one hε hS hadj
  have h12_pos : 0 < Scond.toBlocks₁₂ 0 0 := by
    have : 0 < (Scond.toBlocks₂₂ 0 0)⁻¹ := inv_pos.mpr h22_pos
    nlinarith
  have hr_pos : 0 < r := div_pos h12_pos (mul_pos hsi_pos hsj_pos)
  have hK_pd := pairCondCov_schur_posDef hij hC_pd
  have hK_pos : 0 <
      (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ * (Scond.toBlocks₁₂)ᵀ) 0 0 :=
    hK_pd.diag_pos
  have hK_tr :
      (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ * (Scond.toBlocks₁₂)ᵀ).trace =
        s_i ^ 2 * (1 - r ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, h22_inv, Fin.isValue]
    have h12_eq : Scond.toBlocks₁₂ 0 0 = r * s_i * s_j := by
      simp only [r]
      field_simp [hsi_pos.ne', hsj_pos.ne']
    rw [← hsi_sq, ← hsj_sq, h12_eq]
    field_simp [hsj_pos.ne']
  have hr_sq_lt : r ^ 2 < 1 := by
    have hK_val : (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ *
        (Scond.toBlocks₁₂)ᵀ).trace =
        (Scond.toBlocks₁₁ - Scond.toBlocks₁₂ * (Scond.toBlocks₂₂)⁻¹ *
          (Scond.toBlocks₁₂)ᵀ) 0 0 := by
      simp [Matrix.trace]
    rw [← hK_val, hK_tr] at hK_pos
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [sq_pos_of_pos hsi_pos]
    linarith
  have hr_lt : r < 1 := by nlinarith
  have hε_eq := exactEpsilon_eq G zero_lt_one hε hS hadj
  dsimp only at hε_eq
  rw [hK_tr, htr_den] at hε_eq
  refine ⟨hsi_pos, hsj_pos, hr_pos, hr_lt, ?_⟩
  rw [hε_eq]
  have h12_eq : Scond.toBlocks₁₂ 0 0 = r * s_i * s_j := by
    simp only [r]
    field_simp [hsi_pos.ne', hsj_pos.ne']
  rw [h12_eq, ← hsj_sq]
  field_simp [hsi_pos.ne', hsj_pos.ne', hr_pos.ne']

/-! ### Empirical Precision-Average Choice -/

/-- Empirical precision-average estimator
`\widehat{\varepsilon} = -|E| d / \sum_{\{i,j\} \in E} \mathrm{tr}((\widehat{C}^{-1})_{ij})`
(`subsec:choice-epsilon`). -/
noncomputable def empiricalEpsilon {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) : ℝ :=
  -(((2 * G.edgeFinset.card : ℝ) * (d : ℝ)) /
    ∑ i : Fin p, ∑ j : Fin p, if G.Adj i j then (blockOffDiag C⁻¹ i j).trace else 0)

lemma empiricalEpsilon_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    empiricalEpsilon G d C =
      -(((2 * G.edgeFinset.card : ℝ) * (d : ℝ)) /
        ∑ i : Fin p, ∑ j : Fin p, if G.Adj i j then (blockOffDiag C⁻¹ i j).trace else 0) := by
  rfl

/-- Applying `empiricalEpsilon` to `graphSolution G S ε` recovers `ε` exactly whenever `G` has
at least one edge and `0 < d` (`subsec:choice-epsilon`). -/
theorem empiricalEpsilon_graphSolution {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (hd : 0 < d) {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    empiricalEpsilon G d (graphSolution G S ε) = ε := by
  rw [empiricalEpsilon_def]
  have hterm : ∀ i j : Fin p,
      (if G.Adj i j then (blockOffDiag (graphSolution G S ε)⁻¹ i j).trace else 0) =
        (if G.Adj i j then (1 : ℝ) else 0) * ((-ε⁻¹) * (d : ℝ)) := by
    intro i j
    by_cases hadj : G.Adj i j
    · have hij : i ≠ j := G.ne_of_adj hadj
      rw [ite_eq_left hadj, ite_eq_left hadj, blockOffDiag_inv_graphSolution G hε hS hij,
        ite_eq_left hadj, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        one_mul]
    · simp [hadj]
  simp_rw [hterm, ← Finset.sum_mul]
  have hdeg_sum : (∑ i : Fin p, ∑ j : Fin p, if G.Adj i j then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    have hrow : ∀ i : Fin p,
        (∑ j : Fin p, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
      intro i
      rw [SimpleGraph.degree_eq_sum_if_adj]
    simp_rw [hrow]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg_sum]
  have hcard_ne : (G.edgeFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hcard_ne, hd_ne, hε.ne']

end

end Papers.arxiv_2610_40070

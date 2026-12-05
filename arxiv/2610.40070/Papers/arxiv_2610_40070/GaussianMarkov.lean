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

public import Papers.arxiv_2610_40070.Defs
public import Mathlib.Data.Nat.Dist
public import Mathlib.Probability.Independence.Conditional

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import PaperLib.Analysis.Matrix.SchurLoewner
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Gaussian Conditional Independence and Banded Graph Family

This module formalizes the leave-two-out coordinate projection, the Gaussian conditional
independence equivalence with vanishing precision blocks (`appendix.tex:34-44`), and the family of
`b`-banded graphs (`ex:banded_graph`, `multimargins_main.tex:166-175`).

## Main declarations

* `restIndex`, `coordRest`, `measurable_coordRest`, `pairRestEquiv`:
  leave-two-out index subtype, continuous projection `X_{-ij}`, and block decomposition equivalence.
* `gaussian_condIndepFun_iff_precision_zero`, `hasLaw_gaussian_condIndepFun_iff_precision_zero`:
  for a nondegenerate multivariate Gaussian `N(m, C)`, `X_i` and `X_j` are conditionally
  independent given `X_{-ij}` if and only if the precision block `(C⁻¹)_{ij}` vanishes.
* `bandedGraph`, `bandedGraph_adj`, `bandedGraph_one_eq_path`, `bandedGraph_sub_one_eq_top`,
  `bandedGraph_degree_le`, `bandedGraph_max_degree_eq`:
  the `b`-banded graph on `Fin p`, interpolation between path and complete graphs, and exact
  maximum degree `2 * b` when `2 * b < p`.

## Source correspondence

* Appendix A.2 (`appendix.tex:34-44`): Gaussian conditional independence graph characterization.
* Section 2.3 (`multimargins_main.tex:166-175`): `ex:banded_graph`.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

public section

/-! ### Leave-Two-Out Coordinate Projections -/

/-- Index subtype of all vertices other than `i` and `j`. -/
abbrev restIndex {p : ℕ} (i j : Fin p) : Type :=
  {k : Fin p // k ≠ i ∧ k ≠ j}

/-- Leave-two-out coordinate projection extracting all blocks `k ∉ {i, j}` from
`EuclideanSpace ℝ (Fin p × Fin d)`. -/
noncomputable def coordRest {p d : ℕ} (i j : Fin p) :
    EuclideanSpace ℝ (Fin p × Fin d) →L[ℝ] EuclideanSpace ℝ (restIndex i j × Fin d) where
  toFun x := WithLp.toLp 2 fun q ↦ x.ofLp (q.1.1, q.2)
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)

lemma coordRest_def {p d : ℕ} (i j : Fin p) (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    coordRest i j x = WithLp.toLp 2 fun q ↦ x.ofLp (q.1.1, q.2) := by
  rfl

@[simp]
lemma coordRest_apply {p d : ℕ} (i j : Fin p) (x : EuclideanSpace ℝ (Fin p × Fin d))
    (k : restIndex i j) (a : Fin d) :
    (coordRest i j x).ofLp (k, a) = x.ofLp (k.1, a) := by
  rfl

lemma measurable_coordRest {p d : ℕ} (i j : Fin p) :
    Measurable (coordRest (p := p) (d := d) i j) :=
  (coordRest i j).continuous.measurable

/-- Coordinate equivalence decomposing `Fin p × Fin d` into the `(i, j)` pair of `d`-blocks and
the remaining leave-two-out blocks `restIndex i j × Fin d`. -/
def pairRestEquiv {p d : ℕ} {i j : Fin p} (hij : i ≠ j) :
    ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d)) ≃ (Fin p × Fin d) where
  toFun
    | .inl (.inl a) => (i, a)
    | .inl (.inr a) => (j, a)
    | .inr (k, a) => (k.1, a)
  invFun q :=
    if h1 : q.1 = i then .inl (.inl q.2)
    else if h2 : q.1 = j then .inl (.inr q.2)
    else .inr (⟨q.1, h1, h2⟩, q.2)
  left_inv x := by
    rcases x with (a | a) | ⟨⟨k, hki, hkj⟩, a⟩
    · simp
    · simp [hij.symm]
    · simp [hki, hkj]
  right_inv q := by
    rcases q with ⟨k, a⟩
    dsimp only
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl

@[simp]
lemma pairRestEquiv_inl_inl {p d : ℕ} {i j : Fin p} (hij : i ≠ j) (a : Fin d) :
    pairRestEquiv hij (.inl (.inl a)) = (i, a) := by
  rfl

@[simp]
lemma pairRestEquiv_inl_inr {p d : ℕ} {i j : Fin p} (hij : i ≠ j) (a : Fin d) :
    pairRestEquiv hij (.inl (.inr a)) = (j, a) := by
  rfl

@[simp]
lemma pairRestEquiv_inr {p d : ℕ} {i j : Fin p} (hij : i ≠ j) (k : restIndex i j) (a : Fin d) :
    pairRestEquiv hij (.inr (k, a)) = (k.1, a) := by
  rfl

/-! ### Gaussian Conditional Independence Equivalence -/

private lemma blockOffDiag_inv_eq_zero_iff_gaussianCondCov_toBlocks₁₂_eq_zero {p d : ℕ}
    {i j : Fin p} (hij : i ≠ j) {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : C.PosDef) :
    blockOffDiag C⁻¹ i j = 0 ↔
      (C.submatrix (pairRestEquiv hij) (pairRestEquiv hij)).gaussianCondCov.toBlocks₁₂ = 0 := by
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
  let S := M.gaussianCondCov
  have hS : S.PosDef := Matrix.PosDef.gaussianCondCov hM
  have hSeq : S = M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ := by
    simpa [S, Matrix.toBlocks₁₁_eq_submatrix, Matrix.toBlocks₁₂_eq_submatrix,
      Matrix.toBlocks₂₁_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] using
      Matrix.gaussianCondCov_of_posDef hM₂₂
  have hMblocks : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M :=
    Matrix.fromBlocks_toBlocks M
  have hinv_blocks : (M⁻¹).toBlocks₁₁ = S⁻¹ := by
    let _ : Invertible M := hM.isUnit.invertible
    let _ : Invertible (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) :=
      Invertible.copy ‹Invertible M› _ hMblocks
    let _ : Invertible M.toBlocks₂₂ := hM₂₂.isUnit.invertible
    let _ : Invertible (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟M.toBlocks₂₂ * M.toBlocks₂₁) :=
      Invertible.copy hS.isUnit.invertible _ (by
        rw [hSeq, Matrix.invOf_eq_nonsing_inv])
    have hinv := Matrix.invOf_fromBlocks₂₂_eq M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    have h11 := congrArg Matrix.toBlocks₁₁ hinv
    rw [Matrix.toBlocks_fromBlocks₁₁] at h11
    simpa only [Matrix.invOf_eq_nonsing_inv, hMblocks, hSeq] using h11
  have hblk : blockOffDiag C⁻¹ i j = S⁻¹.toBlocks₁₂ := by
    ext a b
    have hentry := congrFun (congrFun hinv_blocks (Sum.inl a)) (Sum.inr b)
    have hMinv_entry := congrFun (congrFun hMinv (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inr b))
    rw [blockOffDiag_apply]
    change C⁻¹ (i, a) (j, b) = S⁻¹ (Sum.inl a) (Sum.inr b)
    rw [← hentry]
    change C⁻¹ (i, a) (j, b) = M⁻¹ (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b))
    rw [hMinv_entry]
    simp [e]
  rw [hblk]
  have hSsymm : S.IsSymm := hS.isHermitian.isSymm
  have hSinv_symm : (S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSsymm.eq]
  have hS₁₁ : IsUnit S.toBlocks₁₁ := (hS.submatrix Sum.inl_injective).isUnit
  have hS₂₂ : IsUnit S.toBlocks₂₂ := (hS.submatrix Sum.inr_injective).isUnit
  constructor
  · intro h0
    have h21 : S⁻¹.toBlocks₂₁ = 0 := by
      ext a b
      have hsymm := congrFun (congrFun hSinv_symm.eq (Sum.inr a)) (Sum.inl b)
      have h0ab := congrFun (congrFun h0 b) a
      change S⁻¹ (Sum.inr a) (Sum.inl b) = 0
      rw [Matrix.transpose_apply] at hsymm
      change S⁻¹ (Sum.inl b) (Sum.inr a) = 0 at h0ab
      exact hsymm.symm.trans h0ab
    have hSinv_blk : S⁻¹ = Matrix.fromBlocks S⁻¹.toBlocks₁₁ 0 0 S⁻¹.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks S⁻¹]
      rw [h0, h21]
    have hSinv_unit : IsUnit (Matrix.fromBlocks S⁻¹.toBlocks₁₁ 0 0 S⁻¹.toBlocks₂₂) := by
      rw [← hSinv_blk, Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
      exact (isUnit_iff_ne_zero.mpr hS.det_pos.ne').inv
    have hunits := (Matrix.isUnit_fromBlocks_zero₂₁ (A := S⁻¹.toBlocks₁₁)
      (B := 0) (D := S⁻¹.toBlocks₂₂)).mp hSinv_unit
    have hinv_inv := Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff S⁻¹.toBlocks₁₁ 0 S⁻¹.toBlocks₂₂
      (iff_of_true hunits.1 hunits.2)
    rw [← hSinv_blk,
      Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')] at hinv_inv
    have h12 := congrArg Matrix.toBlocks₁₂ hinv_inv
    simpa [Matrix.toBlocks_fromBlocks₁₂] using h12
  · intro h0
    have h21 : S.toBlocks₂₁ = 0 := by
      ext a b
      have hsymm := congrFun (congrFun hSsymm.eq (Sum.inr a)) (Sum.inl b)
      have h0ab := congrFun (congrFun h0 b) a
      change S (Sum.inr a) (Sum.inl b) = 0
      rw [Matrix.transpose_apply] at hsymm
      change S (Sum.inl b) (Sum.inr a) = 0 at h0ab
      exact hsymm.symm.trans h0ab
    have hS_blk : S = Matrix.fromBlocks S.toBlocks₁₁ 0 0 S.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
      rw [h0, h21]
    have hinv := Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff S.toBlocks₁₁ 0 S.toBlocks₂₂
      (iff_of_true hS₁₁ hS₂₂)
    rw [← hS_blk] at hinv
    have h12 := congrArg Matrix.toBlocks₁₂ hinv
    simpa [Matrix.toBlocks_fromBlocks₁₂] using h12

/-- For a random vector `X` with nondegenerate multivariate Gaussian law `N(m, C)`, blocks `X_i`
and `X_j` (`i ≠ j`) are conditionally independent given `X_{-ij}` if and only if the `(i, j)`
block of the precision matrix `C⁻¹` vanishes. -/
theorem hasLaw_gaussian_condIndepFun_iff_precision_zero {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p d : ℕ} {i j : Fin p}
    (hij : i ≠ j) {m : EuclideanSpace ℝ (Fin p × Fin d)}
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef)
    {X : Ω → EuclideanSpace ℝ (Fin p × Fin d)} (hXm : Measurable X)
    (hX : HasLaw X (multivariateGaussian m C) P) :
    CondIndepFun (MeasurableSpace.comap (fun ω ↦ coordRest i j (X ω)) inferInstance)
      ((measurable_coordRest i j).comp hXm).comap_le
      (fun ω ↦ coordProj i (X ω)) (fun ω ↦ coordProj j (X ω)) P ↔
      blockOffDiag C⁻¹ i j = 0 := by
  rw [blockOffDiag_inv_eq_zero_iff_gaussianCondCov_toBlocks₁₂_eq_zero hij hC]
  let e := pairRestEquiv (d := d) hij
  let M := C.submatrix e e
  have hM : M.PosDef := hC.submatrix e.injective
  let S := M.gaussianCondCov
  have hS : S.PosDef := Matrix.PosDef.gaussianCondCov hM
  let peFun : EuclideanSpace ℝ (Fin p × Fin d) →
      EuclideanSpace ℝ ((Fin d ⊕ Fin d) ⊕ (restIndex i j × Fin d)) :=
    fun x ↦ WithLp.toLp 2 fun q ↦ x.ofLp (e q)
  have hpe_meas : Measurable peFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ by fun_prop)).measurable
  let m_e := peFun m
  have hmap_pe : (multivariateGaussian m C).map peFun = multivariateGaussian m_e M := by
    simpa [peFun, m_e, M] using
      TauCeti.Probability.map_comp_multivariateGaussian m hC.posSemidef e
  let κ : Kernel (EuclideanSpace ℝ (restIndex i j × Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (m_e.gaussianCondKernel M).map EuclideanSpace.sumEquivProd
  let κ₁ := κ.map Prod.fst
  let κ₂ := κ.map Prod.snd
  let : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  let : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  let : IsMarkovKernel κ₂ := Kernel.IsMarkovKernel.map _ (by fun_prop)
  let Z : Ω → EuclideanSpace ℝ (restIndex i j × Fin d) := fun ω ↦ coordRest i j (X ω)
  let X₁ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ coordProj i (X ω)
  let X₂ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ coordProj j (X ω)
  have hZ : Measurable Z := (measurable_coordRest i j).comp hXm
  have hX₁ : Measurable X₁ := (measurable_coordProj i).comp hXm
  have hX₂ : Measurable X₂ := (measurable_coordProj j).comp hXm
  have hsum_eq : (fun x ↦ (coordRest i j x, (coordProj i x, coordProj j x))) =
      (Prod.map id EuclideanSpace.sumEquivProd) ∘
        (fun y ↦ ((EuclideanSpace.sumEquivProd y).2, (EuclideanSpace.sumEquivProd y).1)) ∘
        peFun := by
    funext x
    exact Prod.ext (by ext ⟨k, a⟩; simp [peFun, e])
      (Prod.ext (by ext a; simp [peFun, e]) (by ext a; simp [peFun, e]))
  have hJoint : P.map (fun ω ↦ (Z ω, (X₁ ω, X₂ ω))) =
      multivariateGaussian (EuclideanSpace.sumEquivProd m_e).2 (M.submatrix Sum.inr Sum.inr) ⊗ₘ
        κ := by
    change P.map ((fun x ↦ (coordRest i j x, (coordProj i x, coordProj j x))) ∘ X) = _
    rw [← Measure.map_map (by fun_prop) hXm, hX.map_eq, hsum_eq,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) hpe_meas, hmap_pe,
      EuclideanSpace.map_snd_fst_multivariateGaussian m_e hM.posSemidef,
      Measure.compProd_map (by fun_prop)]
  have hZ_map : P.map Z =
      multivariateGaussian (EuclideanSpace.sumEquivProd m_e).2 (M.submatrix Sum.inr Sum.inr) := by
    rw [← Measure.fst_map_prodMk₀ hZ.aemeasurable (hX₁.prodMk hX₂).aemeasurable, hJoint,
      Measure.fst_compProd]
  rw [← hZ_map] at hJoint
  have hJoint₁ : P.map (fun ω ↦ (Z ω, X₁ ω)) = P.map Z ⊗ₘ κ₁ := by
    have hcomp : (fun ω ↦ (Z ω, X₁ ω)) = Prod.map id Prod.fst ∘
        (fun ω ↦ (Z ω, (X₁ ω, X₂ ω))) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hJoint,
      Measure.compProd_map measurable_fst]
  have hJoint₂ : P.map (fun ω ↦ (Z ω, X₂ ω)) = P.map Z ⊗ₘ κ₂ := by
    have hcomp : (fun ω ↦ (Z ω, X₂ ω)) = Prod.map id Prod.snd ∘
        (fun ω ↦ (Z ω, (X₁ ω, X₂ ω))) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hJoint,
      Measure.compProd_map measurable_snd]
  have hcd₁ : condDistrib X₁ Z P =ᵐ[P.map Z] κ₁ :=
    condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hX₁.aemeasurable hJoint₁
  have hcd₂ : condDistrib X₂ Z P =ᵐ[P.map Z] κ₂ :=
    condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hX₂.aemeasurable hJoint₂
  have hprod_ae : condDistrib X₁ Z P ×ₖ condDistrib X₂ Z P =ᵐ[P.map Z] κ₁ ×ₖ κ₂ := by
    filter_upwards [hcd₁, hcd₂] with z hz₁ hz₂
    rw [Kernel.prod_apply, Kernel.prod_apply, hz₁, hz₂]
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX₁ hX₂ hZ]
  have hRHS : (Kernel.id ×ₖ (condDistrib X₁ Z P ×ₖ condDistrib X₂ Z P)) ∘ₘ P.map Z =
      P.map Z ⊗ₘ (κ₁ ×ₖ κ₂) := by
    rw [← Measure.compProd_eq_comp_prod, Measure.compProd_congr hprod_ae]
  rw [hJoint, hRHS, Kernel.compProd_eq_iff]
  have hPprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hPZ_ne : P.map Z ≠ 0 := by
    intro h0
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (restIndex i j × Fin d)) ↦ ν Set.univ) h0
    rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ,
      FunLike.coe_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have h_pt (z : EuclideanSpace ℝ (restIndex i j × Fin d)) :
      κ z = (κ₁ ×ₖ κ₂) z ↔ S.toBlocks₁₂ = 0 := by
    rw [Kernel.prod_apply]
    have hsum_meas : Measurable (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin d ⊕ Fin d) → _) := by fun_prop
    simp only [κ₁, κ₂, κ, Kernel.map_apply _ measurable_fst, Kernel.map_apply _ measurable_snd,
      Kernel.map_apply _ hsum_meas, Measure.map_map measurable_fst hsum_meas,
      Measure.map_map measurable_snd hsum_meas]
    have hmap_pair : (m_e.gaussianCondKernel M z).map EuclideanSpace.sumEquivProd =
        (m_e.gaussianCondKernel M z).map
          (fun y ↦ ((EuclideanSpace.sumEquivProd y).1, (EuclideanSpace.sumEquivProd y).2)) := rfl
    rw [hmap_pair]
    dsimp only [Function.comp_def]
    rw [← indepFun_iff_map_prod_eq_prod_map_map
      (f := fun y ↦ (EuclideanSpace.sumEquivProd y).1)
      (g := fun y ↦ (EuclideanSpace.sumEquivProd y).2)
      (measurable_fst.comp hsum_meas).aemeasurable
      (measurable_snd.comp hsum_meas).aemeasurable,
      EuclideanSpace.gaussianCondKernel_apply]
    simpa [S, Matrix.toBlocks₁₂_eq_submatrix] using
      TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
        (m_e.gaussianCondMean M z) hS.posSemidef
  constructor
  · intro hae
    by_contra hne
    have hnull : (P.map Z) Set.univ = 0 := by
      have hae' : ∀ᵐ z ∂(P.map Z), False := by
        filter_upwards [hae] with z hz
        exact hne ((h_pt z).mp hz)
      simpa using ae_iff.mp hae'
    exact hPZ_ne (Measure.measure_univ_eq_zero.mp hnull)
  · intro hzero
    exact Filter.Eventually.of_forall fun z ↦ (h_pt z).mpr hzero

/-- For a nondegenerate multivariate Gaussian `N(m, C)` on `EuclideanSpace ℝ (Fin p × Fin d)`,
coordinate blocks `coordProj i` and `coordProj j` (`i ≠ j`) are conditionally independent given
`coordRest i j` if and only if the `(i, j)` block of the precision matrix `C⁻¹` vanishes. -/
theorem gaussian_condIndepFun_iff_precision_zero {p d : ℕ} {i j : Fin p} (hij : i ≠ j)
    (m : EuclideanSpace ℝ (Fin p × Fin d)) {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : C.PosDef) :
    CondIndepFun (MeasurableSpace.comap (coordRest i j) inferInstance)
      (measurable_coordRest i j).comap_le (coordProj i) (coordProj j)
      (multivariateGaussian m C) ↔ blockOffDiag C⁻¹ i j = 0 :=
  hasLaw_gaussian_condIndepFun_iff_precision_zero hij hC measurable_id HasLaw.id

/-! ### Banded Graph Family -/

/-- The `b`-banded graph on `Fin p`, where `i` and `j` are adjacent iff `0 < |i - j| ≤ b`. -/
def bandedGraph (p b : ℕ) : SimpleGraph (Fin p) where
  Adj i j := i ≠ j ∧ Nat.dist i.1 j.1 ≤ b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Nat.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma bandedGraph_def (p b : ℕ) :
    bandedGraph p b =
      { Adj := fun i j ↦ i ≠ j ∧ Nat.dist i.1 j.1 ≤ b
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Nat.dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp]
lemma bandedGraph_adj (p b : ℕ) (i j : Fin p) :
    (bandedGraph p b).Adj i j ↔ i ≠ j ∧ Nat.dist i.1 j.1 ≤ b := by
  rfl

instance instDecidableRelBandedGraphAdj (p b : ℕ) : DecidableRel (bandedGraph p b).Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ Nat.dist i.1 j.1 ≤ b) (bandedGraph_adj p b i j).symm

/-- Choosing band width `b = 1` recovers the path graph on `Fin p`. -/
theorem bandedGraph_one_eq_path (p : ℕ) (i j : Fin p) :
    (bandedGraph p 1).Adj i j ↔ Nat.dist i.1 j.1 = 1 := by
  rw [bandedGraph_adj]
  constructor
  · rintro ⟨hij, hle⟩
    have hne : Nat.dist i.1 j.1 ≠ 0 := by
      intro h0
      exact hij (Fin.ext (Nat.eq_of_dist_eq_zero h0))
    omega
  · intro h1
    refine ⟨fun heq ↦ ?_, by omega⟩
    subst heq
    simp at h1

/-- Choosing band width `b = p - 1` recovers the complete graph on `Fin p`. -/
theorem bandedGraph_sub_one_eq_top (p : ℕ) :
    bandedGraph p (p - 1) = ⊤ := by
  ext i j
  simp only [bandedGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  have hi : i.1 < p := i.isLt
  have hj : j.1 < p := j.isLt
  rw [Nat.dist_eq_max_sub_min]
  omega

/-- Every vertex of a `b`-banded graph has degree at most `2 * b`. -/
theorem bandedGraph_degree_le (p b : ℕ) (i : Fin p) :
    (bandedGraph p b).degree i ≤ 2 * b := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Fin.val_injective]
  have hsub : ((bandedGraph p b).neighborFinset i).image Fin.val ⊆
      Finset.Ico (i.1 - b) i.1 ∪ Finset.Ioc i.1 (i.1 + b) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, bandedGraph_adj] at hj
    have hne : i.1 ≠ j.1 := fun h ↦ hj.1 (Fin.ext h)
    have hdist := hj.2
    rw [Nat.dist_eq_max_sub_min] at hdist
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ioc]
  omega

/-- When `2 * b < p`, the `b`-banded graph attains the maximum degree `2 * b`. -/
theorem bandedGraph_max_degree_eq {p b : ℕ} (hp : 2 * b < p) :
    ∃ i : Fin p, (bandedGraph p b).degree i = 2 * b := by
  let i : Fin p := ⟨b, by omega⟩
  refine ⟨i, ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : ((bandedGraph p b).neighborFinset i).image Fin.val =
      Finset.Ico 0 b ∪ Finset.Ioc b (2 * b) := by
    ext m
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, bandedGraph_adj,
      Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, ⟨hij, hdist⟩, rfl⟩
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      rw [Nat.dist_eq_max_sub_min] at hdist
      dsimp only [i] at hne hdist
      omega
    · intro hm
      have hm_lt : m < p := by omega
      refine ⟨⟨m, hm_lt⟩, ⟨fun h ↦ ?_, ?_⟩, rfl⟩
      · have hval := congrArg Fin.val h
        dsimp only [i] at hval
        omega
      · rw [Nat.dist_eq_max_sub_min]
        dsimp only [i]
        omega
  have hdisj : Disjoint (Finset.Ico 0 b) (Finset.Ioc b (2 * b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1
    simp only [Finset.mem_Ioc] at hx2
    omega
  rw [himg, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ioc]
  omega

end

end Papers.arxiv_2610_40070

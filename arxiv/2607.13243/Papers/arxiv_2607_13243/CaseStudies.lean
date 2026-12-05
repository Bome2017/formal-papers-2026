module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.CoordinatePartitionProposals
public import Papers.arxiv_2607_13243.GenericIdentifiability
public import Papers.arxiv_2607_13243.GeometricMCMC
public import Papers.arxiv_2607_13243.ODECaseStudies
public import Papers.arxiv_2607_13243.PseudoMarginalMCMC

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# HIV Structural Non-Identifiability and Intended-Domain Satisfiability Witnesses

Completes Section 4 of Wang, Han, and Li by proving observational
equivalence, Jacobian minor nonvanishing, and structural non-identifiability for the HIV model
(`\eqref{eq:hiv}`, `tab:HIV_param`), together with intended-domain joint-satisfiability witnesses
for the anisotropic Gaussian geometric MCMC theorem (`thm_geoergodic_gaussian`) and the
pseudo-marginal uniformly regular foliation theorem (`PseudoMarginalAssumptions`,
`thm_uniformlyRegular_foliation_ergodic`).

## Main declarations

- **HIV identifiability (`\eqref{eq:hiv}`, `tab:HIV_param`)**:
  `hivODEModel_isObsEquivalentOn_of_combination9_eq`,
  `hivODEModel_steady_isObsEquivalentOn_of_combination6_eq`,
  `hiv6_minor_det_excl4_eq`, `hiv6_minor_det_excl5_eq`, `hiv6_local_nonidentifiable_steady`,
  `hiv9_minor_det_excl4_ne_zero`, `hiv9_minor_det_excl5_ne_zero`,
  `hivODEModel_isStructurallyNonIdentifiableCoord_4`,
  `hivODEModel_isStructurallyNonIdentifiableCoord_5`,
  `not_isStructurallyGloballyIdentifiable_hivODEModel`.
- **Intended-domain joint-satisfiability witnesses**: `exampleGeoErgodicGaussian`,
  `examplePseudoMarginalAssumptions`, `examplePseudoMarginal_convergence_and_ergodic`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 4.2 (`\eqref{eq:hiv}`, `tab:HIV_param`), Section 3.1, and
  Section 3.2.3.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory MvPolynomial
open scoped ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2607_13243

private lemma not_globallyIdentifiable_of_nonIdentifiableCoord {p n m : ℕ}
    (M : ParametricODEModel p n m) {I : Set ℝ} (hopen : IsOpen M.admissible)
    (hne : M.admissible.Nonempty) {i : Fin (p + n)}
    (hnon : IsStructurallyNonIdentifiableCoord M I i) :
    ¬ IsStructurallyGloballyIdentifiable M I := by
  intro hglob
  have hpos : 0 < (volume.restrict M.admissible) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hopen.measure_pos volume hne
  have hne0 : volume.restrict M.admissible ≠ 0 := fun h0 ↦ by
    rw [h0] at hpos; exact lt_irrefl _ hpos
  have : (ae (volume.restrict M.admissible)).NeBot := ae_neBot.mpr hne0
  obtain ⟨θStar, h1, h2⟩ := ((isStructurallyNonIdentifiableCoord_iff M).mp hnon |>.and
    ((isStructurallyGloballyIdentifiable_iff M).mp hglob)).exists
  exact h1 ⟨Set.univ, isOpen_univ, mem_univ _, fun θ hθ heq ↦ congrArg (· i) (h2 θ hθ.1 heq)⟩

/-! ### 1. HIV Observational Equivalence, Minors, and Non-Identifiability -/

section HIVCaseStudy

private lemma hivODEModel_isObsEquivalentOn_of_combination9_eq_ne_zero {Tmax : ℝ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 9)} (h14 : θ₁ 4 ≠ 0) (h23 : θ₂ 3 ≠ 0) (h24 : θ₂ 4 ≠ 0)
    (hξ : hivCombinationMap9.eval θ₁ = hivCombinationMap9.eval θ₂) :
    hivODEModel.IsObsEquivalentOn (Icc 0 Tmax) θ₁ θ₂ := by
  intro x₁ x₂ hx₁ hx₂ t ht
  have hj : ∀ j : Fin 8, hivCombinationMap9.eval θ₁ j = hivCombinationMap9.eval θ₂ j :=
    fun j ↦ congrArg (· j) hξ
  have h0 : θ₁ 4 * θ₁ 5 / θ₁ 3 = θ₂ 4 * θ₂ 5 / θ₂ 3 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 0
  have h1 : θ₁ 3 = θ₂ 3 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 1
  have h2 : θ₁ 1 = θ₂ 1 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 2
  have h3 : θ₁ 0 = θ₂ 0 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 3
  have h4 : θ₁ 2 = θ₂ 2 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 4
  have h5 : θ₁ 6 / θ₁ 4 = θ₂ 6 / θ₂ 4 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 5
  have h6 : θ₁ 7 / θ₁ 4 = θ₂ 7 / θ₂ 4 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 6
  have h7 : θ₁ 8 = θ₂ 8 := by
    simpa [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply] using hj 7
  let α := θ₂ 4 / θ₁ 4
  have hα : α ≠ 0 := div_ne_zero h24 h14
  have h45 : θ₁ 4 * θ₁ 5 = θ₂ 4 * θ₂ 5 := by
    rw [h1] at h0
    exact mul_right_cancel₀ h23 ((div_eq_div_iff h23 h23).mp h0)
  have h64 : θ₁ 6 * θ₂ 4 = θ₂ 6 * θ₁ 4 := (div_eq_div_iff h14 h24).mp h5
  have h74 : θ₁ 7 * θ₂ 4 = θ₂ 7 * θ₁ 4 := (div_eq_div_iff h14 h24).mp h6
  have hscale : hivScale9 α θ₁ = θ₂ := by
    ext k; fin_cases k
    · simpa [hivScale9_apply] using h3
    · simpa [hivScale9_apply] using h2
    · simpa [hivScale9_apply] using h4
    · simpa [hivScale9_apply] using h1
    · simp only [Fin.reduceFinMk, hivScale9_apply, Matrix.cons_val, α]
      exact div_mul_cancel₀ _ h14
    · simp only [Fin.reduceFinMk, hivScale9_apply, Matrix.cons_val, α]
      field_simp [h14, h24]; linarith [h45]
    · simp only [Fin.reduceFinMk, hivScale9_apply, Matrix.cons_val, α]
      field_simp [h14, h24]; linarith [h64]
    · simp only [Fin.reduceFinMk, hivScale9_apply, Matrix.cons_val, α]
      field_simp [h14, h24]; linarith [h74]
    · simpa [hivScale9_apply] using h7
  have hx₁' := hivODEModel_isTrajectory_hivScale9 hα hx₁
  rw [hscale] at hx₁'
  have heq := hivODEModel_trajectory_unique hx₁' hx₂ t ht
  ext j; fin_cases j
  simpa [hivODEModel_obs_apply] using congrArg (· (2 : Fin 3)) heq

/-- Observational equivalence along fibers of `hivCombinationMap9` on `hivAdmissible9`. -/
theorem hivODEModel_isObsEquivalentOn_of_combination9_eq {Tmax : ℝ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 9)} (hθ₁ : θ₁ ∈ hivAdmissible9) (hθ₂ : θ₂ ∈ hivAdmissible9)
    (hξ : hivCombinationMap9.eval θ₁ = hivCombinationMap9.eval θ₂) :
    hivODEModel.IsObsEquivalentOn (Icc 0 Tmax) θ₁ θ₂ := by
  have hm₁ := (mem_hivAdmissible9_iff θ₁).mp hθ₁ |>.1
  have hm₂ := (mem_hivAdmissible9_iff θ₂).mp hθ₂ |>.1
  have h14 : θ₁ 4 ≠ 0 := by
    have := (mem_hivAdmissible6_iff _).mp hm₁ |>.2.2.2.2.1.1
    rw [splitParam_fst_apply] at this; exact (by linarith : θ₁ (Fin.castAdd 3 4) ≠ 0)
  have h23 : θ₂ 3 ≠ 0 := by
    have := (mem_hivAdmissible6_iff _).mp hm₂ |>.2.2.2.1.1
    rw [splitParam_fst_apply] at this; exact (by linarith : θ₂ (Fin.castAdd 3 3) ≠ 0)
  have h24 : θ₂ 4 ≠ 0 := by
    have := (mem_hivAdmissible6_iff _).mp hm₂ |>.2.2.2.2.1.1
    rw [splitParam_fst_apply] at this; exact (by linarith : θ₂ (Fin.castAdd 3 4) ≠ 0)
  exact hivODEModel_isObsEquivalentOn_of_combination9_eq_ne_zero h14 h23 h24 hξ

/-- Steady-state observational equivalence along fibers of `hivCombinationMap6` on
`hivAdmissible6`. -/
theorem hivODEModel_steady_isObsEquivalentOn_of_combination6_eq (Tmax V₀ : ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin 6)} (hθ₁ : θ₁ ∈ hivAdmissible6) (hθ₂ : θ₂ ∈ hivAdmissible6)
    (hξ : hivCombinationMap6.eval θ₁ = hivCombinationMap6.eval θ₂) :
    hivODEModel.IsObsEquivalentOn (Icc 0 Tmax) (hivSteadyEmbed V₀ θ₁) (hivSteadyEmbed V₀ θ₂) := by
  have h14 : θ₁ 4 ≠ 0 := by linarith [(mem_hivAdmissible6_iff θ₁).mp hθ₁ |>.2.2.2.2.1.1]
  have h23 : θ₂ 3 ≠ 0 := by linarith [(mem_hivAdmissible6_iff θ₂).mp hθ₂ |>.2.2.2.1.1]
  have h24 : θ₂ 4 ≠ 0 := by linarith [(mem_hivAdmissible6_iff θ₂).mp hθ₂ |>.2.2.2.2.1.1]
  have hξ9 : hivCombinationMap9.eval (hivSteadyEmbed V₀ θ₁) =
      hivCombinationMap9.eval (hivSteadyEmbed V₀ θ₂) := by
    have hj : ∀ j : Fin 5, hivCombinationMap6.eval θ₁ j = hivCombinationMap6.eval θ₂ j :=
      fun j ↦ congrArg (· j) hξ
    ext k; fin_cases k
    · simpa [hivCombinationMap9_num, hivCombinationMap9_den, hivCombinationMap6_num,
        hivCombinationMap6_den, evalPoly_apply] using hj 0
    · simpa [hivCombinationMap9_num, hivCombinationMap9_den, hivCombinationMap6_num,
        hivCombinationMap6_den, evalPoly_apply] using hj 1
    · simpa [hivCombinationMap9_num, hivCombinationMap9_den, hivCombinationMap6_num,
        hivCombinationMap6_den, evalPoly_apply] using hj 2
    · simpa [hivCombinationMap9_num, hivCombinationMap9_den, hivCombinationMap6_num,
        hivCombinationMap6_den, evalPoly_apply] using hj 3
    · simpa [hivCombinationMap9_num, hivCombinationMap9_den, hivCombinationMap6_num,
        hivCombinationMap6_den, evalPoly_apply] using hj 4
    · have hρ : θ₁ 1 = θ₂ 1 := by
        simpa [hivCombinationMap6_num, hivCombinationMap6_den, evalPoly_apply] using hj 2
      simp only [Fin.reduceFinMk, RationalCombinationMap.eval_apply, Fin.isValue,
        hivCombinationMap9_num, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val,
        evalPoly_apply, hivSteadyEmbed_apply, eval_X, hivCombinationMap9_den]
      rw [div_div_cancel_left₀ h14, div_div_cancel_left₀ h24, hρ]
    · simp [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply]
    · simp [hivCombinationMap9_num, hivCombinationMap9_den, evalPoly_apply]
  exact hivODEModel_isObsEquivalentOn_of_combination9_eq_ne_zero
    (by simpa using h14) (by simpa using h23) (by simpa using h24) hξ9

private lemma evalJacobianMatrix_hivCombinationMap6 {θ : EuclideanSpace ℝ (Fin 6)}
    (hc : θ 3 ≠ 0) (j : Fin 5) (i : Fin 6) :
    evalJacobianMatrix hivCombinationMap6 θ j i =
      if j = 0 then (if i = 3 then -θ 4 * θ 5 / θ 3 ^ 2 else if i = 4 then θ 5 / θ 3 else
        if i = 5 then θ 4 / θ 3 else 0)
      else if j = 1 then (if i = 3 then 1 else 0)
      else if j = 2 then (if i = 1 then 1 else 0)
      else if j = 3 then (if i = 0 then 1 else 0)
      else (if i = 2 then 1 else 0) := by
  have hreg : θ ∈ hivCombinationMap6.regularDomain := fun k ↦ by
    fin_cases k <;> simp [hivCombinationMap6_den, evalPoly_apply, hc]
  rw [evalJacobianMatrix_eq_div hivCombinationMap6 hreg j i]
  fin_cases j
  · fin_cases i <;> simp [hivCombinationMap6_num, hivCombinationMap6_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X] <;> field_simp [hc]
  all_goals
    fin_cases i <;> simp [hivCombinationMap6_num, hivCombinationMap6_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]

private def hivRowPerm5 : Equiv.Perm (Fin 5) where
  toFun := ![3, 2, 4, 1, 0]
  invFun := ![4, 3, 1, 0, 2]
  left_inv := by decide
  right_inv := by decide

theorem hiv6_minor_det_excl4_eq :
    ((evalJacobianMatrix hivCombinationMap6 hivThetaStar6).submatrix id ![0, 1, 2, 3, 5]).det =
      10 / 3 := by
  have hc : hivThetaStar6 3 ≠ 0 := by simp
  let A := (evalJacobianMatrix hivCombinationMap6 hivThetaStar6).submatrix id ![0, 1, 2, 3, 5]
  have htri : (A.submatrix hivRowPerm5 id).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [A, hivRowPerm5, Matrix.submatrix_apply, id_eq];
         simp_rw [evalJacobianMatrix_hivCombinationMap6 hc]; simp)
  have hdet := Matrix.det_permute hivRowPerm5 A
  rw [Matrix.det_of_isLowerTriangular (A.submatrix hivRowPerm5 id) htri] at hdet
  have hsign : Equiv.Perm.sign hivRowPerm5 = 1 := by decide
  rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
  change A.det = 10 / 3
  rw [← hdet, Fin.prod_univ_five]
  simp only [A, hivRowPerm5, Matrix.submatrix_apply, id_eq]
  simp_rw [evalJacobianMatrix_hivCombinationMap6 hc]
  simp [hivThetaStar6_apply]

theorem hiv6_minor_det_excl5_eq :
    ((evalJacobianMatrix hivCombinationMap6 hivThetaStar6).submatrix id ![0, 1, 2, 3, 4]).det =
      1000 / 3 := by
  have hc : hivThetaStar6 3 ≠ 0 := by simp
  let A := (evalJacobianMatrix hivCombinationMap6 hivThetaStar6).submatrix id ![0, 1, 2, 3, 4]
  have htri : (A.submatrix hivRowPerm5 id).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [A, hivRowPerm5, Matrix.submatrix_apply, id_eq];
         simp_rw [evalJacobianMatrix_hivCombinationMap6 hc]; simp)
  have hdet := Matrix.det_permute hivRowPerm5 A
  rw [Matrix.det_of_isLowerTriangular (A.submatrix hivRowPerm5 id) htri] at hdet
  have hsign : Equiv.Perm.sign hivRowPerm5 = 1 := by decide
  rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
  change A.det = 1000 / 3
  rw [← hdet, Fin.prod_univ_five]
  simp only [A, hivRowPerm5, Matrix.submatrix_apply, id_eq]
  simp_rw [evalJacobianMatrix_hivCombinationMap6 hc]
  simp [hivThetaStar6_apply]

/-- Local non-identifiability of `(λ, N)` on `hivAdmissible6` along steady-state initial conditions.
-/
theorem hiv6_local_nonidentifiable_steady {θStar : EuclideanSpace ℝ (Fin 6)}
    (hθStar : θStar ∈ hivAdmissible6) {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hWopen : IsOpen W) (hWmem : θStar ∈ W) :
    ∃ θ ∈ hivAdmissible6 ∩ W, θ 4 ≠ θStar 4 ∧ θ 5 ≠ θStar 5 ∧
      hivCombinationMap6.eval θ = hivCombinationMap6.eval θStar ∧
      ∀ Tmax V₀ : ℝ, hivODEModel.IsObsEquivalentOn (Icc 0 Tmax)
        (hivSteadyEmbed V₀ θ) (hivSteadyEmbed V₀ θStar) := by
  let f : ℝ → EuclideanSpace ℝ (Fin 6) := fun α ↦ hivScale6 α θStar
  have hf1 : f 1 = θStar := by ext i; fin_cases i <;> simp [f]
  have hf_cont : ContinuousAt f 1 := by
    have hf_eq : f = fun α ↦
        WithLp.toLp 2 ![θStar 0, θStar 1, θStar 2, θStar 3, α * θStar 4, θStar 5 / α] := by
      ext α i; simp [f]
    rw [hf_eq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_const
    · exact continuousAt_id.mul continuousAt_const
    · exact continuousAt_const.div continuousAt_id one_ne_zero
  have hev : ∀ᶠ α in 𝓝 (1 : ℝ), f α ∈ hivAdmissible6 ∩ W :=
    hf_cont.eventually (hf1.symm ▸ (isOpen_hivAdmissible6.inter hWopen).mem_nhds ⟨hθStar, hWmem⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let α : ℝ := 1 + min (δ / 2) 1
  have hα_gt : 1 < α := by dsimp [α]; linarith [lt_min (half_pos hδ_pos) zero_lt_one]
  have hα_dist : dist α 1 < δ := by
    rw [Real.dist_eq, show α - 1 = min (δ / 2) 1 from by dsimp [α]; ring,
      abs_of_nonneg (le_min (half_pos hδ_pos).le zero_le_one)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hθ_mem : f α ∈ hivAdmissible6 ∩ W := hδ hα_dist
  have h4_pos : 0 < θStar 4 := by linarith [(mem_hivAdmissible6_iff θStar).mp hθStar |>.2.2.2.2.1.1]
  have h5_pos : 0 < θStar 5 := by linarith [(mem_hivAdmissible6_iff θStar).mp hθStar |>.2.2.2.2.2.1]
  refine ⟨f α, hθ_mem, ?_, ?_, hivCombinationMap6_eval_hivScale6 (by linarith) θStar,
    fun Tmax V₀ ↦ hivODEModel_steady_isObsEquivalentOn_of_combination6_eq Tmax V₀ hθ_mem.1 hθStar
      (hivCombinationMap6_eval_hivScale6 (by linarith) θStar)⟩
  · simp only [f, hivScale6_apply, Matrix.cons_val]
    exact ne_of_gt (lt_mul_left h4_pos hα_gt)
  · simp only [f, hivScale6_apply, Matrix.cons_val]
    exact ne_of_lt (div_lt_self h5_pos hα_gt)

private lemma evalJacobianMatrix_hivCombinationMap9 {θ : EuclideanSpace ℝ (Fin 9)}
    (hc : θ 3 ≠ 0) (hl : θ 4 ≠ 0) (j : Fin 8) (i : Fin 9) :
    evalJacobianMatrix hivCombinationMap9 θ j i =
      if j = 0 then (if i = 3 then -θ 4 * θ 5 / θ 3 ^ 2 else if i = 4 then θ 5 / θ 3 else
        if i = 5 then θ 4 / θ 3 else 0)
      else if j = 1 then (if i = 3 then 1 else 0)
      else if j = 2 then (if i = 1 then 1 else 0)
      else if j = 3 then (if i = 0 then 1 else 0)
      else if j = 4 then (if i = 2 then 1 else 0)
      else if j = 5 then (if i = 4 then -θ 6 / θ 4 ^ 2 else if i = 6 then (θ 4)⁻¹ else 0)
      else if j = 6 then (if i = 4 then -θ 7 / θ 4 ^ 2 else if i = 7 then (θ 4)⁻¹ else 0)
      else (if i = 8 then 1 else 0) := by
  have hreg : θ ∈ hivCombinationMap9.regularDomain := fun k ↦ by
    fin_cases k <;> simp [hivCombinationMap9_den, evalPoly_apply, hc, hl]
  rw [evalJacobianMatrix_eq_div hivCombinationMap9 hreg j i]
  fin_cases j
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X] <;> field_simp [hc]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]; field_simp [hl]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]; field_simp [hl]
  · fin_cases i <;> simp [hivCombinationMap9_num, hivCombinationMap9_den,
      rationalJacobianPolyNum_apply, evalPoly_apply, MvPolynomial.pderiv_X]

private def hivRowPerm8 : Equiv.Perm (Fin 8) where
  toFun := ![3, 2, 4, 1, 0, 5, 6, 7]
  invFun := ![4, 3, 1, 0, 2, 5, 6, 7]
  left_inv := by decide
  right_inv := by decide

theorem hiv9_minor_det_excl4_ne_zero :
    ((evalJacobianMatrix hivCombinationMap9 (hivSteadyEmbed 1 hivThetaStar6)).submatrix
      id ![0, 1, 2, 3, 5, 6, 7, 8]).det ≠ 0 := by
  let θ₀ := hivSteadyEmbed 1 hivThetaStar6
  have hc : θ₀ 3 ≠ 0 := by simp [θ₀]
  have hl : θ₀ 4 ≠ 0 := by simp [θ₀]
  let A := (evalJacobianMatrix hivCombinationMap9 θ₀).submatrix id ![0, 1, 2, 3, 5, 6, 7, 8]
  have htri : (A.submatrix hivRowPerm8 id).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [A, hivRowPerm8, Matrix.submatrix_apply, id_eq];
         simp_rw [evalJacobianMatrix_hivCombinationMap9 hc hl]; simp)
  have hdet := Matrix.det_permute hivRowPerm8 A
  rw [Matrix.det_of_isLowerTriangular (A.submatrix hivRowPerm8 id) htri] at hdet
  have hsign : Equiv.Perm.sign hivRowPerm8 = 1 := by decide
  rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
  change A.det ≠ 0
  rw [← hdet, Fin.prod_univ_eight]
  simp only [A, hivRowPerm8, Matrix.submatrix_apply, id_eq]
  simp_rw [evalJacobianMatrix_hivCombinationMap9 hc hl]
  simp [θ₀]

theorem hiv9_minor_det_excl5_ne_zero :
    ((evalJacobianMatrix hivCombinationMap9 (hivSteadyEmbed 1 hivThetaStar6)).submatrix
      id ![0, 1, 2, 3, 4, 6, 7, 8]).det ≠ 0 := by
  let θ₀ := hivSteadyEmbed 1 hivThetaStar6
  have hc : θ₀ 3 ≠ 0 := by simp [θ₀]
  have hl : θ₀ 4 ≠ 0 := by simp [θ₀]
  let A := (evalJacobianMatrix hivCombinationMap9 θ₀).submatrix id ![0, 1, 2, 3, 4, 6, 7, 8]
  have htri : (A.submatrix hivRowPerm8 id).IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [A, hivRowPerm8, Matrix.submatrix_apply, id_eq];
         simp_rw [evalJacobianMatrix_hivCombinationMap9 hc hl]; simp)
  have hdet := Matrix.det_permute hivRowPerm8 A
  rw [Matrix.det_of_isLowerTriangular (A.submatrix hivRowPerm8 id) htri] at hdet
  have hsign : Equiv.Perm.sign hivRowPerm8 = 1 := by decide
  rw [hsign, Units.val_one, Int.cast_one, one_mul] at hdet
  change A.det ≠ 0
  rw [← hdet, Fin.prod_univ_eight]
  simp only [A, hivRowPerm8, Matrix.submatrix_apply, id_eq]
  simp_rw [evalJacobianMatrix_hivCombinationMap9 hc hl]
  simp [θ₀]

/-- Parameter `λ` (coordinate `4`) of `hivODEModel` is structurally locally non-identifiable. -/
theorem hivODEModel_isStructurallyNonIdentifiableCoord_4 (Tmax : ℝ) :
    IsStructurallyNonIdentifiableCoord hivODEModel (Icc 0 Tmax) 4 :=
  isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero hivODEModel hivCombinationMap9
    (Icc 0 Tmax) 4 (hivODEModel_admissible.symm ▸ isOpen_hivAdmissible9)
    hivCombinationMap9_den_ne_zero
    (fun _ h₁ _ h₂ hξ ↦ hivODEModel_isObsEquivalentOn_of_combination9_eq
      (hivODEModel_admissible ▸ h₁) (hivODEModel_admissible ▸ h₂) hξ)
    ![0, 1, 2, 3, 5, 6, 7, 8] (fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk)
    (hivAdmissible9_subset_regularDomain hivSteadyEmbed_1_hivThetaStar6_mem_hivAdmissible9)
    hiv9_minor_det_excl4_ne_zero

/-- Parameter `N` (coordinate `5`) of `hivODEModel` is structurally locally non-identifiable. -/
theorem hivODEModel_isStructurallyNonIdentifiableCoord_5 (Tmax : ℝ) :
    IsStructurallyNonIdentifiableCoord hivODEModel (Icc 0 Tmax) 5 :=
  isStructurallyNonIdentifiableCoord_of_minor_det_ne_zero hivODEModel hivCombinationMap9
    (Icc 0 Tmax) 5 (hivODEModel_admissible.symm ▸ isOpen_hivAdmissible9)
    hivCombinationMap9_den_ne_zero
    (fun _ h₁ _ h₂ hξ ↦ hivODEModel_isObsEquivalentOn_of_combination9_eq
      (hivODEModel_admissible ▸ h₁) (hivODEModel_admissible ▸ h₂) hξ)
    ![0, 1, 2, 3, 4, 6, 7, 8] (fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp at hk)
    (hivAdmissible9_subset_regularDomain hivSteadyEmbed_1_hivThetaStar6_mem_hivAdmissible9)
    hiv9_minor_det_excl5_ne_zero

/-- The 3-state HIV model is not structurally globally identifiable (`\eqref{eq:hiv}`). -/
theorem not_isStructurallyGloballyIdentifiable_hivODEModel (Tmax : ℝ) :
    ¬ IsStructurallyGloballyIdentifiable hivODEModel (Icc 0 Tmax) :=
  not_globallyIdentifiable_of_nonIdentifiableCoord hivODEModel
    (hivODEModel_admissible.symm ▸ isOpen_hivAdmissible9)
    ⟨hivSteadyEmbed 1 hivThetaStar6,
      hivODEModel_admissible.symm ▸ hivSteadyEmbed_1_hivThetaStar6_mem_hivAdmissible9⟩
    (hivODEModel_isStructurallyNonIdentifiableCoord_4 Tmax)

end HIVCaseStudy

/-! ### 2. Intended-Domain Joint-Satisfiability Witnesses -/

section SatisfiabilityWitnesses

private lemma isCompact_coordBox {m : ℕ} (a b : Fin m → ℝ) : IsCompact (coordBox a b) := by
  have heq : coordBox a b =
      (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ''
        Set.pi Set.univ fun j ↦ Icc (a j) (b j) := by
    ext x
    constructor
    · intro hx; exact ⟨x.ofLp, fun j _ ↦ (mem_coordBox_iff a b x).mp hx j, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact (mem_coordBox_iff a b _).mpr fun j ↦ hy j (Set.mem_univ j)
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma convex_coordBox {m : ℕ} (a b : Fin m → ℝ) : Convex ℝ (coordBox a b) := by
  intro x hx y hy c d hc hd hcd
  rw [mem_coordBox_iff] at hx hy ⊢
  intro j; exact convex_Icc (a j) (b j) (hx j) (hy j) hc hd hcd

/-- Joint-satisfiability witness for `thm_geoergodic_gaussian` on `Θ = [-1, 1]^2` with projection
`ξ(θ₀, θ₁) = θ₀`, uniform target `π ≡ 1 / 4`, and involution `T_M(θ₀, θ₁) = (θ₀, -θ₁)`. -/
theorem exampleGeoErgodicGaussian :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := coordBox ![-1, -1] ![1, 1]
    let ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun θ ↦ WithLp.toLp 2 ![θ 0]
    let π : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let T_inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun θ ↦ WithLp.toLp 2 ![θ 0, -θ 1]
    (∀ μ : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure μ →
        (restrictedGeoMCMCKernel π
          (restrictedTransProposalDensity ξ (0.8 : ℝ) (0.2 : ℝ) Θ) T_inv Θ).Invariant μ →
        μ = restrictedTargetMeasure π Θ) ∧
      ∃ C : ℝ, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ θ ∈ Θ, ∀ n : ℕ, 1 ≤ n →
          tvDist (((restrictedGeoMCMCKernel π
            (restrictedTransProposalDensity ξ (0.8 : ℝ) (0.2 : ℝ) Θ) T_inv Θ) ^ n) θ)
            (restrictedTargetMeasure π Θ) ≤ C * ρ ^ n := by
  let Lξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun θ ↦ WithLp.toLp 2 ![θ 0]
      map_add' := fun u v ↦ by ext j; fin_cases j; simp
      map_smul' := fun r v ↦ by ext j; fin_cases j; simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun j ↦ by
        fin_cases j; exact (EuclideanSpace.proj (0 : Fin 2)).continuous) }
  let L_T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun θ ↦ WithLp.toLp 2 ![θ 0, -θ 1]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ by
        fin_cases k
        · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.neg) }
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := coordBox ![-1, -1] ![1, 1]
  have hΘ_vol : volume Θ = 4 := by
    rw [volume_coordBox_eq, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  have hsurj : ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      Surjective (fderiv ℝ (⇑Lξ) θ) := fun θ _ y ↦ by
    rw [Lξ.fderiv]
    refine ⟨WithLp.toLp 2 ![y 0, 0], ?_⟩
    ext j; fin_cases j; rfl
  have hπ_int : ∫ _ in Θ, (1 / 4 : ℝ) ∂volume = 1 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hΘ_vol, ENNReal.toReal_ofNat]
    norm_num
  have hT_inv_eq : ∀ x, L_T (L_T x) = x := fun x ↦ by
    ext k; fin_cases k <;> simp [L_T]
  have hT_bij : Set.BijOn L_T Θ Θ := by
    refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ⟨L_T y, ?_, hT_inv_eq y⟩⟩
    · rw [mem_coordBox_iff] at hx ⊢
      intro k; fin_cases k
      · change x 0 ∈ Icc (-1 : ℝ) 1
        simpa only [Matrix.cons_val_zero] using hx 0
      · have h1 := hx 1
        change -x 1 ∈ Icc (-1 : ℝ) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] at h1 ⊢
        exact ⟨by linarith, by linarith⟩
    · calc x = L_T (L_T x) := (hT_inv_eq x).symm
        _ = L_T (L_T y) := congrArg L_T hxy
        _ = y := hT_inv_eq y
    · rw [mem_coordBox_iff] at hy ⊢
      intro k; fin_cases k
      · change y 0 ∈ Icc (-1 : ℝ) 1
        simpa only [Matrix.cons_val_zero] using hy 0
      · have h1 := hy 1
        change -y 1 ∈ Icc (-1 : ℝ) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] at h1 ⊢
        exact ⟨by linarith, by linarith⟩
  have hT_det : |LinearMap.det L_T.toLinearMap| = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hm : ∀ i j : Fin 2, LinearMap.toMatrix b b L_T.toLinearMap i j =
        (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0) := fun i j ↦ by
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [b, L_T]
    simp [hm]
  exact thm_geoergodic_gaussian isOpen_univ (subset_univ _) (isCompact_coordBox _ _)
    (hΘ_vol ▸ by norm_num) Lξ.contDiff.contDiffOn hsurj (by norm_num) (by norm_num)
    continuousOn_const (fun _ _ ↦ by norm_num) measurable_const hπ_int
    L_T.continuous.measurable L_T.continuous.measurable hT_bij (fun x _ ↦ hT_inv_eq x)
    (fun x _ ↦ hT_inv_eq x) (fun x _ ↦ L_T.hasFDerivAt.hasFDerivWithinAt) (fun _ _ ↦ hT_det)

private abbrev exPMMap : RationalCombinationMap 2 1 where
  num := ![X 0]
  den := ![1]

private abbrev exPMDom : Set (EuclideanSpace ℝ (Fin 2)) := coordBox ![1, 1] ![2, 2]

private abbrev exPMRange : Set (EuclideanSpace ℝ (Fin 1)) := exPMMap.eval '' exPMDom

private def exPMProj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun v := WithLp.toLp 2 ![v 0]
  map_add' u v := by ext j; fin_cases j; simp
  map_smul' r v := by ext j; fin_cases j; simp
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun j ↦ by
    fin_cases j; exact (EuclideanSpace.proj (0 : Fin 2)).continuous)

private lemma exPMMap_eval (θ : EuclideanSpace ℝ (Fin 2)) : exPMMap.eval θ = exPMProj θ := by
  ext j; fin_cases j; simp [exPMMap, exPMProj, RationalCombinationMap.eval_apply, evalPoly_apply]

private lemma exPMRange_eq : exPMRange = coordBox ![1] ![2] := by
  ext c
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [mem_coordBox_iff]
    intro j; fin_cases j
    rw [exPMMap_eval]
    exact (mem_coordBox_iff ![1, 1] ![2, 2] θ).mp hθ 0
  · intro hc
    have hc0 : 1 ≤ c 0 ∧ c 0 ≤ 2 := by
      simpa only [Matrix.cons_val_zero, mem_Icc] using (mem_coordBox_iff ![1] ![2] c).mp hc 0
    refine ⟨WithLp.toLp 2 ![c 0, 1], ?_, ?_⟩
    · rw [mem_coordBox_iff]
      intro k; fin_cases k <;> simp [hc0]
    · ext j; fin_cases j; rw [exPMMap_eval]; rfl

private lemma exPM_c_mem (c : ↥exPMRange) : 1 ≤ c.1 0 ∧ c.1 0 ≤ 2 := by
  simpa only [Matrix.cons_val_zero, mem_Icc] using
    (mem_coordBox_iff ![1] ![2] c.1).mp (exPMRange_eq ▸ c.2) 0

private lemma exPM_vol_univ :
    (volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) Set.univ = 1 := by
  have hmeas : MeasurableSet exPMRange := exPMRange_eq ▸ measurableSet_coordBox ![1] ![2]
  rw [comap_subtype_coe_apply hmeas, Subtype.coe_image_univ, exPMRange_eq, volume_coordBox_eq,
    Fin.prod_univ_one]
  simp; norm_num

private def exPMKernelFun (p : ↥exPMRange × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1.1 0, p.2]

private lemma measurable_exPMKernelFun : Measurable exPMKernelFun :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k
      · exact ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
          measurable_subtype_coe).comp measurable_fst
      · exact measurable_snd)

private def exPMFiberFun (c : ↥exPMRange) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c.1 0, t]

private lemma measurable_exPMFiberFun (c : ↥exPMRange) : Measurable (exPMFiberFun c) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
    fin_cases k
    · exact measurable_const
    · exact measurable_id)

private def exPMKernel : Kernel ↥exPMRange (EuclideanSpace ℝ (Fin 2)) :=
  (Kernel.id ×ₖ Kernel.const _ (TauCeti.Probability.uniformMeasure (1 : ℝ) 2)).map exPMKernelFun

private lemma isMarkovKernel_exPMKernel : IsMarkovKernel exPMKernel := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact Kernel.IsMarkovKernel.map _ measurable_exPMKernelFun

private lemma exPMKernel_apply (c : ↥exPMRange) :
    exPMKernel c = (TauCeti.Probability.uniformMeasure (1 : ℝ) 2).map (exPMFiberFun c) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [exPMKernel, Kernel.map_apply _ measurable_exPMKernelFun, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_exPMKernelFun measurable_prodMk_left]
  rfl

private def exPMWeight (_ : ↥exPMRange) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 1 (θ 0 + θ 1)

private lemma measurable_uncurry_exPMWeight : Measurable (Function.uncurry exPMWeight) :=
  measurable_const.max (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
    measurable_snd).add ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
    measurable_snd))

private lemma exPM_integral_weight (c : ↥exPMRange) :
    ∫ θ, exPMWeight c θ ∂(exPMKernel c) = c.1 0 + 3 / 2 := by
  rw [exPMKernel_apply c, integral_map (measurable_exPMFiberFun c).aemeasurable
    measurable_uncurry_exPMWeight.of_uncurry_left.aestronglyMeasurable]
  have hcongr : (fun t ↦ exPMWeight c (exPMFiberFun c t)) =ᵐ[
      TauCeti.Probability.uniformMeasure (1 : ℝ) 2] fun t ↦ c.1 0 + t := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    simp only [exPMWeight, exPMFiberFun, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact max_eq_right (by linarith [(exPM_c_mem c).1, ht.1])
  rw [integral_congr_ae hcongr]
  have hint_id : Integrable (fun t : ℝ ↦ t) (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [integral_add (integrable_const _) hint_id, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

private lemma exPM_integrable_sq (c : ↥exPMRange) :
    Integrable (fun θ ↦ exPMWeight c θ ^ 2) (exPMKernel c) := by
  rw [exPMKernel_apply c]
  refine (integrable_map_measure
    (measurable_uncurry_exPMWeight.of_uncurry_left.pow_const 2).aestronglyMeasurable
    (measurable_exPMFiberFun c).aemeasurable).mpr ?_
  refine Integrable.of_bound ((measurable_uncurry_exPMWeight.of_uncurry_left.pow_const 2).comp
    (measurable_exPMFiberFun c)).aestronglyMeasurable 16 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hbd : exPMWeight c (exPMFiberFun c t) ≤ 4 :=
    max_le (by norm_num) (by simp [exPMFiberFun]; linarith [(exPM_c_mem c).2, ht.2])
  have hnn : 0 ≤ exPMWeight c (exPMFiberFun c t) := le_trans zero_le_one (le_max_left _ _)
  nlinarith

private lemma exPM_integral_sq_le (c : ↥exPMRange) :
    ∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c) ≤ 16 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [exPMKernel_apply c, integral_map (measurable_exPMFiberFun c).aemeasurable
    (measurable_uncurry_exPMWeight.of_uncurry_left.pow_const 2).aestronglyMeasurable]
  calc ∫ t, exPMWeight c (exPMFiberFun c t) ^ 2
        ∂(TauCeti.Probability.uniformMeasure (1 : ℝ) 2)
      ≤ ∫ _ : ℝ, (16 : ℝ) ∂(TauCeti.Probability.uniformMeasure (1 : ℝ) 2) := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · exact (integrable_map_measure
            (measurable_uncurry_exPMWeight.of_uncurry_left.pow_const 2).aestronglyMeasurable
            (measurable_exPMFiberFun c).aemeasurable).mp (exPMKernel_apply c ▸ exPM_integrable_sq c)
        · filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
          have hbd : exPMWeight c (exPMFiberFun c t) ≤ 4 :=
            max_le (by norm_num) (by simp [exPMFiberFun]; linarith [(exPM_c_mem c).2, ht.2])
          have hnn : 0 ≤ exPMWeight c (exPMFiberFun c t) := le_trans zero_le_one (le_max_left _ _)
          nlinarith
    _ = 16 := by simp [probReal_univ]

private lemma exPM_resamplingConst_le (c : ↥exPMRange) :
    resamplingTVConst (c.1 0 + 3 / 2) (∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c)) ≤ 40 := by
  have hZ_ge : 5 / 2 ≤ c.1 0 + 3 / 2 := by linarith [(exPM_c_mem c).1]
  have hM2_le : ∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c) ≤ 16 := exPM_integral_sq_le c
  have hsqrt_le : Real.sqrt (∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c)) ≤ 4 :=
    (Real.sqrt_le_sqrt hM2_le).trans_eq (by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  rw [resamplingTVConst_apply]
  have h1 : 8 * Real.sqrt (∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c)) / (c.1 0 + 3 / 2) ≤
      8 * 4 / (5 / 2) :=
    div_le_div₀ (by positivity) (by gcongr) (by norm_num) hZ_ge
  have h2 : 8 * (∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c)) / (c.1 0 + 3 / 2) ^ 2 ≤
      8 * 16 / (5 / 2) ^ 2 :=
    div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by nlinarith)
  linarith

private lemma exPM_integrable_tildePiC :
    Integrable (fun c : ↥exPMRange ↦ c.1 0 + 3 / 2)
      (volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) := by
  have : IsFiniteMeasure (volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) :=
    ⟨by rw [exPM_vol_univ]; exact ENNReal.one_lt_top⟩
  refine Integrable.of_bound
    (((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_subtype_coe).add
      measurable_const).aestronglyMeasurable (7 / 2) (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(exPM_c_mem c).1])]
  linarith [(exPM_c_mem c).2]

private lemma exPM_pos_integral_tildePiC :
    0 < ∫ c : ↥exPMRange, (c.1 0 + 3 / 2)
      ∂(volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) := by
  have : IsFiniteMeasure (volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) :=
    ⟨by rw [exPM_vol_univ]; exact ENNReal.one_lt_top⟩
  calc (0 : ℝ) < 5 / 2 := by norm_num
    _ = ∫ _ : ↥exPMRange, (5 / 2 : ℝ)
          ∂(volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) := by
        rw [integral_const, smul_eq_mul, Measure.real, exPM_vol_univ, ENNReal.toReal_one, one_mul]
    _ ≤ ∫ c : ↥exPMRange, (c.1 0 + 3 / 2)
          ∂(volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))) :=
        integral_mono (integrable_const _) exPM_integrable_tildePiC fun c ↦ by
          linarith [(exPM_c_mem c).1]

/-- Joint-satisfiability witness inhabiting `PseudoMarginalAssumptions 2 1 2 (ℝ^2)` on
`Θ = [1, 2]^2`, `ξ(θ₀, θ₁) = θ₀`, uniform `[1, 2]` fiber sampling, `w(c, θ) = max 1 (θ₀ + θ₁)`,
`tildePiC c = c₀ + 3 / 2`, and `proposalDensity ≡ 1`. -/
def examplePseudoMarginalAssumptions :
    PseudoMarginalAssumptions 2 1 2 (EuclideanSpace ℝ (Fin 2)) where
  admissible := exPMDom
  isCompact_admissible := isCompact_coordBox _ _
  isConnected_admissible := (convex_coordBox ![1, 1] ![2, 2]).isConnected
    ⟨WithLp.toLp 2 ![1, 1], (mem_coordBox_iff _ _ _).mpr fun j ↦ by fin_cases j <;> simp⟩
  rationalMap := exPMMap
  subset_regularDomain := fun _ _ j ↦ by fin_cases j; simp [evalPoly_apply]
  ae_surjective_fderiv := ae_of_all _ fun θ y ↦ by
    have hξ : exPMMap.eval = ⇑exPMProj := funext exPMMap_eval
    rw [hξ, exPMProj.fderiv]
    refine ⟨WithLp.toLp 2 ![y 0, 0], ?_⟩
    ext j; fin_cases j; rfl
  pos_volume_range := by
    rw [show exPMMap.eval '' exPMDom = exPMRange from rfl, exPMRange_eq, volume_coordBox_eq,
      Fin.prod_univ_one]
    simp
  pos_sampleCount := by norm_num
  fiberKernel := exPMKernel
  isMarkovKernel_fiberKernel := isMarkovKernel_exPMKernel
  weight := exPMWeight
  measurable_uncurry_weight := measurable_uncurry_exPMWeight
  pos_weight := fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  memLp_weight := fun c ↦ by
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 2) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    rw [exPMKernel_apply c, memLp_map_measure_iff
      measurable_uncurry_exPMWeight.of_uncurry_left.aestronglyMeasurable
      (measurable_exPMFiberFun c).aemeasurable]
    refine MemLp.of_bound (measurable_uncurry_exPMWeight.of_uncurry_left.comp
      (measurable_exPMFiberFun c)).aestronglyMeasurable 4 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
    rw [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    exact max_le (by norm_num) (by simp [exPMFiberFun]; linarith [(exPM_c_mem c).2, ht.2])
  tildePiC := fun c ↦ c.1 0 + 3 / 2
  measurable_tildePiC :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_subtype_coe).add
      measurable_const
  unbiased_tildePiC := exPM_integral_weight
  integrable_tildePiC := exPM_integrable_tildePiC
  pos_integral_tildePiC := exPM_pos_integral_tildePiC
  integrable_resamplingConst := by
    let μ_C := volume.comap ((↑) : ↥exPMRange → EuclideanSpace ℝ (Fin 1))
    let tildePiC : ↥exPMRange → ℝ := fun c ↦ c.1 0 + 3 / 2
    have htilde_meas : Measurable tildePiC :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_subtype_coe).add
        measurable_const
    have htilde_nn : ∀ᵐ c ∂μ_C, 0 ≤ tildePiC c :=
      ae_of_all _ fun c ↦ by dsimp only [tildePiC]; linarith [(exPM_c_mem c).1]
    have : IsProbabilityMeasure (marginalTargetMeasure μ_C tildePiC) :=
      isProbabilityMeasure_marginalTargetMeasure htilde_nn exPM_integrable_tildePiC
        exPM_pos_integral_tildePiC
    have : IsMarkovKernel exPMKernel := isMarkovKernel_exPMKernel
    have h2_meas : Measurable fun c : ↥exPMRange ↦
        ∫ θ : EuclideanSpace ℝ (Fin 2), exPMWeight c θ ^ 2 ∂(exPMKernel c) := by
      have heq : (fun c : ↥exPMRange ↦
          ∫ θ : EuclideanSpace ℝ (Fin 2), exPMWeight c θ ^ 2 ∂(exPMKernel c)) =
          fun c ↦ (∫⁻ θ : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal (exPMWeight c θ ^ 2) ∂(exPMKernel c)).toReal := by
        ext c
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          (exPM_integrable_sq c).aestronglyMeasurable
      rw [heq]
      have hm : Measurable (Function.uncurry fun (c : ↥exPMRange)
          (θ : EuclideanSpace ℝ (Fin 2)) ↦ ENNReal.ofReal (exPMWeight c θ ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_uncurry_exPMWeight.pow_const 2)
      exact hm.lintegral_kernel_prod_right.ennreal_toReal
    have hconst_meas : Measurable fun c : ↥exPMRange ↦ resamplingTVConst (tildePiC c)
        (∫ θ : EuclideanSpace ℝ (Fin 2), exPMWeight c θ ^ 2 ∂(exPMKernel c)) := by
      simp_rw [resamplingTVConst_apply]
      exact (((measurable_const.mul h2_meas.sqrt).div htilde_meas).add
        ((measurable_const.mul h2_meas).div (htilde_meas.pow_const 2)))
    refine Integrable.of_bound hconst_meas.aestronglyMeasurable 40 (ae_of_all _ fun c ↦ ?_)
    have hnn := resamplingTVConst_nonneg (Z := c.1 0 + 3 / 2)
      (M2 := ∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c))
      (by linarith [(exPM_c_mem c).1]) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact exPM_resamplingConst_le c
  proposalDensity := fun _ _ ↦ 1
  measurable_uncurry_proposal := measurable_const
  pos_proposal := fun _ _ ↦ zero_lt_one
  lintegral_proposal_eq_one := fun _ ↦ by rw [ENNReal.ofReal_one, lintegral_one, exPM_vol_univ]

private lemma exPM_resamplingConst_integral_le (c : ↥exPMRange) :
    resamplingTVConst (∫ θ, exPMWeight c θ ∂(exPMKernel c))
      (∫ θ, exPMWeight c θ ^ 2 ∂(exPMKernel c)) ≤ 40 := by
  rw [exPM_integral_weight c]
  exact exPM_resamplingConst_le c

/-- Joint verification that `examplePseudoMarginalAssumptions` satisfies both
`PseudoMarginalAssumptions.convergence_summary` and `thm_uniformlyRegular_foliation_ergodic`
with uniform singular value lower bound `δ = 1` and resampling constant bound `C_δ = 40`. -/
theorem examplePseudoMarginal_convergence_and_ergodic :
    let M := examplePseudoMarginalAssumptions
    have : IsMarkovKernel M.fiberKernel := M.isMarkovKernel_fiberKernel
    have : SigmaFinite M.rangeRefMeasure := M.sigmaFinite_rangeRefMeasure
    let κ := pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel 2 M.weight M.proposalDensity
    have : IsMarkovKernel κ := isMarkovKernel_pseudoMarginalKernel M.rangeRefMeasure M.fiberKernel 2
      M.measurable_uncurry_weight M.measurable_uncurry_proposal
      (fun c ↦ M.rangeRefMeasure_def ▸ M.lintegral_proposal_eq_one c)
    let piHat := pseudoMarginalTarget M.rangeRefMeasure M.fiberKernel 2 M.weight
    let π_C := marginalTargetMeasure M.rangeRefMeasure M.tildePiC
    let π_full := fullTargetMeasure M.rangeRefMeasure M.fiberKernel M.tildePiC
      M.measurable_uncurry_weight
    (IsMarkovKernel κ ∧ κ.IsReversible piHat ∧ κ.Invariant piHat ∧
      κ.IsHarrisRecurrent piHat ∧ piHat.map Prod.fst = π_C ∧
      (∀ x₀, Tendsto (fun k : ℕ ↦ tvDist ((κ ^ k : Kernel _ _) x₀) piHat) atTop (𝓝 0)) ∧
      (tvDist (resampledMarginalLaw M.fiberKernel 2 M.measurable_uncurry_weight π_C) π_full ≤
        (1 / Real.sqrt 2) *
          ∫ c, resamplingTVConst (M.tildePiC c)
            (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)) ∂π_C) ∧
      (∀ (ρ₀ : Measure (↥(M.rationalMap.eval '' M.admissible) ×
          (Fin 2 → EuclideanSpace ℝ (Fin 2)))) [IsProbabilityMeasure ρ₀],
        Tendsto (fun k : ℕ ↦ tvDist
          (reconstructedChainLaw M.rangeRefMeasure M.fiberKernel 2 M.measurable_uncurry_weight
            M.proposalDensity ρ₀ k) π_full) atTop (𝓝 0))) ∧
    (∀ θ ∈ M.admissible,
      Surjective (fderiv ℝ M.rationalMap.eval θ) ∧
        (1 : ℝ) ^ 1 ≤ coareaJacobian M.rationalMap.eval θ) ∧
    ∃ M₀ > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      let κ_C := mhKernel M.rangeRefMeasure (fun c ↦ ENNReal.ofReal (M.tildePiC c))
        (fun c c' ↦ ENNReal.ofReal (M.proposalDensity c c'))
      have : IsMarkovKernel κ_C := isMarkovKernel_mhKernel M.rangeRefMeasure
        (ENNReal.measurable_ofReal.comp M.measurable_tildePiC)
        (ENNReal.measurable_ofReal.comp M.measurable_uncurry_proposal) M.lintegral_proposal_eq_one
      ∀ (ρ₀ : Measure ↥(M.rationalMap.eval '' M.admissible)) [IsProbabilityMeasure ρ₀] (k : ℕ),
        tvDist ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀) π_C ≤ M₀ * ρ ^ k ∧
        tvDist (resampledMarginalLaw M.fiberKernel 2 M.measurable_uncurry_weight
          ((κ_C ^ k : Kernel _ _) ∘ₘ ρ₀)) π_full ≤ M₀ * ρ ^ k + 40 / Real.sqrt 2 := by
  let M := examplePseudoMarginalAssumptions
  have hσ : ∀ θ ∈ M.admissible, ∀ u : EuclideanSpace ℝ (Fin 1),
      (1 : ℝ) * ‖u‖ ≤ ‖(fderiv ℝ M.rationalMap.eval θ).adjoint u‖ := by
    intro θ _ u
    have hξ : M.rationalMap.eval = ⇑exPMProj := funext exPMMap_eval
    rw [hξ, exPMProj.fderiv]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u 0, 0]
    have hv_norm : ‖v‖ = ‖u‖ := by simp [EuclideanSpace.norm_eq, v]
    have hLv : exPMProj v = u := by ext j; fin_cases j; rfl
    have hinner : ‖u‖ ^ 2 = ⟪exPMProj.adjoint u, v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq u, ContinuousLinearMap.adjoint_inner_left, hLv]
    have hle : ‖u‖ ^ 2 ≤ ‖exPMProj.adjoint u‖ * ‖u‖ := by
      rw [hinner, ← hv_norm]; exact real_inner_le_norm _ _
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
    · rw [← hu0, mul_zero]; exact norm_nonneg _
    · rw [one_mul]; exact le_of_mul_le_mul_right (by simpa [sq] using hle) hupos
  have hC_unif : ∀ c, resamplingTVConst (∫ θ, M.weight c θ ∂(M.fiberKernel c))
      (∫ θ, M.weight c θ ^ 2 ∂(M.fiberKernel c)) ≤ 40 :=
    exPM_resamplingConst_integral_le
  have hπ_cont : Continuous M.tildePiC :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val).add continuous_const
  have hπ_pos : ∀ c, 0 < M.tildePiC c := fun c ↦ by
    dsimp only [M, examplePseudoMarginalAssumptions]
    linarith [(exPM_c_mem c).1]
  exact ⟨M.convergence_summary,
    thm_uniformlyRegular_foliation_ergodic M one_pos hσ hC_unif hπ_cont hπ_pos continuous_const⟩

end SatisfiabilityWitnesses

end Papers.arxiv_2607_13243

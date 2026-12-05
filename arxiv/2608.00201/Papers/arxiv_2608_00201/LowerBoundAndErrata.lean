module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00201.AdaptiveCramerRao

import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2608_00201.ModelBounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unconditional Adaptive Multivariate Van Trees Lower Bound for MCAT

Building on `Papers.«arxiv-2608.00201».AdaptiveLikelihood` and
`Papers.«arxiv-2608.00201».AdaptiveCramerRao`, this module establishes the unconditional
finite-sample multivariate Bayesian Cramér–Rao / van Trees inequality and the repaired local
asymptotic minimax version of Theorem 4.1(2) and Remark 4.3 of
`main.tex`:

1. **Multivariate Integration by Parts under the Product Cosine-Squared Prior**:
   `integral_fderiv_m2plCosinePrior` lifts the 1D integration-by-parts identity to product measures
   on `EuclideanSpace ℝ ι`.
2. **Unconditional Finite-Sample Multivariate Van Trees Inequality**:
   `vanTrees_wmse_le_bayesian` proves for **every** estimator
   `θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)` (zero unbiasedness assumptions)
   and **every** adaptive selection rule `rule` that
   `(Φ_{1, δ}(M_star⁻¹))² ≤ (∫ WMSE_δ dλ) *`
   `(∫ tr(W_δ² M_star⁻¹ E_θ[Λ_T(θ)] M_star⁻¹) dλ + (4 / ε²) tr(W_δ² M_star⁻²))`.
3. **Repaired Local Asymptotic Minimax Theorem 4.1(2)**:
   `repaired_thm_optimality_lowerBound_vanTrees` chooses `ε_r = T_r^{-1/4}` and applies the KKT
   trace bound at `M_star` together with uniform Lipschitz continuity of `m2plItemInfo` to prove
   `m2plSimplexOptVal α b δ θ_star ≤ liminf_{r → ∞} sSup_{θ ∈ Θ ∩ closedBall θ_star η} T_r · WMSE_δ`
   for every `η > 0`, every adaptive selection rule sequence, and every estimator sequence.

## Main declarations

- `Papers.«arxiv-2608.00201».vanTrees_wmse_le_bayesian`: unconditional finite-sample multivariate
  Bayesian Cramér–Rao / van Trees inequality under `m2plCosinePrior θ_star ε`.
- `Papers.«arxiv-2608.00201».repaired_thm_optimality_lowerBound_vanTrees`: unconditional local
asymptotic
  minimax lower bound repairing `\label{thm:optimality}`(2) and `\label{rem:unbiased}`.

## Source correspondence

- `main.tex` (`arXiv:2608.00201v1`):
  - `\label{thm:optimality}`(2), `\label{eq:lowerbound}`, `\label{rem:unbiased}`

## Formalization notes

- Replaces the vacuous finite-sample unbiasedness hypothesis of `\label{thm:optimality}`(2)
  (refuted in `Papers.«arxiv-2608.00201».not_exists_unbiased_m2plEstimator_of_nonempty_interior`)
  with the
  unconditional local asymptotic minimax lower bound `repaired_thm_optimality_lowerBound_vanTrees`,
  which holds for all estimators (including the finite-sample biased MLE) and all adaptive rules.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

section VanTrees

private lemma continuous_m2plAdaptiveProb {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (rule : (k : ℕ) → (Fin k → Bool) → J)
    (T : ℕ) (y : Fin T → Bool) :
    Continuous (fun θ ↦ m2plAdaptiveProb α b rule T θ y) := by
  classical
  have hprod : ∀ s : Finset (Fin T), Continuous (fun θ : EuclideanSpace ℝ ι ↦
      ∏ k ∈ s, m2plDensity α b (adaptiveItem rule k y) θ (y k)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (continuous_m2plDensity α b _ (y a)).mul ih
  exact hprod Finset.univ

private lemma continuous_m2plAdaptiveScore {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (rule : (k : ℕ) → (Fin k → Bool) → J)
    (T : ℕ) (y : Fin T → Bool) :
    Continuous (fun θ ↦ m2plAdaptiveScore α b rule T θ y) := by
  refine continuous_finsetSum _ fun s _ ↦ ?_
  exact (continuous_const.sub (continuous_m2plProb α b _)).smul continuous_const

/-- Coordinate partial integration by parts under the product cosine-squared prior
`m2plCosinePrior θ_star ε`: for any `C¹` function `g : EuclideanSpace ℝ ι → ℝ`,
`∫ θ, (g' θ e_i) ∂λ = -∫ θ, g θ * m2plCosinePriorScore1D (θ_star i) ε (θ i) ∂λ`. -/
private lemma integral_fderiv_m2plCosinePrior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ_star : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ ι → ℝ} {g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (hg : ∀ θ, HasFDerivAt g (g' θ) θ) (hg'_cont : Continuous g') (i : ι) :
    ∫ θ, g' θ (WithLp.toLp 2 (Pi.single i (1 : ℝ))) ∂(m2plCosinePrior θ_star ε) =
      -∫ θ, g θ * m2plCosinePriorScore1D (θ_star i) ε (θ i) ∂(m2plCosinePrior θ_star ε) := by
  have _ : ∀ k : ι, IsProbabilityMeasure (m2plCosinePrior1DMeasure (θ_star k) ε) :=
    fun k ↦ isProbabilityMeasure_m2plCosinePrior1DMeasure (θ_star k) hε
  let μ_i : ι → Measure ℝ := fun k ↦ m2plCosinePrior1DMeasure (θ_star k) ε
  let e_i : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  have hcont_g' : Continuous (fun θ : EuclideanSpace ℝ ι ↦ g' θ e_i) :=
    (continuous_eval_const e_i).comp hg'_cont
  have hmeas_sc : Measurable (fun θ : EuclideanSpace ℝ ι ↦
      g θ * m2plCosinePriorScore1D (θ_star i) ε (θ i)) :=
    hg_cont.measurable.mul
      ((measurable_m2plCosinePriorScore1D (θ_star i) ε).comp
        (PiLp.continuous_apply 2 _ i).measurable)
  rw [m2plCosinePrior_def,
    integral_map hmeas_toLp.aemeasurable hcont_g'.aestronglyMeasurable,
    integral_map hmeas_toLp.aemeasurable hmeas_sc.aestronglyMeasurable]
  let p : ι → Prop := fun k ↦ k = i
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let mp := measurePreserving_piEquivPiSubtypeProd μ_i p
  let _ : Unique {k : ι // p k} := ⟨⟨⟨i, rfl⟩⟩, fun ⟨k, hk⟩ ↦ Subtype.ext hk⟩
  let eSingle : ({k : ι // p k} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : {k // p k} ↦ ℝ)
  have hpi_eq : @Measure.pi {k : ι // p k} (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun k ↦ μ_i k.1) =
      @Measure.pi {k : ι // p k} (fun _ ↦ ℝ) (Fintype.subtypeEq i) _ (fun k ↦ μ_i k.1) := by
    congr 1; exact Subsingleton.elim _ _
  have hmp1 : MeasurePreserving eSingle
      (@Measure.pi {k : ι // p k} (fun _ ↦ ℝ) (Subtype.fintype p) _ (fun k ↦ μ_i k.1)) (μ_i i) := by
    rw [hpi_eq]
    exact measurePreserving_piUnique (fun k : {k // p k} ↦ μ_i k.1)
  let eAll : (ι → ℝ) ≃ᵐ ℝ × ({k : ι // ¬ p k} → ℝ) :=
    eSplit.trans (eSingle.prodCongr (MeasurableEquiv.refl _))
  have hmpAll : MeasurePreserving eAll (Measure.pi μ_i)
      ((μ_i i).prod (Measure.pi fun k : {k // ¬ p k} ↦ μ_i k.1)) :=
    (hmp1.prod (MeasurePreserving.id _)).comp mp
  let ν_rest : Measure ({k : ι // ¬ p k} → ℝ) := Measure.pi fun k : {k // ¬ p k} ↦ μ_i k.1
  have _ : IsProbabilityMeasure ν_rest := Measure.pi.instIsProbabilityMeasure _
  have heAll_symm_apply : ∀ (x : ℝ) (r : {k : ι // ¬ p k} → ℝ) (k : ι),
      eAll.symm (x, r) k = if h : k = i then x else r ⟨k, h⟩ := fun x r k ↦ by
    change eSplit.symm (eSingle.symm x, r) k = _
    by_cases hk : k = i
    · subst hk
      simp [eSplit, eSingle, p]
    · simp [eSplit, eSingle, p, hk]
  have hinv_update : ∀ (x : ℝ) (r : {k : ι // ¬ p k} → ℝ),
      eAll.symm (x, r) = Function.update (eAll.symm (0, r)) i x := fun x r ↦ by
    ext k; rw [heAll_symm_apply]
    by_cases hk : k = i
    · subst hk; simp [Function.update]
    · simp [Function.update, hk, heAll_symm_apply]
  have hinv_cont : Continuous eAll.symm := by
    refine continuous_pi fun k ↦ ?_
    have heq : (fun z : ℝ × ({j : ι // ¬ p j} → ℝ) ↦ eAll.symm z k) =
        fun z ↦ if h : k = i then z.1 else z.2 ⟨k, h⟩ := funext fun ⟨x, r⟩ ↦ heAll_symm_apply x r k
    rw [heq]
    by_cases hk : k = i
    · simp only [hk, dite_true]; exact continuous_fst
    · simp only [hk, dite_false]
      exact (continuous_apply (⟨k, hk⟩ : {j // ¬ p j})).comp continuous_snd
  let K_prod : Set (ℝ × ({k : ι // ¬ p k} → ℝ)) :=
    Set.Icc (θ_star i - ε * Real.pi / 2) (θ_star i + ε * Real.pi / 2) ×ˢ
      Set.univ.pi fun k ↦ Set.Icc (θ_star k.1 - ε * Real.pi / 2) (θ_star k.1 + ε * Real.pi / 2)
  have hK_cpt : IsCompact K_prod :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK_ae : ∀ᵐ z ∂((μ_i i).prod ν_rest), z ∈ K_prod := by
    have hae1 : ∀ᵐ x ∂(μ_i i), x ∈ Set.Icc (θ_star i - ε * Real.pi / 2)
        (θ_star i + ε * Real.pi / 2) :=
      (m2plCosinePrior1D_ae_mem_Icc (θ_star i) ε).mono fun x hx ↦ by
        have h := abs_le.mp hx; exact ⟨by linarith, by linarith⟩
    have hae2 : ∀ᵐ r ∂ν_rest, r ∈ Set.univ.pi fun k : {k // ¬ p k} ↦
        Set.Icc (θ_star k.1 - ε * Real.pi / 2) (θ_star k.1 + ε * Real.pi / 2) := by
      have hall : ∀ k : {k // ¬ p k}, (μ_i k.1)
          ((Set.Icc (θ_star k.1 - ε * Real.pi / 2) (θ_star k.1 + ε * Real.pi / 2))ᶜ) = 0 :=
        fun k ↦ ae_iff.mp ((m2plCosinePrior1D_ae_mem_Icc (θ_star k.1) ε).mono fun x hx ↦ by
          have h := abs_le.mp hx; exact ⟨by linarith, by linarith⟩)
      have hmeas_pi : MeasurableSet (Set.univ.pi fun k : {k // ¬ p k} ↦
          Set.Icc (θ_star k.1 - ε * Real.pi / 2) (θ_star k.1 + ε * Real.pi / 2)) :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have h1 : ν_rest (Set.univ.pi fun k : {k // ¬ p k} ↦
          Set.Icc (θ_star k.1 - ε * Real.pi / 2) (θ_star k.1 + ε * Real.pi / 2)) = 1 := by
        rw [Measure.pi_pi]
        exact Finset.prod_eq_one fun k _ ↦
          (prob_compl_eq_zero_iff (μ := μ_i k.1) measurableSet_Icc).mp (hall k)
      exact ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_pi).mpr h1)
    exact (Measure.ae_prod_iff_ae_ae (hK_cpt.isClosed.measurableSet)).mpr <|
      hae1.mono fun x hx ↦ hae2.mono fun r hr ↦ ⟨hx, hr⟩
  obtain ⟨B_g, hB_g⟩ := (hK_cpt.image (hg_cont.comp ((PiLp.continuous_toLp 2 _).comp hinv_cont)))
    |>.isBounded.exists_norm_le
  obtain ⟨B_g', hB_g'⟩ := (hK_cpt.image (hcont_g'.comp ((PiLp.continuous_toLp 2 _).comp hinv_cont)))
    |>.isBounded.exists_norm_le
  have hint_L : Integrable (fun z : ℝ × ({k // ¬ p k} → ℝ) ↦
      g' (WithLp.toLp 2 (eAll.symm z)) e_i) ((μ_i i).prod ν_rest) := by
    refine Integrable.of_bound
      ((hcont_g'.comp ((PiLp.continuous_toLp 2 _).comp hinv_cont)).aestronglyMeasurable)
      (max B_g' 0) ?_
    filter_upwards [hK_ae] with z hz
    exact (hB_g' _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hint_R : Integrable (fun z : ℝ × ({k // ¬ p k} → ℝ) ↦
      g (WithLp.toLp 2 (eAll.symm z)) * m2plCosinePriorScore1D (θ_star i) ε z.1)
      ((μ_i i).prod ν_rest) := by
    have hsc_int : Integrable (fun z : ℝ × ({k // ¬ p k} → ℝ) ↦
        max B_g 0 * |m2plCosinePriorScore1D (θ_star i) ε z.1|) ((μ_i i).prod ν_rest) :=
      ((integrable_m2plCosinePriorScore1D (c := θ_star i) hε).abs.const_mul (max B_g 0)).comp_fst _
    have hmeas_R : AEStronglyMeasurable (fun z : ℝ × ({k // ¬ p k} → ℝ) ↦
        g (WithLp.toLp 2 (eAll.symm z)) * m2plCosinePriorScore1D (θ_star i) ε z.1)
        ((μ_i i).prod ν_rest) :=
      ((hg_cont.comp ((PiLp.continuous_toLp 2 _).comp hinv_cont)).measurable.mul
        ((measurable_m2plCosinePriorScore1D (θ_star i) ε).comp measurable_fst)).aestronglyMeasurable
    refine hsc_int.mono' hmeas_R ?_
    filter_upwards [hK_ae] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((hB_g _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
  have hcomp_L := hmpAll.symm.integral_comp' (g := fun x : ι → ℝ ↦ g' (WithLp.toLp 2 x) e_i)
  have hcomp_R := hmpAll.symm.integral_comp'
    (g := fun x : ι → ℝ ↦ g (WithLp.toLp 2 x) * m2plCosinePriorScore1D (θ_star i) ε (x i))
  have hxi : ∀ z : ℝ × ({k // ¬ p k} → ℝ), (eAll.symm z) i = z.1 := fun ⟨x, r⟩ ↦ by
    rw [heAll_symm_apply]; simp
  simp_rw [hxi] at hcomp_R
  rw [← hcomp_L, ← hcomp_R, integral_prod_symm _ hint_L, integral_prod_symm _ hint_R,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  let γ : ℝ → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 (eAll.symm (x, r))
  have hγ_deriv : ∀ x : ℝ, HasDerivAt γ e_i x := fun x ↦ by
    have heq_γ : γ = fun u ↦ WithLp.toLp 2 (eAll.symm (0, r)) + u • e_i := by
      ext u k
      change eAll.symm (u, r) k = eAll.symm (0, r) k + u * (Pi.single (M := fun _ : ι ↦ ℝ) i 1 k)
      rw [hinv_update u r]
      by_cases hk : k = i
      · subst hk; simp [Function.update, hxi (0, r)]
      · simp [Function.update, hk]
    rw [heq_γ]
    simpa only [one_smul, id_eq] using ((hasDerivAt_id x).smul_const e_i).const_add _
  have hslice := integral_f_mul_m2plCosinePriorScore1D (c := θ_star i) hε
    (f := fun x ↦ g (γ x)) (f' := fun x ↦ g' (γ x) e_i)
    (fun x ↦ (hg (γ x)).comp_hasDerivAt x (hγ_deriv x))
    (hcont_g'.comp ((PiLp.continuous_toLp 2 _).comp
      (hinv_cont.comp (continuous_id.prodMk continuous_const))))
  linarith

/-- **Unconditional Finite-Sample Multivariate Van Trees Inequality (`vanTrees_wmse_le_bayesian`)**:
For **every** estimator `θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)` (with
zero unbiasedness assumptions), any adaptive rule `rule`, any `0 ≤ δ`, any `0 < ε`, and any
positive-definite matrix `M_star`:
`(Φ_{1, δ}(M_star⁻¹))² ≤
  (∫ θ, m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ ∂λ) *
  (∫ θ, tr(W_δ² * M_star⁻¹ * E_θ[Λ_T(θ)] * M_star⁻¹) ∂λ +
    (4 / ε²) * tr(W_δ² * M_star⁻¹ * M_star⁻¹))`,
where `λ = m2plCosinePrior θ_star ε`. -/
theorem vanTrees_wmse_le_bayesian {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (rule : (k : ℕ) → (Fin k → Bool) → J) (T : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hε : 0 < ε)
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hM_pd : M_star.PosDef)
    (θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    let lam := m2plCosinePrior θ_star ε
    (weightedAOptCriterion δ M_star⁻¹) ^ 2 ≤
      (∫ θ, m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ ∂lam) *
      ((∫ θ, (weightSqDiag d_I d_N δ * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
          M_star⁻¹)).trace ∂lam) +
        (4 / ε ^ 2) * (weightSqDiag d_I d_N δ * (M_star⁻¹ * M_star⁻¹)).trace) := by
  intro lam
  have _ : IsProbabilityMeasure lam := isProbabilityMeasure_m2plCosinePrior θ_star hε
  let ι := Fin d_I ⊕ Fin d_N
  let W : Matrix ι ι ℝ := weightDiag d_I d_N δ
  let W2 : Matrix ι ι ℝ := weightSqDiag d_I d_N δ
  have hW_mul : W * W = W2 := weightDiag_mul_weightDiag hδ0
  have hW_symm : Wᵀ = W := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (weightDiag_isHermitian d_I d_N δ).eq
  have hMinv_symm : (M_star⁻¹)ᵀ = M_star⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_pd.inv.isHermitian.eq
  set R : ℝ := Real.sqrt (Fintype.card ι : ℝ) * (ε * Real.pi / 2)
  have hK_ae : ∀ᵐ θ ∂lam, θ ∈ Metric.closedBall θ_star R :=
    ae_mem_closedBall_m2plCosinePrior θ_star hε
  have hK_cpt : IsCompact (Metric.closedBall θ_star R) := isCompact_closedBall θ_star R
  have hcont_int : ∀ f : EuclideanSpace ℝ ι → ℝ, Continuous f → Integrable f lam := fun f hf ↦ by
    obtain ⟨B, hB⟩ := (hK_cpt.image hf).isBounded.exists_norm_le
    refine Integrable.of_bound hf.aestronglyMeasurable (max B 0) ?_
    filter_upwards [hK_ae] with θ hθ
    exact (hB _ ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)
  let ρ_sc : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun θ ↦ WithLp.toLp 2 fun i : ι ↦ m2plCosinePriorScore1D (θ_star i) ε (θ i)
  let U : EuclideanSpace ℝ ι → (Fin T → Bool) → EuclideanSpace ℝ ι :=
    fun θ y ↦ W.toEuclideanLin (θ_hat y - θ)
  let V : EuclideanSpace ℝ ι → (Fin T → Bool) → EuclideanSpace ℝ ι :=
    fun θ y ↦ (W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ y + ρ_sc θ)
  have hU_sq : ∀ θ, ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ‖U θ y‖ ^ 2 =
      m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ := fun θ ↦ by
    have _ := isProbabilityMeasure_m2plAdaptiveLaw α b rule T θ
    rw [m2plWMSE_eq_integral_inner_weightSqDiag, integral_m2plAdaptiveLaw]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul]; congr 1
    have hsym : W.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (weightDiag_isHermitian d_I d_N δ)
    change ‖W.toEuclideanLin (θ_hat y - θ)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, hsym (θ_hat y - θ) (W.toEuclideanLin (θ_hat y - θ))]
    have hcomp : W.toEuclideanLin (W.toEuclideanLin (θ_hat y - θ)) =
        W2.toEuclideanLin (θ_hat y - θ) := by
      ext i
      change (W *ᵥ (W *ᵥ (θ_hat y - θ).ofLp)) i = (W2 *ᵥ (θ_hat y - θ).ofLp) i
      rw [Matrix.mulVec_mulVec, hW_mul]
    rw [hcomp]
  have hρ_int_coord : ∀ i j : ι,
      Integrable (fun θ : EuclideanSpace ℝ ι ↦ ρ_sc θ i * ρ_sc θ j) lam ∧
      ∫ θ, ρ_sc θ i * ρ_sc θ j ∂lam = if i = j then 4 / ε ^ 2 else 0 := fun i j ↦ by
    have _ : ∀ k : ι, IsProbabilityMeasure (m2plCosinePrior1DMeasure (θ_star k) ε) :=
      fun k ↦ isProbabilityMeasure_m2plCosinePrior1DMeasure (θ_star k) hε
    let μ_i : ι → Measure ℝ := fun k ↦ m2plCosinePrior1DMeasure (θ_star k) ε
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
    have hm_ij : Measurable (fun θ : EuclideanSpace ℝ ι ↦ ρ_sc θ i * ρ_sc θ j) :=
      ((measurable_m2plCosinePriorScore1D (θ_star i) ε).comp
        (PiLp.continuous_apply 2 _ i).measurable).mul
        ((measurable_m2plCosinePriorScore1D (θ_star j) ε).comp
          (PiLp.continuous_apply 2 _ j).measurable)
    by_cases hij : i = j
    · subst hij
      let f_diag : ι → ℝ → ℝ := fun k x ↦
        if k = i then m2plCosinePriorScore1D (θ_star k) ε x ^ 2 else 1
      have hprod_f : (fun x : ι → ℝ ↦
            m2plCosinePriorScore1D (θ_star i) ε (x i) *
              m2plCosinePriorScore1D (θ_star i) ε (x i)) =
          fun x ↦ ∏ k : ι, f_diag k (x k) := by ext x; simp [f_diag, sq]
      have hint_pi : Integrable (fun x : ι → ℝ ↦
            m2plCosinePriorScore1D (θ_star i) ε (x i) *
              m2plCosinePriorScore1D (θ_star i) ε (x i)) (Measure.pi μ_i) := by
        rw [hprod_f]
        refine Integrable.fintype_prod_dep (f := f_diag) fun k ↦ ?_
        by_cases hk : k = i
        · subst hk; simpa [f_diag] using integrable_m2plCosinePriorScore1D_sq (c := θ_star k) hε
        · simp [f_diag, hk]
      have hint_lam : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ρ_sc θ i * ρ_sc θ i) lam := by
        rw [show lam = (Measure.pi μ_i).map (WithLp.toLp 2) from rfl,
          integrable_map_measure hm_ij.aestronglyMeasurable hmeas_toLp.aemeasurable]
        exact hint_pi
      refine ⟨hint_lam, ?_⟩
      rw [show lam = (Measure.pi μ_i).map (WithLp.toLp 2) from rfl,
        integral_map hmeas_toLp.aemeasurable hm_ij.aestronglyMeasurable]
      change ∫ x : ι → ℝ, m2plCosinePriorScore1D (θ_star i) ε (x i) *
          m2plCosinePriorScore1D (θ_star i) ε (x i) ∂(Measure.pi μ_i) = _
      rw [hprod_f, integral_fintype_prod_eq_prod f_diag]
      have h1 : ∀ k : ι, ∫ x, f_diag k x ∂(μ_i k) = if k = i then 4 / ε ^ 2 else 1 := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simpa [f_diag] using integral_m2plCosinePriorScore1D_sq (c := θ_star k) hε
        · simp [f_diag, hk]
      simp_rw [h1]; simp
    · let f_off : ι → ℝ → ℝ := fun k x ↦
        if k = i then m2plCosinePriorScore1D (θ_star k) ε x else
          if k = j then m2plCosinePriorScore1D (θ_star k) ε x else 1
      have hprod_f : (fun x : ι → ℝ ↦
            m2plCosinePriorScore1D (θ_star i) ε (x i) *
              m2plCosinePriorScore1D (θ_star j) ε (x j)) =
          fun x ↦ ∏ k : ι, f_off k (x k) := by
        ext x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f_off k (x k) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hk1 := (Finset.mem_erase.mp hk).1
            have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [f_off, hk1, hk2]
        simp [f_off, Ne.symm hij, hrest]
      have hint_pi : Integrable (fun x : ι → ℝ ↦
            m2plCosinePriorScore1D (θ_star i) ε (x i) *
              m2plCosinePriorScore1D (θ_star j) ε (x j)) (Measure.pi μ_i) := by
        rw [hprod_f]
        refine Integrable.fintype_prod_dep (f := f_off) fun k ↦ ?_
        by_cases hki : k = i
        · subst hki; simpa [f_off] using integrable_m2plCosinePriorScore1D (c := θ_star k) hε
        · by_cases hkj : k = j
          · subst hkj
            simpa [f_off, hki] using integrable_m2plCosinePriorScore1D (c := θ_star k) hε
          · simp [f_off, hki, hkj]
      have hint_lam : Integrable (fun θ : EuclideanSpace ℝ ι ↦ ρ_sc θ i * ρ_sc θ j) lam := by
        rw [show lam = (Measure.pi μ_i).map (WithLp.toLp 2) from rfl,
          integrable_map_measure hm_ij.aestronglyMeasurable hmeas_toLp.aemeasurable]
        exact hint_pi
      refine ⟨hint_lam, ?_⟩
      rw [show lam = (Measure.pi μ_i).map (WithLp.toLp 2) from rfl,
        integral_map hmeas_toLp.aemeasurable hm_ij.aestronglyMeasurable]
      change ∫ x : ι → ℝ, m2plCosinePriorScore1D (θ_star i) ε (x i) *
          m2plCosinePriorScore1D (θ_star j) ε (x j) ∂(Measure.pi μ_i) = _
      rw [hprod_f, integral_fintype_prod_eq_prod f_off]
      have h0 : ∫ x, f_off i x ∂(μ_i i) = 0 := by
        simpa [f_off] using integral_m2plCosinePriorScore1D_eq_zero (c := θ_star i) hε
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  have hV_sq_int :
      Integrable (fun θ ↦ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ‖V θ y‖ ^ 2) lam ∧
      ∫ θ, (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ‖V θ y‖ ^ 2) ∂lam =
        (∫ θ, (W2 * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
          M_star⁻¹)).trace ∂lam) +
        (4 / ε ^ 2) * (W2 * (M_star⁻¹ * M_star⁻¹)).trace := by
    have hpt_V : ∀ θ : EuclideanSpace ℝ ι,
        ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ‖V θ y‖ ^ 2 =
          (W2 * (M_star⁻¹ *
            (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
            M_star⁻¹)).trace +
          ‖(W * M_star⁻¹).toEuclideanLin (ρ_sc θ)‖ ^ 2 := fun θ ↦ by
      have hexp : ∀ y : Fin T → Bool,
          ‖V θ y‖ ^ 2 =
            ‖(W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ y)‖ ^ 2 +
            2 * ⟪(W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ y),
              (W * M_star⁻¹).toEuclideanLin (ρ_sc θ)⟫_ℝ +
            ‖(W * M_star⁻¹).toEuclideanLin (ρ_sc θ)‖ ^ 2 := fun y ↦ by
        simp only [V, map_add]; exact norm_add_sq_real _ _
      simp_rw [hexp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_m2plAdaptiveProb_eq_one, one_mul]
      have hcross0 : ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
          (2 * ⟪(W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ y),
            (W * M_star⁻¹).toEuclideanLin (ρ_sc θ)⟫_ℝ) = 0 := by
        have hsc0 : ∑ y : Fin T → Bool,
            m2plAdaptiveProb α b rule T θ y • m2plAdaptiveScore α b rule T θ y = 0 := by
          rw [← integral_m2plAdaptiveLaw, integral_m2plAdaptiveScore_eq_zero]
        have hlin : (W * M_star⁻¹).toEuclideanLin
            (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y •
              m2plAdaptiveScore α b rule T θ y) = 0 := by rw [hsc0, map_zero]
        have hinn := congrArg (fun z ↦ 2 * ⟪z, (W * M_star⁻¹).toEuclideanLin (ρ_sc θ)⟫_ℝ) hlin
        simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, Finset.mul_sum,
          inner_zero_left, mul_zero] at hinn
        simpa [mul_left_comm] using hinn
      have hfirst : ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
          ‖(W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ y)‖ ^ 2 =
          (W2 * (M_star⁻¹ *
            (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
            M_star⁻¹)).trace := by
        have hpt1 : ∀ y, ‖(W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ y)‖ ^ 2 =
            (W2 * (M_star⁻¹ * Matrix.vecMulVec (m2plAdaptiveScore α b rule T θ y).ofLp
              (m2plAdaptiveScore α b rule T θ y).ofLp * M_star⁻¹)).trace := fun y ↦ by
          set s := (m2plAdaptiveScore α b rule T θ y).ofLp
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          change ((W * M_star⁻¹) *ᵥ s) ⬝ᵥ ((W * M_star⁻¹) *ᵥ s) = _
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
            hMinv_symm, hW_symm, dotProduct_comm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.mul_assoc M_star⁻¹ W W, hW_mul,
            show s ⬝ᵥ ((M_star⁻¹ * W2 * M_star⁻¹) *ᵥ s) =
              ((M_star⁻¹ * W2 * M_star⁻¹) * Matrix.vecMulVec s s).trace by
                rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm],
            show M_star⁻¹ * W2 * M_star⁻¹ * Matrix.vecMulVec s s =
              M_star⁻¹ * (W2 * (M_star⁻¹ * Matrix.vecMulVec s s)) by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
        simp_rw [hpt1]
        have hsum_eq : ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y •
            Matrix.vecMulVec (m2plAdaptiveScore α b rule T θ y).ofLp
              (m2plAdaptiveScore α b rule T θ y).ofLp =
            ∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ) := by
          rw [← integral_m2plAdaptiveLaw, integral_vecMulVec_m2plAdaptiveScore_eq]
        rw [← hsum_eq]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rw [hcross0, add_zero, hfirst]
    have hcont1 : Continuous (fun θ : EuclideanSpace ℝ ι ↦
        (W2 * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
          M_star⁻¹)).trace) := by
      have heq : (fun θ : EuclideanSpace ℝ ι ↦ (W2 * (M_star⁻¹ *
            (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
            M_star⁻¹)).trace) =
          fun θ ↦ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
            ∑ s : Fin T, (W2 * (M_star⁻¹ * m2plItemInfo α b (adaptiveItem rule s y) θ *
              M_star⁻¹)).trace := by
        ext θ; rw [integral_m2plAdaptiveLaw]
        simp only [m2plAdaptiveCumInfo_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rw [heq]
      refine continuous_finsetSum _ fun y _ ↦
        (continuous_m2plAdaptiveProb α b rule T y).mul (continuous_finsetSum _ fun s _ ↦ ?_)
      unfold Matrix.trace
      exact continuous_finsetSum _ fun i _ ↦ (continuous_apply_apply i i).comp
        (continuous_const.mul ((continuous_const.mul (continuous_m2plItemInfo α b _)).mul
          continuous_const))
    let A : Matrix ι ι ℝ := M_star⁻¹ * W2 * M_star⁻¹
    have hρ_norm_eq : ∀ θ : EuclideanSpace ℝ ι,
        ‖(W * M_star⁻¹).toEuclideanLin (ρ_sc θ)‖ ^ 2 =
          ∑ i : ι, ∑ j : ι, A i j * (ρ_sc θ i * ρ_sc θ j) := fun θ ↦ by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ((W * M_star⁻¹) *ᵥ (ρ_sc θ).ofLp) ⬝ᵥ ((W * M_star⁻¹) *ᵥ (ρ_sc θ).ofLp) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        hMinv_symm, hW_symm, dotProduct_comm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_assoc M_star⁻¹ W W, hW_mul]
      simp only [A, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint2 : Integrable (fun θ ↦ ‖(W * M_star⁻¹).toEuclideanLin (ρ_sc θ)‖ ^ 2) lam := by
      simp_rw [hρ_norm_eq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hρ_int_coord i j).1.const_mul (A i j)
    have hval2 : ∫ θ, ‖(W * M_star⁻¹).toEuclideanLin (ρ_sc θ)‖ ^ 2 ∂lam =
        (4 / ε ^ 2) * (W2 * (M_star⁻¹ * M_star⁻¹)).trace := by
      simp_rw [hρ_norm_eq]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hρ_int_coord i j).1.const_mul (A i j)]
      have hrow : ∀ i : ι, ∫ θ, ∑ j : ι, A i j * (ρ_sc θ i * ρ_sc θ j) ∂lam =
          (4 / ε ^ 2) * A i i := fun i ↦ by
        rw [integral_finsetSum _ fun j _ ↦ (hρ_int_coord i j).1.const_mul (A i j)]
        have hterm : ∀ j : ι, ∫ θ, A i j * (ρ_sc θ i * ρ_sc θ j) ∂lam =
            if i = j then A i j * (4 / ε ^ 2) else 0 := fun j ↦ by
          rw [integral_const_mul, (hρ_int_coord i j).2]; split_ifs <;> ring
        have hsum_j : ∑ j : ι, ∫ θ, A i j * (ρ_sc θ i * ρ_sc θ j) ∂lam =
            ∑ j : ι, if i = j then A i j * (4 / ε ^ 2) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
        rw [hsum_j, Finset.sum_ite_eq Finset.univ i (fun j ↦ A i j * (4 / ε ^ 2)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h), mul_comm]
      have hsum_row : ∑ i : ι, ∫ θ, ∑ j : ι, A i j * (ρ_sc θ i * ρ_sc θ j) ∂lam =
          (4 / ε ^ 2) * ∑ i : ι, A i i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hrow i
      rw [hsum_row]
      congr 1
      change A.trace = (W2 * (M_star⁻¹ * M_star⁻¹)).trace
      rw [show A = M_star⁻¹ * (W2 * M_star⁻¹) by simp [A, Matrix.mul_assoc],
        Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [hpt_V]
    exact ⟨(hcont_int _ hcont1).add hint2,
      by rw [integral_add (hcont_int _ hcont1) hint2, hval2]⟩
  have hcross_eq :
      Integrable (fun θ ↦ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ⟪U θ y, V θ y⟫_ℝ)
        lam ∧
      ∫ θ, (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ⟪U θ y, V θ y⟫_ℝ) ∂lam =
        weightedAOptCriterion δ M_star⁻¹ := by
    let Bmat : Matrix ι ι ℝ := W2 * M_star⁻¹
    have hinner_pt : ∀ θ y, ⟪U θ y, V θ y⟫_ℝ =
        ∑ i : ι, ∑ j : ι, Bmat i j * (θ_hat y i - θ i) *
          (m2plAdaptiveScore α b rule T θ y j + ρ_sc θ j) := fun θ y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ((W * M_star⁻¹) *ᵥ (m2plAdaptiveScore α b rule T θ y + ρ_sc θ).ofLp) ⬝ᵥ
        (W *ᵥ (θ_hat y - θ).ofLp) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm, dotProduct_comm,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hW_mul]
      simp only [Bmat, dotProduct, Matrix.mulVec, Finset.mul_sum, PiLp.sub_apply, PiLp.add_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_int : ∀ y : Fin T → Bool, ∀ i j : ι,
        Integrable (fun θ ↦ m2plAdaptiveProb α b rule T θ y *
          (Bmat i j * (θ_hat y i - θ i) *
            (m2plAdaptiveScore α b rule T θ y j + ρ_sc θ j))) lam ∧
        ∫ θ, m2plAdaptiveProb α b rule T θ y *
          (Bmat i j * (θ_hat y i - θ i) *
            (m2plAdaptiveScore α b rule T θ y j + ρ_sc θ j)) ∂lam =
          Bmat i j * (if i = j then ∫ θ, m2plAdaptiveProb α b rule T θ y ∂lam else 0) :=
      fun y i j ↦ by
        let g : EuclideanSpace ℝ ι → ℝ := fun θ ↦
          m2plAdaptiveProb α b rule T θ y * (θ_hat y i - θ i)
        let e_j : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j (1 : ℝ))
        let proj_i : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
        let g' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ := fun θ ↦
          (θ_hat y i - θ i) • ((m2plAdaptiveProb α b rule T θ y) •
            innerSL ℝ (m2plAdaptiveScore α b rule T θ y)) +
            (m2plAdaptiveProb α b rule T θ y) • (-proj_i)
        have hg_deriv : ∀ θ, HasFDerivAt g (g' θ) θ := fun θ ↦ by
          have h1 := m2plAdaptiveProb_hasFDerivAt α b rule T θ y
          have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ θ_hat y i - proj_i v)
              (-proj_i) θ := by
            simpa only [zero_sub] using
              (hasFDerivAt_const (θ_hat y i) θ).fun_sub proj_i.hasFDerivAt
          have hmul := h1.fun_mul h2
          refine hmul.congr_fderiv ?_
          ext v
          change m2plAdaptiveProb α b rule T θ y * (-proj_i v) +
              (θ_hat y i - θ i) * (m2plAdaptiveProb α b rule T θ y *
                ⟪m2plAdaptiveScore α b rule T θ y, v⟫_ℝ) =
            (θ_hat y i - θ i) * (m2plAdaptiveProb α b rule T θ y *
                ⟪m2plAdaptiveScore α b rule T θ y, v⟫_ℝ) +
              m2plAdaptiveProb α b rule T θ y * (-proj_i v)
          ring
        have hcont_p : Continuous (fun θ ↦ m2plAdaptiveProb α b rule T θ y) :=
          continuous_m2plAdaptiveProb α b rule T y
        have hg'_cont : Continuous g' :=
          (((continuous_const.sub (PiLp.continuous_apply 2 _ i)).smul
            (hcont_p.smul ((innerSL ℝ).continuous.comp
              (continuous_m2plAdaptiveScore α b rule T y))))).add (hcont_p.smul continuous_const)
        have hibp := integral_fderiv_m2plCosinePrior θ_star hε hg_deriv hg'_cont j
        have h_eval : ∀ θ, g' θ e_j =
            m2plAdaptiveProb α b rule T θ y * (θ_hat y i - θ i) *
              m2plAdaptiveScore α b rule T θ y j -
              m2plAdaptiveProb α b rule T θ y * (if i = j then 1 else 0) := fun θ ↦ by
          change (θ_hat y i - θ i) * (m2plAdaptiveProb α b rule T θ y *
              ⟪m2plAdaptiveScore α b rule T θ y, e_j⟫_ℝ) +
              m2plAdaptiveProb α b rule T θ y * (-(e_j i)) = _
          have hsc_j : ⟪m2plAdaptiveScore α b rule T θ y, e_j⟫_ℝ =
              m2plAdaptiveScore α b rule T θ y j := by
            simp [e_j, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          have he_ji : e_j i = if i = j then 1 else 0 := by simp [e_j, Pi.single_apply]
          rw [hsc_j, he_ji]; ring
        have hcont_g : Continuous g :=
          hcont_p.mul (continuous_const.sub (PiLp.continuous_apply 2 _ i))
        have hcont_sc : Continuous (fun θ ↦ m2plAdaptiveScore α b rule T θ y j) :=
          (PiLp.continuous_apply 2 _ j).comp (continuous_m2plAdaptiveScore α b rule T y)
        have hint_a : Integrable (fun θ ↦ g θ * m2plAdaptiveScore α b rule T θ y j) lam :=
          hcont_int _ (hcont_g.mul hcont_sc)
        have hint_b : Integrable (fun θ ↦ g θ * ρ_sc θ j) lam := by
          obtain ⟨Bg, hBg⟩ := (hK_cpt.image hcont_g).isBounded.exists_norm_le
          have hmeas_ρj : Measurable (fun θ : EuclideanSpace ℝ ι ↦ ρ_sc θ j) :=
            (measurable_m2plCosinePriorScore1D (θ_star j) ε).comp
              (PiLp.continuous_apply 2 _ j).measurable
          have hρ1 : Integrable (fun θ ↦ |ρ_sc θ j|) lam :=
            ((integrable_const (1 : ℝ)).add (hρ_int_coord j j).1).mono'
              (continuous_abs.measurable.comp hmeas_ρj).aestronglyMeasurable
              (ae_of_all _ fun θ ↦ by
                change |(|ρ_sc θ j|)| ≤ 1 + ρ_sc θ j * ρ_sc θ j
                rw [abs_abs]
                nlinarith [sq_nonneg (|ρ_sc θ j| - 1), sq_abs (ρ_sc θ j)])
          refine (hρ1.const_mul (max Bg 0)).mono'
            (hcont_g.aestronglyMeasurable.mul hmeas_ρj.aestronglyMeasurable) ?_
          filter_upwards [hK_ae] with θ hθ
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((hBg _ ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
        have hrew : (fun θ ↦ m2plAdaptiveProb α b rule T θ y *
              (Bmat i j * (θ_hat y i - θ i) *
                (m2plAdaptiveScore α b rule T θ y j + ρ_sc θ j))) =
            fun θ ↦ Bmat i j * (g θ * m2plAdaptiveScore α b rule T θ y j + g θ * ρ_sc θ j) := by
          ext θ; dsimp only [g]; ring
        rw [hrew]
        refine ⟨(hint_a.add hint_b).const_mul (Bmat i j), ?_⟩
        rw [integral_const_mul, integral_add hint_a hint_b]
        congr 1
        have h_eval' : (fun θ ↦ g' θ e_j) = fun θ ↦
            g θ * m2plAdaptiveScore α b rule T θ y j -
              m2plAdaptiveProb α b rule T θ y * (if i = j then 1 else 0) :=
          funext fun θ ↦ h_eval θ
        have hibp' : ∫ θ, g' θ e_j ∂lam = -∫ θ, g θ * ρ_sc θ j ∂lam := hibp
        rw [h_eval'] at hibp'
        have hint_p : Integrable (fun θ ↦
            m2plAdaptiveProb α b rule T θ y * (if i = j then (1 : ℝ) else 0)) lam :=
          hcont_int _ (hcont_p.mul continuous_const)
        rw [integral_sub hint_a hint_p] at hibp'
        have hrhs : ∫ θ, m2plAdaptiveProb α b rule T θ y * (if i = j then (1 : ℝ) else 0) ∂lam =
            if i = j then ∫ θ, m2plAdaptiveProb α b rule T θ y ∂lam else 0 := by
          by_cases hij : i = j <;> simp [hij]
        rw [hrhs] at hibp'
        linarith
    have hsum_eq :
        (fun θ ↦ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ⟪U θ y, V θ y⟫_ℝ) =
        fun θ ↦ ∑ y : Fin T → Bool, ∑ i : ι, ∑ j : ι, m2plAdaptiveProb α b rule T θ y *
          (Bmat i j * (θ_hat y i - θ i) * (m2plAdaptiveScore α b rule T θ y j + ρ_sc θ j)) := by
      ext θ; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hinner_pt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hsum_eq]
    have hint_all : Integrable (fun θ ↦ ∑ y : Fin T → Bool, ∑ i : ι, ∑ j : ι,
        m2plAdaptiveProb α b rule T θ y *
          (Bmat i j * (θ_hat y i - θ i) *
            (m2plAdaptiveScore α b rule T θ y j + ρ_sc θ j))) lam :=
      integrable_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hterm_int y i j).1
    refine ⟨hint_all, ?_⟩
    rw [integral_finsetSum _ fun y _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hterm_int y i j).1]
    simp_rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hterm_int _ i j).1,
      integral_finsetSum _ fun j _ ↦ (hterm_int _ _ j).1, (hterm_int _ _ _).2,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    have htr : ∑ i : ι, ∑ y : Fin T → Bool, Bmat i i * ∫ θ, m2plAdaptiveProb α b rule T θ y ∂lam =
        Bmat.trace := by
      have hsum_p : ∑ y : Fin T → Bool, ∫ θ, m2plAdaptiveProb α b rule T θ y ∂lam = 1 := by
        rw [← integral_finsetSum _ fun y _ ↦ hcont_int _ (continuous_m2plAdaptiveProb α b rule T y)]
        simp_rw [sum_m2plAdaptiveProb_eq_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
      simp_rw [← Finset.mul_sum, hsum_p, mul_one]; rfl
    rw [htr, weightedAOptCriterion_eq_trace_mul δ hM_pd.inv.posSemidef]
  set A_val : ℝ := ∫ θ, m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ ∂lam
  set B_val : ℝ := (∫ θ, (W2 * (M_star⁻¹ *
      (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
      M_star⁻¹)).trace ∂lam) +
    (4 / ε ^ 2) * (W2 * (M_star⁻¹ * M_star⁻¹)).trace
  set C_val : ℝ := weightedAOptCriterion δ M_star⁻¹
  have hU_int : Integrable (fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ) lam := by
    refine hcont_int _ ?_
    have heq : (fun θ ↦ m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ) =
        fun θ ↦ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ‖U θ y‖ ^ 2 :=
      funext fun θ ↦ (hU_sq θ).symm
    rw [heq]
    refine continuous_finsetSum _ fun y _ ↦ (continuous_m2plAdaptiveProb α b rule T y).mul ?_
    exact ((W.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_const.sub continuous_id)).norm.pow 2)
  have hquad_nn : ∀ t : ℝ, 0 ≤ t ^ 2 * A_val + 2 * t * C_val + B_val := fun t ↦ by
    have hpt : ∀ θ, 0 ≤ ∑ y : Fin T → Bool,
        m2plAdaptiveProb α b rule T θ y * ‖t • U θ y + V θ y‖ ^ 2 := fun θ ↦
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (m2plAdaptiveProb_nonneg α b rule T θ y) (sq_nonneg _)
    have hexp : ∀ θ, ∑ y : Fin T → Bool,
          m2plAdaptiveProb α b rule T θ y * ‖t • U θ y + V θ y‖ ^ 2 =
        t ^ 2 * m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ +
        2 * t * (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ⟪U θ y, V θ y⟫_ℝ) +
        (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ‖V θ y‖ ^ 2) := fun θ ↦ by
      have h1 : ∀ y, ‖t • U θ y + V θ y‖ ^ 2 =
          t ^ 2 * ‖U θ y‖ ^ 2 + 2 * t * ⟪U θ y, V θ y⟫_ℝ + ‖V θ y‖ ^ 2 := fun y ↦ by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
        ring
      simp_rw [h1, mul_add, Finset.sum_add_distrib, show ∀ y,
          m2plAdaptiveProb α b rule T θ y * (t ^ 2 * ‖U θ y‖ ^ 2) =
            t ^ 2 * (m2plAdaptiveProb α b rule T θ y * ‖U θ y‖ ^ 2) from fun _ ↦ by ring,
        show ∀ y, m2plAdaptiveProb α b rule T θ y * (2 * t * ⟪U θ y, V θ y⟫_ℝ) =
            2 * t * (m2plAdaptiveProb α b rule T θ y * ⟪U θ y, V θ y⟫_ℝ) from fun _ ↦ by ring,
        ← Finset.mul_sum, hU_sq]
    have hnn : 0 ≤ ∫ θ, ∑ y : Fin T → Bool,
        m2plAdaptiveProb α b rule T θ y * ‖t • U θ y + V θ y‖ ^ 2 ∂lam :=
      integral_nonneg fun θ ↦ hpt θ
    simp_rw [hexp] at hnn
    have h1_int : Integrable (fun θ ↦ t ^ 2 * m2plWMSE (m2plAdaptiveLaw α b rule T θ) δ θ_hat θ +
        2 * t * ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y * ⟪U θ y, V θ y⟫_ℝ) lam :=
      (hU_int.const_mul (t ^ 2)).add (hcross_eq.1.const_mul (2 * t))
    rw [integral_add h1_int hV_sq_int.1,
      integral_add (hU_int.const_mul (t ^ 2)) (hcross_eq.1.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hcross_eq.2, hV_sq_int.2] at hnn
    exact hnn
  have hA_nn : 0 ≤ A_val := integral_nonneg fun θ ↦ m2plWMSE_nonneg _ hδ0 _ _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hC0 : C_val = 0 := by
      by_contra hne
      have hbad := hquad_nn (-(B_val + 1) / (2 * C_val))
      rw [← hA0, mul_zero, zero_add] at hbad
      have hsimp : 2 * (-(B_val + 1) / (2 * C_val)) * C_val = -(B_val + 1) := by field_simp [hne]
      linarith
    rw [hC0, zero_pow two_ne_zero]; exact mul_nonneg hA_nn (by linarith [hquad_nn 0])
  · have hmin := hquad_nn (-C_val / A_val)
    have hsimp : (-C_val / A_val) ^ 2 * A_val + 2 * (-C_val / A_val) * C_val + B_val =
        (A_val * B_val - C_val ^ 2) / A_val := by field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Unconditional Repaired Theorem 4.1(2) — Local Asymptotic Minimax Van Trees Lower Bound
(`repaired_thm_optimality_lowerBound_vanTrees`)**:
Under Assumptions 1, 3, and 4 (`span (range α) = ⊤`, `θ_star ∈ interior Θ`, `0 < δ ≤ 1`,
`T_r → ∞`), for EVERY neighborhood radius `η > 0`, EVERY sequence of adaptive selection rules
`rule_r`, and EVERY sequence of estimators `θ_hat_r` (with ZERO unbiasedness assumptions):
`m2plSimplexOptVal α b δ θ_star ≤
  liminf_{r → ∞} sSup ((fun θ ↦ (T_r : ℝ) * WMSE_δ(θ_hat_r, θ)) '' (Θ ∩ closedBall θ_star η))`. -/
theorem repaired_thm_optimality_lowerBound_vanTrees {M d_I d_N : ℕ} (hdI : 0 < d_I)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} (hθ_int : θ_star ∈ interior Θ)
    (hspan : Submodule.span ℝ (Set.range α) = ⊤)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T : ℕ → ℕ} (hT_lim : Tendsto T atTop atTop)
    (rule : (r : ℕ) → (k : ℕ) → (Fin k → Bool) → Fin M)
    (θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {η : ℝ} (hη : 0 < η)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun r ↦ sSup ((fun θ ↦ (T r : ℝ) *
      m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ) ''
        (Θ ∩ Metric.closedBall θ_star η)))) :
    m2plSimplexOptVal α b δ θ_star ≤
      liminf (fun r ↦ sSup ((fun θ ↦ (T r : ℝ) *
        m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ) ''
          (Θ ∩ Metric.closedBall θ_star η))) atTop := by
  have _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  let ι := Fin d_I ⊕ Fin d_N
  have hsum_pd := sum_m2plItemInfo_posDef_of_span α b hspan θ_star
  obtain ⟨M_star, ⟨hM_mem, hM_pd, hM_min, hM_val, _⟩, _⟩ :=
    m2plSimplexOptVal_isLeast_and_eq_optimal α b hδ0 hδ1 θ_star hsum_pd
  set V_opt := m2plSimplexOptVal α b δ θ_star
  have hV_pos : 0 < V_opt := m2plSimplexOptVal_pos α b hδ0 hδ1 θ_star hsum_pd
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hθ_int)
  set ρ : ℝ := min η (r₀ / 2)
  have hρ_pos : 0 < ρ := lt_min hη (half_pos hr₀_pos)
  have hρ_sub : Metric.closedBall θ_star ρ ⊆ Θ ∩ Metric.closedBall θ_star η := fun θ hθ ↦
    ⟨hr₀_sub (Metric.closedBall_subset_ball (by linarith [min_le_right η (r₀ / 2)]) hθ),
      Metric.closedBall_subset_closedBall (min_le_left _ _) hθ⟩
  let A_mat : Matrix ι ι ℝ := M_star⁻¹ * weightSqDiag d_I d_N δ * M_star⁻¹
  let C_α : ℝ := ∑ a : Fin M, ‖α a‖
  let L_tr : ℝ := (∑ i : ι, ∑ j : ι, |A_mat i j|) * ((1 / 4 : ℝ) * C_α ^ 3)
  have hL_nn : 0 ≤ L_tr := by positivity
  have hlip_item : ∀ a : Fin M, ∀ θ : EuclideanSpace ℝ ι,
      (weightSqDiag d_I d_N δ * (M_star⁻¹ * m2plItemInfo α b a θ * M_star⁻¹)).trace ≤
        V_opt + L_tr * ‖θ - θ_star‖ := fun a θ ↦ by
    have hkkt := kkt_optimalInfoMatrix_trace_le α b δ θ_star hM_mem hM_pd hM_min a
    rw [hM_val] at hkkt
    have hdiff :
        (weightSqDiag d_I d_N δ * (M_star⁻¹ * m2plItemInfo α b a θ * M_star⁻¹)).trace -
        (weightSqDiag d_I d_N δ * (M_star⁻¹ * m2plItemInfo α b a θ_star * M_star⁻¹)).trace =
        (A_mat * (m2plItemInfo α b a θ - m2plItemInfo α b a θ_star)).trace := by
      have hcyc : ∀ X : Matrix ι ι ℝ,
          (weightSqDiag d_I d_N δ * (M_star⁻¹ * X * M_star⁻¹)).trace = (A_mat * X).trace :=
        fun X ↦ by
          rw [show weightSqDiag d_I d_N δ * (M_star⁻¹ * X * M_star⁻¹) =
              (weightSqDiag d_I d_N δ * M_star⁻¹ * X) * M_star⁻¹ by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [hcyc, hcyc, Matrix.mul_sub, Matrix.trace_sub]
    have htr_le : |(A_mat * (m2plItemInfo α b a θ - m2plItemInfo α b a θ_star)).trace| ≤
        L_tr * ‖θ - θ_star‖ := by
      rw [Matrix.trace]; simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      calc |∑ i : ι, ∑ j : ι, A_mat i j * (m2plItemInfo α b a θ - m2plItemInfo α b a θ_star) j i|
          ≤ ∑ i : ι, ∑ j : ι, |A_mat i j| *
              |(m2plItemInfo α b a θ - m2plItemInfo α b a θ_star) j i| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
        _ ≤ ∑ i : ι, ∑ j : ι, |A_mat i j| * ((1 / 4 : ℝ) * C_α ^ 3 * ‖θ - θ_star‖) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hαa : ‖α a‖ ≤ C_α :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
            exact (abs_m2plItemInfo_sub_apply_le α b a θ θ_star j i).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hαa 3) (by norm_num))
                (norm_nonneg _))
        _ = L_tr * ‖θ - θ_star‖ := by simp_rw [← Finset.sum_mul, L_tr]; ring
    linarith [le_abs_self ((A_mat * (m2plItemInfo α b a θ - m2plItemInfo α b a θ_star)).trace)]
  let ε : ℕ → ℝ := fun r ↦ ((T r : ℝ) ^ (-(1 / 4 : ℝ)))
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp hT_lim)
  have hT_inv_ε_sq : Tendsto (fun r ↦ (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2)) atTop (𝓝 0) := by
    have hev : ∀ᶠ r in atTop, (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) = 4 * (T r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [hT_lim.eventually_ge_atTop 1] with r hr
      have hTp : (0 : ℝ) < T r := Nat.cast_pos.mpr hr
      have hsq : (ε r) ^ 2 = (T r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul hTp.le]; norm_num
      rw [hsq, div_eq_mul_inv, ← Real.rpow_neg hTp.le, neg_neg, ← Real.rpow_neg_one,
        mul_left_comm, ← Real.rpow_add hTp]; norm_num
    have hlim : Tendsto (fun r ↦ 4 * (T r : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hT_lim)).const_mul 4
    exact (tendsto_congr' hev).mpr hlim
  set C_pr : ℝ := (weightSqDiag d_I d_N δ * (M_star⁻¹ * M_star⁻¹)).trace
  set R_scale : ℝ := Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2)
  let lowSeq : ℕ → ℝ := fun r ↦
    V_opt ^ 2 / (V_opt + L_tr * (R_scale * ε r) + (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr)
  have hlow_lim : Tendsto lowSeq atTop (𝓝 V_opt) := by
    have hden : Tendsto (fun r ↦ V_opt + L_tr * (R_scale * ε r) +
        (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr) atTop (𝓝 V_opt) := by
      simpa using ((tendsto_const_nhds.add ((hε_lim.const_mul R_scale).const_mul L_tr)).add
        (hT_inv_ε_sq.mul_const C_pr))
    have hdiv : Tendsto lowSeq atTop (𝓝 (V_opt ^ 2 / V_opt)) :=
      (tendsto_const_nhds (x := V_opt ^ 2)).div hden hV_pos.ne'
    have hval : V_opt ^ 2 / V_opt = V_opt := by field_simp [hV_pos.ne']
    rwa [hval] at hdiv
  have hev_le : ∀ᶠ r in atTop,
      lowSeq r ≤ sSup ((fun θ ↦ (T r : ℝ) *
        m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ) ''
          (Θ ∩ Metric.closedBall θ_star η)) := by
    have hev_rad : ∀ᶠ r in atTop, R_scale * ε r ≤ ρ := by
      have hlim : Tendsto (fun r ↦ R_scale * ε r) atTop (𝓝 0) := by
        simpa using hε_lim.const_mul R_scale
      exact (Metric.tendsto_nhds.mp hlim ρ hρ_pos).mono fun r hr ↦ by
        rw [Real.dist_eq, sub_zero] at hr; exact (le_abs_self _).trans hr.le
    filter_upwards [hT_lim.eventually_ge_atTop 1, hev_rad] with r hr_T hr_rad
    have hTp : (0 : ℝ) < T r := Nat.cast_pos.mpr hr_T
    have hεp : 0 < ε r := Real.rpow_pos_of_pos hTp _
    set lam := m2plCosinePrior θ_star (ε r)
    have _ : IsProbabilityMeasure lam := isProbabilityMeasure_m2plCosinePrior θ_star hεp
    have hvt := vanTrees_wmse_le_bayesian α b (rule r) (T r) θ_star hδ0.le hεp hM_pd (θ_hat r)
    rw [hM_val] at hvt
    set R_r : ℝ := Real.sqrt (Fintype.card ι : ℝ) * (ε r * Real.pi / 2)
    have hRr_eq : R_r = R_scale * ε r := by simp [R_r, R_scale]; ring
    have hball_ae : ∀ᵐ θ ∂lam, θ ∈ Metric.closedBall θ_star R_r :=
      ae_mem_closedBall_m2plCosinePrior θ_star hεp
    let riskFun : EuclideanSpace ℝ ι → ℝ := fun θ ↦
      (T r : ℝ) * m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ
    have hrisk_cont : Continuous riskFun := by
      have heq : riskFun = fun θ ↦ (T r : ℝ) * ∑ y : Fin (T r) → Bool,
          m2plAdaptiveProb α b (rule r) (T r) θ y *
            ⟪θ_hat r y - θ, (weightSqDiag d_I d_N δ).toEuclideanLin (θ_hat r y - θ)⟫_ℝ := by
        ext θ
        have _ := isProbabilityMeasure_m2plAdaptiveLaw α b (rule r) (T r) θ
        change (T r : ℝ) * m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ = _
        rw [m2plWMSE_eq_integral_inner_weightSqDiag, integral_m2plAdaptiveLaw]
        simp [smul_eq_mul]
      rw [heq]
      refine continuous_const.mul (continuous_finsetSum _ fun y _ ↦
        (continuous_m2plAdaptiveProb α b (rule r) (T r) y).mul ?_)
      exact (continuous_const.sub continuous_id).inner
        ((weightSqDiag d_I d_N δ).toEuclideanLin.continuous_of_finiteDimensional.comp
          (continuous_const.sub continuous_id))
    have hrisk_bdd : BddAbove (riskFun '' (Θ ∩ Metric.closedBall θ_star η)) :=
      ((isCompact_closedBall θ_star η).image hrisk_cont).bddAbove.mono
        (Set.image_mono Set.inter_subset_right)
    have hrisk_int : Integrable riskFun lam := by
      obtain ⟨B, hB⟩ :=
        ((isCompact_closedBall θ_star R_r).image hrisk_cont).isBounded.exists_norm_le
      refine Integrable.of_bound hrisk_cont.aestronglyMeasurable (max B 0) ?_
      filter_upwards [hball_ae] with θ hθ
      exact (hB _ ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)
    have hsup_ge : (T r : ℝ) * ∫ θ, m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ
          ∂lam ≤ sSup (riskFun '' (Θ ∩ Metric.closedBall θ_star η)) := by
      rw [← integral_const_mul]
      have hae_le : ∀ᵐ θ ∂lam, riskFun θ ≤ sSup (riskFun '' (Θ ∩ Metric.closedBall θ_star η)) :=
        hball_ae.mono fun θ hθ ↦ le_csSup hrisk_bdd
          ⟨θ, hρ_sub (Metric.closedBall_subset_closedBall (hRr_eq ▸ hr_rad) hθ), rfl⟩
      simpa using integral_mono_ae hrisk_int (integrable_const _) hae_le
    have hden_pt : ∀ θ ∈ Metric.closedBall θ_star R_r,
        (weightSqDiag d_I d_N δ * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
            ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace ≤
          (T r : ℝ) * (V_opt + L_tr * (R_scale * ε r)) := fun θ hθ ↦ by
      have hnorm_le : ‖θ - θ_star‖ ≤ R_scale * ε r := by
        rw [← hRr_eq, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hθ
      rw [integral_m2plAdaptiveLaw]
      simp only [m2plAdaptiveCumInfo_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      calc ∑ y : Fin (T r) → Bool, m2plAdaptiveProb α b (rule r) (T r) θ y *
            ∑ s : Fin (T r), (weightSqDiag d_I d_N δ *
              (M_star⁻¹ * m2plItemInfo α b (adaptiveItem (rule r) s y) θ * M_star⁻¹)).trace
          ≤ ∑ y : Fin (T r) → Bool, m2plAdaptiveProb α b (rule r) (T r) θ y *
              ∑ _s : Fin (T r), (V_opt + L_tr * (R_scale * ε r)) :=
            Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
                (hlip_item _ θ).trans (add_le_add_right
                  (mul_le_mul_of_nonneg_left hnorm_le hL_nn) V_opt |>.trans_eq (by ring)
                  |>.trans' (by linarith)))
                (m2plAdaptiveProb_nonneg α b (rule r) (T r) θ y)
        _ = (T r : ℝ) * (V_opt + L_tr * (R_scale * ε r)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_mul, sum_m2plAdaptiveProb_eq_one, one_mul]
    have hfish_cont : Continuous (fun θ : EuclideanSpace ℝ ι ↦
        (weightSqDiag d_I d_N δ * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
            ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace) := by
      have heq : (fun θ : EuclideanSpace ℝ ι ↦ (weightSqDiag d_I d_N δ * (M_star⁻¹ *
            (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
              ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace) =
          fun θ ↦ ∑ y : Fin (T r) → Bool, m2plAdaptiveProb α b (rule r) (T r) θ y *
            ∑ s : Fin (T r), (weightSqDiag d_I d_N δ * (M_star⁻¹ *
              m2plItemInfo α b (adaptiveItem (rule r) s y) θ * M_star⁻¹)).trace := by
        ext θ; rw [integral_m2plAdaptiveLaw]
        simp only [m2plAdaptiveCumInfo_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      rw [heq]
      refine continuous_finsetSum _ fun y _ ↦
        (continuous_m2plAdaptiveProb α b (rule r) (T r) y).mul (continuous_finsetSum _ fun s _ ↦ ?_)
      unfold Matrix.trace
      exact continuous_finsetSum _ fun i _ ↦ (continuous_apply_apply i i).comp
        (continuous_const.mul ((continuous_const.mul (continuous_m2plItemInfo α b _)).mul
          continuous_const))
    have hfish_int : Integrable (fun θ : EuclideanSpace ℝ ι ↦
        (weightSqDiag d_I d_N δ * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
            ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace) lam := by
      obtain ⟨B, hB⟩ :=
        ((isCompact_closedBall θ_star R_r).image hfish_cont).isBounded.exists_norm_le
      refine Integrable.of_bound hfish_cont.aestronglyMeasurable (max B 0) ?_
      filter_upwards [hball_ae] with θ hθ
      exact (hB _ ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)
    have hfish_le : ∫ θ, (weightSqDiag d_I d_N δ * (M_star⁻¹ *
          (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
            ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace ∂lam ≤
        (T r : ℝ) * (V_opt + L_tr * (R_scale * ε r)) := by
      simpa using integral_mono_ae hfish_int (integrable_const _) (hball_ae.mono hden_pt)
    have hCpr_nn : 0 ≤ C_pr := by
      have hM2_psd : (M_star⁻¹ * M_star⁻¹).PosSemidef := by
        have h1 : (M_star⁻¹ᴴ * M_star⁻¹).PosSemidef :=
          Matrix.posSemidef_conjTranspose_mul_self M_star⁻¹
        rwa [hM_pd.inv.isHermitian.eq] at h1
      have htr : C_pr = ∑ i : ι, (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i) *
          (M_star⁻¹ * M_star⁻¹) i i := by
        rw [show C_pr = (weightSqDiag d_I d_N δ * (M_star⁻¹ * M_star⁻¹)).trace from rfl,
          weightSqDiag_def, Matrix.trace]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diagonal_mul]
      rw [htr]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ hM2_psd.diag_nonneg
      cases i <;> simp [hδ0.le]
    have hden_pos : 0 < V_opt + L_tr * (R_scale * ε r) + (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr := by
      have h1 : 0 ≤ L_tr * (R_scale * ε r) := mul_nonneg hL_nn (by positivity)
      have h2 : 0 ≤ (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr := by positivity
      linarith
    have hwmse_nn : 0 ≤ ∫ θ, m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ ∂lam :=
      integral_nonneg fun θ ↦ m2plWMSE_nonneg _ hδ0.le _ _
    have hvt' : V_opt ^ 2 ≤
        ((T r : ℝ) * ∫ θ, m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ ∂lam) *
        (V_opt + L_tr * (R_scale * ε r) + (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr) := by
      have hden_tot :
          (∫ θ, (weightSqDiag d_I d_N δ * (M_star⁻¹ *
            (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
              ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace ∂lam) +
            (4 / (ε r) ^ 2) * C_pr ≤
          (T r : ℝ) * (V_opt + L_tr * (R_scale * ε r) + (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr) := by
        have hmul : (T r : ℝ) * ((T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr) =
            (4 / (ε r) ^ 2) * C_pr := by field_simp [hTp.ne']
        linarith [show (T r : ℝ) * (V_opt + L_tr * (R_scale * ε r) +
              (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr) =
            (T r : ℝ) * (V_opt + L_tr * (R_scale * ε r)) + (4 / (ε r) ^ 2) * C_pr by linarith]
      calc V_opt ^ 2
          ≤ (∫ θ, m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ ∂lam) *
            ((∫ θ, (weightSqDiag d_I d_N δ * (M_star⁻¹ *
              (∫ y, m2plAdaptiveCumInfo α b (rule r) (T r) θ y
                ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) * M_star⁻¹)).trace ∂lam) +
              (4 / (ε r) ^ 2) * C_pr) := hvt
        _ ≤ (∫ θ, m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ ∂lam) *
            ((T r : ℝ) * (V_opt + L_tr * (R_scale * ε r) +
              (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr)) :=
            mul_le_mul_of_nonneg_left hden_tot hwmse_nn
        _ = ((T r : ℝ) * ∫ θ, m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ) δ (θ_hat r) θ ∂lam) *
            (V_opt + L_tr * (R_scale * ε r) + (T r : ℝ)⁻¹ * (4 / (ε r) ^ 2) * C_pr) := by ring
    exact ((div_le_iff₀ hden_pos).mpr hvt').trans hsup_ge
  exact (le_of_eq hlow_lim.liminf_eq.symm).trans
    (liminf_le_liminf hev_le hlow_lim.isBoundedUnder_ge hcobdd)

end VanTrees

end Papers.arxiv_2608_00201

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Paula Cambeses-Franco,
   "Second order periodic boundary value problems with reflection and piecewise constant
   arguments", arXiv:2601.13291 (v1), https://arxiv.org/abs/2601.13291. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13291.EigenvalueSignShift
public import Papers.arxiv_2601_13291.GreensHmmKernel
public import Papers.arxiv_2601_13291.SignRegion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# General-Period Green's Kernel Properties and Forward Shifted-Eigenfunction Bridge

Formalizes general-`T` (`T > 0`) Green's-kernel uniqueness, Proposition `\ref{carah}` packaging,
the upper bound `M ≤ (π / T)²` for positive Green's kernels, and the forward shifted-eigenfunction
construction for Cabada–Cambeses-Franco (`arXiv:2601.13291v1`) under standard Lean axioms:

* **Green's kernel uniqueness & Carathéodory package**: `isGreensKernelTot1_eqOn` and
  `satisfiesPropCarah_greensHmm_of_nonResonant`.
* **Unit derivative jump condition**: `HasGreensUnitJumpAt` and
  `hasGreensUnitJumpAt_greensHmm_of_nonResonant`.
* **Upper bound on positivity**: `not_greensKernel_pos_of_gt_pi_div_T_sq` showing no continuous
  Green's kernel of `(tot1)` can be strictly positive on `I × I` when `M > (π / T)²` (`m ≥ 0`).
* **Forward shifted-eigenfunction bridge**: `isDirichletEigenShift_of_greensKernel_zero` and
  `isDirichletEigenShift_of_zero` for all `T > 0`, `m, M : ℝ`, and `s₀ ∈ [0, T]`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval Matrix

namespace Papers.arxiv_2601_13291

/-! ### Section 1: Uniqueness of Green's kernels and Proposition `\ref{carah}` packaging -/

/-- Uniqueness of the continuous Green's kernel of Problem `(tot1)` on `[-T, T] × [-T, T]`:
any two continuous Green's kernels `H₁` and `H₂` agree everywhere on `[-T, T] × [-T, T]`. -/
theorem isGreensKernelTot1_eqOn {T m M : ℝ} {H₁ H₂ : ℝ → ℝ → ℝ}
    (hH₁ : IsGreensKernelTot1 T m M H₁) (hH₂ : IsGreensKernelTot1 T m M H₂) :
    ∀ t ∈ symInterval T, ∀ s ∈ symInterval T, H₁ t s = H₂ t s := by
  rcases (isGreensKernelTot1_iff).mp hH₁ with ⟨hT, hcont₁, hex₁, _⟩
  rcases (isGreensKernelTot1_iff).mp hH₂ with ⟨_, hcont₂, _, huniq₂⟩
  intro t ht
  let σ : ℝ → ℝ := fun s ↦ H₁ t s - H₂ t s
  have hσ_cont : ContinuousOn σ (symInterval T) :=
    (hcont₁.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩).sub
      (hcont₂.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
  have hσ_int : IntegrableOn σ (symInterval T) := by
    rw [symInterval_def] at hσ_cont ⊢
    exact hσ_cont.integrableOn_Icc
  have hσ_ii : IntervalIntegrable σ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
    exact hσ_int
  let v₁ : ℝ → ℝ := fun x ↦ ∫ s in (-T)..T, H₁ x s * σ s
  have hv₁ : IsLinearSolW21 T m M σ v₁ := hex₁ σ hσ_int
  have hrep₂ := huniq₂ σ v₁ hσ_int hv₁ t ht
  have hint₁ : IntervalIntegrable (fun s ↦ H₁ t s * σ s) volume (-T) T :=
    hσ_ii.continuousOn_mul (by
      rw [uIcc_of_le (by linarith), ← symInterval_def]
      exact hcont₁.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
  have hint₂ : IntervalIntegrable (fun s ↦ H₂ t s * σ s) volume (-T) T :=
    hσ_ii.continuousOn_mul (by
      rw [uIcc_of_le (by linarith), ← symInterval_def]
      exact hcont₂.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩)
  have hsq_eq : (fun s ↦ σ s * σ s) = fun s ↦ H₁ t s * σ s - H₂ t s * σ s := by
    ext s; dsimp only [σ]; ring
  have hint_zero : ∫ s in (-T)..T, σ s * σ s = 0 := by
    rw [hsq_eq, intervalIntegral.integral_sub hint₁ hint₂]
    dsimp only [v₁] at hrep₂
    linarith
  have hsq_ii : IntervalIntegrable (fun s ↦ σ s * σ s) volume (-T) T :=
    hσ_ii.continuousOn_mul (by rwa [uIcc_of_le (by linarith), ← symInterval_def])
  have hae0 : (fun s ↦ σ s * σ s) =ᵐ[volume.restrict (Ioc (-T) T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
      (Eventually.of_forall fun s ↦ mul_self_nonneg (σ s)) hsq_ii).mp hint_zero
  have hae0' : (fun s ↦ σ s * σ s) =ᵐ[volume.restrict (Ioc (-T) T ∪ Ioc T (-T))] 0 := by
    rwa [Ioc_eq_empty (by linarith : ¬ T < -T), union_empty]
  have hzero := eq_zero_on_Icc_of_ae_eq_zero (by linarith : -T < T)
    (by rw [← symInterval_def]; exact hσ_cont.mul hσ_cont) hae0'
  intro s hs
  rw [symInterval_def] at hs
  have hss : σ s * σ s = 0 := hzero s hs
  have hs0 : σ s = 0 := mul_self_eq_zero.mp hss
  dsimp only [σ] at hs0
  linarith

private lemma cellGmInt_deriv_props {T m : ℝ} (hT : 0 < T) (hm : IsNonResonantSimp T m)
    (j : ℤ) :
    ContinuousOn (deriv (cellGmInt T m j)) (Icc (-T) T) ∧
      cellGmInt T m j T = cellGmInt T m j (-T) ∧
      deriv (cellGmInt T m j) (-T) = deriv (cellGmInt T m j) T := by
  have hsol : IsLinearSolW21 T m 0 (cellInd j) (cellGmInt T m j) := by
    rw [show cellGmInt T m j = fun t ↦ ∫ r in (-T)..T, greensGm T m t r * cellInd j r from
      funext (cellGmInt_def T m j)]
    exact isLinearSolW21_integral_greensGm hT hm (integrableOn_cellInd T j)
  obtain ⟨hw21, _, hbc1, hbc2⟩ := (isLinearSolW21_iff).mp hsol
  obtain ⟨_, hac⟩ := (isW21On_iff).mp hw21
  have hc : ContinuousOn (deriv (cellGmInt T m j)) (Icc (-T) T) := by
    have hac' := hac.continuousOn
    rwa [uIcc_of_le (by linarith : -T ≤ T)] at hac'
  exact ⟨hc, hbc1, hbc2⟩

private lemma greensHmmExplicit_hasDerivAt_s_off_jump {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hst : s ≠ t) (hsJ : s ∉ jumpPoints T) :
    HasDerivAt (fun y ↦ greensHmmExplicit T m M t y)
      (deriv (fun y ↦ greensGm T m t y) s -
        M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          deriv (fun y ↦ greensGm T m (j : ℝ) y) s * (greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) t) s := by
  have hfun : (fun y ↦ greensHmmExplicit T m M t y) = fun y ↦
      greensGm T m t y - M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) y * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) t := by
    ext y; rw [greensHmmExplicit_def]; simp_rw [← cellGmInt_eq_ite]
  rw [hfun]
  have hd1 := greensGm_hasDerivAt_s hT hm hst.symm
  have hd2 : HasDerivAt
      (fun y ↦ M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) y * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) t)
      (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        deriv (fun y ↦ greensGm T m (j : ℝ) y) s * (greensMatrix T m M)⁻¹ i j *
          cellGmInt T m (i : ℤ) t) s := by
    refine HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_)
    have hjs : (j : ℝ) ≠ s := fun heq ↦ hsJ (by rw [jumpPoints_def]; exact ⟨j, j.2, heq⟩)
    exact ((greensGm_hasDerivAt_s hT hm hjs).mul_const _).mul_const _
  exact hd1.fun_sub hd2

private lemma continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma greensHmmExplicit_hasDerivAt_s_deriv_off_jump {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) {t s : ℝ} (hst : s ≠ t) (hsJ : s ∉ jumpPoints T) :
    HasDerivAt (fun σ ↦ deriv (fun y ↦ greensHmmExplicit T m M t y) σ)
      (-m * greensHmmExplicit T m M t (-s)) s := by
  have hsD : ∀ j : jumpIndices T, s ≠ (j : ℝ) :=
    fun j heq ↦ hsJ (by rw [jumpPoints_def]; exact ⟨j, j.2, heq.symm⟩)
  have h2 : HasDerivAt
      (fun σ ↦ deriv (fun y ↦ greensGm T m t y) σ -
        M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          deriv (fun y ↦ greensGm T m (j : ℝ) y) σ * (greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) t)
      (-m * greensHmmExplicit T m M t (-s)) s := by
    have hd1 := greensGm_secondDeriv_s_add_mul_neg hT hm hst
    have hd2 : HasDerivAt
        (fun σ ↦ M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          deriv (fun y ↦ greensGm T m (j : ℝ) y) σ * (greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) t)
        (-m * (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          greensGm T m (j : ℝ) (-s) * (greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) t)) s := by
      have hraw : HasDerivAt
          (fun σ ↦ M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
            deriv (fun y ↦ greensGm T m (j : ℝ) y) σ * (greensMatrix T m M)⁻¹ i j *
              cellGmInt T m (i : ℤ) t)
          (M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
            (-m * greensGm T m (j : ℝ) (-s)) * (greensMatrix T m M)⁻¹ i j *
              cellGmInt T m (i : ℤ) t) s :=
        HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun i _ ↦
          ((greensGm_secondDeriv_s_add_mul_neg hT hm (hsD j)).mul_const
            ((greensMatrix T m M)⁻¹ i j)).mul_const (cellGmInt T m (i : ℤ) t))
      refine hraw.congr_deriv ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    refine (hd1.fun_sub hd2).congr_deriv ?_
    rw [greensHmmExplicit_def]; simp_rw [← cellGmInt_eq_ite]; ring
  refine h2.congr_of_eventuallyEq ?_
  have hopen : {σ : ℝ | σ ≠ t ∧ ∀ j : jumpIndices T, σ ≠ (j : ℝ)} ∈ 𝓝 s := by
    rw [ofPred_and]
    refine Filter.inter_mem (isOpen_ne.mem_nhds hst) ?_
    rw [show {σ : ℝ | ∀ j : jumpIndices T, σ ≠ (j : ℝ)} =
        ⋂ j : jumpIndices T, {σ : ℝ | σ ≠ (j : ℝ)} by ext; simp]
    exact Filter.iInter_mem.mpr fun j ↦ isOpen_ne.mem_nhds (hsD j)
  filter_upwards [hopen] with σ ⟨hσt, hσD⟩
  have hσJ : σ ∉ jumpPoints T := by
    rw [jumpPoints_def]; rintro ⟨j, hj_mem, hj⟩; exact hσD ⟨j, hj_mem⟩ hj.symm
  exact (greensHmmExplicit_hasDerivAt_s_off_jump hT hm hσt hσJ).deriv

private lemma not_neg_mem_jumpPoints_of_not_mem {T : ℝ} (hT_not : T ∉ jumpPoints T) :
    -T ∉ jumpPoints T := by
  rw [jumpPoints_def] at hT_not ⊢
  rintro ⟨j, hj, hj_eq⟩
  apply hT_not
  refine ⟨-j, ?_, by push_cast; linarith⟩
  rw [Finset.mem_coe, mem_jumpIndices_iff] at hj ⊢
  exact ⟨by omega, by omega⟩

/-- Packages the eight structural properties of Proposition `\ref{carah}` (`L650–679`) into
`SatisfiesPropCarah T m M (greensHmm T m M)` in the non-resonant invertible-matrix regime. -/
theorem satisfiesPropCarah_greensHmm_of_nonResonant {T m M : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det) :
    SatisfiesPropCarah T m M (greensHmm T m M) := by
  have h1 : ContinuousOn (Function.uncurry (greensHmm T m M)) (symInterval T ×ˢ symInterval T) :=
    greensHmm_continuousOn_of_nonResonant hT hm hdet
  have h2 : ∀ s ∈ symInterval T, ∀ t ∈ Ioo (-T) T, t ≠ s →
      HasDerivAt (fun x ↦ greensHmm T m M x s) (deriv (fun x ↦ greensHmm T m M x s) t) t :=
    fun _ _ _ _ hts ↦ greensHmm_hasDerivAt_t_of_nonResonant hT hm hdet hts
  have h3 : ∀ s ∈ symInterval T,
      ContinuousOn (fun t ↦ deriv (fun x ↦ greensHmm T m M x s) t)
        {t ∈ symInterval T | t ≠ s} := fun s hs ↦
    (greensHmm_deriv_t_continuousOn_off_diag_of_nonResonant hT hm hdet).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨⟨ht.1, hs⟩, ht.2⟩
  have h4 : ∀ s ∈ symInterval T, ∀ t ∈ Ioo (-T) T, t ≠ s → t ∉ jumpPoints T \ {0} →
      HasDerivAt (fun x ↦ deriv (fun y ↦ greensHmm T m M y s) x)
        (-m * greensHmm T m M (-t) s - M * greensHmm T m M (piecewiseArg t) s) t := by
    intro s _ t ht hts htD
    refine (greensHmm_hasDerivAt_t_deriv_of_nonResonant hT hm hdet ht hts htD).congr_deriv ?_
    linarith [greensHmm_secondDeriv_t_pde_of_nonResonant hT hm hdet ht hts htD]
  have h5 : ∀ t ∈ symInterval T, ∀ s ∈ Ioo (-T) T, s ≠ t → s ∉ jumpPoints T →
      HasDerivAt (fun y ↦ greensHmm T m M t y) (deriv (fun y ↦ greensHmm T m M t y) s) s := by
    intro t _ s _ hst hsJ
    rw [greensHmm_of_nonResonant hm hdet]
    exact (greensHmmExplicit_hasDerivAt_s_off_jump hT hm hst hsJ).differentiableAt.hasDerivAt
  have h6 : ∀ t ∈ symInterval T,
      ContinuousOn (fun s ↦ deriv (fun y ↦ greensHmm T m M t y) s)
        {s ∈ symInterval T | s ≠ t ∧ s ∉ jumpPoints T} := by
    intro t _ s hs
    have hst : s ≠ t := hs.2.1
    have hsJ : s ∉ jumpPoints T := hs.2.2
    have hjs : ∀ j : jumpIndices T, (j : ℝ) ≠ s :=
      fun j heq ↦ hsJ (by rw [jumpPoints_def]; exact ⟨j, j.2, heq⟩)
    have hcont_at : ContinuousAt (fun y ↦ deriv (fun z ↦ greensGm T m t z) y -
        M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          deriv (fun z ↦ greensGm T m (j : ℝ) z) y * (greensMatrix T m M)⁻¹ i j *
            cellGmInt T m (i : ℤ) t) s := by
      refine (greensGm_deriv_s_continuousAt hT hm hst.symm).comp
        (continuousAt_const.prodMk continuousAt_id) |>.sub (continuousAt_const.mul
          (continuousAt_finset_sum_real Finset.univ fun j _ ↦
            continuousAt_finset_sum_real Finset.univ fun i _ ↦ ?_))
      exact (((greensGm_deriv_s_continuousAt hT hm (hjs j)).comp
        (continuousAt_const.prodMk continuousAt_id)).mul continuousAt_const).mul
        continuousAt_const
    refine (hcont_at.congr ?_).continuousWithinAt
    have hopen : {σ : ℝ | σ ≠ t ∧ ∀ j : jumpIndices T, σ ≠ (j : ℝ)} ∈ 𝓝 s := by
      rw [ofPred_and]
      refine Filter.inter_mem (isOpen_ne.mem_nhds hst) ?_
      rw [show {σ : ℝ | ∀ j : jumpIndices T, σ ≠ (j : ℝ)} =
          ⋂ j : jumpIndices T, {σ : ℝ | σ ≠ (j : ℝ)} by ext; simp]
      exact Filter.iInter_mem.mpr fun j ↦ isOpen_ne.mem_nhds (hjs j).symm
    filter_upwards [hopen] with σ ⟨hσt, hσD⟩
    have hσJ : σ ∉ jumpPoints T := by
      rw [jumpPoints_def]; rintro ⟨j, hj_mem, hj⟩; exact hσD ⟨j, hj_mem⟩ hj.symm
    rw [greensHmm_of_nonResonant hm hdet]
    exact (greensHmmExplicit_hasDerivAt_s_off_jump hT hm hσt hσJ).deriv.symm
  have h7 : ∀ t ∈ symInterval T, ∀ s ∈ Ioo (-T) T, s ∉ jumpPointsWith T t →
      HasDerivAt (fun y ↦ deriv (fun z ↦ greensHmm T m M t z) y)
        (-m * greensHmm T m M t (-s)) s := by
    intro t _ s _ hs
    rw [greensHmm_of_nonResonant hm hdet]
    have hst : s ≠ t := fun heq ↦ hs (by rw [jumpPointsWith_def]; exact Or.inr (Or.inl heq))
    have hsJ : s ∉ jumpPoints T := fun hj ↦ hs (by rw [jumpPointsWith_def]; exact Or.inl hj)
    exact greensHmmExplicit_hasDerivAt_s_deriv_off_jump hT hm hst hsJ
  have h8 : ∀ t ∈ Ioo (-T) T, t ∉ jumpPoints T →
      ∃ lMinus lPlus : ℝ,
        Tendsto (fun x ↦ deriv (fun y ↦ greensHmm T m M y t) x) (𝓝[<] t) (𝓝 lMinus) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ greensHmm T m M y t) x) (𝓝[>] t) (𝓝 lPlus) ∧
        lPlus - lMinus = 1 := fun t _ _ ↦ by
    obtain ⟨lM, lP, hL, _, _, hR, hdiff⟩ := greensHmm_deriv_t_diag_jump_of_nonResonant hT hm hdet t
    exact ⟨lM, lP, hL, hR, hdiff⟩
  have h9 : ∀ s ∈ symInterval T, greensHmm T m M T s = greensHmm T m M (-T) s := by
    have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
    have hnegT_mem : (-T : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩
    have hcT : ContinuousOn (fun s ↦ greensHmm T m M T s) (symInterval T) :=
      h1.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hT_mem, hs⟩
    have hcNegT : ContinuousOn (fun s ↦ greensHmm T m M (-T) s) (symInterval T) :=
      h1.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hnegT_mem, hs⟩
    have heq_on : EqOn (fun s ↦ greensHmm T m M T s) (fun s ↦ greensHmm T m M (-T) s)
        (Ioo (-T) T) := fun s hs ↦
      (greensHmm_periodic_t_of_nonResonant hT hm hdet hs).1
    intro s hs
    have hcl : s ∈ closure (Ioo (-T) T) := by
      rw [closure_Ioo (by linarith : (-T : ℝ) ≠ T), ← symInterval_def]; exact hs
    have : (𝓝[Ioo (-T) T] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hcT s hs).mono_left
        (nhdsWithin_mono s (by rw [symInterval_def]; exact Ioo_subset_Icc_self)))
      ((hcNegT s hs).mono_left
        (nhdsWithin_mono s (by rw [symInterval_def]; exact Ioo_subset_Icc_self)))
      (eventually_nhdsWithin_of_forall heq_on)
  have h10 : ∀ s ∈ Ioo (-T) T,
      deriv (fun x ↦ greensHmm T m M x s) T = deriv (fun x ↦ greensHmm T m M x s) (-T) :=
    fun _ hs ↦ (greensHmm_periodic_t_of_nonResonant hT hm hdet hs).2
  have h11 : ∀ s ∈ Ioo (-T) T,
      Tendsto (fun x ↦ deriv (fun y ↦ greensHmm T m M y s) x) (𝓝[<] T)
        (𝓝 (deriv (fun x ↦ greensHmm T m M x s) T)) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ greensHmm T m M y s) x) (𝓝[>] (-T))
        (𝓝 (deriv (fun x ↦ greensHmm T m M x s) (-T))) := by
    intro s hs
    have hs_mem : s ∈ symInterval T := mem_symInterval_iff.mpr ⟨hs.1.le, hs.2.le⟩
    let S : Set ℝ := {t ∈ symInterval T | t ≠ s}
    have hT_S : T ∈ S := ⟨mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩, hs.2.ne'⟩
    have hnegT_S : (-T : ℝ) ∈ S := ⟨mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩, hs.1.ne⟩
    have hsub1 : Ioo s T ⊆ S := fun t ht ↦
      ⟨mem_symInterval_iff.mpr ⟨(hs.1.trans ht.1).le, ht.2.le⟩, ht.1.ne'⟩
    have hsub2 : Ioo (-T) s ⊆ S := fun t ht ↦
      ⟨mem_symInterval_iff.mpr ⟨ht.1.le, (ht.2.trans hs.2).le⟩, ht.2.ne⟩
    have hnhds1 : 𝓝[<] T ≤ 𝓝[S] T :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hs.2) hsub1)
    have hnhds2 : 𝓝[>] (-T) ≤ 𝓝[S] (-T) :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hs.1) hsub2)
    exact ⟨(h3 s hs_mem T hT_S).tendsto.mono_left hnhds1,
      (h3 s hs_mem (-T) hnegT_S).tendsto.mono_left hnhds2⟩
  have h12 : ∀ t ∈ symInterval T, greensHmm T m M t T = greensHmm T m M t (-T) := by
    have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
    have hnegT_mem : (-T : ℝ) ∈ symInterval T := mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩
    have hcT : ContinuousOn (fun t ↦ greensHmm T m M t T) (symInterval T) :=
      h1.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hT_mem⟩
    have hcNegT : ContinuousOn (fun t ↦ greensHmm T m M t (-T)) (symInterval T) :=
      h1.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hnegT_mem⟩
    have heq_on : EqOn (fun t ↦ greensHmm T m M t T) (fun t ↦ greensHmm T m M t (-T))
        (Ioo (-T) T) := fun t ht ↦
      (greensHmm_periodic_s_of_nonResonant hT hm hdet ht).1
    intro t ht
    have hcl : t ∈ closure (Ioo (-T) T) := by
      rw [closure_Ioo (by linarith : (-T : ℝ) ≠ T), ← symInterval_def]; exact ht
    have : (𝓝[Ioo (-T) T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hcT t ht).mono_left
        (nhdsWithin_mono t (by rw [symInterval_def]; exact Ioo_subset_Icc_self)))
      ((hcNegT t ht).mono_left
        (nhdsWithin_mono t (by rw [symInterval_def]; exact Ioo_subset_Icc_self)))
      (eventually_nhdsWithin_of_forall heq_on)
  have h13 : ∀ t ∈ Ioo (-T) T, T ∉ jumpPoints T →
      deriv (fun y ↦ greensHmm T m M t y) T = deriv (fun y ↦ greensHmm T m M t y) (-T) :=
    fun _ ht _ ↦ (greensHmm_periodic_s_of_nonResonant hT hm hdet ht).2
  have h14 : ∀ t ∈ Ioo (-T) T, T ∉ jumpPoints T →
      Tendsto (fun y ↦ deriv (fun z ↦ greensHmm T m M t z) y) (𝓝[<] T)
        (𝓝 (deriv (fun y ↦ greensHmm T m M t y) T)) ∧
      Tendsto (fun y ↦ deriv (fun z ↦ greensHmm T m M t z) y) (𝓝[>] (-T))
        (𝓝 (deriv (fun y ↦ greensHmm T m M t y) (-T))) := by
    intro t ht hT_not
    have ht_mem : t ∈ symInterval T := mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩
    let F : Set ℝ := insert t (jumpPoints T)
    have hF_fin : F.Finite := by
      dsimp only [F]
      rw [jumpPoints_def]
      exact ((Finset.finite_toSet (jumpIndices T)).image _).insert t
    have hF_open : IsOpen Fᶜ := hF_fin.isClosed.isOpen_compl
    have hT_Fc : T ∈ Fᶜ := by
      simp only [F, mem_compl_iff, mem_insert_iff, not_or]
      exact ⟨ht.2.ne', hT_not⟩
    have hnegT_Fc : (-T : ℝ) ∈ Fᶜ := by
      simp only [F, mem_compl_iff, mem_insert_iff, not_or]
      exact ⟨ht.1.ne, not_neg_mem_jumpPoints_of_not_mem hT_not⟩
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hF_open T hT_Fc
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hF_open (-T) hnegT_Fc
    let S : Set ℝ := {s ∈ symInterval T | s ≠ t ∧ s ∉ jumpPoints T}
    have hT_S : T ∈ S := ⟨mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩, ht.2.ne', hT_not⟩
    have hnegT_S : (-T : ℝ) ∈ S :=
      ⟨mem_symInterval_iff.mpr ⟨le_rfl, by linarith⟩, ht.1.ne,
        not_neg_mem_jumpPoints_of_not_mem hT_not⟩
    let a := max (-T) (T - ε₁)
    have ha_lt : a < T := max_lt (by linarith) (by linarith)
    have hsub1 : Ioo a T ⊆ S := by
      intro s hs
      have hs_Fc : s ∈ Fᶜ := hball₁ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hs.2], by linarith [le_max_right (-T) (T - ε₁), hs.1]⟩)
      simp only [F, mem_compl_iff, mem_insert_iff, not_or] at hs_Fc
      exact ⟨mem_symInterval_iff.mpr ⟨(le_max_left (-T) (T - ε₁)).trans hs.1.le, hs.2.le⟩, hs_Fc⟩
    let b := min T (-T + ε₂)
    have hb_gt : -T < b := lt_min (by linarith) (by linarith)
    have hsub2 : Ioo (-T) b ⊆ S := by
      intro s hs
      have hs_Fc : s ∈ Fᶜ := hball₂ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hs.2, min_le_right T (-T + ε₂)], by linarith [hs.1]⟩)
      simp only [F, mem_compl_iff, mem_insert_iff, not_or] at hs_Fc
      exact ⟨mem_symInterval_iff.mpr ⟨hs.1.le, hs.2.le.trans (min_le_left T (-T + ε₂))⟩, hs_Fc⟩
    have hnhds1 : 𝓝[<] T ≤ 𝓝[S] T :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ha_lt) hsub1)
    have hnhds2 : 𝓝[>] (-T) ≤ 𝓝[S] (-T) :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hb_gt) hsub2)
    exact ⟨(h6 t ht_mem T hT_S).tendsto.mono_left hnhds1,
      (h6 t ht_mem (-T) hnegT_S).tendsto.mono_left hnhds2⟩
  have h15 : ∀ t ∈ symInterval T, ∀ s ∈ symInterval T,
      greensHmm T m M t s = greensHmm T m M (-t) (-s) := fun t _ s _ ↦
    (greensHmm_neg_neg_of_nonResonant hm hdet t s).symm
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Unit derivative jump condition for a Green's kernel `H` at `s₀ ∈ [0, T]`:
for `s₀ < T`, the lateral `t`-derivatives of `H(·, s₀)` at `s₀⁻` and `s₀⁺` satisfy
`lPlus - lMinus = 1`; for `s₀ = T`, the interior endpoint `t`-derivatives of `H(·, T)` at `T⁻`
and `(-T)⁺` satisfy `lPlus - lMinus = 1`. -/
def HasGreensUnitJumpAt (T s₀ : ℝ) (H : ℝ → ℝ → ℝ) : Prop :=
  if s₀ < T then
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun x ↦ deriv (fun y ↦ H y s₀) x) (𝓝[<] s₀) (𝓝 lMinus) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ H y s₀) x) (𝓝[>] s₀) (𝓝 lPlus) ∧
      lPlus - lMinus = 1
  else
    ∃ lMinus lPlus : ℝ,
      Tendsto (fun x ↦ deriv (fun y ↦ H y T) x) (𝓝[<] T) (𝓝 lMinus) ∧
      Tendsto (fun x ↦ deriv (fun y ↦ H y T) x) (𝓝[>] (-T)) (𝓝 lPlus) ∧
      lPlus - lMinus = 1

/-- Definitional unfolding of `HasGreensUnitJumpAt`. -/
lemma hasGreensUnitJumpAt_def (T s₀ : ℝ) (H : ℝ → ℝ → ℝ) :
    HasGreensUnitJumpAt T s₀ H =
      (if s₀ < T then
        ∃ lMinus lPlus : ℝ,
          Tendsto (fun x ↦ deriv (fun y ↦ H y s₀) x) (𝓝[<] s₀) (𝓝 lMinus) ∧
          Tendsto (fun x ↦ deriv (fun y ↦ H y s₀) x) (𝓝[>] s₀) (𝓝 lPlus) ∧
          lPlus - lMinus = 1
      else
        ∃ lMinus lPlus : ℝ,
          Tendsto (fun x ↦ deriv (fun y ↦ H y T) x) (𝓝[<] T) (𝓝 lMinus) ∧
          Tendsto (fun x ↦ deriv (fun y ↦ H y T) x) (𝓝[>] (-T)) (𝓝 lPlus) ∧
          lPlus - lMinus = 1) := by
  rw [HasGreensUnitJumpAt]

/-- Characterization of `HasGreensUnitJumpAt` for interior points `s₀ < T`. -/
@[simp] lemma hasGreensUnitJumpAt_iff_lt {T s₀ : ℝ} (hs : s₀ < T) (H : ℝ → ℝ → ℝ) :
    HasGreensUnitJumpAt T s₀ H ↔
      ∃ lMinus lPlus : ℝ,
        Tendsto (fun x ↦ deriv (fun y ↦ H y s₀) x) (𝓝[<] s₀) (𝓝 lMinus) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ H y s₀) x) (𝓝[>] s₀) (𝓝 lPlus) ∧
        lPlus - lMinus = 1 := by
  rw [hasGreensUnitJumpAt_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Characterization of `HasGreensUnitJumpAt` at the right endpoint `s₀ = T`. -/
@[simp] lemma hasGreensUnitJumpAt_iff_eq {T : ℝ} (H : ℝ → ℝ → ℝ) :
    HasGreensUnitJumpAt T T H ↔
      ∃ lMinus lPlus : ℝ,
        Tendsto (fun x ↦ deriv (fun y ↦ H y T) x) (𝓝[<] T) (𝓝 lMinus) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ H y T) x) (𝓝[>] (-T)) (𝓝 lPlus) ∧
        lPlus - lMinus = 1 := by
  rw [hasGreensUnitJumpAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl T)]

/-- In the non-resonant invertible-matrix regime, `greensHmm T m M` satisfies
`HasGreensUnitJumpAt T s₀` for every `s₀ ∈ [0, T]`. -/
theorem hasGreensUnitJumpAt_greensHmm_of_nonResonant {T m M s₀ : ℝ} (hT : 0 < T)
    (hm : IsNonResonantSimp T m) (hdet : IsUnit (greensMatrix T m M).det)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) T) :
    HasGreensUnitJumpAt T s₀ (greensHmm T m M) := by
  rcases lt_or_eq_of_le hs₀.2 with hs_lt | hs_eq
  · rw [hasGreensUnitJumpAt_iff_lt hs_lt]
    obtain ⟨lM, lP, hL, _, _, hR, hdiff⟩ :=
      greensHmm_deriv_t_diag_jump_of_nonResonant hT hm hdet s₀
    exact ⟨lM, lP, hL, hR, hdiff⟩
  · rw [hs_eq, hasGreensUnitJumpAt_iff_eq]
    rw [greensHmm_of_nonResonant hm hdet]
    let corr : ℝ → ℝ := fun x ↦
      M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
        greensGm T m (j : ℝ) T * (greensMatrix T m M)⁻¹ i j * deriv (cellGmInt T m (i : ℤ)) x
    have hcorr_cont : ContinuousOn corr (Icc (-T) T) := by
      refine continuousOn_const.mul (continuousOn_finset_sum_real Finset.univ fun j _ ↦
        continuousOn_finset_sum_real Finset.univ fun i _ ↦ ?_)
      exact continuousOn_const.mul (cellGmInt_deriv_props hT hm (i : ℤ)).1
    have hcorr_eq : corr (-T) = corr T := by
      dsimp only [corr]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(cellGmInt_deriv_props hT hm (i : ℤ)).2.2]
    have hdiff : ∀ x : ℝ, x ≠ T →
        deriv (fun y ↦ greensHmmExplicit T m M y T) x =
          deriv (fun y ↦ greensGm T m y T) x - corr x := by
      intro x hx
      have hfun : (fun y ↦ greensHmmExplicit T m M y T) = fun y ↦
          greensGm T m y T -
            M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
              greensGm T m (j : ℝ) T * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) y := by
        ext y; rw [greensHmmExplicit_def]; simp_rw [← cellGmInt_eq_ite]
      rw [hfun]
      have hd1 := greensGm_hasDerivAt_t hT hm hx
      have hd2 : HasDerivAt (fun y ↦ M * ∑ j : jumpIndices T, ∑ i : jumpIndices T,
          greensGm T m (j : ℝ) T * (greensMatrix T m M)⁻¹ i j * cellGmInt T m (i : ℤ) y)
          (corr x) x := by
        refine HasDerivAt.const_mul M (HasDerivAt.fun_sum fun j _ ↦
          HasDerivAt.fun_sum fun i _ ↦ ?_)
        exact ((differentiableAt_cellGmInt hT hm (i : ℤ) x).hasDerivAt.const_mul _)
      exact (hd1.fun_sub hd2).deriv
    have hG_negT : Tendsto (fun x ↦ deriv (fun y ↦ greensGm T m y T) x) (𝓝[>] (-T))
        (𝓝 (1 / 2)) := by
      refine (greensGm_deriv_t_tendsto_negT_right hT hm).congr' ?_
      have hmem : Ioo (-T) T ∈ 𝓝[>] (-T) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hmem] with x hx
      have hev : (fun y ↦ greensGm T m y (-T)) =ᶠ[𝓝 x] (fun y ↦ greensGm T m y T) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact (greensGm_periodic_s hT y (mem_symInterval_iff.mpr ⟨hy.1.le, hy.2.le⟩)).symm
      exact hev.deriv_eq
    have hcorr_L : Tendsto corr (𝓝[<] T) (𝓝 (corr T)) := by
      have hT_mem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
      exact (hcorr_cont T hT_mem).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : -T < T))
          Ioo_subset_Icc_self))
    have hcorr_R : Tendsto corr (𝓝[>] (-T)) (𝓝 (corr (-T))) := by
      have hnegT_mem : (-T : ℝ) ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
      exact (hcorr_cont (-T) hnegT_mem).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : -T < T))
          Ioo_subset_Icc_self))
    refine ⟨-1 / 2 - corr T, 1 / 2 - corr T, ?_, ?_, by ring⟩
    · refine ((greensGm_deriv_t_tendsto_T_left hT hm).sub hcorr_L).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hdiff x (mem_Iio.mp hx).ne).symm
    · rw [← hcorr_eq]
      refine (hG_negT.sub hcorr_R).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : -T < T)] with x hx
      exact (hdiff x hx.2.ne).symm

/-! ### Section 2: Upper bound `M ≤ (π / T)²` for positive Green's kernels -/

/-- No continuous Green's kernel `H` of Problem `(tot1)` with `m ≥ 0` can be strictly positive
everywhere on `[-T, T] × [-T, T]` when `M > (π / T)²`. -/
theorem not_greensKernel_pos_of_gt_pi_div_T_sq {T m M : ℝ} (hT : 0 < T) (hm : 0 ≤ m)
    (hM : (Real.pi / T) ^ 2 < M) {H : ℝ → ℝ → ℝ} (hH : IsGreensKernelTot1 T m M H) :
    ¬ (∀ t ∈ symInterval T, ∀ s ∈ symInterval T, 0 < H t s) := by
  intro hpos
  rcases (isGreensKernelTot1_iff).mp hH with ⟨_, hcont, _, huniq⟩
  let ω : ℝ := Real.pi / T
  have hω : 0 < ω := div_pos Real.pi_pos hT
  let v : ℝ → ℝ := fun t ↦ 1 + Real.cos (ω * t)
  have hv_nn : ∀ t : ℝ, 0 ≤ v t := fun t ↦ by
    dsimp only [v]; linarith [Real.neg_one_le_cos (ω * t)]
  have hv_cd : ContDiff ℝ ⊤ v :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hv_d1 : ∀ t : ℝ, HasDerivAt v (-ω * Real.sin (ω * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun x ↦ ω * x) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    exact ((hasDerivAt_const t (1 : ℝ)).add
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin)).congr_deriv (by ring)
  have hderiv_eq : deriv v = fun t ↦ -ω * Real.sin (ω * t) := funext fun t ↦ (hv_d1 t).deriv
  have hdv_cd : ContDiff ℝ ⊤ (deriv v) := by
    rw [hderiv_eq]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  let σ : ℝ → ℝ := fun t ↦ -ω ^ 2 * Real.cos (ω * t) + m * v (-t) + M * v (piecewiseArg t)
  have hσ_int : IntegrableOn σ (symInterval T) := by
    have h1 : Continuous (fun t : ℝ ↦ -ω ^ 2 * Real.cos (ω * t) + m * v (-t)) := by fun_prop
    have h1_int : IntegrableOn (fun t : ℝ ↦ -ω ^ 2 * Real.cos (ω * t) + m * v (-t))
        (symInterval T) := by
      rw [symInterval_def]; exact h1.continuousOn.integrableOn_Icc
    exact h1_int.add ((integrableOn_comp_piecewiseArg T v).const_mul M)
  have hv_negT : v (-T) = 0 := by
    dsimp only [v, ω]
    rw [show Real.pi / T * -T = -Real.pi by field_simp [hT.ne'], Real.cos_neg, Real.cos_pi]
    ring
  have hv_T : v T = 0 := by
    dsimp only [v, ω]
    rw [show Real.pi / T * T = Real.pi by field_simp [hT.ne'], Real.cos_pi]
    ring
  have hdv_eq : deriv v (-T) = deriv v T := by
    rw [hderiv_eq]
    dsimp only [ω]
    rw [show Real.pi / T * -T = -Real.pi by field_simp [hT.ne'],
      show Real.pi / T * T = Real.pi by field_simp [hT.ne'], Real.sin_neg, Real.sin_pi]
    ring
  have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
      HasDerivAt (deriv v) (σ t - m * v (-t) - M * v (piecewiseArg t)) t := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [hderiv_eq]
    have hlin : HasDerivAt (fun x ↦ ω * x) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    exact (((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul (-ω)).congr_deriv
      (by dsimp only [σ]; ring)
  have hv_sol : IsLinearSolW21 T m M σ v :=
    (isLinearSolW21_iff).mpr ⟨(isW21On_iff).mpr ⟨hv_cd.contDiffOn.of_le le_top,
      (hdv_cd.contDiffOn.of_le le_top).absolutelyContinuousOnInterval⟩, hae,
      by rw [hv_T, hv_negT], hdv_eq⟩
  have hT_mem : T ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith, le_rfl⟩
  have hrep := huniq σ v hσ_int hv_sol T hT_mem
  rw [hv_T] at hrep
  have hM_pos : 0 < M := lt_trans (sq_pos_of_pos hω) hM
  have hσ_nn : ∀ t ∈ symInterval T, 0 ≤ σ t := by
    intro t ht
    rw [mem_symInterval_iff] at ht
    have hm_term : 0 ≤ m * v (-t) := mul_nonneg hm (hv_nn (-t))
    have hM_term : 0 ≤ M * v (piecewiseArg t) := mul_nonneg hM_pos.le (hv_nn _)
    rcases le_or_gt (T / 2) |t| with hge | hlt
    · have hlo : Real.pi / 2 ≤ ω * |t| := by
        dsimp only [ω]; rw [div_mul_eq_mul_div, le_div_iff₀ hT]
        nlinarith [Real.pi_pos]
      have hhi : ω * |t| ≤ Real.pi := by
        dsimp only [ω]; rw [div_mul_eq_mul_div, div_le_iff₀ hT]
        nlinarith [Real.pi_pos, abs_le.mpr ht]
      have hcos_np : Real.cos (ω * t) ≤ 0 := by
        rw [← Real.cos_abs, abs_mul, abs_of_pos hω]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith [Real.pi_pos])
      have h1 : 0 ≤ -ω ^ 2 * Real.cos (ω * t) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg ω)) hcos_np
      dsimp only [σ]; linarith
    · have hp_abs : |piecewiseArg t| ≤ |t| := by
        rw [piecewiseArg_def]
        rcases le_total 0 t with h0 | h0
        · rw [piecewiseArgInt_of_nonneg h0]
          have hfl0 : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
          rw [abs_of_nonneg hfl0, abs_of_nonneg h0]
          exact Int.floor_le t
        · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg, abs_neg]
          have hfl0 : (0 : ℝ) ≤ (⌊-t⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by linarith)
          rw [abs_of_nonneg hfl0, abs_of_nonpos h0]
          exact Int.floor_le (-t)
      have harg_lt : |ω * piecewiseArg t| < Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hω]
        have hlt1 : ω * |piecewiseArg t| < ω * (T / 2) :=
          mul_lt_mul_of_pos_left (hp_abs.trans_lt hlt) hω
        have heq : ω * (T / 2) = Real.pi / 2 := by dsimp only [ω]; field_simp [hT.ne']
        linarith
      have hcos_nn : 0 ≤ Real.cos (ω * piecewiseArg t) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_lt.mp harg_lt).1, Real.pi_pos],
          (abs_lt.mp harg_lt).2.le⟩
      have hv_ge1 : 1 ≤ v (piecewiseArg t) := by dsimp only [v]; linarith
      have hM_ge : M ≤ M * v (piecewiseArg t) := le_mul_of_one_le_right hM_pos.le hv_ge1
      have h1_ge : -ω ^ 2 ≤ -ω ^ 2 * Real.cos (ω * t) := by
        have := mul_le_mul_of_nonpos_left (Real.cos_le_one (ω * t))
          (neg_nonpos.mpr (sq_nonneg ω))
        linarith
      dsimp only [σ, ω] at h1_ge ⊢
      linarith
  let δ : ℝ := min (1 / 2) (T / 2)
  have hδ0 : 0 < δ := by positivity
  have hδT : δ < T := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let σ₀ : ℝ → ℝ := fun t ↦ -ω ^ 2 * Real.cos (ω * t) + m * v (-t) + M * 2
  have hσ₀_cont : Continuous σ₀ := by fun_prop
  have hσ₀_pos : 0 < σ₀ 0 := by
    dsimp only [σ₀, v, ω]
    simp only [mul_zero, neg_zero, Real.cos_zero]
    linarith
  have hσ_eq_on : ∀ t ∈ Icc (-δ) δ, σ t = σ₀ t := by
    intro t ht
    have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp0 : piecewiseArg t = 0 := piecewiseArg_Ioo_neg_one_one (abs_lt.mp ht1)
    dsimp only [σ, σ₀, v]
    rw [hp0, mul_zero, Real.cos_zero]
    norm_num
  have hHT_cont : ContinuousOn (fun s ↦ H T s) (symInterval T) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hT_mem, hs⟩
  have hsub_δ : Icc (-δ) δ ⊆ symInterval T := fun s hs ↦
    mem_symInterval_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint_pos_δ : 0 < ∫ s in (-δ)..δ, H T s * σ s := by
    have hcont_δ : ContinuousOn (fun s ↦ H T s * σ₀ s) (Icc (-δ) δ) :=
      (hHT_cont.mono hsub_δ).mul hσ₀_cont.continuousOn
    have hpos_δ : 0 < ∫ s in (-δ)..δ, H T s * σ₀ s := by
      simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith : -δ < δ) continuousOn_const hcont_δ
        (fun s hs ↦ mul_nonneg (hpos T hT_mem s (hsub_δ (Ioc_subset_Icc_self hs))).le
          (hσ_eq_on s (Ioc_subset_Icc_self hs) ▸ hσ_nn s (hsub_δ (Ioc_subset_Icc_self hs))))
        ⟨0, ⟨by linarith, hδ0.le⟩, mul_pos (hpos T hT_mem 0
          (mem_symInterval_iff.mpr ⟨by linarith, hT.le⟩)) hσ₀_pos⟩
    have hcongr : (∫ s in (-δ)..δ, H T s * σ s) = ∫ s in (-δ)..δ, H T s * σ₀ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs; rw [hσ_eq_on s hs]
    linarith
  have hint_all : IntervalIntegrable (fun s ↦ H T s * σ s) volume (-T) T := by
    have hσ_ii : IntervalIntegrable σ volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith), ← symInterval_def]
      exact hσ_int
    exact hσ_ii.continuousOn_mul (by rwa [uIcc_of_le (by linarith), ← symInterval_def])
  have hi1 : IntervalIntegrable (fun s ↦ H T s * σ s) volume (-T) (-δ) :=
    hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith))
  have hi2 : IntervalIntegrable (fun s ↦ H T s * σ s) volume (-δ) δ :=
    hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) hδT.le)
  have hi3 : IntervalIntegrable (fun s ↦ H T s * σ s) volume δ T :=
    hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left (by linarith))
  have hsplit : (∫ s in (-T)..T, H T s * σ s) =
      ((∫ s in (-T)..(-δ), H T s * σ s) + (∫ s in (-δ)..δ, H T s * σ s)) +
        (∫ s in δ..T, H T s * σ s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hnn1 : 0 ≤ ∫ s in (-T)..(-δ), H T s * σ s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
      mul_nonneg (hpos T hT_mem s (mem_symInterval_iff.mpr ⟨hs.1, by linarith [hs.2]⟩)).le
        (hσ_nn s (mem_symInterval_iff.mpr ⟨hs.1, by linarith [hs.2]⟩))
  have hnn3 : 0 ≤ ∫ s in δ..T, H T s * σ s :=
    intervalIntegral.integral_nonneg hδT.le fun s hs ↦
      mul_nonneg (hpos T hT_mem s (mem_symInterval_iff.mpr ⟨by linarith [hs.1], hs.2⟩)).le
        (hσ_nn s (mem_symInterval_iff.mpr ⟨by linarith [hs.1], hs.2⟩))
  linarith

/-! ### Section 3: Analytic helpers and forward shifted-eigenfunction bridge -/

/-- Fundamental theorem of calculus on `[a, b]` for a continuous function differentiable outside a
finite set `S` with an interval-integrable derivative `g'`. -/
lemma integral_eq_sub_of_hasDerivAt_off_finset (S : Finset ℝ) :
    ∀ {a b : ℝ} {g g' : ℝ → ℝ}, a ≤ b → ContinuousOn g (Icc a b) →
      IntervalIntegrable g' volume a b →
      (∀ x ∈ Ioo a b, x ∉ (S : Set ℝ) → HasDerivAt g (g' x) x) →
      ∫ x in a..b, g' x = g b - g a := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b g g' hab hg hg' hd
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
        (fun x hx ↦ hd x hx (by simp)) hg'
        ((hg a ⟨le_rfl, hab⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt) Ioo_subset_Icc_self)))
        ((hg b ⟨hab, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hlt) Ioo_subset_Icc_self)))
  | @insert c S _ ih =>
    intro a b g g' hab hg hg' hd
    by_cases hcab : c ∈ Ioo a b
    · have hg1 : IntervalIntegrable g' volume a c := hg'.mono_set (by
        rw [uIcc_of_le hcab.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hcab.2.le)
      have hg2 : IntervalIntegrable g' volume c b := hg'.mono_set (by
        rw [uIcc_of_le hcab.2.le, uIcc_of_le hab]; exact Icc_subset_Icc_left hcab.1.le)
      have h1 := ih hcab.1.le (hg.mono (Icc_subset_Icc_right hcab.2.le)) hg1
        fun x hx hxS ↦ hd x ⟨hx.1, hx.2.trans hcab.2⟩ (by simp [hx.2.ne, hxS])
      have h2 := ih hcab.2.le (hg.mono (Icc_subset_Icc_left hcab.1.le)) hg2
        fun x hx hxS ↦ hd x ⟨hcab.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxS])
      rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2, h1, h2]; ring
    · refine ih hab hg hg' fun x hx hxS ↦ hd x hx ?_
      simp only [Finset.coe_insert, mem_insert_iff, not_or]
      exact ⟨fun hxc ↦ hcab (hxc ▸ hx), hxS⟩

/-- Joins absolute continuity of `f` across two adjacent intervals `[a, c]` and `[c, b]`. -/
lemma ac_join {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf1 : AbsolutelyContinuousOnInterval f a c)
    (hf2 : AbsolutelyContinuousOnInterval f c b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hi1 := hf1.intervalIntegrable_deriv
  have hi2 := hf2.intervalIntegrable_deriv
  have hall : IntervalIntegrable (deriv f) volume a b := hi1.trans hi2
  have hrep : ∀ t ∈ Icc a b, f t = f a + ∫ r in a..t, deriv f r := by
    intro t ht
    rcases le_total t c with htc | hct
    · have hsub := hf1.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hac]; exact Icc_subset_Icc_right htc)
      linarith [hsub.integral_deriv_eq_sub]
    · have hsub := hf2.mono (by
        rw [uIcc_of_le hct, uIcc_of_le hcb]; exact Icc_subset_Icc_right ht.2)
      have hi2' := hi2.mono_set (by
        rw [uIcc_of_le hct, uIcc_of_le hcb]; exact Icc_subset_Icc_right ht.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2',
        hf1.integral_deriv_eq_sub, hsub.integral_deriv_eq_sub]; ring
  exact ((contDiffOn_const (c := f a)).absolutelyContinuousOnInterval.add
    (hall.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr fun t ht ↦ by
      rw [uIcc_of_le (hac.trans hcb)] at ht; exact (hrep t ht).symm

/-- Absolute continuity on `[a, b] ⊆ [-T, T]` of a continuous extension `g` of the partial
derivative `t ↦ ∂_t H(t, s₀)` away from the diagonal point `s₀`. -/
lemma greensKernel_deriv_t_ac_off {T m M s₀ a b : ℝ} (hT : 0 < T)
    {H : ℝ → ℝ → ℝ} (hcar : SatisfiesPropCarah T m M H) (hs₀ : s₀ ∈ symInterval T)
    (hab : a ≤ b) (hsub : Icc a b ⊆ symInterval T) (hs₀_out : s₀ ∉ Ioo a b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hg_eq : EqOn g (fun t ↦ deriv (fun y ↦ H y s₀) t) (Ioo a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  let ψ : ℝ → ℝ := fun t ↦ -m * H (-t) s₀ - M * H (piecewiseArg t) s₀
  have hH_neg_cont : ContinuousOn (fun t ↦ H (-t) s₀) (symInterval T) :=
    hcar.continuousOn.comp (continuousOn_neg.prodMk continuousOn_const) fun t ht ↦
      ⟨mem_symInterval_iff.mpr ⟨by linarith [(mem_symInterval_iff.mp ht).2],
        by linarith [(mem_symInterval_iff.mp ht).1]⟩, hs₀⟩
  have hψ_int : IntegrableOn ψ (symInterval T) := by
    have h1 : IntegrableOn (fun t ↦ -m * H (-t) s₀) (symInterval T) := by
      rw [symInterval_def] at hH_neg_cont ⊢
      exact (continuousOn_const.mul hH_neg_cont).integrableOn_Icc
    exact h1.sub ((integrableOn_comp_piecewiseArg T (fun x ↦ H x s₀)).const_mul M)
  have hψ_ii_T : IntervalIntegrable ψ volume (-T) T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith),
      ← symInterval_def]; exact hψ_int
  have hsub' : Icc a b ⊆ Icc (-T) T := by rwa [← symInterval_def]
  have hψ_ii : IntervalIntegrable ψ volume a b :=
    hψ_ii_T.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact hsub')
  let S : Finset ℝ := (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ))
  have hrep : ∀ t ∈ Icc a b, g t = g a + ∫ r in a..t, ψ r := by
    intro t ht
    have hsub_t : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hψ_t : IntervalIntegrable ψ volume a t :=
      hψ_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub_t)
    have hd : ∀ x ∈ Ioo a t, x ∉ (S : Set ℝ) → HasDerivAt g (ψ x) x := by
      intro x hx hxS
      have hx_ab : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le ht.2⟩
      have hx_T : x ∈ Ioo (-T) T := by
        have h1 := hsub' ⟨hx_ab.1.le, hx_ab.2.le⟩
        exact ⟨lt_of_le_of_ne h1.1 fun h ↦ by have := (hsub' ⟨le_rfl, hab⟩).1; linarith [hx_ab.1],
          lt_of_le_of_ne h1.2 fun h ↦ by have := (hsub' ⟨hab, le_rfl⟩).2; linarith [hx_ab.2]⟩
      have hxD : x ∉ jumpPoints T \ {0} := by
        rintro ⟨hjp, _⟩; apply hxS
        rw [jumpPoints_def] at hjp; rcases hjp with ⟨j, hj, rfl⟩
        exact Finset.mem_image_of_mem _ hj
      exact (hcar.hasDerivAt_t_deriv s₀ hs₀ x hx_T (fun h ↦ hs₀_out (h ▸ hx_ab))
        hxD).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_ab.1 hx_ab.2) fun y hy ↦ hg_eq hy)
    linarith [integral_eq_sub_of_hasDerivAt_off_finset S ht.1 (hg_cont.mono hsub_t) hψ_t hd]
  exact ((contDiffOn_const (c := g a)).absolutelyContinuousOnInterval.add
    (hψ_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr fun t ht ↦ by
      rw [uIcc_of_le hab] at ht; exact (hrep t ht).symm

/-- Glues continuity on `(-∞, a]` and `[a, b]` into continuity on `(-∞, b]`. -/
lemma continuousOn_Iic_glue {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h1 : ContinuousOn f₁ (Iic a)) (h2 : ContinuousOn f₂ (Icc a b)) (ha : f₁ a = f₂ a) :
    ContinuousOn (fun t ↦ if t ≤ a then f₁ t else f₂ t) (Iic b) := by
  have hIic : {r : ℝ | r ≤ a} = Iic a := rfl
  refine ContinuousOn.if (fun y hy ↦ ?_)
    (h1.mono (by rw [hIic, closure_Iic]; exact inter_subset_right))
    (h2.mono (by
      rw [show {r : ℝ | ¬ r ≤ a} = Ioi a from ext fun _ ↦ not_le, closure_Ioi,
        inter_comm (Iic b) (Ici a), Ici_inter_Iic]))
  have hy_eq : y = a := by rw [hIic, frontier_Iic] at hy; exact hy.2
  rw [hy_eq, ha]

/-- Glues continuity on `[a, b]` and `[b, ∞)` into continuity on `[a, ∞)`. -/
lemma continuousOn_Ici_glue {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h1 : ContinuousOn f₁ (Icc a b)) (h2 : ContinuousOn f₂ (Ici b)) (hb : f₁ b = f₂ b) :
    ContinuousOn (fun t ↦ if t ≤ b then f₁ t else f₂ t) (Ici a) := by
  have hIic : {r : ℝ | r ≤ b} = Iic b := rfl
  refine ContinuousOn.if (fun y hy ↦ ?_)
    (h1.mono (by rw [hIic, closure_Iic, Ici_inter_Iic]))
    (h2.mono (by
      rw [show {r : ℝ | ¬ r ≤ b} = Ioi b from ext fun _ ↦ not_le, closure_Ioi]
      exact inter_subset_right))
  have hy_eq : y = b := by rw [hIic, frontier_Iic] at hy; exact hy.2
  rw [hy_eq, hb]

/-- Extends a function continuous on `(a, b)` with finite one-sided endpoint limits `lA` at `a⁺`
and `lB` at `b⁻` to a function continuous on `[a, b]`. -/
lemma continuousOn_of_tendsto_endpoints {a b lA lB : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo a b))
    (hA : Tendsto f (𝓝[>] a) (𝓝 lA)) (hB : Tendsto f (𝓝[<] b) (𝓝 lB)) :
    ContinuousOn (fun t ↦ if t ≤ a then lA else if t < b then f t else lB) (Icc a b) := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ a then lA else if t < b then f t else lB
  change ContinuousOn g (Icc a b)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hat_eq | hat
  · subst hat_eq
    have hga : g a = lA := by simp [g]
    rw [ContinuousWithinAt, hga]
    have hsub : 𝓝[Icc a b] a ≤ pure a ⊔ 𝓝[>] a := by
      rw [← nhdsWithin_insert]
      exact nhdsWithin_mono a fun x hx ↦
        (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inl h.symm) Or.inr
    refine (tendsto_sup.mpr ⟨hga ▸ tendsto_pure_nhds g a, ?_⟩).mono_left hsub
    exact hA.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun x hx ↦ by
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)])
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · subst htb_eq
      have hgb : g t = lB := by
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hat)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl t))]
      rw [ContinuousWithinAt, hgb]
      have hsub : 𝓝[Icc a t] t ≤ pure t ⊔ 𝓝[<] t := by
        rw [← nhdsWithin_insert]
        exact nhdsWithin_mono t fun x hx ↦ (eq_or_lt_of_le hx.2).elim Or.inl Or.inr
      refine (tendsto_sup.mpr ⟨hgb ▸ tendsto_pure_nhds g t, ?_⟩).mono_left hsub
      exact hB.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) fun x hx ↦ by
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)])
    · refine ((hf_cont t ⟨hat, htb⟩).continuousAt
        (Ioo_mem_nhds hat htb)).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hat htb)] with x hx
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]
      · dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hat)),
          ite_eq_left_iff.mpr (fun h ↦ absurd htb h)]

/-- Translation preserves right-hand punctured neighborhoods `𝓝[>] a`. -/
lemma tendsto_add_const_nhdsGT (a c : ℝ) :
    Tendsto (fun x : ℝ ↦ x + c) (𝓝[>] a) (𝓝[>] (a + c)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])

/-- Translation preserves left-hand punctured neighborhoods `𝓝[<] b`. -/
lemma tendsto_add_const_nhdsLT (b c : ℝ) :
    Tendsto (fun x : ℝ ↦ x + c) (𝓝[<] b) (𝓝[<] (b + c)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mem_Iio.mpr (by linarith [mem_Iio.mp hx])

/-- Simplification of `dirichletShiftRHS` at the endpoint shift `s₀ = T` for `t ∈ (-T, T)`. -/
lemma dirichletShiftRHS_eq_of_at_T {T m M : ℝ} (z : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (-T) T) :
    dirichletShiftRHS T m M T z t = -m * z (-t) - M * z (piecewiseArg t) := by
  by_cases hnat : ∃ n : ℕ, T = (n : ℝ)
  · rw [dirichletShiftRHS_of_nat hnat]
    split_ifs <;> try (exfalso; linarith [ht.1])
    ring_nf
  · rw [dirichletShiftRHS_of_not_nat hnat]
    dsimp only
    have hcut : min (piecewiseArg T + 1 - T - T) (-T) ≤ -T := min_le_right _ _
    split_ifs <;> try (exfalso; linarith [ht.1, hcut])
    ring_nf

/-- Bounds `-T < [u] ≤ s₀` for `u ∈ (-T, s₀)` when `T > 0` and `s₀ ≥ 0`. -/
lemma piecewiseArg_Ioo_neg_T_bound {T s₀ u : ℝ} (hT : 0 < T) (hs₀ : 0 ≤ s₀)
    (hu : u ∈ Ioo (-T) s₀) : -T < piecewiseArg u ∧ piecewiseArg u ≤ s₀ := by
  rw [piecewiseArg_def]
  rcases le_total 0 u with h0 | h0
  · rw [piecewiseArgInt_of_nonneg h0]
    have hfl0 : (0 : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h0
    exact ⟨by linarith [hu.1], (Int.floor_le u).trans hu.2.le⟩
  · rw [piecewiseArgInt_of_nonpos h0, Int.cast_neg]
    have hfl0 : (0 : ℝ) ≤ (⌊-u⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by linarith)
    exact ⟨by linarith [Int.floor_le (-u), hu.1], by linarith⟩

private lemma exists_ne_zero_of_deriv_jump {T : ℝ} (hT : 0 < T) {z dz : ℝ → ℝ}
    (hdz_cont : Continuous dz) (hderiv_eq : deriv z = dz)
    (hjump_z : deriv z (-T) - deriv z T = 1) :
    ∃ t ∈ symInterval T, z t ≠ 0 := by
  by_contra hall; push Not at hall
  have hdz0 : ∀ t ∈ Ioo (-T) T, dz t = 0 := fun t ht ↦ by
    rw [← hderiv_eq]
    have hev : z =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun y hy ↦ hall y (mem_symInterval_iff.mpr ⟨hy.1.le, hy.2.le⟩)
    rw [hev.deriv_eq, deriv_const]
  have hlP0 : dz (-T) = 0 :=
    tendsto_nhds_unique
      (hdz_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-T))))
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhdsGT (by linarith : -T < T)) fun x hx ↦ (hdz0 x hx).symm))
  have hlM0 : dz T = 0 :=
    tendsto_nhds_unique
      (hdz_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T)))
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhdsLT (by linarith : -T < T)) fun x hx ↦ (hdz0 x hx).symm))
  rw [← hderiv_eq] at hlP0 hlM0; linarith

private lemma dirichletShiftRHS_shift_left {T m M s₀ t : ℝ}
    (hs₀0 : 0 ≤ s₀) (hs₀T : s₀ < T) (ht1 : -T < t) (ht2 : t < -s₀)
    {v z : ℝ → ℝ}
    (hz : ∀ x ∈ Icc (-T) T,
      z x = if x ≤ -s₀ then v (T + x + s₀) else v (-T + x + s₀)) :
    dirichletShiftRHS T m M s₀ z t =
      -m * v (-(T + t + s₀)) - M * v (piecewiseArg (T + t + s₀)) := by
  let u := T + t + s₀
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_lt : u < T := by dsimp only [u]; linarith
  have hm_arg_mem : -t - 2 * s₀ ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  have hm_arg_gt : ¬ (-t - 2 * s₀ ≤ -s₀) := not_le.mpr (by linarith)
  have hzm : z (-t - 2 * s₀) = v (-u) := by
    rw [hz (-t - 2 * s₀) hm_arg_mem, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_arg_gt)]
    congr 1; dsimp only [u]; ring
  have hp_nn : 0 ≤ piecewiseArg u := by
    rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hu_pos.le]
    exact_mod_cast Int.floor_nonneg.mpr hu_pos.le
  have hp_le : piecewiseArg u ≤ u := by
    rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hu_pos.le]; exact Int.floor_le u
  by_cases hnat : ∃ n : ℕ, s₀ = (n : ℝ)
  · rw [dirichletShiftRHS_of_nat hnat, ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h), hzm]
    rcases hnat with ⟨n, rfl⟩
    have hn_le : (n : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by push_cast; dsimp only [u]; linarith)
    have hs_le_p : (n : ℝ) ≤ piecewiseArg u := by
      rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hu_pos.le]; exact_mod_cast hn_le
    have harg_mem : -T + piecewiseArg u - (n : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
    have harg_le : -T + piecewiseArg u - (n : ℝ) ≤ -(n : ℝ) := by linarith
    change -m * v (-u) - M * z (-T + piecewiseArg u - (n : ℝ)) =
      -m * v (-u) - M * v (piecewiseArg u)
    rw [hz (-T + piecewiseArg u - (n : ℝ)) harg_mem,
      ite_eq_left_iff.mpr (fun h ↦ absurd harg_le h),
      show T + (-T + piecewiseArg u - (n : ℝ)) + (n : ℝ) = piecewiseArg u by ring]
  · rw [dirichletShiftRHS_of_not_nat hnat]; dsimp only
    set cut := min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀)
    have hps_nn : 0 ≤ piecewiseArg s₀ := by
      rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]
      exact_mod_cast Int.floor_nonneg.mpr hs₀0
    have hps_le : piecewiseArg s₀ ≤ s₀ := by
      rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]; exact Int.floor_le s₀
    have hps_lt_p1 : s₀ < piecewiseArg s₀ + 1 := by
      rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]; exact Int.lt_floor_add_one s₀
    by_cases hcut : t < cut
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcut h), hzm]
      have hu_lt_p1 : u < piecewiseArg s₀ + 1 := by
        have h1 : cut ≤ piecewiseArg s₀ + 1 - s₀ - T := min_le_left _ _
        dsimp only [u]; linarith
      have hp_eq : piecewiseArg u = piecewiseArg s₀ := by
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hu_pos.le,
          piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0]
        congr 1; refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · exact_mod_cast (Int.floor_le s₀).trans (by dsimp only [u]; linarith)
        · rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0] at hu_lt_p1; exact hu_lt_p1
      rw [hp_eq]
      have harg_mem : T + piecewiseArg s₀ - s₀ ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
      have harg_gt : ¬ (T + piecewiseArg s₀ - s₀ ≤ -s₀) := not_le.mpr (by linarith)
      rw [hz (T + piecewiseArg s₀ - s₀) harg_mem, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_gt),
        show -T + (T + piecewiseArg s₀ - s₀) + s₀ = piecewiseArg s₀ by ring]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcut),
        ite_eq_left_iff.mpr (fun h ↦ absurd ht2 h), hzm]
      have hcut_eq : cut = piecewiseArg s₀ + 1 - s₀ - T := by
        by_contra hne
        have hle : -s₀ ≤ piecewiseArg s₀ + 1 - s₀ - T := by
          by_contra hlt; push Not at hlt; exact hne (min_eq_left hlt.le)
        have hmin : cut = -s₀ := min_eq_right hle
        exact hcut (hmin ▸ ht2)
      have hp1_le_u : piecewiseArg s₀ + 1 ≤ u := by
        have : cut ≤ t := not_lt.mp hcut; rw [hcut_eq] at this; dsimp only [u]; linarith
      have hp1_le_p : piecewiseArg s₀ + 1 ≤ piecewiseArg u := by
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hs₀0] at hp1_le_u ⊢
        rw [piecewiseArg_def, piecewiseArgInt_of_nonneg hu_pos.le]
        exact_mod_cast Int.le_floor.mpr (by push_cast; linarith : ((⌊s₀⌋ + 1 : ℤ) : ℝ) ≤ u)
      have harg_mem : -T + piecewiseArg u - s₀ ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
      have harg_le : -T + piecewiseArg u - s₀ ≤ -s₀ := by linarith
      change -m * v (-u) - M * z (-T + piecewiseArg u - s₀) =
        -m * v (-u) - M * v (piecewiseArg u)
      rw [hz (-T + piecewiseArg u - s₀) harg_mem,
        ite_eq_left_iff.mpr (fun h ↦ absurd harg_le h),
        show T + (-T + piecewiseArg u - s₀) + s₀ = piecewiseArg u by ring]

private lemma dirichletShiftRHS_shift_right {T m M s₀ t : ℝ} (hT : 0 < T)
    (hs₀0 : 0 ≤ s₀) (hs₀T : s₀ < T) (ht1 : -s₀ < t) (ht2 : t < T)
    {v z : ℝ → ℝ}
    (hz : ∀ x ∈ Icc (-T) T,
      z x = if x ≤ -s₀ then v (T + x + s₀) else v (-T + x + s₀)) :
    dirichletShiftRHS T m M s₀ z t =
      -m * v (-(-T + t + s₀)) - M * v (piecewiseArg (-T + t + s₀)) := by
  let u := -T + t + s₀
  obtain ⟨hp_gt, hp_le⟩ := piecewiseArg_Ioo_neg_T_bound hT hs₀0 (u := u)
    ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hM_arg_mem : T + piecewiseArg u - s₀ ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  have hM_arg_gt : ¬ (T + piecewiseArg u - s₀ ≤ -s₀) := not_le.mpr (by linarith)
  have hzM : z (T + piecewiseArg u - s₀) = v (piecewiseArg u) := by
    rw [hz (T + piecewiseArg u - s₀) hM_arg_mem, ite_eq_right_iff.mpr (fun h ↦ absurd h hM_arg_gt)]
    congr 1; ring
  have hnot1 : ¬ t < -s₀ := not_lt.mpr ht1.le
  have hzm_eq : (if t < T - 2 * s₀ then -m * z (-t - 2 * s₀)
      else -m * z (-t - 2 * s₀ + 2 * T)) = -m * v (-u) := by
    split_ifs with hlt
    · rw [hz (-t - 2 * s₀) ⟨by linarith, by linarith⟩,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -t - 2 * s₀ ≤ -s₀) h)]
      congr 2; dsimp only [u]; ring
    · rw [hz (-t - 2 * s₀ + 2 * T) ⟨by linarith, by linarith⟩,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith)))]
      congr 2; dsimp only [u]; ring
  by_cases hnat : ∃ n : ℕ, s₀ = (n : ℝ)
  · rw [dirichletShiftRHS_of_nat hnat, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
      ← hzm_eq, hzM]
    split_ifs <;> ring
  · rw [dirichletShiftRHS_of_not_nat hnat]; dsimp only
    have hnot_cut : ¬ t < min (piecewiseArg s₀ + 1 - s₀ - T) (-s₀) :=
      not_lt.mpr ((min_le_right _ _).trans ht1.le)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_cut),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), ← hzm_eq, hzM]
    split_ifs <;> ring

/-- Shifted-eigenfunction construction from a zero of `H(·, s₀)` on the diagonal:
if `H` satisfies Proposition `\ref{carah}` and the unit jump condition at `s₀ ∈ [0, T]`,
`H(s₀, s₀) = 0`, and `H(t, s₀) ≥ 0` on `[-T, T]`, then shifting `H(·, s₀)` produces a nonnegative
`W^{2,1}` solution `z` of `(znoentero)`/`(zentero)` with `z(-T) = z(T) = 0` and
`z'(-T) - z'(T) = 1`. -/
theorem isDirichletEigenShift_of_greensKernel_zero {T m M s₀ : ℝ} (hT : 0 < T)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) T) {H : ℝ → ℝ → ℝ}
    (hcar : SatisfiesPropCarah T m M H)
    (hjump : HasGreensUnitJumpAt T s₀ H) (hzero : H s₀ s₀ = 0)
    (hnn : ∀ t ∈ symInterval T, 0 ≤ H t s₀) :
    ∃ z : ℝ → ℝ, IsW21On T z ∧ (∀ t ∈ symInterval T, 0 ≤ z t) ∧
      z (-T) = 0 ∧ z T = 0 ∧ deriv z (-T) - deriv z T = 1 ∧
      (∃ t ∈ symInterval T, z t ≠ 0) ∧
      (∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z t) t) := by
  have hs₀_mem : s₀ ∈ symInterval T := mem_symInterval_iff.mpr ⟨by linarith [hs₀.1], hs₀.2⟩
  let v : ℝ → ℝ := fun x ↦ H x s₀
  have hv_cont : ContinuousOn v (Icc (-T) T) := by
    rw [← symInterval_def]
    exact hcar.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, hs₀_mem⟩
  rcases lt_or_eq_of_le hs₀.2 with hs_lt | hs_eq
  · have hs₀_Ioo : s₀ ∈ Ioo (-T) T := ⟨by linarith [hs₀.1], hs_lt⟩
    rw [hasGreensUnitJumpAt_iff_lt hs_lt] at hjump
    obtain ⟨lMinus, lPlus, hlM, hlP, hdiff⟩ := hjump
    set dHT : ℝ := deriv v T
    have hd_negT : deriv v (-T) = dHT := (hcar.deriv_t_periodic s₀ hs₀_Ioo).symm
    have htend_T := hcar.deriv_t_periodic_tendsto s₀ hs₀_Ioo
    let z₀ : ℝ → ℝ := fun t ↦ if t ≤ -s₀ then v (T + t + s₀) else v (-T + t + s₀)
    have hz₀_cont : ContinuousOn z₀ (Icc (-T) T) := by
      have hIic : {r : ℝ | r ≤ -s₀} = Iic (-s₀) := rfl
      refine ContinuousOn.if (fun y hy ↦ ?_) ?_ ?_
      · have hy_eq : y = -s₀ := by rw [hIic, frontier_Iic] at hy; exact hy.2
        rw [hy_eq, show T + -s₀ + s₀ = T by ring, show -T + -s₀ + s₀ = -T by ring]
        exact hcar.periodic_t s₀ hs₀_mem
      · rw [hIic, closure_Iic]
        exact hv_cont.comp (continuous_const.add continuous_id |>.add continuous_const).continuousOn
          fun y hy ↦ ⟨by linarith [hy.1.1, hs₀.1], by linarith [mem_Iic.mp hy.2]⟩
      · rw [show {r : ℝ | ¬ r ≤ -s₀} = Ioi (-s₀) from ext fun _ ↦ not_le, closure_Ioi]
        exact hv_cont.comp (continuous_const.add continuous_id |>.add continuous_const).continuousOn
          fun y hy ↦ ⟨by linarith [mem_Ici.mp hy.2], by linarith [hy.1.2, hs_lt]⟩
    let f₂ : ℝ → ℝ := fun t ↦
      if t ≤ -T then lPlus else if t < -s₀ then deriv v (T + t + s₀) else dHT
    let f₃ : ℝ → ℝ := fun t ↦
      if t ≤ -s₀ then dHT else if t < T then deriv v (-T + t + s₀) else lMinus
    have hf₂_Icc : ContinuousOn f₂ (Icc (-T) (-s₀)) := by
      refine continuousOn_of_tendsto_endpoints (by linarith : -T < -s₀) ?_ ?_ ?_
      · refine (hcar.deriv_t_continuousOn s₀ hs₀_mem).comp
          (continuous_const.add continuous_id |>.add continuous_const).continuousOn fun t ht ↦
          ⟨mem_symInterval_iff.mpr ⟨by linarith [ht.1, hs₀.1], by linarith [ht.2]⟩,
            by linarith [ht.1]⟩
      · refine hlP.comp ?_
        simpa [add_assoc, add_comm, add_left_comm] using tendsto_add_const_nhdsGT (-T) (T + s₀)
      · refine htend_T.1.comp ?_
        simpa [add_assoc, add_comm, add_left_comm] using tendsto_add_const_nhdsLT (-s₀) (T + s₀)
    have hf₃_Icc : ContinuousOn f₃ (Icc (-s₀) T) := by
      refine continuousOn_of_tendsto_endpoints (by linarith [hs₀.1] : -s₀ < T) ?_ ?_ ?_
      · refine (hcar.deriv_t_continuousOn s₀ hs₀_mem).comp
          (continuous_const.add continuous_id |>.add continuous_const).continuousOn fun t ht ↦
          ⟨mem_symInterval_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2, hs_lt]⟩,
            by linarith [ht.2]⟩
      · rw [← hd_negT]; refine htend_T.2.comp ?_
        simpa [add_assoc, add_comm, add_left_comm] using tendsto_add_const_nhdsGT (-s₀) (-T + s₀)
      · refine hlM.comp ?_
        simpa [add_assoc, add_comm, add_left_comm] using tendsto_add_const_nhdsLT T (-T + s₀)
    have hf₂_Iic : ContinuousOn f₂ (Iic (-s₀)) :=
      (continuousOn_Iic_glue (continuousOn_const (c := lPlus)) hf₂_Icc (by simp [f₂])).congr
        fun t _ ↦ by dsimp only [f₂]; split_ifs <;> rfl
    have hf₃_Ici : ContinuousOn f₃ (Ici (-s₀)) :=
      (continuousOn_Ici_glue hf₃_Icc (continuousOn_const (c := lMinus))
        (by simp [f₃, (by linarith [hs₀.1] : ¬ T ≤ -s₀)])).congr fun t _ ↦ by
        dsimp only [f₃]; split_ifs <;> try rfl
        · linarith [hs₀.1]
        · linarith
    let dz : ℝ → ℝ := fun t ↦ if t ≤ -s₀ then f₂ t else f₃ t
    have hdz_cont : Continuous dz :=
      continuous_if_le continuous_id continuous_const hf₂_Iic hf₃_Ici
        (fun x hx ↦ by rw [hx]; simp [f₂, f₃, (by linarith : ¬ -s₀ ≤ -T)])
    let z : ℝ → ℝ := fun t ↦ z₀ (-T) + ∫ r in (-T)..t, dz r
    have hz_d : ∀ t : ℝ, HasDerivAt z (dz t) t := fun t ↦
      (hdz_cont.integral_hasStrictDerivAt (-T) t).hasDerivAt.const_add (z₀ (-T))
    have hderiv_eq : deriv z = dz := funext fun t ↦ (hz_d t).deriv
    have hz_cd : ContDiff ℝ 1 z :=
      contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hz_d t).differentiableAt, hderiv_eq ▸ hdz_cont⟩
    have hz_eq : ∀ t ∈ Icc (-T) T, z t = z₀ t := by
      intro t ht
      have hd_off : ∀ x ∈ Ioo (-T) t, x ∉ (({-s₀} : Finset ℝ) : Set ℝ) →
          HasDerivAt z₀ (dz x) x := by
        intro x hx hxs
        rcases lt_or_gt_of_ne (by simpa using hxs : x ≠ -s₀) with hlt | hgt
        · have hdz_x : dz x = deriv v (T + x + s₀) := by
            dsimp only [dz, f₂]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          rw [hdz_x]
          have hd_v := (hcar.hasDerivAt_t s₀ hs₀_mem (T + x + s₀)
            ⟨by linarith [hx.1, hs₀.1], by linarith⟩ (by linarith [hx.1])).comp x
            (((hasDerivAt_const x T).add (hasDerivAt_id x)).add_const s₀)
          refine (hd_v.congr_deriv (by ring)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx.1 hlt] with y hy
          exact ite_eq_left_iff.mpr fun h ↦ absurd hy.2.le h
        · have hdz_x : dz x = deriv v (-T + x + s₀) := by
            dsimp only [dz, f₃]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
              ite_eq_left_iff.mpr (fun h ↦ absurd (hx.2.trans_le ht.2) h)]
          rw [hdz_x]
          have hd_v := (hcar.hasDerivAt_t s₀ hs₀_mem (-T + x + s₀)
            ⟨by linarith, by linarith [hx.2.trans_le ht.2, hs_lt]⟩
            (by linarith [hx.2.trans_le ht.2])).comp x
            (((hasDerivAt_const x (-T)).add (hasDerivAt_id x)).add_const s₀)
          refine (hd_v.congr_deriv (by ring)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt (hx.2.trans_le ht.2)] with y hy
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy.1)
      have hsub := integral_eq_sub_of_hasDerivAt_off_finset {-s₀} ht.1
        (hz₀_cont.mono (Icc_subset_Icc_right ht.2)) (hdz_cont.intervalIntegrable (-T) t) hd_off
      dsimp only [z]; linarith
    have hzNeg : z (-T) = 0 := by
      rw [hz_eq (-T) ⟨le_rfl, by linarith⟩]; dsimp only [z₀]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -T ≤ -s₀) h),
        show T + -T + s₀ = s₀ by ring]; exact hzero
    have hzPos : z T = 0 := by
      rw [hz_eq T ⟨by linarith, le_rfl⟩]; dsimp only [z₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [hs₀.1] : -s₀ < T))),
        show -T + T + s₀ = s₀ by ring]; exact hzero
    have hz_nn : ∀ t ∈ symInterval T, 0 ≤ z t := by
      intro t ht; rw [symInterval_def] at ht; rw [hz_eq t ht]; dsimp only [z₀]
      split_ifs with hle
      · exact hnn _ (mem_symInterval_iff.mpr ⟨by linarith [ht.1, hs₀.1], by linarith⟩)
      · exact hnn _ (mem_symInterval_iff.mpr ⟨by linarith [not_le.mp hle], by linarith [ht.2,
        hs_lt]⟩)
    have hdz_negT : deriv z (-T) = lPlus := by
      rw [hderiv_eq]; dsimp only [dz, f₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -T ≤ -s₀) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    have hdz_T : deriv z T = lMinus := by
      rw [hderiv_eq]; dsimp only [dz, f₃]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [hs₀.1] : -s₀ < T))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith [hs₀.1] : -s₀ < T))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl T))]
    have hjump_z : deriv z (-T) - deriv z T = 1 := by rw [hdz_negT, hdz_T, hdiff]
    have hz_ne := exists_ne_zero_of_deriv_jump hT hdz_cont hderiv_eq hjump_z
    have hdz_ac : AbsolutelyContinuousOnInterval (deriv z) (-T) T := by
      let gL : ℝ → ℝ := fun y ↦ if y ≤ s₀ then lPlus else if y < T then deriv v y else dHT
      have hgL_cont : ContinuousOn gL (Icc s₀ T) :=
        continuousOn_of_tendsto_endpoints hs_lt ((hcar.deriv_t_continuousOn s₀ hs₀_mem).mono
          fun y hy ↦ ⟨mem_symInterval_iff.mpr ⟨by linarith [hy.1, hs₀.1], hy.2.le⟩, hy.1.ne'⟩)
          hlP htend_T.1
      have hgL_ac : AbsolutelyContinuousOnInterval gL s₀ T :=
        greensKernel_deriv_t_ac_off hT hcar hs₀_mem hs_lt.le
          (fun y hy ↦ mem_symInterval_iff.mpr ⟨by linarith [hy.1, hs₀.1], hy.2⟩)
          (fun h ↦ lt_irrefl s₀ h.1) hgL_cont fun y hy ↦ by
            dsimp only [gL]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy.1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
      have hdz_acL : AbsolutelyContinuousOnInterval dz (-T) (-s₀) := by
        have h1 := ac_comp_add_const (by linarith : -T ≤ -s₀) (c := T + s₀)
          (by simpa [sub_add_cancel, add_sub_cancel_right] using hgL_ac)
        refine h1.congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith : -T ≤ -s₀)] at ht
        dsimp only [dz, gL]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]
        rcases eq_or_lt_of_le ht.1 with ht_eq | hlt1
        · rw [← ht_eq]; simp [f₂]
        · rcases eq_or_lt_of_le ht.2 with ht_eq | hlt2
          · rw [ht_eq]; simp [f₂, (by linarith : ¬ -s₀ ≤ -T), (by linarith : ¬ T ≤ s₀)]
          · dsimp only [f₂]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith))),
              ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : t + (T + s₀) < T) h)]
            congr 1; ring
      let gR : ℝ → ℝ := fun y ↦ if y ≤ -T then dHT else if y < s₀ then deriv v y else lMinus
      have hgR_cont : ContinuousOn gR (Icc (-T) s₀) :=
        continuousOn_of_tendsto_endpoints (by linarith [hs₀.1] : -T < s₀)
          ((hcar.deriv_t_continuousOn s₀ hs₀_mem).mono fun y hy ↦
            ⟨mem_symInterval_iff.mpr ⟨hy.1.le, by linarith [hy.2, hs_lt]⟩, hy.2.ne⟩)
          (hd_negT ▸ htend_T.2) hlM
      have hgR_ac : AbsolutelyContinuousOnInterval gR (-T) s₀ :=
        greensKernel_deriv_t_ac_off hT hcar hs₀_mem (by linarith [hs₀.1] : -T ≤ s₀)
          (fun y hy ↦ mem_symInterval_iff.mpr ⟨hy.1, by linarith [hy.2, hs_lt]⟩)
          (fun h ↦ lt_irrefl s₀ h.2) hgR_cont fun y hy ↦ by
            dsimp only [gR]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy.1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
      have hdz_acR : AbsolutelyContinuousOnInterval dz (-s₀) T := by
        have h1 := ac_comp_add_const (by linarith [hs₀.1] : -s₀ ≤ T) (c := -T + s₀)
          (by simpa [add_sub_cancel_right] using hgR_ac)
        refine h1.congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [hs₀.1] : -s₀ ≤ T)] at ht; dsimp only [dz, gR]
        rcases eq_or_lt_of_le ht.1 with ht_eq | hlt1
        · rw [← ht_eq]; simp [f₂, (by linarith : ¬ -s₀ ≤ -T)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt1))]
          rcases eq_or_lt_of_le ht.2 with ht_eq | hlt2
          · rw [ht_eq]
            simp [f₃, (by linarith [hs₀.1] : ¬ T ≤ -s₀), (by linarith [hs₀.1] : ¬ s₀ ≤ -T)]
          · dsimp only [f₃]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd hlt2 h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith))),
              ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : t + (-T + s₀) < s₀) h)]
            congr 1; ring
      rw [hderiv_eq]
      exact ac_join (by linarith : -T ≤ -s₀) (by linarith [hs₀.1] : -s₀ ≤ T) hdz_acL hdz_acR
    have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (dirichletShiftRHS T m M s₀ z t) t := by
      let S : Finset ℝ := {-T, -s₀, T} ∪
        (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ) - T - s₀) ∪
        (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ) + T - s₀)
      have hae_notS : ∀ᵐ t ∂volume.restrict (symInterval T), t ∉ (S : Set ℝ) := by
        rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using S.finite_toSet.measure_zero _
      filter_upwards [hae_notS, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)]
        with t htS ht_mem
      have ht_ns0 : t ≠ -s₀ := fun h ↦ htS (by simp [S, h])
      rw [mem_symInterval_iff] at ht_mem
      have ht1 : -T < t := lt_of_le_of_ne ht_mem.1 (fun h ↦ htS (by simp [S, h.symm]))
      have ht2 : t < T := lt_of_le_of_ne ht_mem.2 (fun h ↦ htS (by simp [S, h]))
      rw [hderiv_eq]
      rcases lt_or_gt_of_ne ht_ns0 with hlt | hgt
      · let u := T + t + s₀
        have huD : u ∉ jumpPoints T \ {0} := by
          rintro ⟨hjp, _⟩; apply htS
          rw [jumpPoints_def] at hjp; rcases hjp with ⟨j, hj, hju⟩
          simp only [S, Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_image]
          left; right; exact ⟨j, hj, by dsimp only [u] at hju; linarith⟩
        have hd_v := (hcar.hasDerivAt_t_deriv s₀ hs₀_mem u
          ⟨by dsimp only [u]; linarith [hs₀.1], by dsimp only [u]; linarith⟩
          (by dsimp only [u]; linarith) huD).comp t
          (((hasDerivAt_const t T).add (hasDerivAt_id t)).add_const s₀)
        have hd_dz : HasDerivAt dz (-m * v (-u) - M * v (piecewiseArg u)) t := by
          refine (hd_v.congr_deriv (by ring)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht1 hlt] with x hx
          dsimp only [dz, f₂]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx.2.le h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]; rfl
        rwa [dirichletShiftRHS_shift_left hs₀.1 hs_lt ht1 hlt hz_eq]
      · let u := -T + t + s₀
        have huD : u ∉ jumpPoints T \ {0} := by
          rintro ⟨hjp, _⟩; apply htS
          rw [jumpPoints_def] at hjp; rcases hjp with ⟨j, hj, hju⟩
          simp only [S, Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_image]
          right; exact ⟨j, hj, by dsimp only [u] at hju; linarith⟩
        have hd_v := (hcar.hasDerivAt_t_deriv s₀ hs₀_mem u
          ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [hs_lt]⟩
          (by dsimp only [u]; linarith) huD).comp t
          (((hasDerivAt_const t (-T)).add (hasDerivAt_id t)).add_const s₀)
        have hd_dz : HasDerivAt dz (-m * v (-u) - M * v (piecewiseArg u)) t := by
          refine (hd_v.congr_deriv (by ring)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hgt ht2] with x hx
          dsimp only [dz, f₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]; rfl
        rwa [dirichletShiftRHS_shift_right hT hs₀.1 hs_lt hgt ht2 hz_eq]
    exact ⟨z, (isW21On_iff).mpr ⟨hz_cd.contDiffOn, hdz_ac⟩,
      hz_nn, hzNeg, hzPos, hjump_z, hz_ne, hae⟩
  · subst s₀
    rw [hasGreensUnitJumpAt_iff_eq] at hjump
    obtain ⟨lMinus, lPlus, hlM, hlP, hdiff⟩ := hjump
    let dz : ℝ → ℝ := fun t ↦ if t ≤ -T then lPlus else if t < T then deriv v t else lMinus
    have hdz_Icc : ContinuousOn dz (Icc (-T) T) :=
      continuousOn_of_tendsto_endpoints (by linarith : -T < T)
        ((hcar.deriv_t_continuousOn T hs₀_mem).mono fun t ht ↦
          ⟨mem_symInterval_iff.mpr ⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩) hlP hlM
    have hdz_Iic : ContinuousOn dz (Iic T) :=
      (continuousOn_Iic_glue (continuousOn_const (c := lPlus)) hdz_Icc (by simp [dz])).congr
        fun t _ ↦ by dsimp only [dz]; split_ifs <;> rfl
    have hdz_cont : Continuous dz :=
      (continuous_if_le continuous_id continuous_const hdz_Iic (continuousOn_const (c := lMinus))
        (fun x hx ↦ by
          dsimp only [id] at hx; rw [hx]; simp [dz, (by linarith : ¬ T ≤ -T)])).congr fun t ↦ by
        dsimp only [dz, id]; split_ifs <;> try rfl
        · linarith
        · linarith
    let z : ℝ → ℝ := fun t ↦ v (-T) + ∫ r in (-T)..t, dz r
    have hz_d : ∀ t : ℝ, HasDerivAt z (dz t) t := fun t ↦
      (hdz_cont.integral_hasStrictDerivAt (-T) t).hasDerivAt.const_add (v (-T))
    have hderiv_eq : deriv z = dz := funext fun t ↦ (hz_d t).deriv
    have hz_cd : ContDiff ℝ 1 z :=
      contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hz_d t).differentiableAt, hderiv_eq ▸ hdz_cont⟩
    have hz_eq : ∀ t ∈ Icc (-T) T, z t = v t := by
      intro t ht
      have hd_off : ∀ x ∈ Ioo (-T) t, x ∉ (∅ : Finset ℝ) → HasDerivAt v (dz x) x := by
        intro x hx _
        have hdz_x : dz x = deriv v x := by
          dsimp only [dz]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (hx.2.trans_le ht.2) h)]
        rw [hdz_x]
        exact hcar.hasDerivAt_t T hs₀_mem x ⟨hx.1, hx.2.trans_le ht.2⟩ (hx.2.trans_le ht.2).ne
      have hsub := integral_eq_sub_of_hasDerivAt_off_finset ∅ ht.1
        (hv_cont.mono (Icc_subset_Icc_right ht.2)) (hdz_cont.intervalIntegrable (-T) t) hd_off
      dsimp only [z]; linarith
    have hzNeg : z (-T) = 0 := by
      rw [hz_eq (-T) ⟨le_rfl, by linarith⟩]; dsimp only [v]
      rw [← hcar.periodic_t T hs₀_mem]; exact hzero
    have hzPos : z T = 0 := by rw [hz_eq T ⟨by linarith, le_rfl⟩]; exact hzero
    have hz_nn : ∀ t ∈ symInterval T, 0 ≤ z t := fun t ht ↦ by
      rw [symInterval_def] at ht; rw [hz_eq t ht]; exact hnn t (by rwa [symInterval_def])
    have hjump_z : deriv z (-T) - deriv z T = 1 := by
      rw [hderiv_eq]
      have h1 : dz (-T) = lPlus := by simp [dz]
      have h2 : dz T = lMinus := by
        dsimp only [dz]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith : -T < T))),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl T))]
      rw [h1, h2, hdiff]
    have hz_ne := exists_ne_zero_of_deriv_jump hT hdz_cont hderiv_eq hjump_z
    have hdz_ac : AbsolutelyContinuousOnInterval (deriv z) (-T) T := by
      rw [hderiv_eq]
      refine greensKernel_deriv_t_ac_off hT hcar hs₀_mem (by linarith : -T ≤ T)
        (fun y hy ↦ mem_symInterval_iff.mpr hy) (fun h ↦ lt_irrefl T h.2) hdz_Icc fun y hy ↦ ?_
      dsimp only [dz]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy.1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
    have hae : ∀ᵐ t ∂volume.restrict (symInterval T),
        HasDerivAt (deriv z) (dirichletShiftRHS T m M T z t) t := by
      let S : Finset ℝ := {-T, T} ∪ (jumpIndices T).image (fun j : ℤ ↦ (j : ℝ))
      have hae_notS : ∀ᵐ t ∂volume.restrict (symInterval T), t ∉ (S : Set ℝ) := by
        rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using S.finite_toSet.measure_zero _
      filter_upwards [hae_notS, ae_restrict_mem (symInterval_def T ▸ measurableSet_Icc)]
        with t htS ht_mem
      have ht_T : t ≠ T := fun h ↦ htS (by simp [S, h])
      rw [mem_symInterval_iff] at ht_mem
      have ht_Ioo : t ∈ Ioo (-T) T :=
        ⟨lt_of_le_of_ne ht_mem.1 (fun h ↦ htS (by simp [S, h.symm])), lt_of_le_of_ne ht_mem.2 ht_T⟩
      have htD : t ∉ jumpPoints T \ {0} := by
        rintro ⟨hjp, _⟩; apply htS
        rw [jumpPoints_def] at hjp; rcases hjp with ⟨j, hj, rfl⟩
        simp only [S, Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_image]
        right; exact ⟨j, hj, rfl⟩
      rw [hderiv_eq]
      have hd_dz : HasDerivAt dz (-m * v (-t) - M * v (piecewiseArg t)) t := by
        refine (hcar.hasDerivAt_t_deriv T hs₀_mem t ht_Ioo ht_T htD).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with x hx
        dsimp only [dz]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx.1)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]
      have hnt_mem : -t ∈ Icc (-T) T := ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
      have hp_mem : piecewiseArg t ∈ Icc (-T) T := by
        rw [← symInterval_def]
        exact piecewiseArg_mem_symInterval hT.le (mem_symInterval_iff.mpr ht_mem)
      rw [dirichletShiftRHS_eq_of_at_T z ht_Ioo, hz_eq (-t) hnt_mem, hz_eq (piecewiseArg t) hp_mem]
      exact hd_dz
    exact ⟨z, (isW21On_iff).mpr ⟨hz_cd.contDiffOn, hdz_ac⟩,
      hz_nn, hzNeg, hzPos, hjump_z, hz_ne, hae⟩

/-- Corollary of `isDirichletEigenShift_of_greensKernel_zero`: if `H` satisfies Proposition
`\ref{carah}` and the unit-jump condition at `s₀ ∈ [0, T]` with `H(s₀, s₀) = 0` and
`H(t, s₀) ≥ 0` on `[-T, T]`, then `M` is a shifted Dirichlet eigenvalue
(`IsDirichletEigenShift`). -/
theorem isDirichletEigenShift_of_zero {T m M s₀ : ℝ} (hT : 0 < T)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) T) {H : ℝ → ℝ → ℝ}
    (hcar : SatisfiesPropCarah T m M H)
    (hjump : HasGreensUnitJumpAt T s₀ H) (hzero : H s₀ s₀ = 0)
    (hnn : ∀ t ∈ symInterval T, 0 ≤ H t s₀) :
    IsDirichletEigenShift T m s₀ M := by
  obtain ⟨z, hz_w21, _, hzNeg, hzPos, _, hz_ne, hae⟩ :=
    isDirichletEigenShift_of_greensKernel_zero hT hs₀ hcar hjump hzero hnn
  exact (isDirichletEigenShift_def T m s₀ M).mpr ⟨z, hz_w21, hz_ne, hzNeg, hzPos, hae⟩

end Papers.arxiv_2601_13291

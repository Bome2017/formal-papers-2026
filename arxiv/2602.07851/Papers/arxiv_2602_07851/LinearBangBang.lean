module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, C.
   Yalçın Kaya, Walaa M. Moursi, "Best Approximation Optimal Control for Infeasible Double
   Integrator and Douglas--Rachford Algorithm", arXiv:2602.07851,
   https://arxiv.org/abs/2602.07851. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AnalyticSystem
public import Papers.arxiv_2602_07851.LinearBestApprox

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Gap Vector Formula and Bang--Bang Best Approximation Control (Theorem 1 & Corollary 1)

Formalization of Theorem 1 (`\label{thm:gap&bbang}`, eqs. (12)–(13), lines 292–305), Corollary 1
(`\eqref{uA}`, lines 308–317), and the time-invariant Kalman rank bang--bang specialization
(line 332) of Burachik--Caldwell--Kaya--Moursi (*Best Approximation Optimal Control for Infeasible
Double Integrator and Douglas--Rachford Algorithm*, `arXiv:2602.07851`):

1. `exists_adjoint_gap_eq_of_isBestApproxPair`: adjoint representation `v(t) = -B(t)ᵀ λ(t)` with
   `λ'(t) = -A(t)ᵀ λ(t)` and transversality conditions, plus nonvanishing of `λ` on `[0, 1]`
   whenever `A_set ∩ B_set = ∅`.
2. `ae_bangBang_of_gap_ne_zero_ae`: pointwise bang--bang characterization on any coordinate `i`
   whose gap component `v_i(t)` is nonzero almost everywhere.
3. `bestApprox_bangBang_of_analytic_controllable` and `bestApprox_bangBang_of_lti_rank`: full
   bang--bang theorem under real-analytic `(A, B)` and componentwise controllability (or the
   Kalman rank condition in the time-invariant case).
4. `bestApprox_affineControl_ae_eq`: Corollary 1 formula `u_{A,i}(t) = aHi_i(t) + v_i(t)` or
   `aLo_i(t) + v_i(t)` a.e.

## Main declarations

* `Papers.«arxiv-2602.07851».exists_adjoint_gap_eq_of_isBestApproxPair`
* `Papers.«arxiv-2602.07851».ae_bangBang_of_gap_ne_zero_ae`
* `Papers.«arxiv-2602.07851».bestApprox_bangBang_of_analytic_controllable`
* `Papers.«arxiv-2602.07851».bestApprox_bangBang_of_lti_rank`
* `Papers.«arxiv-2602.07851».bestApprox_affineControl_ae_eq`

## Source correspondence

* `infeasible_DI.tex`, Section `\label{subsec:best_approx}`
  (lines 291–333): Theorem 1 (`\label{thm:gap&bbang}`, `\eqref{eq:gap_soln}`, `\eqref{uB}`),
  Corollary 1 (`\eqref{uA}`), and the time-invariant Kalman rank criterion.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2602_07851

section GapAndBangBang

private lemma analyticAt_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (f : ι → E → F) {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert analyticAt_const (v := (0 : F)) using 1
    ext y; simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext y; simp [Finset.sum_insert ha]

private lemma clm_adjoint_neg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) : (-T).adjoint = -T.adjoint := by
  ext x
  apply ext_inner_right ℝ
  intro y
  simp [ContinuousLinearMap.adjoint_inner_left]

private lemma clm_adjoint_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (1 : E →L[ℝ] E).adjoint = 1 := by
  ext x
  apply ext_inner_right ℝ
  intro y
  simp [ContinuousLinearMap.adjoint_inner_left]

private lemma starProjection_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    K.starProjection.adjoint = K.starProjection := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.inner_starProjection_left_eq_right K x y).symm

private lemma adjoint_eq_zero_of_point {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) {lam : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlam_cont : ContinuousOn lam (Icc 0 1))
    (hlam_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hzero : lam t₀ = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, lam t = 0 := by
  have hA_cont : Continuous (fun t ↦ projMatrixOp A t) := continuous_projMatrixOp hA
  have hAnorm : IntegrableOn (fun t ↦ ‖projMatrixOp A t‖) (Icc 0 1) :=
    hA_cont.norm.continuousOn.integrableOn_Icc
  have hint : ∀ t ∈ Icc (0 : ℝ) 1,
      lam t = lam 1 + ∫ s in t..1, (projMatrixOp A s).adjoint (lam s) := by
    intro t ht
    have hrhs_cont :
        ContinuousOn (fun s ↦ -((projMatrixOp A s).adjoint (lam s))) (Icc 0 1) :=
      ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA_cont.continuousOn).clm_apply
        hlam_cont).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2
      (hlam_cont.mono (Icc_subset_Icc_left ht.1))
      (fun s hs ↦ by
        have hs' : s ∈ Icc (0 : ℝ) 1 :=
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) hs
        have hd := ((hlam_deriv s hs').mono
          ((Ioo_subset_Ioo_left hs.1.le).trans
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)))).mono_of_mem_nhdsWithin
            (Ioo_mem_nhdsGT hs.2)
        refine hd.congr_deriv ?_
        rw [projMatrixOp_eq_on A hs', adjoint_matrixCLM, matrixCLM_apply])
      ((hrhs_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    have hneg : (∫ s in t..1, -((projMatrixOp A s).adjoint (lam s))) =
        -∫ s in t..1, (projMatrixOp A s).adjoint (lam s) := intervalIntegral.integral_neg
    rw [hneg] at hftc
    exact eq_add_of_sub_eq' (by rw [← neg_sub (lam 1) (lam t), ← hftc, neg_neg])
  exact ODE.eqOn_zero_of_backwardAdjoint_eq_zero zero_le_one hA_cont.aestronglyMeasurable
    hAnorm hlam_cont hint ht₀ hzero

/-- **Theorem 1, Part 1 (`\eqref{eq:gap_soln}`)**: for any continuous `(A, B)` on `[0, 1]` and any
best approximation pair `(uA, uB)`, there exists an adjoint trajectory `λ` solving
`λ'(t) = -A(t)ᵀ λ(t)` on `[0, 1]` with transversality `λ(0) = φ₁† ζ`, `λ(1) = -φ₂† ζ` such
that `uA - uB =ᵐ -B(t)ᵀ λ(t)` on `[0, 1]`. Moreover, if `A_set ∩ B_set = ∅`, then `λ` never
vanishes on `[0, 1]`. -/
theorem exists_adjoint_gap_eq_of_isBestApproxPair {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m}
    (hbest : IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB) :
    ∃ (lam : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin r)),
      ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
      lam 0 = (φ.linear.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      lam 1 = -(φ.linear.comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t))) ∧
      (controlAffineSet A B φ ∩ controlBoxSet aLo aHi = ∅ → ∀ t ∈ Icc (0 : ℝ) 1, lam t ≠ 0) := by
  let maps := affineBoundaryMaps hA hB φ
  let M := maps.1
  let φ₁ := maps.2.1
  let φ₂ := maps.2.2
  let Q : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (LinearMap.range M.toLinearMap)ᗮ.starProjection
  let F : L2Control m →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    Q ∘L φ₂ ∘L terminalForcedMap hA hB
  have hker_iff : ∀ w : L2Control m, uA + w ∈ controlAffineSet A B φ ↔ w ∈ F.ker := by
    intro w
    have hw_iff := mem_controlAffineSet_iff_linear_range hA hB φ (uA + w)
    dsimp only at hw_iff
    have huA_mem : maps.2.2 (terminalForcedMap hA hB uA) + φ (0, 0) ∈
        LinearMap.range M.toLinearMap := by
      have h0 := mem_controlAffineSet_iff_linear_range hA hB φ uA
      dsimp only at h0
      exact h0.mp hbest.1
    rw [hw_iff, map_add, map_add, add_right_comm]
    have hker_Q : LinearMap.ker Q.toLinearMap = LinearMap.range M.toLinearMap := by
      ext z
      rw [LinearMap.mem_ker]
      change (LinearMap.range M.toLinearMap)ᗮ.starProjection z = 0 ↔
        z ∈ LinearMap.range M.toLinearMap
      rw [Submodule.starProjection_orthogonal, sub_apply,
        ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
    change (maps.2.2 (terminalForcedMap hA hB uA) + φ (0, 0)) +
        maps.2.2 (terminalForcedMap hA hB w) ∈ LinearMap.range M.toLinearMap ↔
      Q (maps.2.2 (terminalForcedMap hA hB w)) = 0
    rw [Submodule.add_mem_iff_right _ huA_mem, ← hker_Q, LinearMap.mem_ker]
    rfl
  have hv_orth : uA - uB ∈ F.kerᗮ := by
    intro w hw
    have h1 : uA + w ∈ controlAffineSet A B φ := (hker_iff w).mpr hw
    have h2 : uA - w ∈ controlAffineSet A B φ := by
      rw [sub_eq_add_neg]
      exact (hker_iff (-w)).mpr (F.ker.neg_mem hw)
    have hi1 := inner_sub_le_zero_of_isBestApproxPair_left
      (convex_controlAffineSet A B φ) hbest h1
    have hi2 := inner_sub_le_zero_of_isBestApproxPair_left
      (convex_controlAffineSet A B φ) hbest h2
    rw [add_sub_cancel_left] at hi1
    rw [sub_sub_cancel_left, inner_neg_right] at hi2
    rw [← neg_sub uA uB, inner_neg_left, real_inner_comm] at hi1 hi2
    linarith
  have hF_closed : F.kerᗮ = F.adjoint.range := by
    rw [ContinuousLinearMap.orthogonal_ker]
    exact (F.adjoint.range.isClosed_of_finiteDimensional).submodule_topologicalClosure_eq
  rw [hF_closed] at hv_orth
  obtain ⟨ξ, hξ⟩ := hv_orth
  let ζ : EuclideanSpace ℝ (Fin r) := Q ξ
  let η : EuclideanSpace ℝ (Fin n) := -(φ₂.adjoint ζ)
  let lam : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (statePropagator A 1 t).adjoint η
  have hlam_deriv_all : ∀ t : ℝ, HasDerivAt lam (-((projMatrixOp A t).adjoint (lam t))) t := by
    intro t
    have hprop := TauCeti.hasDerivAt_linearPropagator_right (continuous_projMatrixOp hA) 1 t
    have hadj : HasDerivAt (fun s ↦ (statePropagator A 1 s).adjoint)
        (-((projMatrixOp A t).adjoint ∘L (statePropagator A 1 t).adjoint)) t := by
      let adjL := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
      have hd := adjL.hasFDerivAt.comp_hasDerivAt t hprop
      refine hd.congr_deriv ?_
      change (-(statePropagator A 1 t ∘L projMatrixOp A t)).adjoint = _
      rw [clm_adjoint_neg, ContinuousLinearMap.adjoint_comp]
    simpa [lam] using hadj.clm_apply (hasDerivAt_const t η)
  have hlam_cont : ContinuousOn lam (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hlam_deriv_all t).continuousAt).continuousOn
  have hlam_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t := by
    intro t ht
    have hd := (hlam_deriv_all t).hasDerivWithinAt (s := Icc 0 1)
    rwa [projMatrixOp_eq_on A ht, adjoint_matrixCLM, matrixCLM_apply] at hd
  have hM_ker : M.adjoint ζ = 0 := by
    have hQ_mem : ζ ∈ (LinearMap.range M.toLinearMap)ᗮ := Submodule.starProjection_apply_mem _ _
    change ζ ∈ (M.range)ᗮ at hQ_mem
    rwa [ContinuousLinearMap.orthogonal_range] at hQ_mem
  have htrans0 : lam 0 = φ₁.adjoint ζ := by
    have hM_adj : M.adjoint = φ₁.adjoint + (statePropagator A 1 0).adjoint ∘L φ₂.adjoint := by
      change (φ₁ + φ₂ ∘L statePropagator A 1 0).adjoint = _
      rw [ContinuousLinearMap.adjoint.map_add, ContinuousLinearMap.adjoint_comp]
    rw [hM_adj] at hM_ker
    have hsum : φ₁.adjoint ζ + (statePropagator A 1 0).adjoint (φ₂.adjoint ζ) = 0 := hM_ker
    dsimp only [lam, η]
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
  have htrans1 : lam 1 = -(φ₂.adjoint ζ) := by
    dsimp only [lam, η]
    rw [statePropagator_self hA 1, clm_adjoint_one, one_apply_eq_self]
  have hgap_ae :
      uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t)) := by
    have hQ_adj : Q.adjoint = Q := starProjection_adjoint _
    have hF_adj : F.adjoint ξ = -((terminalForcedMap hA hB).adjoint η) := by
      change (Q ∘L φ₂ ∘L terminalForcedMap hA hB).adjoint ξ = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQ_adj]
      dsimp only [η, ζ]
      rw [map_neg, neg_neg]
    have hξ' : uA - uB = -((terminalForcedMap hA hB).adjoint η) := hξ.symm.trans hF_adj
    have hadj_ae := adjoint_terminalForcedMap_apply hA hB η
    filter_upwards [Lp.coeFn_neg ((terminalForcedMap hA hB).adjoint η), hadj_ae]
      with t ht_neg ht_adj
    rw [hξ', ht_neg, Pi.neg_apply, ht_adj]
  refine ⟨lam, ζ, hlam_cont, hlam_deriv, htrans0, htrans1, hgap_ae, ?_⟩
  intro hdisj t ht hlam_t
  have hlam0 := adjoint_eq_zero_of_point hA hlam_cont hlam_deriv ht hlam_t
  have hzero_gap : uA - uB = 0 := by
    refine Lp.ext ?_
    filter_upwards [hgap_ae, ae_restrict_mem measurableSet_Icc,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 unitIntervalMeasure] with s hs_eq hs hs0
    rw [hs_eq, hlam0 s hs, map_zero, neg_zero, hs0]
    rfl
  have hu_eq : uA = uB := sub_eq_zero.mp hzero_gap
  have hinter : uB ∈ controlAffineSet A B φ ∩ controlBoxSet aLo aHi := ⟨hu_eq ▸ hbest.1, hbest.2.1⟩
  rw [hdisj] at hinter
  exact hinter

/-- Pointwise bang--bang characterization on any coordinate `i` (`\eqref{uB}`): whenever
`v t i ≠ 0` for a.e. `t ∈ [0, 1]`, `uB t i` equals `aHi t i` where `0 ≤ v t i` and `aLo t i`
where `v t i < 0`. -/
theorem ae_bangBang_of_gap_ne_zero_ae {m : ℕ} {A_set : Set (L2Control m)}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    {uA uB : L2Control m} {v : ℝ → EuclideanSpace ℝ (Fin m)}
    (hbest : IsBestApproxPair A_set (controlBoxSet aLo aHi) uA uB)
    (hv : uA - uB =ᵐ[unitIntervalMeasure] v)
    (i : Fin m) (hne : ∀ᵐ t ∂unitIntervalMeasure, v t i ≠ 0) :
    ∀ᵐ t ∂unitIntervalMeasure,
      uB t i = if 0 ≤ v t i then aHi t i else aLo t i := by
  have hv_m : AEStronglyMeasurable v unitIntervalMeasure :=
    (Lp.aestronglyMeasurable (uA - uB)).congr hv
  have hv_i : AEStronglyMeasurable (fun t ↦ v t i) unitIntervalMeasure :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable hv_m
  let vi' : ℝ → ℝ := hv_i.mk (fun t ↦ v t i)
  have hvi_ae : (fun t ↦ v t i) =ᵐ[unitIntervalMeasure] vi' := hv_i.ae_eq_mk
  have haLo_i : AEStronglyMeasurable (fun t ↦ aLo t i) unitIntervalMeasure :=
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_continuousOn haLo).aestronglyMeasurable
      measurableSet_Icc
  have haHi_i : AEStronglyMeasurable (fun t ↦ aHi t i) unitIntervalMeasure :=
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_continuousOn haHi).aestronglyMeasurable
      measurableSet_Icc
  let S : Set ℝ := {t | 0 ≤ vi' t}
  have hS : MeasurableSet S := measurableSet_le measurable_const hv_i.measurable_mk
  let gi : ℝ → ℝ := S.piecewise (fun t ↦ aHi t i) (fun t ↦ aLo t i)
  have hgi_meas : AEStronglyMeasurable gi unitIntervalMeasure :=
    AEStronglyMeasurable.piecewise hS.nullMeasurableSet haHi_i.restrict haLo_i.restrict
  let wFun' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    WithLp.toLp 2 fun j ↦ if j = i then gi t else uB t j
  have hwFun'_meas : AEStronglyMeasurable wFun' unitIntervalMeasure := by
    have huB_i : AEStronglyMeasurable (fun t ↦ uB t i) unitIntervalMeasure :=
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable uB)
    have hsum_eq : wFun' = fun t ↦
        (uB t : EuclideanSpace ℝ (Fin m)) + (gi t - uB t i) • EuclideanSpace.single i (1 : ℝ) := by
      ext t k
      by_cases hki : k = i
      · subst hki; simp [wFun']
      · simp [wFun', hki]
    rw [hsum_eq]
    exact (Lp.aestronglyMeasurable uB).add
      ((hgi_meas.sub huB_i).smul_const (EuclideanSpace.single i (1 : ℝ)))
  have hw_memLp : MemLp wFun' 2 unitIntervalMeasure := by
    obtain ⟨MLo, hMLo⟩ := isCompact_Icc.exists_bound_of_continuousOn haLo.norm
    obtain ⟨MHi, hMHi⟩ := isCompact_Icc.exists_bound_of_continuousOn haHi.norm
    let M : ℝ := max (max MLo MHi) 0
    have ha_memLp : MemLp (fun _ : ℝ ↦ M) 2 unitIntervalMeasure :=
      memLp_const M
    refine (ha_memLp.add (Lp.memLp uB).norm).mono' hwFun'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hgi_le : |gi t| ≤ M := by
      dsimp only [gi, Set.piecewise]
      split_ifs
      · have hHi_le : ‖aHi t‖ ≤ MHi := by simpa [Real.norm_eq_abs] using hMHi t ht
        exact (Real.norm_eq_abs (aHi t i)).symm.trans_le
          ((PiLp.norm_apply_le (aHi t) i).trans
            (hHi_le.trans ((le_max_right _ _).trans (le_max_left _ _))))
      · have hLo_le : ‖aLo t‖ ≤ MLo := by simpa [Real.norm_eq_abs] using hMLo t ht
        exact (Real.norm_eq_abs (aLo t i)).symm.trans_le
          ((PiLp.norm_apply_le (aLo t) i).trans
            (hLo_le.trans ((le_max_left _ _).trans (le_max_left _ _))))
    have hnorm_le : ‖wFun' t‖ ≤ |gi t| + ‖uB t‖ := by
      have h1 : wFun' t = (WithLp.toLp 2 fun j ↦ if j = i then gi t else 0) +
          (WithLp.toLp 2 fun j ↦ if j = i then 0 else uB t j) := by
        ext j; by_cases hji : j = i <;> simp [wFun', hji]
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
        refine ⟨abs_nonneg _, ?_⟩
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [Real.norm_eq_abs]
      · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
        by_cases hji : j = i
        · subst hji; simp [sq_nonneg]
        · simp [hji]
    simp only [Pi.add_apply]
    linarith
  let w : L2Control m := hw_memLp.toLp wFun'
  have hw_ae : w =ᵐ[unitIntervalMeasure] fun t ↦
      WithLp.toLp 2 fun j ↦ if j = i then (if 0 ≤ v t i then aHi t i else aLo t i) else uB t j := by
    filter_upwards [hw_memLp.coeFn_toLp, hvi_ae] with t hto hvi
    rw [hto]
    ext j
    by_cases hji : j = i
    · subst hji
      simp [wFun', gi, Set.piecewise, S, hvi]
    · simp [wFun', hji]
  have hw_box : w ∈ controlBoxSet aLo aHi := by
    rw [mem_controlBoxSet_iff]
    filter_upwards [hw_ae, hbest.2.1] with t hwt hub j
    rw [hwt]
    by_cases hji : j = i
    · subst hji
      have hle : aLo t j ≤ aHi t j := (hub j).1.trans (hub j).2
      simp only [↓reduceIte]
      split_ifs
      · exact ⟨hle, le_rfl⟩
      · exact ⟨le_rfl, hle⟩
    · simp only [hji, ↓reduceIte]
      exact hub j
  have hinner_le : ⟪uA - uB, w - uB⟫_ℝ ≤ 0 :=
    inner_sub_le_zero_of_isBestApproxPair_right (convex_controlBoxSet aLo aHi) hbest hw_box
  have hpt_nonneg : ∀ᵐ t ∂unitIntervalMeasure, 0 ≤ ⟪(uA - uB) t, (w - uB) t⟫_ℝ := by
    filter_upwards [hv, hw_ae, hbest.2.1, Lp.coeFn_sub w uB] with t hvt hwt hub hsub
    rw [hvt, hsub, Pi.sub_apply, hwt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte, PiLp.sub_apply]
    by_cases hv0 : 0 ≤ v t i
    · simp only [hv0, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr (hub i).2) hv0
    · simp only [hv0, ↓reduceIte]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hub i).1) (not_le.mp hv0).le
  have hint_nonneg : 0 ≤ ∫ t, ⟪(uA - uB) t, (w - uB) t⟫_ℝ ∂unitIntervalMeasure :=
    integral_nonneg_of_ae hpt_nonneg
  have hint_eq : ∫ t, ⟪(uA - uB) t, (w - uB) t⟫_ℝ ∂unitIntervalMeasure = 0 := by
    rw [← L2.inner_def]
    exact le_antisymm hinner_le hint_nonneg
  have hintegrable : Integrable (fun t ↦ ⟪(uA - uB) t, (w - uB) t⟫_ℝ) unitIntervalMeasure :=
    L2.integrable_inner (uA - uB) (w - uB)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hpt_nonneg hintegrable).mp hint_eq
  filter_upwards [hae_zero, hv, hw_ae, Lp.coeFn_sub w uB, hne] with t h0 hvt hwt hsub hne_t
  rw [hvt, hsub, Pi.sub_apply, hwt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
  simp only [star_trivial] at h0
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h0
  simp only [↓reduceIte, PiLp.sub_apply] at h0
  rcases mul_eq_zero.mp h0 with hdiff | hv_zero
  · exact (sub_eq_zero.mp hdiff).symm
  · exact absurd hv_zero hne_t

/-- **Theorem 1 (`\label{thm:gap&bbang}`, `\eqref{uB}`)**: when `A` and `B` are entrywise
real-analytic on `[0, 1]`, `A_set ∩ B_set = ∅`, and `(A, b_i)` is componentwise controllable on
every `[t₀, t₁] ⊂ [0, 1]` with `t₀ < t₁`, the optimal box control component `u_{B,i}` is of
bang--bang type a.e. -/
theorem bestApprox_bangBang_of_analytic_controllable {n m r : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hA_an : ∀ j k, AnalyticOnNhd ℝ (fun t ↦ A t j k) (Icc 0 1))
    (hB_an : ∀ j k, AnalyticOnNhd ℝ (fun t ↦ B t j k) (Icc 0 1))
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    (hdisj : controlAffineSet A B φ ∩ controlBoxSet aLo aHi = ∅)
    {uA uB : L2Control m}
    (hbest : IsBestApproxPair (controlAffineSet A B φ) (controlBoxSet aLo aHi) uA uB)
    (i : Fin m)
    (hctrl : ∀ t₀ t₁ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → t₁ ∈ Icc (0 : ℝ) 1 → t₀ < t₁ →
      IsComponentwiseControllableOn A (fun t ↦ matrixColVec (B t) i) t₀ t₁) :
    ∃ (lam : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin r)),
      ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt lam (-((A t)ᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
      lam 0 = (φ.linear.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      lam 1 = -(φ.linear.comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap.adjoint ζ ∧
      (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -((B t)ᵀ.toEuclideanLin (lam t))) ∧
      (∀ᵐ t ∂unitIntervalMeasure,
        uB t i = if 0 ≤ -((B t)ᵀ.toEuclideanLin (lam t)) i then aHi t i else aLo t i) := by
  have hA_cont : ContinuousOn A (Icc 0 1) :=
    continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun k ↦ (hA_an j k).continuousOn
  have hB_cont : ContinuousOn B (Icc 0 1) :=
    continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun k ↦ (hB_an j k).continuousOn
  obtain ⟨lam, ζ, hlam_cont, hlam_deriv, htrans0, htrans1, hgap_ae, hne_lam⟩ :=
    exists_adjoint_gap_eq_of_isBestApproxPair hA_cont hB_cont φ hbest
  let toLpE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  let P : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun p ↦
    (1, toLpE fun j ↦ -∑ k : Fin n, A p.1 k j * p.2 k)
  let Z : ℝ → ℝ × EuclideanSpace ℝ (Fin n) := fun t ↦ (t, lam t)
  have hP_an : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ P (Z t) := by
    intro t ht
    have hP_eq : P = fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1, ∑ j : Fin n, (-∑ k : Fin n, A p.1 k j * p.2 k) • EuclideanSpace.single j (1 : ℝ)) := by
      funext p
      refine Prod.ext rfl ?_
      ext j
      simp [P, toLpE, Pi.single_apply]
    rw [hP_eq]
    refine analyticAt_const.prod (analyticAt_finset_sum Finset.univ _ fun j _ ↦ ?_)
    have hcoeff : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        -∑ k : Fin n, A p.1 k j * p.2 k) (Z t) := by
      refine (analyticAt_finset_sum Finset.univ _ fun k _ ↦ ?_).neg
      have hA_kj : AnalyticAt ℝ ((fun s ↦ A s k j) ∘ Prod.fst) (Z t) :=
        (hA_an k j t ht).comp analyticAt_fst
      have hy_k : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 k) (Z t) :=
        ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).analyticAt _).comp
          analyticAt_snd
      exact hA_kj.mul hy_k
    exact hcoeff.smul analyticAt_const
  have hZ_cont : ContinuousOn Z (Icc 0 1) := continuousOn_id.prodMk hlam_cont
  have hZ_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (P (Z t)) (Icc 0 1) t := by
    intro t ht
    have hlam' : HasDerivWithinAt lam
        (toLpE fun j ↦ -∑ k : Fin n, A t k j * lam t k) (Icc 0 1) t := by
      refine (hlam_deriv t ht).congr_deriv ?_
      ext j
      simp [toLpE, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    exact (hasDerivWithinAt_id t (Icc 0 1)).prodMk hlam'
  obtain ⟨ε, hε, Z_ext, hZ_an, hZ_eq, _⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc zero_lt_one hZ_cont hZ_ode hP_an
  let lam_ext : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (Z_ext t).2
  let g : ℝ → ℝ := fun t ↦ -∑ j : Fin n, B t j i * lam_ext t j
  have hg_an : AnalyticOnNhd ℝ g (Icc 0 1) := by
    intro t ht
    have ht_open : t ∈ Ioo (0 - ε) (1 + ε) := ⟨by linarith [ht.1, hε], by linarith [ht.2, hε]⟩
    have hlam_at : AnalyticAt ℝ lam_ext t := analyticAt_snd.comp (hZ_an t ht_open)
    refine (analyticAt_finset_sum Finset.univ _ fun j _ ↦ ?_).neg
    have hlam_j : AnalyticAt ℝ (fun s ↦ lam_ext s j) t :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).analyticAt _).comp hlam_at
    exact (hB_an j i t ht).mul hlam_j
  have hg_eq : ∀ t ∈ Icc (0 : ℝ) 1, g t = -((B t)ᵀ.toEuclideanLin (lam t)) i := by
    intro t ht
    have hlt : lam_ext t = lam t := congrArg Prod.snd (hZ_eq ht)
    simp [g, hlt, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hex_nz : ∃ t₀ ∈ Icc (0 : ℝ) 1, g t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have horth : ∀ t ∈ Icc (0 : ℝ) 1, ⟪matrixColVec (B t) i, lam t⟫_ℝ = 0 := by
      intro t ht
      have h0 := hall t ht
      rw [hg_eq t ht] at h0
      have hinner : ⟪matrixColVec (B t) i, lam t⟫_ℝ = ((B t)ᵀ.toEuclideanLin (lam t)) i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matrixColVec_def]
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
      linarith
    have hlam0 := eq_zero_of_inner_col_adjoint_eq_zero zero_le_one
      (hctrl 0 1 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)
      hlam_deriv horth
    exact hne_lam hdisj 0 (left_mem_Icc.mpr zero_le_one) hlam0
  obtain ⟨t₀, ht₀, hgt₀⟩ := hex_nz
  have hfin : {t ∈ Icc (0 : ℝ) 1 | g t = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Icc ht₀ hgt₀
      isCompact_Icc Subset.rfl
  have hmeas_zero : unitIntervalMeasure {t | -((B t)ᵀ.toEuclideanLin (lam t)) i = 0} = 0 := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null ?_ (hfin.measure_zero volume)
    rintro t ⟨ht_eq, ht_icc⟩
    exact ⟨ht_icc, by rw [hg_eq t ht_icc]; exact ht_eq⟩
  have hne_ae : ∀ᵐ t ∂unitIntervalMeasure, -((B t)ᵀ.toEuclideanLin (lam t)) i ≠ 0 :=
    ae_iff.mpr (by simpa using hmeas_zero)
  exact ⟨lam, ζ, hlam_cont, hlam_deriv, htrans0, htrans1, hgap_ae,
    ae_bangBang_of_gap_ne_zero_ae haLo haHi hbest hgap_ae i hne_ae⟩

/-- Time-invariant Kalman rank specialization of Theorem 1 (line 332): if `A` and `B` are
constant matrices and `rank [b_i | A b_i | ... | A^{n-1} b_i] = n`, then `u_{B,i}` is of
bang--bang type a.e. -/
theorem bestApprox_bangBang_of_lti_rank {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin r))
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)}
    (haLo : ContinuousOn aLo (Icc 0 1)) (haHi : ContinuousOn aHi (Icc 0 1))
    (hdisj : controlAffineSet (fun _ ↦ A) (fun _ ↦ B) φ ∩ controlBoxSet aLo aHi = ∅)
    {uA uB : L2Control m}
    (hbest : IsBestApproxPair
      (controlAffineSet (fun _ ↦ A) (fun _ ↦ B) φ) (controlBoxSet aLo aHi) uA uB)
    (i : Fin m) (hrank : (kalmanColMatrix A (matrixColVec B i)).rank = n) :
    ∃ (lam : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : EuclideanSpace ℝ (Fin r)),
      ContinuousOn lam (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt lam (-(Aᵀ.toEuclideanLin (lam t))) (Icc 0 1) t) ∧
      lam 0 = (φ.linear.comp (LinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))).toContinuousLinearMap.adjoint ζ ∧
      lam 1 = -(φ.linear.comp (LinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))).toContinuousLinearMap.adjoint ζ ∧
      (uA - uB =ᵐ[unitIntervalMeasure] fun t ↦ -(Bᵀ.toEuclideanLin (lam t))) ∧
      (∀ᵐ t ∂unitIntervalMeasure,
        uB t i = if 0 ≤ -(Bᵀ.toEuclideanLin (lam t)) i then aHi t i else aLo t i) := by
  exact bestApprox_bangBang_of_analytic_controllable
    (fun j k t _ ↦ analyticAt_const (v := A j k) (x := t))
    (fun j k t _ ↦ analyticAt_const (v := B j k) (x := t))
    φ haLo haHi hdisj hbest i
    (fun _ _ _ _ ht ↦ isComponentwiseControllableOn_const_of_rank_eq hrank ht)

/-- **Corollary 1 (`\eqref{uA}`)**: given the bang--bang representation of `u_{B,i}` and
`v = uA - uB`, the best approximation control `u_{A,i}` in `controlAffineSet` satisfies
`u_{A,i}(t) = aHi_i(t) + v_i(t)` when `v_i(t) ≥ 0` and `aLo_i(t) + v_i(t)` when `v_i(t) < 0`
for a.e. `t ∈ [0, 1]`. -/
theorem bestApprox_affineControl_ae_eq {m : ℕ}
    {aLo aHi : ℝ → EuclideanSpace ℝ (Fin m)} {uA uB : L2Control m}
    {v : ℝ → EuclideanSpace ℝ (Fin m)} (hv : uA - uB =ᵐ[unitIntervalMeasure] v)
    (i : Fin m)
    (huB : ∀ᵐ t ∂unitIntervalMeasure, uB t i = if 0 ≤ v t i then aHi t i else aLo t i) :
    ∀ᵐ t ∂unitIntervalMeasure,
      uA t i = if 0 ≤ v t i then aHi t i + v t i else aLo t i + v t i := by
  filter_upwards [hv, huB, Lp.coeFn_sub uA uB] with t hvt hub hsub
  have huA_i : uA t i = uB t i + v t i := by
    have h1 : (uA - uB) t i = v t i := congrFun (congrArg WithLp.ofLp hvt) i
    rw [hsub, Pi.sub_apply, PiLp.sub_apply] at h1
    linarith
  rw [huA_i, hub]
  split_ifs <;> ring

end GapAndBangBang

end Papers.arxiv_2602_07851

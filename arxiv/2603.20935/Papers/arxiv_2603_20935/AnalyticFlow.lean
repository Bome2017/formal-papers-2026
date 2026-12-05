module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Real-Analytic Parametric ODE Flows and Analytic IFT Flow-Matching Engine

Real-analytic parametric ODE flows via complexification and the holomorphic IFT, switched-flow
composition, and analytic IFT flow matching (`unitIntervalIntegralComplex`,
`exists_analyticAt_parametric_flow*`, `exists_analyticAt_scaled_flow`,
`exists_analyticAt_switched_flow`, `analyticAt_isBigO_pow_of_iteratedDeriv_eq_zero`,
`exists_analyticAt_correction_flow_match`) for `arXiv:2603.20935v3`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2603_20935

noncomputable section

section VolterraComplex

/-- Complex-linear Volterra operator on `C(Icc (0 : ℝ) 1, F)`. -/
def unitIntervalIntegralComplex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] :
    C(Icc (0 : ℝ) 1, F) →L[ℂ] C(Icc (0 : ℝ) 1, F) :=
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  { toFun := ContinuousMap.unitIntervalIntegral
    map_add' := map_add ContinuousMap.unitIntervalIntegral
    map_smul' := fun c f ↦ by
      ext t; simp [ContinuousMap.unitIntervalIntegral_apply, intervalIntegral.integral_smul]
    cont := ContinuousMap.unitIntervalIntegral.continuous }

/-- Definitional expansion of `unitIntervalIntegralComplex`. -/
theorem unitIntervalIntegralComplex_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : C(Icc (0 : ℝ) 1, F)) :
    unitIntervalIntegralComplex f = ContinuousMap.unitIntervalIntegral f := by rfl

/-- Evaluation of `unitIntervalIntegralComplex` at `t : Icc (0 : ℝ) 1`. -/
@[simp] theorem unitIntervalIntegralComplex_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : C(Icc (0 : ℝ) 1, F)) (t : Icc (0 : ℝ) 1) :
    unitIntervalIntegralComplex f t = ∫ s in (0 : ℝ)..t, f (projIcc 0 1 zero_le_one s) := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  exact ContinuousMap.unitIntervalIntegral_apply f t

/-- The complex Volterra integral operator has operator norm at most `1`. -/
theorem norm_unitIntervalIntegralComplex_le_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] : ‖unitIntervalIntegralComplex (F := F)‖ ≤ 1 := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  simpa only [one_mul, unitIntervalIntegralComplex_def] using
    (ContinuousMap.unitIntervalIntegral (E := F)).le_opNorm f |>.trans
      (mul_le_of_le_one_left (norm_nonneg f) ContinuousMap.norm_unitIntervalIntegral_le_one)

end VolterraComplex

section ComplexPicardHelpers

private lemma eventually_forall_mem_of_continuousMap {X T E : Type*} [TopologicalSpace X]
    [TopologicalSpace T] [CompactSpace T] [NormedAddCommGroup E] {γ : X → C(T, E)}
    {x₀ : X} {y₀ : C(T, E)} (hγ : Tendsto γ (𝓝 x₀) (𝓝 y₀)) {U : Set E} (hU : IsOpen U)
    (h0 : ∀ t, y₀ t ∈ U) : ∀ᶠ x in 𝓝 x₀, ∀ t : T, γ x t ∈ U :=
  (hγ.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hU fun t _ ↦ h0 t)).mono
    fun _ hx t ↦ hx (mem_univ t)

private lemma eventually_analyticAt_prod_rect {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : P → E → E} {p₀ : P} {x₀ : E}
    (hG : AnalyticAt ℝ (fun p : P × E ↦ G p.1 p.2) (p₀, x₀)) :
    ∃ W₁ ∈ 𝓝 p₀, ∃ W₂ : Set E, IsOpen W₂ ∧ x₀ ∈ W₂ ∧
      ∀ q ∈ W₁, ∀ y ∈ W₂, AnalyticAt ℝ (fun p : P × E ↦ G p.1 p.2) (q, y) := by
  obtain ⟨W, hWsub, hWo, hp₀W⟩ := mem_nhds_iff.mp hG.eventually_analyticAt
  have hWn := hWo.mem_nhds hp₀W; rw [nhds_prod_eq] at hWn
  obtain ⟨W₁, hW₁, W₂', hW₂', hWprod⟩ := Filter.mem_prod_iff.mp hWn
  obtain ⟨W₂, hW₂sub, hW₂o, hx₀W₂⟩ := mem_nhds_iff.mp hW₂'
  exact ⟨W₁, hW₁, W₂, hW₂o, hx₀W₂, fun q hq y hy ↦ hWsub (hWprod ⟨hq, hW₂sub hy⟩)⟩

private def prodSumEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜] (ι κ : Type*) :
    ((ι → 𝕜) × (κ → 𝕜)) ≃L[𝕜] (ι ⊕ κ → 𝕜) where
  toFun p := Sum.elim p.1 p.2; invFun z := (z ∘ Sum.inl, z ∘ Sum.inr)
  map_add' _ _ := by ext s; cases s <;> rfl
  map_smul' _ _ := by ext s; cases s <;> rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext s; cases s <;> rfl
  continuous_toFun := by
    rw [continuous_pi_iff]; rintro (i | j)
    exacts [(continuous_apply i).comp continuous_fst, (continuous_apply j).comp continuous_snd]
  continuous_invFun := (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
    (continuous_pi fun j ↦ continuous_apply (Sum.inr j))

private def conjVecCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.piMap fun _ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
@[simp] private lemma conjVecCLM_apply {n : ℕ} (v : Fin n → ℂ) : conjVecCLM n v = star v := by
  ext i; simp [conjVecCLM]
private def conjPathCLM (n : ℕ) :
    C(Icc (0 : ℝ) 1, Fin n → ℂ) →L[ℝ] C(Icc (0 : ℝ) 1, Fin n → ℂ) :=
  (conjVecCLM n).compLeftContinuous ℝ _
@[simp] private lemma conjPathCLM_apply {n : ℕ} (y : C(Icc (0 : ℝ) 1, Fin n → ℂ))
    (t : Icc (0 : ℝ) 1) : conjPathCLM n y t = star (y t) := by
  change conjVecCLM n (y t) = star (y t); exact conjVecCLM_apply (y t)
private def reVecCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.piMap fun _ ↦ Complex.reCLM)
private def rePathCLM (n : ℕ) :
    C(Icc (0 : ℝ) 1, Fin n → ℂ) →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) :=
  (reVecCLM n).compLeftContinuous ℝ _
private def ofRealParamCLM (p n : ℕ) :
    (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℂ) × (Fin n → ℂ) :=
  (ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM).prodMap
    ((ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

private def picardInputComplex {p n : ℕ} :
    ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ) →L[ℂ]
      C(Icc (0 : ℝ) 1, Fin p ⊕ Fin n → ℂ) :=
  (prodSumEquiv ℂ (Fin p) (Fin n)).toContinuousLinearMap.compLeftContinuous ℂ _ ∘L
    (((ContinuousLinearMap.inl ℂ (Fin p → ℂ) (Fin n → ℂ)).compLeftContinuous ℂ _ ∘L
      ContinuousLinearMap.const ℂ (Icc (0 : ℝ) 1) ∘L ContinuousLinearMap.fst ℂ _ _ ∘L
        ContinuousLinearMap.fst ℂ ((Fin p → ℂ) × (Fin n → ℂ)) _) +
    ((ContinuousLinearMap.inr ℂ (Fin p → ℂ) (Fin n → ℂ)).compLeftContinuous ℂ _ ∘L
      ContinuousLinearMap.snd ℂ ((Fin p → ℂ) × (Fin n → ℂ)) _))
@[simp] private lemma picardInputComplex_apply {p n : ℕ}
    (u : ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ)) (t : Icc (0 : ℝ) 1) :
    picardInputComplex u t = Sum.elim u.1.1 (u.2 t) := by
  ext s; cases s <;> simp [picardInputComplex, prodSumEquiv]

private def picardResidualComplex {p n : ℕ} (F : (Fin p ⊕ Fin n → ℂ) → Fin n → ℂ)
    (u : ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ)) :
    C(Icc (0 : ℝ) 1, Fin n → ℂ) :=
  u.2 - ContinuousMap.const _ u.1.2 -
    unitIntervalIntegralComplex (ContinuousMap.mkD (fun t ↦ F (picardInputComplex u t)) 0)

private lemma picardResidualComplex_eq_zero_iff {p n : ℕ}
    (F : (Fin p ⊕ Fin n → ℂ) → Fin n → ℂ) {s : Set (Fin p ⊕ Fin n → ℂ)}
    (hF : ContinuousOn F s) (u : ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ))
    (hu : ∀ t, picardInputComplex u t ∈ s) :
    picardResidualComplex F u = 0 ↔ ∀ t : Icc (0 : ℝ) 1, u.2 t = u.1.2 +
      ∫ r in (0 : ℝ)..t, F (Sum.elim u.1.1 (u.2 (projIcc 0 1 zero_le_one r))) := by
  have hcont : Continuous fun t ↦ F (picardInputComplex u t) :=
    hF.comp_continuous (picardInputComplex u).continuous hu
  rw [picardResidualComplex, ContinuousMap.mkD_of_continuous hcont]
  simp [ContinuousMap.ext_iff, sub_sub, sub_eq_zero]

private lemma contDiffAt_picardResidualComplex {p n : ℕ}
    (F : (Fin p ⊕ Fin n → ℂ) → Fin n → ℂ) {s : Set (Fin p ⊕ Fin n → ℂ)}
    (hs : IsOpen s) (hF : ContDiffOn ℂ 1 F s)
    (u : ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ))
    (hu : ∀ t, picardInputComplex u t ∈ s) : ContDiffAt ℂ 1 (picardResidualComplex F) u :=
  (contDiffAt_snd.sub ((ContinuousLinearMap.const ℂ (Icc (0 : ℝ) 1)).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin n → ℂ)).comp
      (ContinuousLinearMap.fst ℂ ((Fin p → ℂ) × (Fin n → ℂ))
        C(Icc (0 : ℝ) 1, Fin n → ℂ)))).contDiff.contDiffAt).sub
    ((unitIntervalIntegralComplex (F := Fin n → ℂ)).contDiff.comp_contDiffAt u
      ((ContinuousMap.contDiffAt_mkD_comp 1 hs hF hu 0).comp u
        (picardInputComplex (p := p) (n := n)).contDiff.contDiffAt))

private lemma hasStrictFDerivAt_picardResidualComplex_path {p n : ℕ}
    (F : (Fin p ⊕ Fin n → ℂ) → Fin n → ℂ) (p₀ : Fin p → ℂ) (x₀ : Fin n → ℂ)
    (hzero : ∀ᶠ y in 𝓝 x₀, F (Sum.elim p₀ y) = 0) :
    HasStrictFDerivAt
      (fun y : C(Icc (0 : ℝ) 1, Fin n → ℂ) ↦ picardResidualComplex F ((p₀, x₀), y))
      (ContinuousLinearMap.id ℂ C(Icc (0 : ℝ) 1, Fin n → ℂ)) (ContinuousMap.const _ x₀) := by
  obtain ⟨U, hUsub, hUo, hx₀U⟩ := mem_nhds_iff.mp hzero
  refine (hasStrictFDerivAt_sub_const (ContinuousMap.const _ x₀)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_forall_mem_of_continuousMap tendsto_id hUo fun _ ↦ hx₀U] with y hy
  rw [picardResidualComplex, show (fun t ↦ F (picardInputComplex ((p₀, x₀), y) t)) = 0 from
    funext fun t ↦ by simpa using hUsub (hy t), ← ContinuousMap.coe_zero,
    ContinuousMap.mkD_eq_self, map_zero, sub_zero]

private lemma picardResidualComplex_conj_eq_zero {p n : ℕ}
    (F : (Fin p ⊕ Fin n → ℂ) → Fin n → ℂ) {s : Set (Fin p ⊕ Fin n → ℂ)}
    (hFcont : ContinuousOn F s) (hFstar : ∀ z, F (star z) = star (F z))
    {q : Fin p → ℂ} {x : Fin n → ℂ} {y : C(Icc (0 : ℝ) 1, Fin n → ℂ)}
    (hq : star q = q) (hx : star x = x) (hy : ∀ t, picardInputComplex ((q, x), y) t ∈ s)
    (hsol : picardResidualComplex F ((q, x), y) = 0) :
    picardResidualComplex F ((q, x), conjPathCLM n y) = 0 := by
  have hstar_in : ∀ t, Sum.elim q (conjPathCLM n y t) = star (Sum.elim q (y t)) := fun t ↦ by
    ext a; cases a with | inl i => simpa using (congrFun hq i).symm | inr j => simp
  have hf_cont : Continuous fun t : Icc (0 : ℝ) 1 ↦ F (Sum.elim q (y t)) :=
    hFcont.comp_continuous ((prodSumEquiv ℂ (Fin p) (Fin n)).continuous.comp
      (continuous_const.prodMk y.continuous)) fun t ↦ by simpa using hy t
  have hf_star : Continuous fun t : Icc (0 : ℝ) 1 ↦
      F (picardInputComplex ((q, x), conjPathCLM n y) t) := by
    rw [show (fun t ↦ F (picardInputComplex ((q, x), conjPathCLM n y) t)) =
        fun t ↦ star (F (Sum.elim q (y t))) from funext fun t ↦ by
      simp only [picardInputComplex_apply, hstar_in, hFstar]]
    exact continuous_star.comp hf_cont
  have hpic := (picardResidualComplex_eq_zero_iff F hFcont ((q, x), y) hy).mp hsol
  have heq_int (t : Icc (0 : ℝ) 1) : (∫ r in (0 : ℝ)..t,
      F (Sum.elim q (conjPathCLM n y (projIcc 0 1 zero_le_one r)))) =
      conjVecCLM n (∫ r in (0 : ℝ)..t, F (Sum.elim q (y (projIcc 0 1 zero_le_one r)))) := by
    simp_rw [hstar_in, hFstar, ← conjVecCLM_apply]
    exact (conjVecCLM n).intervalIntegral_comp_comm
      ((hf_cont.comp continuous_projIcc).intervalIntegrable (μ := volume) _ _)
  rw [picardResidualComplex, ContinuousMap.mkD_of_continuous hf_star]; ext t j
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
    unitIntervalIntegralComplex_apply, picardInputComplex_apply]
  rw [heq_int t, conjVecCLM_apply, conjPathCLM_apply]
  simp only [ContinuousMap.zero_apply, Pi.zero_apply, Pi.sub_apply, Pi.star_apply,
    hpic t, Pi.add_apply, Complex.star_def, map_add,
    show (starRingEnd ℂ) (x j) = x j from congrFun hx j]
  ring

private lemma picard_Icc_of_continuousMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {x : E} {γ : C(Icc (0 : ℝ) 1, E)} (h0 : γ 0 = x)
    (hpic : ∀ t : Icc (0 : ℝ) 1,
      γ t = x + ∫ r in (0 : ℝ)..t, g (γ (projIcc 0 1 zero_le_one r)))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ γ (projIcc 0 1 zero_le_one s))
      (g (γ (projIcc 0 1 zero_le_one t))) (Icc 0 1) t) :
    ContinuousOn (fun s ↦ γ (projIcc 0 1 zero_le_one s)) (Icc 0 1) ∧
    γ (projIcc 0 1 zero_le_one 0) = x ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ (projIcc 0 1 zero_le_one t) =
      x + ∫ r in (0 : ℝ)..t, g (γ (projIcc 0 1 zero_le_one r))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ γ (projIcc 0 1 zero_le_one s))
      (g (γ (projIcc 0 1 zero_le_one t))) (Icc 0 1) t :=
  ⟨(γ.continuous.comp continuous_projIcc).continuousOn,
    by simpa [projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)] using h0,
    fun t ht ↦ by simp only [projIcc_of_mem zero_le_one ht, hpic ⟨t, ht⟩], hderiv⟩

end ComplexPicardHelpers

section ParametricFlow

/-- Real-analytic parametric ODE flow in `C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))`. -/
theorem exists_analyticAt_parametric_flow_continuousMap {p n : ℕ}
    {G : (Fin p → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p₀ : Fin p → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ (fun qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) ↦ G qx.1 qx.2) (p₀, x₀))
    (hG₀ : ∀ᶠ y in 𝓝 x₀, G p₀ y = 0) :
    ∃ γ : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) →
        C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)),
      AnalyticAt ℝ γ (p₀, x₀) ∧ γ (p₀, x₀) = ContinuousMap.const _ x₀ ∧
      (∀ᶠ x in 𝓝 x₀, γ (p₀, x) = ContinuousMap.const _ x) ∧
      ∀ᶠ qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
        γ qx 0 = qx.2 ∧ (∀ t : Icc (0 : ℝ) 1, γ qx t = qx.2 + ∫ r in (0 : ℝ)..t,
          G qx.1 (γ qx (projIcc 0 1 zero_le_one r))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ γ qx (projIcc 0 1 zero_le_one s))
          (G qx.1 (γ qx (projIcc 0 1 zero_le_one t))) (Icc 0 1) t := by
  let eE := EuclideanSpace.equiv (Fin n) ℝ
  let g_real : (Fin p ⊕ Fin n → ℝ) → Fin n → ℝ :=
    fun z ↦ eE (G (z ∘ Sum.inl) (eE.symm (z ∘ Sum.inr)))
  let a₀ : Fin p ⊕ Fin n → ℝ := prodSumEquiv ℝ (Fin p) (Fin n) (p₀, eE x₀)
  have hg_an : AnalyticAt ℝ g_real a₀ := (eE.toContinuousLinearMap.analyticAt _).comp
    (hG.comp_of_eq ((((ContinuousLinearMap.id ℝ (Fin p → ℝ)).prodMap
      eE.symm.toContinuousLinearMap) ∘L (prodSumEquiv ℝ (Fin p)
        (Fin n)).symm.toContinuousLinearMap).analyticAt a₀) rfl)
  obtain ⟨r, hr, F_ℂ, hF_ℂ, hF_real, hF_star⟩ := hg_an.exists_complexification_pi
  let a₀_ℂ : Fin p ⊕ Fin n → ℂ := fun s ↦ (a₀ s : ℂ)
  let p₀_ℂ : Fin p → ℂ := fun i ↦ (p₀ i : ℂ)
  let x₀_ℂ : Fin n → ℂ := fun j ↦ (eE x₀ j : ℂ)
  have ha₀_eq : Sum.elim p₀_ℂ x₀_ℂ = a₀_ℂ := by ext s; cases s <;> rfl
  have hF_ℂ_zero : ∀ᶠ z in 𝓝 x₀_ℂ, F_ℂ (Sum.elim p₀_ℂ z) = 0 := by
    refine ((hF_ℂ a₀_ℂ (Metric.mem_ball_self hr)).comp_of_eq ((prodSumEquiv ℂ (Fin p)
      (Fin n)).toContinuousLinearMap.analyticAt _ |>.comp (analyticAt_const.prod analyticAt_id))
      ha₀_eq : AnalyticAt ℂ (fun z : Fin n → ℂ ↦ F_ℂ (Sum.elim p₀_ℂ z))
        x₀_ℂ).eventually_eq_zero_of_eventually_real ?_
    have hev0 : ∀ᶠ y in 𝓝 (eE x₀), G p₀ (eE.symm y) = 0 := (eE.symm.continuous.continuousAt
      |>.tendsto.mono_right (le_of_eq (congrArg 𝓝 (eE.symm_apply_apply x₀)))).eventually hG₀
    filter_upwards [((prodSumEquiv ℝ (Fin p) (Fin n)).continuous.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).eventually (Metric.ball_mem_nhds a₀ hr),
      hev0] with y hyB hy0
    have hyB' : Sum.elim p₀ y ∈ Metric.ball a₀ r := hyB
    have hsum : (fun s : Fin p ⊕ Fin n ↦ ((Sum.elim p₀ y) s : ℂ)) =
        Sum.elim p₀_ℂ fun j ↦ (y j : ℂ) := by ext s; cases s <;> rfl
    dsimp only [Function.comp_def]; rw [← hsum, hF_real _ hyB']; ext j
    simp [g_real, show Sum.elim p₀ y ∘ Sum.inl = p₀ from rfl,
      show Sum.elim p₀ y ∘ Sum.inr = y from rfl, hy0]
  let R_ℂ := picardResidualComplex F_ℂ
  let u₀ : ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ) :=
    ((p₀_ℂ, x₀_ℂ), ContinuousMap.const _ x₀_ℂ)
  let S_ℂ := {u : ((Fin p → ℂ) × (Fin n → ℂ)) × C(Icc (0 : ℝ) 1, Fin n → ℂ) |
    ∀ t, picardInputComplex u t ∈ Metric.ball a₀_ℂ r}
  have hS_ℂ : IsOpen S_ℂ := isOpen_iff_mem_nhds.mpr fun _ hu ↦
    eventually_forall_mem_of_continuousMap
      (picardInputComplex (p := p) (n := n)).continuous.continuousAt.tendsto
      Metric.isOpen_ball hu
  have hu₀ : u₀ ∈ S_ℂ := fun _ ↦ by simpa [u₀, ha₀_eq] using hr
  have hR_global : ContDiffOn ℂ 1 R_ℂ S_ℂ := fun u hu ↦ (contDiffAt_picardResidualComplex F_ℂ
    Metric.isOpen_ball (hF_ℂ.contDiffOn_of_completeSpace (n := 1)) u hu).contDiffWithinAt
  have hR_at := hR_global.contDiffAt (hS_ℂ.mem_nhds hu₀)
  have hinvertible : (fderiv ℂ R_ℂ u₀ ∘L ContinuousLinearMap.inr ℂ ((Fin p → ℂ) × (Fin n → ℂ))
      C(Icc (0 : ℝ) 1, Fin n → ℂ)).IsInvertible := by
    rw [(hR_at.differentiableAt one_ne_zero |>.hasFDerivAt.comp (ContinuousMap.const _ x₀_ℂ)
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (p₀_ℂ, x₀_ℂ) (ContinuousMap.const _ x₀_ℂ))).unique
        (hasStrictFDerivAt_picardResidualComplex_path F_ℂ p₀_ℂ x₀_ℂ hF_ℂ_zero).hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.refl ℂ _, rfl⟩
  let γ_ℂ := hR_at.implicitFunction one_ne_zero hinvertible
  have hR_base : R_ℂ u₀ = 0 :=
    (picardResidualComplex_eq_zero_iff F_ℂ hF_ℂ.continuousOn u₀ hu₀).2 fun _ ↦ by
      change x₀_ℂ = x₀_ℂ + ∫ r in (0 : ℝ).._, F_ℂ (Sum.elim p₀_ℂ x₀_ℂ)
      rw [hF_ℂ_zero.self_of_nhds]; simp
  have hγ_ℂ_an : AnalyticAt ℂ γ_ℂ (p₀_ℂ, x₀_ℂ) := by
    obtain ⟨U, hU, hp₀U, hγU⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
      hR_global hS_ℂ hu₀ one_ne_zero hinvertible
    exact (hγU.differentiableOn one_ne_zero).analyticAt_of_finiteDimensional (hU.mem_nhds hp₀U)
  have hγ_base : γ_ℂ (p₀_ℂ, x₀_ℂ) = ContinuousMap.const _ x₀_ℂ :=
    hR_at.implicitFunction_apply_self one_ne_zero hinvertible
  have hofReal_tend : Tendsto (ofRealParamCLM p n) (𝓝 (p₀, x₀)) (𝓝 (p₀_ℂ, x₀_ℂ)) :=
    (ofRealParamCLM p n).continuous.continuousAt.tendsto
  have hev_sol : ∀ᶠ qx in 𝓝 (p₀, x₀),
      R_ℂ (ofRealParamCLM p n qx, γ_ℂ (ofRealParamCLM p n qx)) = 0 :=
    hofReal_tend.eventually ((hR_at.eventually_apply_implicitFunction one_ne_zero
      hinvertible).mono fun _ hv ↦ hv.trans hR_base)
  have hev_inS : ∀ᶠ qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
      ∀ t, picardInputComplex (ofRealParamCLM p n qx, γ_ℂ (ofRealParamCLM p n qx)) t ∈
        Metric.ball a₀_ℂ r := by
    have ht := hofReal_tend.prodMk (hγ_ℂ_an.continuousAt.tendsto.comp hofReal_tend)
    rw [← nhds_prod_eq] at ht
    exact ht.eventually (hS_ℂ.mem_nhds (by simpa only [hγ_base, u₀] using hu₀))
  have hγ_real_conj : ∀ᶠ qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
      conjPathCLM n (γ_ℂ (ofRealParamCLM p n qx)) = γ_ℂ (ofRealParamCLM p n qx) := by
    have hconj_tend : Tendsto (fun qx ↦ (ofRealParamCLM p n qx,
        conjPathCLM n (γ_ℂ (ofRealParamCLM p n qx)))) (𝓝 (p₀, x₀)) (𝓝 u₀) := by
      change Tendsto _ _ (𝓝 ((p₀_ℂ, x₀_ℂ), _)); conv_rhs => rw [nhds_prod_eq]
      refine hofReal_tend.prodMk ?_
      rw [show ContinuousMap.const _ x₀_ℂ = conjPathCLM n (γ_ℂ (p₀_ℂ, x₀_ℂ)) by
        rw [hγ_base]; ext t j; simp [x₀_ℂ]]
      exact (conjPathCLM n).continuous.continuousAt.tendsto.comp
        (hγ_ℂ_an.continuousAt.tendsto.comp hofReal_tend)
    filter_upwards [hev_sol, hev_inS, hconj_tend.eventually
      (hR_at.eventually_apply_eq_iff_implicitFunction one_ne_zero hinvertible)] with
      qx hsol hinS hiff
    exact (hiff.mp ((picardResidualComplex_conj_eq_zero F_ℂ hF_ℂ.continuousOn hF_star
      (by ext i; simp) (by ext j; simp) hinS hsol).trans hR_base.symm)).symm
  let γ : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) :=
    fun qx ↦ rePathCLM n (γ_ℂ (ofRealParamCLM p n qx))
  have hγ_an : AnalyticAt ℝ γ (p₀, x₀) := (rePathCLM n).analyticAt _ |>.comp_of_eq
    ((hγ_ℂ_an.restrictScalars (𝕜 := ℝ)).comp_of_eq ((ofRealParamCLM p n).analyticAt _) rfl) rfl
  have hγ_base_real : γ (p₀, x₀) = ContinuousMap.const _ x₀ := by
    ext t i; change (eE.symm (fun j ↦ (γ_ℂ (p₀_ℂ, x₀_ℂ) t j).re)) i = x₀ i
    rw [hγ_base]; simp [x₀_ℂ, eE]
  have hev_ball : ∀ᶠ qx in 𝓝 (p₀, x₀),
      ∀ t : Icc (0 : ℝ) 1, Sum.elim qx.1 (eE (γ qx t)) ∈ Metric.ball a₀ r := by
    filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (p₀, x₀)).eventually
        (Metric.ball_mem_nhds p₀ hr),
      eventually_forall_mem_of_continuousMap ((eE.toContinuousLinearMap.compLeftContinuous ℝ _
        ).continuous.continuousAt.comp hγ_an.continuousAt).tendsto
        (Metric.isOpen_ball : IsOpen (Metric.ball (eE x₀) r)) fun _ ↦ by
          simpa [hγ_base_real] using Metric.mem_ball_self (x := eE x₀) hr] with qx hq₁ hq₂ t
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; rintro (i | j)
    · exact (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hq₁) i
    · exact (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp (hq₂ t)) j
  have hev_picard : ∀ᶠ qx in 𝓝 (p₀, x₀), ∀ t : Icc (0 : ℝ) 1,
      γ qx t = qx.2 + ∫ r in (0 : ℝ)..t, G qx.1 (γ qx (projIcc 0 1 zero_le_one r)) := by
    filter_upwards [hev_sol, hev_inS, hγ_real_conj, hev_ball] with qx hsol hinS hconj hball t
    have hpic_ℂ := (picardResidualComplex_eq_zero_iff F_ℂ hF_ℂ.continuousOn _ hinS).mp hsol t
    have hf_cont_ℂ : Continuous fun r : Icc (0 : ℝ) 1 ↦
        F_ℂ (Sum.elim (ofRealParamCLM p n qx).1 (γ_ℂ (ofRealParamCLM p n qx) r)) :=
      hF_ℂ.continuousOn.comp_continuous ((prodSumEquiv ℂ (Fin p) (Fin n)).continuous.comp
        (continuous_const.prodMk (γ_ℂ (ofRealParamCLM p n qx)).continuous))
        fun s ↦ by simpa only [picardInputComplex_apply, a₀_ℂ] using hinS s
    have hcomm := ((reVecCLM n).intervalIntegral_comp_comm ((hf_cont_ℂ.comp
      (continuous_projIcc (a := 0) (b := 1) (h := zero_le_one))).intervalIntegrable
        (μ := volume) 0 t)).symm
    have harg := congrArg (reVecCLM n) hpic_ℂ
    dsimp only [Function.comp_def] at hcomm; dsimp only at harg
    rw [map_add, show reVecCLM n (ofRealParamCLM p n qx).2 = qx.2 by
      ext j; simp [reVecCLM, ofRealParamCLM], hcomm] at harg
    change γ qx t = qx.2 + _ at harg; rw [harg]; congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    set s := projIcc 0 1 zero_le_one r
    have hsum_real : Sum.elim (ofRealParamCLM p n qx).1 (γ_ℂ (ofRealParamCLM p n qx) s) =
        fun a ↦ ((Sum.elim qx.1 (eE (γ qx s)) : Fin p ⊕ Fin n → ℝ) a : ℂ) := by
      ext a; cases a with
      | inl i => rfl
      | inr j =>
        refine Complex.ext ?_ (Complex.conj_eq_iff_im.mp ?_)
        · change (γ_ℂ (ofRealParamCLM p n qx) s j).re =
            eE (eE.symm fun k ↦ (γ_ℂ (ofRealParamCLM p n qx) s k).re) j
          rw [eE.apply_symm_apply]
        · simpa [Complex.star_def] using congrFun (DFunLike.congr_fun hconj s) j
    rw [hsum_real, hF_real _ (hball s)]
    change eE.symm (fun k ↦ ((g_real _ k : ℂ).re)) = G qx.1 (γ qx s)
    simp only [Complex.ofReal_re, g_real,
      show Sum.elim qx.1 (eE (γ qx s)) ∘ Sum.inl = qx.1 from rfl,
      show Sum.elim qx.1 (eE (γ qx s)) ∘ Sum.inr = eE (γ qx s) from rfl, eE.symm_apply_apply]
  have hγ_p₀ : ∀ᶠ x in 𝓝 x₀, γ (p₀, x) = ContinuousMap.const _ x := by
    obtain ⟨V, hVsub, hVo, hx₀V⟩ := mem_nhds_iff.mp hG₀
    filter_upwards [eventually_forall_mem_of_continuousMap
        ((hγ_an.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_right
          (le_of_eq (congrArg 𝓝 hγ_base_real))) hVo fun _ ↦ hx₀V,
      (continuousAt_const.prodMk continuousAt_id :
        ContinuousAt (fun x ↦ (p₀, x)) x₀).eventually hev_picard] with x hxV hxpic
    refine ContinuousMap.ext fun t ↦ ?_
    have h0 : ∀ r, G p₀ (γ (p₀, x) (projIcc 0 1 zero_le_one r)) = 0 := fun r ↦ hVsub (hxV _)
    simp only [hxpic t, h0, intervalIntegral.integral_zero, add_zero, ContinuousMap.const_apply]
  obtain ⟨W₁, hW₁, W₂, hW₂o, hx₀W₂, hWan⟩ := eventually_analyticAt_prod_rect hG
  have hev_W : ∀ᶠ qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
      ∀ t : Icc (0 : ℝ) 1, (qx.1, γ qx t) ∈ W₁ ×ˢ W₂ :=
    (((continuousAt_fst : ContinuousAt Prod.fst (p₀, x₀)).eventually hW₁).and
      (eventually_forall_mem_of_continuousMap hγ_an.continuousAt.tendsto hW₂o fun _ ↦ by
        rw [hγ_base_real]; exact hx₀W₂)).mono fun _ ⟨hq₁, hq₂⟩ t ↦ ⟨hq₁, hq₂ t⟩
  refine ⟨γ, hγ_an, hγ_base_real, hγ_p₀, ?_⟩
  filter_upwards [hev_picard, hev_W] with qx hpic hW
  refine ⟨by simpa using hpic 0, hpic, fun t ht ↦ ?_⟩
  have hGc : ContinuousOn (fun p : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2)
      (W₁ ×ˢ W₂) := fun p hp ↦ (hWan p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  have hcont : Continuous fun s : ℝ ↦ G qx.1 (γ qx (projIcc 0 1 zero_le_one s)) :=
    hGc.comp_continuous (continuous_const.prodMk ((γ qx).continuous.comp continuous_projIcc))
      fun s ↦ hW _
  exact ((hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add qx.2).hasDerivWithinAt
    |>.congr_of_mem (fun s hs ↦ by simp only [projIcc_of_mem zero_le_one hs]; exact hpic ⟨s, hs⟩)
      ht

/-- Real-analytic parametric ODE flow on `[0, 1]` for a jointly `AnalyticAt ℝ` vector field. -/
theorem exists_analyticAt_parametric_flow {p n : ℕ}
    {G : (Fin p → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p₀ : Fin p → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ (fun qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) ↦ G qx.1 qx.2) (p₀, x₀))
    (hG₀ : ∀ᶠ y in 𝓝 x₀, G p₀ y = 0) :
    ∃ Φ : (Fin p → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t ∈ Icc (0 : ℝ) 1,
        AnalyticAt ℝ (fun qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) ↦ Φ qx.1 qx.2 t)
          (p₀, x₀)) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1, Φ p₀ x t = x) ∧
      (∀ ε > 0, ∀ᶠ qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
        ∀ t ∈ Icc (0 : ℝ) 1, dist (Φ qx.1 qx.2 t) x₀ < ε) ∧
      ∀ᶠ qx : (Fin p → ℝ) × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
        ContinuousOn (Φ qx.1 qx.2) (Icc 0 1) ∧ Φ qx.1 qx.2 0 = qx.2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Φ qx.1 qx.2 t = qx.2 + ∫ r in (0 : ℝ)..t, G qx.1 (Φ qx.1 qx.2 r)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (Φ qx.1 qx.2) (G qx.1 (Φ qx.1 qx.2 t)) (Icc 0 1) t := by
  obtain ⟨γ, hγ_an, hγ_base, hγ_p₀, hev⟩ := exists_analyticAt_parametric_flow_continuousMap hG hG₀
  refine ⟨fun q x t ↦ γ (q, x) (projIcc 0 1 zero_le_one t), fun t _ ↦
    (ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one t) :
      C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)).analyticAt _
        |>.comp hγ_an,
    hγ_p₀.mono fun x hx t ht ↦ by simp [hx, projIcc_of_mem zero_le_one ht], fun ε hε ↦
    (eventually_forall_mem_of_continuousMap hγ_an.continuousAt.tendsto Metric.isOpen_ball
      fun _ ↦ by rw [hγ_base]; exact Metric.mem_ball_self hε).mono
        fun qx hqx t ht ↦ by simpa [projIcc_of_mem zero_le_one ht] using hqx ⟨t, ht⟩,
    hev.mono fun _ ⟨h0, hpic, hderiv⟩ ↦ picard_Icc_of_continuousMap h0 hpic hderiv⟩

/-- Finite-dimensional parameter version of `exists_analyticAt_parametric_flow_continuousMap`. -/
theorem exists_analyticAt_parametric_flow_of_finiteDimensional {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {n : ℕ}
    {G : P → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p₀ : P} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ (fun px : P × EuclideanSpace ℝ (Fin n) ↦ G px.1 px.2) (p₀, x₀))
    (hG₀ : ∀ᶠ y in 𝓝 x₀, G p₀ y = 0) :
    ∃ γ : P × EuclideanSpace ℝ (Fin n) → C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)),
      AnalyticAt ℝ γ (p₀, x₀) ∧ γ (p₀, x₀) = ContinuousMap.const _ x₀ ∧
      (∀ᶠ x in 𝓝 x₀, γ (p₀, x) = ContinuousMap.const _ x) ∧
      ∀ᶠ px : P × EuclideanSpace ℝ (Fin n) in 𝓝 (p₀, x₀),
        γ px 0 = px.2 ∧ (∀ t : Icc (0 : ℝ) 1, γ px t = px.2 + ∫ r in (0 : ℝ)..t,
          G px.1 (γ px (projIcc 0 1 zero_le_one r))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ γ px (projIcc 0 1 zero_le_one s))
          (G px.1 (γ px (projIcc 0 1 zero_le_one t))) (Icc 0 1) t := by
  let eP : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ) := (Module.finBasis ℝ P).equivFunL
  let G' : (Fin (Module.finrank ℝ P) → ℝ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) := fun q y ↦ G (eP.symm q) y
  let Linv := eP.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ
    (EuclideanSpace ℝ (Fin n)))
  obtain ⟨γ', hγ'_an, hγ'_base, hγ'_p₀, hev'⟩ := exists_analyticAt_parametric_flow_continuousMap
    (G := G') (hG.comp_of_eq (Linv.analyticAt (eP p₀, x₀)) (by simp [Linv, eP]))
    (by simpa [G', eP] using hG₀)
  let L := eP.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
  refine ⟨fun px ↦ γ' (L px), hγ'_an.comp_of_eq (L.analyticAt (p₀, x₀)) rfl,
    hγ'_base, hγ'_p₀, ?_⟩
  filter_upwards [L.continuous.continuousAt.tendsto.eventually hev'] with px hpx
  simpa [G', L, eP] using hpx

end ParametricFlow

section ScaledAndSwitchedFlows

/-- Real-analytic scaled autonomous flow `Φ τ x = e^{c τ v} x` bridging to
`HasFlowValue D v (c * τ)` with uniqueness on `D`. -/
theorem exists_analyticAt_scaled_flow {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : AnalyticOnNhd ℝ v D) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) (c : ℝ) :
    ∃ Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ p.1 p.2) (0, x₀) ∧
      (∀ᶠ x in 𝓝 x₀, Φ 0 x = x) ∧
      ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (0, x₀), 0 ≤ c * p.1 →
        HasFlowValue D v (c * p.1) p.2 (Φ p.1 p.2) ∧
        ∀ y, HasFlowValue D v (c * p.1) p.2 y → y = Φ p.1 p.2 := by
  let G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun τ y ↦ (c * τ) • v y
  have hG : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2) (0, x₀) :=
    (analyticAt_const.mul analyticAt_fst).smul ((hv x₀ hx₀).comp analyticAt_snd)
  obtain ⟨γ, hγ_an, hγ_base, hγ_p₀, hev⟩ := exists_analyticAt_parametric_flow_of_finiteDimensional
    hG (Eventually.of_forall fun y ↦ by simp [G])
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun τ x ↦ γ (τ, x) 1
  refine ⟨Φ, (ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1) :
      C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)).analyticAt _
        |>.comp hγ_an, hγ_p₀.mono fun _ hx ↦ by simp [Φ, hx], ?_⟩
  filter_upwards [hev, eventually_forall_mem_of_continuousMap hγ_an.continuousAt.tendsto hD
    fun _ ↦ by rw [hγ_base]; exact hx₀] with p ⟨h0, hpic, hderiv⟩ hpD hnonneg
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hΦ_eq : Φ p.1 p.2 = p.2 := by simpa [Φ, G, ← hzero] using hpic 1
    rw [← hzero]
    refine ⟨(hasFlowValue_def ..).mpr ⟨le_rfl, fun _ ↦ p.2, rfl, hΦ_eq.symm,
      continuousOn_const, fun _ _ ↦ by rw [← h0]; exact hpD 0, fun s hs ↦ ?_⟩, fun y hy ↦ ?_⟩
    · rw [Icc_self] at hs ⊢; obtain rfl := mem_singleton_iff.mp hs
      rw [← hasDerivWithinAt_sdiff_singleton, sdiff_self]
      exact HasFDerivWithinAt.of_notMem_closure (by simp)
    · rw [hasFlowValue_def] at hy; obtain ⟨_, η, hη0, hηend, _⟩ := hy
      rw [← hηend, hη0, hΦ_eq]
  · set T : ℝ := c * p.1
    let η : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ γ p (projIcc 0 1 zero_le_one (s / T))
    have hη_cont : ContinuousOn η (Icc 0 T) :=
      ((γ p).continuous.comp (continuous_projIcc.comp (continuous_id.div_const T))).continuousOn
    have hη_0 : η 0 = p.2 := by
      simpa [η, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)] using h0
    have hη_end : η T = Φ p.1 p.2 := by simp [η, div_self hpos.ne', Φ]
    have hη_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt η (v (η s)) (Icc 0 T) s := fun s hs ↦ by
      have hmaps : MapsTo (fun r : ℝ ↦ r / T) (Icc 0 T) (Icc 0 1) := fun r hr ↦
        ⟨div_nonneg hr.1 hpos.le, (div_le_one hpos).mpr hr.2⟩
      have hval : (1 / T) • G p.1 (γ p (projIcc 0 1 zero_le_one (s / T))) = v (η s) := by
        simp only [G, η, smul_smul, T]; rw [one_div_mul_cancel hpos.ne', one_smul]
      simpa only [Function.comp_def, η, hval] using (hderiv (s / T) (hmaps hs)).scomp s
        ((hasDerivAt_id' s).div_const T).hasDerivWithinAt hmaps
    refine ⟨(hasFlowValue_def ..).mpr ⟨hpos.le, η, hη_0, hη_end, hη_cont, fun _ _ ↦ hpD _,
      hη_deriv⟩, fun y hy ↦ ?_⟩
    rw [hasFlowValue_def] at hy; obtain ⟨_, η', hη'0, hη'end, hη'cont, _, hη'deriv⟩ := hy
    have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (left_mem_Icc.mpr hpos.le)
      (hη_0.trans hη'0.symm) hη_cont hη'cont hη_deriv hη'deriv fun s _ ↦ hv _ (hpD _)
    rw [← hη'end, ← heq (right_mem_Icc.mpr hpos.le), hη_end]

/-- Real-analytic `N`-step switched flow bridging to `HasSwitchedFlow D α τ f x`. -/
theorem exists_analyticAt_switched_flow {n N : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D) :
    ∃ Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Φ p.1 p.2) (0, x₀) ∧
      (∀ᶠ x in 𝓝 x₀, Φ 0 x = x) ∧
      ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (0, x₀), 0 ≤ p.1 →
        HasSwitchedFlow D α p.1 f p.2 (Φ p.1 p.2) ∧
        ∀ y, HasSwitchedFlow D α p.1 f p.2 y → y = Φ p.1 p.2 := by
  induction N with
  | zero =>
    refine ⟨fun _ x ↦ x, analyticAt_snd, Eventually.of_forall fun _ ↦ rfl,
      Eventually.of_forall fun p _ ↦ ⟨(hasSwitchedFlow_def ..).mpr ⟨fun _ ↦ p.2, rfl, rfl,
        fun k ↦ Fin.elim0 k⟩, fun y hy ↦ ?_⟩⟩
    obtain ⟨w, hw0, hwN, _⟩ := (hasSwitchedFlow_def ..).mp hy
    rw [← hwN, show Fin.last 0 = (0 : Fin 1) from rfl, hw0]
  | succ N ih =>
    let f' : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k ↦ f k.castSucc
    let α' : Fin N → ℝ := fun k ↦ α k.castSucc
    obtain ⟨Φ_prev, hprev_an, hprev_0, hev_prev⟩ :=
      ih (fun k ↦ hf k.castSucc) (fun k ↦ hα k.castSucc)
    obtain ⟨Φ_last, hlast_an, hlast_0, hev_last⟩ :=
      exists_analyticAt_scaled_flow hD (hf (Fin.last N)) hx₀ (α (Fin.last N))
    let Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun τ x ↦ Φ_last τ (Φ_prev τ x)
    have hprev_base : Φ_prev 0 x₀ = x₀ := hprev_0.self_of_nhds
    have hcomp_tend : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, Φ_prev p.1 p.2))
        (𝓝 (0, x₀)) (𝓝 (0, x₀)) := by
      have h := (continuousAt_fst.prodMk hprev_an.continuousAt).tendsto
      dsimp at h
      rwa [show ((0 : ℝ), Φ_prev 0 x₀) = (0, x₀) from Prod.ext rfl hprev_base] at h
    refine ⟨Φ, hlast_an.comp_of_eq (analyticAt_fst.prod hprev_an) (by simp [hprev_base]), ?_, ?_⟩
    · filter_upwards [hprev_0, ((hprev_an.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_right
          (le_of_eq (congrArg 𝓝 hprev_base))).eventually hlast_0] with x h1 h2
      change Φ_last 0 (Φ_prev 0 x) = x; dsimp only [Function.comp_def] at h2
      rw [h1] at h2 ⊢; exact h2
    · filter_upwards [hev_prev, hcomp_tend.eventually hev_last] with p hp_prev hp_last hpτ
      have hp_prev' := hp_prev hpτ
      have hp_last' := hp_last (mul_nonneg (hα (Fin.last N)).le hpτ)
      refine ⟨?_, fun y hy ↦ ?_⟩
      · obtain ⟨w', hw'0, hw'end, hw'blocks⟩ := (hasSwitchedFlow_def ..).mp hp_prev'.1
        refine (hasSwitchedFlow_def ..).mpr ⟨Fin.snoc w' (Φ p.1 p.2), ?_, Fin.snoc_last _ _,
          fun k ↦ Fin.lastCases (by
            rw [Fin.snoc_castSucc, hw'end, show (Fin.last N).succ = Fin.last (N + 1) from rfl,
              Fin.snoc_last]; exact hp_last'.1) (fun j ↦ by
            rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hw'blocks j) k⟩
        rw [show (0 : Fin (N + 1 + 1)) = (0 : Fin (N + 1)).castSucc from rfl, Fin.snoc_castSucc,
          hw'0]
      · rw [hasSwitchedFlow_def] at hy; obtain ⟨w, hw0, hwy, hwblocks⟩ := hy
        have hsw_prev : HasSwitchedFlow D α' p.1 f' p.2 (w (Fin.last N).castSucc) :=
          (hasSwitchedFlow_def ..).mpr ⟨fun j ↦ w j.castSucc, hw0, rfl, fun j ↦ by
            have h := hwblocks j.castSucc; rw [Fin.succ_castSucc] at h; exact h⟩
        exact hp_last'.2 y (by rw [← hp_prev'.2 _ hsw_prev, ← hwy]; exact hwblocks (Fin.last N))

end ScaledAndSwitchedFlows

section FlowMatching

/-- Any `AnalyticAt ℝ` function at `0` with derivatives `≤ M` vanishing is `O(τ ^ (M + 1))`. -/
theorem analyticAt_isBigO_pow_of_iteratedDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {M : ℕ}
    (hf : AnalyticAt ℝ f 0) (hzero : ∀ j ≤ M, iteratedDeriv j f 0 = 0) :
    f =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1) := by
  obtain ⟨g, hg_an, hfg⟩ := (natCast_le_analyticOrderAt hf).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
      fun i hi ↦ hzero i (Nat.lt_succ_iff.mp hi))
  have hpow : (fun τ : ℝ ↦ τ ^ (M + 1) • g τ) =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1) := by
    simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ (M + 1)) (𝓝 0)).smul
      (hg_an.continuousAt.isBigO_one ℝ)
  exact hpow.congr' (hfg.mono fun z hz ↦ by simpa using hz.symm) EventuallyEq.rfl

private lemma order_transfer_of_analytic_ift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H : ℝ × E → E} {c Φ_target : ℝ → E}
    (hH_an : AnalyticAt ℝ H (0, 0))
    (hH_fderiv : fderiv ℝ (fun u : E ↦ H (0, u)) 0 = ContinuousLinearMap.id ℝ E)
    (hc_an : AnalyticAt ℝ c 0) (hc₀ : c 0 = 0) (hΦ : AnalyticAt ℝ Φ_target 0)
    (hmatch_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), H (τ, c τ) = Φ_target τ) {M : ℕ}
    (hmatch : ∀ j ≤ M, iteratedDeriv j (fun τ ↦ H (τ, 0) - Φ_target τ) 0 = 0) :
    ∀ j ≤ M, iteratedDeriv j c 0 = 0 := by
  let partDiff : ℝ × E → E →L[ℝ] E :=
    fun p ↦ (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E) - ContinuousLinearMap.id ℝ E
  have hH_part_0 : partDiff (0, 0) = 0 := by
    have heq := (hH_an.differentiableAt.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : E))).fderiv
    change fderiv ℝ (fun u : E ↦ H (0, u)) 0 = (fderiv ℝ H (0, 0)).comp _ at heq
    dsimp only [partDiff]; rw [← heq, hH_fderiv, sub_self]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hH_an.eventually_analyticAt.mono fun _ hp ↦ hp.differentiableAt).and
      (((continuous_norm.continuousAt.comp ((((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp
          hH_an.fderiv.continuousAt).sub continuousAt_const)).tendsto.eventually
        (Iio_mem_nhds (by rw [hH_part_0, norm_zero]; norm_num :
          ‖partDiff (0, 0)‖ < (1 / 2 : ℝ)))).mono fun p (h : ‖partDiff p‖ < 1 / 2) ↦ h.le))
  by_contra hc_bad
  have hord_c_lt : analyticOrderAt c 0 < ((M + 1 : ℕ) : ℕ∞) := lt_of_not_ge fun h ↦
    hc_bad fun j hj ↦ (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc_an).mp h j
      (Nat.lt_succ_of_le hj)
  obtain ⟨g, hg_an, hg₀, hcg⟩ := hc_an.analyticOrderAt_ne_top.mp (ne_top_of_lt hord_c_lt)
  set k : ℕ := analyticOrderNatAt c 0
  have hk_le : k ≤ M := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp (by
    simpa only [k, Nat.cast_analyticOrderNatAt (ne_top_of_lt hord_c_lt)] using hord_c_lt))
  have hdiff_an := (hH_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).sub hΦ
  obtain ⟨r, hr_an, hdr⟩ := (natCast_le_analyticOrderAt hdiff_an).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdiff_an).mpr
      fun j hj ↦ hmatch j (Nat.lt_succ_iff.mp hj))
  have hc_small : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖c τ‖ < δ :=
    (continuous_norm.continuousAt.comp hc_an.continuousAt).eventually
      (Iio_mem_nhds (by simpa [hc₀] using hδ))
  have hg_bound : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ‖g τ‖ ≤ 2 * |τ| ^ (M + 1 - k) * ‖r τ‖ := by
    filter_upwards [self_mem_nhdsWithin, hmatch_ev.filter_mono nhdsWithin_le_nhds,
      hdr.filter_mono nhdsWithin_le_nhds, hcg.filter_mono nhdsWithin_le_nhds,
      hc_small.filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with
      τ hτne hmat hrτ hcgτ hcδ hτδ
    have hmem : ∀ u ∈ Metric.ball (0 : E) δ, (τ, u) ∈ Metric.ball ((0 : ℝ), (0 : E)) δ :=
      fun u hu ↦ Metric.mem_ball.mpr
        (max_lt (by simpa [Real.dist_eq] using Metric.mem_ball.mp hτδ) (by simpa using hu))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := ContinuousLinearMap.id ℝ E)
      (fun u hu ↦ ((hball (τ, u) (hmem u hu)).1.hasFDerivAt.comp u
        (hasFDerivAt_prodMk_right τ u)).hasFDerivWithinAt)
      (fun u hu ↦ (hball (τ, u) (hmem u hu)).2)
      (convex_ball (0 : E) δ) (Metric.mem_ball_self hδ) (by simpa using hcδ)
    have hdiff_id : H (τ, c τ) - H (τ, 0) = -(τ ^ (M + 1) • r τ) := by
      rw [hmat, ← neg_sub]; simpa using congrArg Neg.neg hrτ
    have htri := norm_sub_le (H (τ, c τ) - H (τ, 0)) (H (τ, c τ) - H (τ, 0) - c τ)
    have hsub : ‖H (τ, c τ) - H (τ, 0)‖ = |τ| ^ (M + 1) * ‖r τ‖ := by
      rw [hdiff_id, norm_neg, norm_smul, norm_pow, Real.norm_eq_abs]
    rw [sub_sub_cancel] at htri; rw [ContinuousLinearMap.id_apply, sub_zero] at hmvt
    dsimp only [Function.comp_def] at hmvt
    have hmul : 2 * (|τ| ^ k * |τ| ^ (M + 1 - k)) * ‖r τ‖ = 2 * |τ| ^ (M + 1) * ‖r τ‖ := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_succ_of_le hk_le)]
    have hcτ' : ‖c τ‖ = |τ| ^ k * ‖g τ‖ := by
      rw [hcgτ, sub_zero, norm_smul, norm_pow, Real.norm_eq_abs]
    exact le_of_mul_le_mul_left (by linarith : |τ| ^ k * ‖g τ‖ ≤ _) (pow_pos (abs_pos.mpr hτne) k)
  have htend_rhs : Tendsto (fun τ : ℝ ↦ 2 * |τ| ^ (M + 1 - k) * ‖r τ‖) (𝓝[≠] 0) (𝓝 0) := by
    have hpow0 : Tendsto (fun τ : ℝ ↦ |τ| ^ (M + 1 - k)) (𝓝 0) (𝓝 0) := by
      simpa [show M + 1 - k ≠ 0 by omega] using
        ((continuous_abs : Continuous (abs : ℝ → ℝ)).tendsto 0).pow (M + 1 - k)
    simpa using ((tendsto_const_nhds.mul hpow0).mul
      (continuous_norm.continuousAt.comp hr_an.continuousAt)).mono_left nhdsWithin_le_nhds
  exact hg₀ (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    ((continuous_norm.continuousAt.comp hg_an.continuousAt).mono_left nhdsWithin_le_nhds)
    htend_rhs hg_bound))

/-- Analytic implicit-function flow-matching engine (`\eqref{flows_Z}`) with `HasFlowValue`,
uniqueness, and order transfer `(∀ j ≤ M, D^j(Φ_pert(·,0)(x₀,1) - Φ_target)(0) = 0) →
∀ j ≤ M, c^(j)(0) = 0`. -/
theorem exists_analyticAt_correction_flow_match {n : ℕ}
    {G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hG : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G p.1 p.2) (0, x₀))
    (hG₀ : ∀ᶠ y in 𝓝 x₀, G 0 y = 0)
    {Φ_target : ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : AnalyticAt ℝ Φ_target 0) (hΦ₀ : Φ_target 0 = x₀) :
    ∃ (Φ_pert : (ℝ × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →
        ℝ → EuclideanSpace ℝ (Fin n))
      (c : ℝ → EuclideanSpace ℝ (Fin n)),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        AnalyticAt ℝ (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
          Φ_pert p.1 p.2 t) ((0, 0), x₀)) ∧
      (∀ᶠ p : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) in 𝓝 ((0, 0), x₀),
        ContinuousOn (Φ_pert p.1 p.2) (Icc 0 1) ∧ Φ_pert p.1 p.2 0 = p.2 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Φ_pert p.1 p.2 t = p.2 + ∫ r in (0 : ℝ)..t,
          G p.1.1 (Φ_pert p.1 p.2 r) + p.1.2) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Φ_pert p.1 p.2)
          (G p.1.1 (Φ_pert p.1 p.2 t) + p.1.2) (Icc 0 1) t) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), Φ_pert (τ, c τ) x₀ 1 = Φ_target τ ∧
        Φ_pert (τ, c τ) x₀ 0 = x₀ ∧ ContinuousOn (Φ_pert (τ, c τ) x₀) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Φ_pert (τ, c τ) x₀)
          (G τ (Φ_pert (τ, c τ) x₀ t) + c τ) (Icc 0 1) t) ∧
      (∀ D : Set (EuclideanSpace ℝ (Fin n)), IsOpen D → x₀ ∈ D →
        ∀ᶠ τ in 𝓝 (0 : ℝ), HasFlowValue D (fun y ↦ G τ y + c τ) 1 x₀ (Φ_target τ) ∧
          ∀ y, HasFlowValue D (fun y ↦ G τ y + c τ) 1 x₀ y → y = Φ_target τ) ∧
      ∀ M : ℕ,
        (∀ j ≤ M, iteratedDeriv j (fun τ ↦ Φ_pert (τ, 0) x₀ 1 - Φ_target τ) 0 = 0) →
        ∀ j ≤ M, iteratedDeriv j c 0 = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let G_pert : (ℝ × E) → E → E := fun p y ↦ G p.1 y + p.2
  have hG_pert : AnalyticAt ℝ (fun p : (ℝ × E) × E ↦ G_pert p.1 p.2) ((0, 0), x₀) :=
    (hG.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).add
      (analyticAt_snd.comp analyticAt_fst)
  obtain ⟨γ_pert, hγ_an, hγ_base, _, hev_pert⟩ :=
    exists_analyticAt_parametric_flow_of_finiteDimensional hG_pert
      (hG₀.mono fun _ hy ↦ by simp [G_pert, hy])
  let Φ_pert : (ℝ × E) → E → ℝ → E := fun p x t ↦ γ_pert (p, x) (projIcc 0 1 zero_le_one t)
  have hΦ_pert_an : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℝ (fun p : (ℝ × E) × E ↦ Φ_pert p.1 p.2 t) ((0, 0), x₀) := fun t _ ↦
    (ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one t) :
      C(Icc (0 : ℝ) 1, E) →L[ℝ] E).analyticAt _ |>.comp hγ_an
  have hslice_c : ∀ᶠ u in 𝓝 (0 : E), Φ_pert (0, u) x₀ 1 = x₀ + u := by
    obtain ⟨V, hVsub, hVo, hx₀V⟩ := mem_nhds_iff.mp hG₀
    have htend : Tendsto (fun u : E ↦ (((0 : ℝ), u), x₀)) (𝓝 0) (𝓝 ((0, 0), x₀)) :=
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const).tendsto
    filter_upwards [eventually_forall_mem_of_continuousMap (hγ_base ▸
        hγ_an.continuousAt.tendsto.comp htend) hVo fun _ ↦ hx₀V,
      htend.eventually (hev_pert.mono fun _ h ↦ h.2.1)] with u huV hupic
    have hint : (∫ r in (0 : ℝ)..(1 : ℝ),
        G_pert (0, u) (γ_pert ((0, u), x₀) (projIcc 0 1 zero_le_one r))) = u := by
      have hG0 : ∀ r, G_pert (0, u) (γ_pert ((0, u), x₀) (projIcc 0 1 zero_le_one r)) = u :=
        fun r ↦ by
          have h0 : G 0 (γ_pert ((0, u), x₀) (projIcc 0 1 zero_le_one r)) = 0 := hVsub (huV _)
          dsimp only [G_pert]; rw [h0, zero_add]
      simp_rw [hG0]; simp
    simpa [Φ_pert, hint] using hupic 1
  let Ψ : ℝ × E → E := fun p ↦ Φ_pert p x₀ 1 - Φ_target p.1
  have hΨ_an : AnalyticAt ℝ Ψ (0, 0) :=
    ((hΦ_pert_an 1 (right_mem_Icc.mpr zero_le_one)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).sub (hΦ.comp_of_eq analyticAt_fst rfl)
  have hΨ₀ : Ψ (0, 0) = 0 := by simp [Ψ, Φ_pert, hγ_base, hΦ₀]
  have hΨ_deriv : (fderiv ℝ Ψ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    have heq := (hΨ_an.differentiableAt.hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : E))).unique
        ((hasFDerivAt_id 0).congr_of_eventuallyEq (hslice_c.mono fun u hu ↦ by simp [Ψ, hu, hΦ₀]))
    rw [heq]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  let dΨ := hΨ_an.hasStrictFDerivAt
  let c : ℝ → E := dΨ.implicitFunctionOfProdDomain hΨ_deriv
  have hc_an : AnalyticAt ℝ c 0 := dΨ.analyticAt_implicitFunctionOfProdDomain hΨ_deriv hΨ_an
  have hc₀ : c 0 = 0 := eq_of_tendsto_nhds (dΨ.tendsto_implicitFunctionOfProdDomain hΨ_deriv)
  have hmatch_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Φ_pert (τ, c τ) x₀ 1 = Φ_target τ :=
    (dΨ.eventually_apply_implicitFunctionOfProdDomain hΨ_deriv).mono
      fun τ hτ ↦ sub_eq_zero.mp (hΨ₀ ▸ hτ)
  have hev_general := hev_pert.mono fun _ ⟨h0, hpic, hderiv⟩ ↦
    picard_Icc_of_continuousMap h0 hpic hderiv
  have hcont_c_path : Tendsto (fun τ : ℝ ↦ ((τ, c τ), x₀)) (𝓝 0) (𝓝 ((0, 0), x₀)) :=
    hc₀ ▸ ((continuousAt_id.prodMk hc_an.continuousAt).prodMk continuousAt_const).tendsto
  have hev_c_ode := (hmatch_ev.and (hcont_c_path.eventually hev_general)).mono
    fun _ ⟨hmatch, hcont, h0, _, hderiv⟩ ↦ And.intro hmatch (And.intro h0 (And.intro hcont hderiv))
  refine ⟨Φ_pert, c, hc_an, hc₀, hΦ_pert_an, hev_general, hev_c_ode, ?_, ?_⟩
  · intro D hD hx₀D
    obtain ⟨W₁, hW₁, W₂, hW₂o, hx₀W₂, hWan⟩ := eventually_analyticAt_prod_rect hG
    have hγ_c_tend := hγ_base ▸ hγ_an.continuousAt.tendsto.comp hcont_c_path
    filter_upwards [hev_c_ode, hW₁,
      eventually_forall_mem_of_continuousMap hγ_c_tend hD fun _ ↦ hx₀D,
      eventually_forall_mem_of_continuousMap hγ_c_tend hW₂o fun _ ↦ hx₀W₂] with
      τ ⟨h1, h0, hcont, hderiv⟩ hτW₁ hτD hτW₂
    have han_along : ∀ t ∈ Icc (0 : ℝ) 1,
        AnalyticAt ℝ (fun y ↦ G τ y + c τ) (Φ_pert (τ, c τ) x₀ t) := fun t ht ↦
      ((hWan τ hτW₁ _ (by simpa [Φ_pert, projIcc_of_mem zero_le_one ht] using hτW₂ ⟨t, ht⟩))
        |>.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).add analyticAt_const
    refine ⟨(hasFlowValue_def ..).mpr ⟨zero_le_one, Φ_pert (τ, c τ) x₀, h0, h1, hcont,
      fun t ht ↦ by simpa [Φ_pert, projIcc_of_mem zero_le_one ht] using hτD ⟨t, ht⟩, hderiv⟩,
      fun y hy ↦ ?_⟩
    rw [hasFlowValue_def] at hy; obtain ⟨_, η, hη0, hη1, hηcont, _, hηderiv⟩ := hy
    have heq := ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
      (left_mem_Icc.mpr zero_le_one) (h0.trans hη0.symm) hcont hηcont hderiv hηderiv han_along
    rw [← hη1, ← heq (right_mem_Icc.mpr zero_le_one)]
    exact h1
  · intro M hmatch
    exact order_transfer_of_analytic_ift
      ((hΦ_pert_an 1 (right_mem_Icc.mpr zero_le_one)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl)
      (((hasFDerivAt_id (0 : E)).const_add x₀).congr_of_eventuallyEq hslice_c |>.fderiv)
      hc_an hc₀ hΦ hmatch_ev hmatch

end FlowMatching

end
end Papers.arxiv_2603_20935

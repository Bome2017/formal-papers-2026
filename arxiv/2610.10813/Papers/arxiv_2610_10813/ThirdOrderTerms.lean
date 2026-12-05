module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.ReducedHessian
public import Papers.arxiv_2610_10813.LocalizationDefect
public import Papers.arxiv_2610_10813.Simplices

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Third-Order Expansion Terms and Exact Expansion (`arXiv:2610.10813`)

Definitions of `perturbationVectorField`, `secondOrderChartTerm`, and `cubicRemainderTerm`,
together with the exact third-order expansion identity and second-order term bound from
Section 5.1 of Boarotto (*Strong Legendre regularity and short-time analysis of abnormal curves*,
`arXiv:2610.10813`), using standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open AdaptedNormalization Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- Integrated first-order perturbation vector field `W_v(z) = ∫₀ᵗ ∑ i, v_i(τ) H_i(τ - t, z) dτ`
in base-chart coordinates. -/
def perturbationVectorField (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ∫ τ in (0 : ℝ)..t, ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)

lemma perturbationVectorField_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    perturbationVectorField A t v =
      fun z ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin d, v τ i • H_joint A i (τ - t, z) := by
  rfl

@[grind =]
lemma perturbationVectorField_apply (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    perturbationVectorField A t v z =
      ∫ τ in (0 : ℝ)..t, ∑ i : Fin d, v τ i • H_joint A i (τ - t, z) := by
  rfl

/-- Second-order chart operator term `S^t(v) = (1/2) (q(t) ∘ W_v ∘ W_v) a_t`. -/
def secondOrderChartTerm (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * A.chartCovector t
    (fderiv ℝ (perturbationVectorField A t v) (adaptedBaseChart I q₀ (q t))
      (perturbationVectorField A t v (adaptedBaseChart I q₀ (q t))))

lemma secondOrderChartTerm_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    secondOrderChartTerm A t v =
      (1 / 2 : ℝ) * A.chartCovector t
        (fderiv ℝ (perturbationVectorField A t v) (adaptedBaseChart I q₀ (q t))
          (perturbationVectorField A t v (adaptedBaseChart I q₀ (q t)))) := by
  rfl

/-- Third-order Volterra remainder `R^t(v)` along the abnormal direction. -/
def cubicRemainderTerm (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let Z : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
  let y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun τ ↦
    adaptedBaseChart I q₀ (TauCeti.flowOf A.Y₀ (t - τ)
      (controlledTrajectory A.Y q₀ (fun s ↦ e1Vec d + v s) 0 t τ))
  simplex3Integral t (fun τ₃ τ₂ τ₁ ↦
    A.chartCovector t (vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃)))

lemma cubicRemainderTerm_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    cubicRemainderTerm A t v =
      let Z : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
        fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
      let y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun τ ↦
        adaptedBaseChart I q₀ (TauCeti.flowOf A.Y₀ (t - τ)
          (controlledTrajectory A.Y q₀ (fun s ↦ e1Vec d + v s) 0 t τ))
      simplex3Integral t (fun τ₃ τ₂ τ₁ ↦
        A.chartCovector t (vfApply (Z τ₃) (vfApply (Z τ₂) (Z τ₁)) (y τ₃))) := by
  rfl

lemma integrableOn_coord {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hv : IntegrableOn v s) (i : Fin d) : IntegrableOn (fun τ ↦ v τ i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hv

lemma l2_inner_norm_le {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedAddCommGroup G₂]
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → G₁} {g : ℝ → G₂}
    (hf : MemLp f 2 (volume.restrict (Icc 0 t))) (hg : MemLp g 2 (volume.restrict (Icc 0 t))) :
    (∫ τ in (0 : ℝ)..t, ‖f τ‖ * ‖g τ‖) ≤
      √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) * √(∫ τ in (0 : ℝ)..t, ‖g τ‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hf_ioc : MemLp (fun τ ↦ ‖f τ‖) 2 μ :=
    hf.norm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hg_ioc : MemLp (fun τ ↦ ‖g τ‖) 2 μ :=
    hg.norm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  let F₁ : Lp ℝ 2 μ := hf_ioc.toLp (fun τ ↦ ‖f τ‖)
  let F₂ : Lp ℝ 2 μ := hg_ioc.toLp (fun τ ↦ ‖g τ‖)
  have hinn : (∫ τ in (0 : ℝ)..t, ‖f τ‖ * ‖g τ‖) = ⟪F₁, F₂⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf_ioc.coeFn_toLp, hg_ioc.coeFn_toLp] with τ h1 h2
    simp only [F₁, F₂, h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hF₁ : ‖F₁‖ = √(∫ τ in (0 : ℝ)..t, ‖f τ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg F₁), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq F₁,
      intervalIntegral.integral_of_le ht]
    refine congrArg Real.sqrt (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [hf_ioc.coeFn_toLp] with τ h1
    rw [h1, Real.norm_of_nonneg (norm_nonneg _)]
  have hF₂ : ‖F₂‖ = √(∫ τ in (0 : ℝ)..t, ‖g τ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg F₂), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq F₂,
      intervalIntegral.integral_of_le ht]
    refine congrArg Real.sqrt (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [hg_ioc.coeFn_toLp] with τ h2
    rw [h2, Real.norm_of_nonneg (norm_nonneg _)]
  rw [hinn, ← hF₁, ← hF₂]
  exact real_inner_le_norm F₁ F₂

lemma l1_norm_le_sqrt_mul_l2 {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    (∫ τ in (0 : ℝ)..t, ‖v τ‖) ≤ √t * √(∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2) := by
  have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖v τ‖ :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
  rw [← Real.sqrt_sq hnn]
  calc √((∫ τ in (0 : ℝ)..t, ‖v τ‖) ^ 2)
    _ ≤ √(t * ∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2) :=
        Real.sqrt_le_sqrt (sq_intervalIntegral_norm_le ht hv)
    _ = √t * √(∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2) := Real.sqrt_mul ht _

lemma memLp_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    {t : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc 0 t)) :
    MemLp f 2 (volume.restrict (Icc 0 t)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) B
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hB τ hτ)

lemma integrableOn_smul_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → ℝ} {V : ℝ → F} {α β : ℝ} (ha : IntegrableOn a (Icc α β))
    (hV : ContinuousOn V (Icc α β)) : IntegrableOn (fun τ ↦ a τ • V τ) (Icc α β) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  refine (ha.norm.mul_const (max B 0)).mono'
    (ha.aestronglyMeasurable.smul (hV.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (norm_smul (a τ) (V τ)).le.trans
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

lemma integrableOn_sum_u_smul_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)} {V : Fin d → ℝ → F}
    {a b : ℝ} (hv : IntegrableOn v (Icc a b)) (hV : ∀ i, ContinuousOn (V i) (Icc a b)) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, v τ i • V i τ) (Icc a b) :=
  integrable_finsetSum Finset.univ fun i _ ↦
    integrableOn_smul_continuousOn (integrableOn_coord hv i) (hV i)

lemma sum_abs_le_sqrt_mul_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |w i| ≤ √(d : ℝ) * ‖w‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) (fun i ↦ |w i|)
  have h1 : √(∑ _ : Fin d, (1 : ℝ) ^ 2) = √(d : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : √(∑ i : Fin d, |w i| ^ 2) = ‖w‖ := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm ▸ rfl)
  rw [h1, h2] at hcs; simp only [one_mul] at hcs; exact hcs

lemma ae_hasDerivAt_intervalIntegral_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {t : ℝ} (ht : 0 ≤ t) {f y : ℝ → F} {y₀ : F}
    (hf : IntervalIntegrable f volume 0 t) (hy : ∀ s ∈ Icc 0 t, y s = y₀ + ∫ τ in (0 : ℝ)..s, f τ) :
    ∀ᵐ τ, τ ∈ uIoc 0 t → HasDerivAt y (f τ) τ := by
  have h_ae := hf.ae_hasDerivAt_integral
  have hne : ∀ᵐ τ ∂volume, τ ≠ t := ae_iff.mpr (by simp)
  filter_upwards [h_ae, hne] with τ hτ hτt hτ_uioc
  have hτ_ioc : τ ∈ Ioc 0 t := uIoc_of_le ht ▸ hτ_uioc
  have hτ_ioo : τ ∈ Ioo 0 t := ⟨hτ_ioc.1, lt_of_le_of_ne hτ_ioc.2 hτt⟩
  have hd := (hτ (uIoc_subset_uIcc hτ_uioc) 0 (left_mem_uIcc)).const_add y₀
  refine hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hτ_ioo.1 hτ_ioo.2) fun s hs ↦ ?_)
  exact hy s (Ioo_subset_Icc_self hs)

lemma Iic_inter_Ioc_eq {τ t : ℝ} (hτ : τ ≤ t) : Iic τ ∩ Ioc 0 t = Ioc 0 τ :=
  Set.ext fun x ↦ by
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ⟩⟩

lemma ball_delta_subset_UB (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) :
    Metric.ball (adaptedBaseChart I q₀ (q t)) A.δ ⊆ A.U_B :=
  ball_subset_closedBall.trans <|
    (by rw [← closure_ball (adaptedBaseChart I q₀ (q t)) A.hδ_pos.ne']
        exact (closure_mono (A.hδ_ball t ht)).trans A.hUB_sub)

lemma shifted_time_mem_Icc' (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ}
    (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 t) :
    τ - t ∈ Icc (-2 * A.t₀) (2 * A.t₀) :=
  ⟨by linarith [hτ.1, ht.2, A.ht₀_pos], by linarith [hτ.2, ht.1, A.ht₀_pos]⟩

lemma contDiffOn_H_joint' (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) :
    ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
  rw [H_joint_def]
  exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [AdaptedNormalization.Y₀_def]

lemma continuousOn_transportedCoord_time (A : AdaptedNormalization X q₀ u q lam c)
    (i : Fin d) {t : ℝ} (ht : t ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    ContinuousOn (fun τ ↦ H_joint A i (τ - t, z)) (Icc 0 t) :=
  (contDiffOn_H_joint' A i).continuousOn.comp
    ((continuousOn_id.sub continuousOn_const).prodMk continuousOn_const)
    fun _ hτ ↦ ⟨A.hUt_sub (shifted_time_mem_Icc' A ht hτ), hz⟩

lemma continuousOn_fderiv_transportedCoord_prod
    (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) {t : ℝ} (ht : t ∈ Icc 0 A.t₀) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      fderiv ℝ (fun z ↦ H_joint A i (p.1 - t, z)) p.2) (Icc 0 t ×ˢ A.U_B) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  have hfd_cd : ContinuousOn (fderiv ℝ (H_joint A i)) (A.U_t ×ˢ A.U_B) :=
    ((contDiffOn_H_joint' A i).continuousOn_fderiv_of_isOpen hU_open (by simp))
  have hm : ContinuousOn (fun p : ℝ × F_κ ↦ (p.1 - t, p.2)) (Icc 0 t ×ˢ A.U_B) :=
    (continuousOn_fst.sub continuousOn_const).prodMk continuousOn_snd
  have hm_sub : MapsTo (fun p : ℝ × F_κ ↦ (p.1 - t, p.2)) (Icc 0 t ×ˢ A.U_B) (A.U_t ×ˢ A.U_B) :=
    fun p hp ↦ ⟨A.hUt_sub (shifted_time_mem_Icc' A ht hp.1), hp.2⟩
  have hcomp := (((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
    (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp hfd_cd
    (mapsTo_univ _ _)).comp hm hm_sub
  refine hcomp.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (H_joint A i) (p.1 - t, p.2) :=
    ((contDiffOn_H_joint' A i).contDiffAt (hU_open.mem_nhds (hm_sub hp))).differentiableAt (by simp)
  exact (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (p.1 - t) p.2)).fderiv

lemma continuousOn_fderiv_transportedCoord_at
    (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) {t : ℝ} (ht : t ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    ContinuousOn (fun τ ↦ fderiv ℝ (transportedCoord A i t τ) z) (Icc 0 t) :=
  ((continuousOn_fderiv_transportedCoord_prod A i ht).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hz⟩).congr
    fun τ _ ↦ by dsimp only [Function.comp_apply, id_eq]; rw [transportedCoord_def]

lemma integrableOn_Z_at (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ}
    (ht : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Icc 0 t))
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)) (Icc 0 t) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hvi := integrableOn_coord hv i
  have hci := continuousOn_transportedCoord_time A i ht hz
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hci
  refine (hvi.norm.mul_const (max B 0)).mono'
    (hvi.aestronglyMeasurable.smul (hci.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

lemma hasFDerivAt_perturbationVectorField (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IntegrableOn v (Icc 0 t)) {z₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz₀ : z₀ ∈ A.U_B) :
    HasFDerivAt (perturbationVectorField A t v)
      (∫ τ in (0 : ℝ)..t, ∑ i : Fin d,
        v τ i • fderiv ℝ (transportedCoord A i t τ) z₀) z₀ := by
  have hcp := fun i : Fin d ↦ continuousOn_fderiv_transportedCoord_prod A i ht
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp A.hUB_open z₀ hz₀
  let r := r₀ / 2
  have hcb_sub : closedBall z₀ r ⊆ A.U_B :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
  choose B hB using fun i : Fin d ↦
    (isCompact_Icc.prod (isCompact_closedBall z₀ r)).exists_bound_of_continuousOn
      ((hcp i).mono (prod_mono Subset.rfl hcb_sub))
  have hsub_uIoc : uIoc 0 t ⊆ Icc 0 t := uIoc_of_le ht.1 ▸ Ioc_subset_Icc_self
  have hfd_cont : ∀ i : Fin d,
      ContinuousOn (fun τ ↦ fderiv ℝ (transportedCoord A i t τ) z₀) (Icc 0 t) :=
    fun i ↦ continuousOn_fderiv_transportedCoord_at A i ht hz₀
  have hfd_int : IntegrableOn
      (fun τ ↦ ∑ i : Fin d, v τ i • fderiv ℝ (transportedCoord A i t τ) z₀) (Icc 0 t) :=
    integrableOn_sum_u_smul_continuousOn hv hfd_cont
  rw [perturbationVectorField_def]
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z))
    (F' := fun z τ ↦ ∑ i : Fin d, v τ i • fderiv ℝ (transportedCoord A i t τ) z)
    (bound := fun τ ↦ ∑ i : Fin d, |v τ i| * max (B i) 0)
    (ball_mem_nhds z₀ (half_pos hr₀))
    (by filter_upwards [A.hUB_open.mem_nhds hz₀] with z hz
        exact (integrableOn_Z_at A ht hv hz).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub_uIoc le_rfl))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (integrableOn_Z_at A ht hv hz₀))
    (hfd_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_uIoc le_rfl))
    (Eventually.of_forall fun τ hτ z hz ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, transportedCoord_def]
      exact mul_le_mul_of_nonneg_left
        ((hB i (τ, z) ⟨hsub_uIoc hτ, ball_subset_closedBall hz⟩).trans (le_max_left _ _))
        (abs_nonneg _)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrableOn_coord hv i).norm.mul_const (max (B i) 0)))
    (Eventually.of_forall fun τ hτ z hz ↦ HasFDerivAt.fun_sum fun i _ ↦ by
      have hτ' : τ ∈ Icc 0 A.t₀ := ⟨(hsub_uIoc hτ).1, (hsub_uIoc hτ).2.trans ht.2⟩
      have hd := (differentiableAt_transportedCoord A i ht hτ'
        (hcb_sub (ball_subset_closedBall hz))).hasFDerivAt.fun_const_smul (v τ i)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      simp only [transportedCoord_apply])

lemma chartCovector_first_term_eq_zero (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IntegrableOn v (Icc 0 t)) :
    A.chartCovector t (perturbationVectorField A t v (adaptedBaseChart I q₀ (q t))) = 0 := by
  let z_t := adaptedBaseChart I q₀ (q t)
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  have hint : IntervalIntegrable
      (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z_t)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (integrableOn_Z_at A ht hv hz_t)
  rw [perturbationVectorField_apply, ← (A.chartCovector t).intervalIntegral_comp_comm hint]
  calc ∫ τ in (0 : ℝ)..t, A.chartCovector t (∑ i : Fin d, v τ i • H_joint A i (τ - t, z_t))
    _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_congr fun τ hτ ↦ by
        have hτ' : τ ∈ Icc 0 A.t₀ :=
          ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans ht.2⟩
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← transportedCoord_apply,
          transportedCoord_eq_chartFieldCoord A i ht hτ' hz_t,
          A.hchartCovector_apply t ht, A.lam_transportedField_eq_zero ht hτ' i, mul_zero]
    _ = 0 := intervalIntegral.integral_zero

lemma chartCovector_second_term_eq (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IntegrableOn v (Icc 0 t)) :
    let Z : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
    let z_t := adaptedBaseChart I q₀ (q t)
    A.chartCovector t (simplex2Integral t (fun τ₂ τ₁ ↦ vfApply (Z τ₂) (Z τ₁) z_t)) =
      (1 / 2 : ℝ) * reducedHessian A t v + secondOrderChartTerm A t v := by
  intro Z z_t
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  have hY_cont : ∀ i : Fin d, ContinuousOn (fun p : ℝ × F_κ ↦ H_joint A i (p.1 - t, p.2))
      (Icc 0 t ×ˢ A.U_B) := fun i ↦
    (contDiffOn_H_joint' A i).continuousOn.comp
      ((continuousOn_fst.sub continuousOn_const).prodMk continuousOn_snd)
      fun p hp ↦ ⟨A.hUt_sub (shifted_time_mem_Icc' A ht hp.1), hp.2⟩
  have hY_diff : ∀ i : Fin d, ∀ τ ∈ Icc 0 t,
      DifferentiableOn ℝ (fun z ↦ H_joint A i (τ - t, z)) A.U_B := fun i τ hτ z hz ↦ by
    rw [← transportedCoord_def]
    exact (differentiableAt_transportedCoord A i ht ⟨hτ.1, hτ.2.trans ht.2⟩
      hz).differentiableWithinAt
  have hY_fd : ∀ i : Fin d, ContinuousOn (fun p : ℝ × F_κ ↦
      fderiv ℝ (fun z ↦ H_joint A i (p.1 - t, z)) p.2) (Icc 0 t ×ˢ A.U_B) := fun i ↦
    continuousOn_fderiv_transportedCoord_prod A i ht
  have hsplit := simplex2_vfApply_eq ht.1 A.hUB_open hz_t hY_cont hY_diff hY_fd hv
    (contDiff_id.contDiffOn (s := A.U_B))
  have hid : ∀ g : F_κ → F_κ, vfApply g id = g := fun g ↦ funext fun x ↦ vfApply_id g x
  dsimp only at hsplit
  simp_rw [hid, fderiv_id, ContinuousLinearMap.coe_id', id_eq] at hsplit
  have h_lam := congrArg (fun x ↦ (1 / 2 : ℝ) * A.chartCovector t x) hsplit
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, one_div_mul_cancel two_ne_zero,
    one_mul, map_add, mul_add] at h_lam
  have h_w_eq : vfApply (fun x ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin d, v τ i • H_joint A i (τ - t, x))
      (fun x ↦ ∫ τ in (0 : ℝ)..t, ∑ i : Fin d, v τ i • H_joint A i (τ - t, x)) z_t =
      fderiv ℝ (perturbationVectorField A t v) z_t (perturbationVectorField A t v z_t) := by
    rw [vfApply_apply]; rfl
  rw [h_lam, h_w_eq, ← secondOrderChartTerm_def]; congr 1; congr 1
  have h_lie_prod : IntegrableOn (Function.uncurry fun τ₂ τ₁ ↦
      VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t) (Icc 0 t ×ˢ Icc 0 t) := by
    let B_ij : Fin d → Fin d → ℝ × ℝ → F_κ := fun i j p ↦
      VectorField.lieBracket ℝ (transportedCoord A i t p.1) (transportedCoord A j t p.2) z_t
    have hB_cont : ∀ i j : Fin d, ContinuousOn (B_ij i j) (Icc 0 t ×ˢ Icc 0 t) := fun i j ↦ by
      have hi1 : ContinuousOn (fun p : ℝ × ℝ ↦ transportedCoord A i t p.1 z_t)
          (Icc 0 t ×ˢ Icc 0 t) :=
        ((hY_cont i).comp (continuousOn_fst.prodMk continuousOn_const)
          fun p (hp : p ∈ Icc 0 t ×ˢ Icc 0 t) ↦ mk_mem_prod hp.1 hz_t).congr fun p _ ↦ by
            dsimp only [Function.comp_apply]; rw [← transportedCoord_apply]
      have hj1 : ContinuousOn (fun p : ℝ × ℝ ↦ transportedCoord A j t p.2 z_t)
          (Icc 0 t ×ˢ Icc 0 t) :=
        ((hY_cont j).comp (continuousOn_snd.prodMk continuousOn_const)
          fun p (hp : p ∈ Icc 0 t ×ˢ Icc 0 t) ↦ mk_mem_prod hp.2 hz_t).congr fun p _ ↦ by
            dsimp only [Function.comp_apply]; rw [← transportedCoord_apply]
      have hi2 := (continuousOn_fderiv_transportedCoord_at A i ht hz_t).comp
        continuousOn_fst fun p (hp : p ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.1
      have hj2 := (continuousOn_fderiv_transportedCoord_at A j ht hz_t).comp
        continuousOn_snd fun p (hp : p ∈ Icc 0 t ×ˢ Icc 0 t) ↦ hp.2
      exact (hj2.clm_apply hi1).sub (hi2.clm_apply hj1)
    have hsum : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
        (v p.1 i * v p.2 j) • B_ij i j p) (Icc 0 t ×ˢ Icc 0 t) := by
      refine integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_
      have hi := integrableOn_coord hv i
      have hj := integrableOn_coord hv j
      obtain ⟨M, hM⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hB_cont i j)
      have hpr : (volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)) =
          volume.restrict (Icc 0 t ×ˢ Icc 0 t) := Measure.prod_restrict _ _
      change Integrable (fun p : ℝ × ℝ ↦ (v p.1 i * v p.2 j) • B_ij i j p)
        (volume.restrict (Icc 0 t ×ˢ Icc 0 t))
      rw [← hpr]
      refine ((hi.norm.mul_prod hj.norm).mul_const (max M 0)).mono'
        (((hi.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (hj.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).smul
          (hpr ▸ (hB_cont i j).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))) ?_
      rw [hpr]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM p hp).trans (le_max_left M 0)) (by positivity)
    refine hsum.congr_fun (fun p hp ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
    dsimp only [Function.uncurry, Z, B_ij]
    simp_rw [← transportedCoord_apply]
    exact (lieBracket_sum_sum' Finset.univ Finset.univ (v p.1) (v p.2)
      (fun i ↦ transportedCoord A i t p.1) (fun j ↦ transportedCoord A j t p.2)
      (fun i _ ↦ differentiableAt_transportedCoord A i ht ⟨hp.1.1, hp.1.2.trans ht.2⟩ hz_t)
      (fun j _ ↦ differentiableAt_transportedCoord A j ht ⟨hp.2.1, hp.2.2.trans ht.2⟩ hz_t)).symm
  have h_in : ∀ τ₁ ∈ Icc 0 t, IntervalIntegrable
      (fun τ₂ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t) volume 0 τ₁ := fun τ₁ hτ₁ ↦ by
    have hsub : Icc 0 τ₁ ⊆ Icc 0 t := Icc_subset_Icc_right hτ₁.2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1]
    have hsum : IntegrableOn (fun τ₂ ↦ ∑ i : Fin d, v τ₂ i •
        VectorField.lieBracket ℝ (transportedCoord A i t τ₂) (Z τ₁) z_t) (Icc 0 τ₁) := by
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hvi := (integrableOn_coord hv i).mono_set hsub
      have hc : ContinuousOn
          (fun τ₂ ↦ VectorField.lieBracket ℝ (transportedCoord A i t τ₂) (Z τ₁) z_t) (Icc 0 τ₁) :=
        (((fderiv ℝ (Z τ₁) z_t).continuous.continuousOn.comp
          (((hY_cont i).comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hτ₂ ↦ mk_mem_prod (hsub hτ₂) hz_t).congr fun τ₂ _ ↦ by
              dsimp only [Function.comp_apply, id_eq]; rw [← transportedCoord_apply])
          (mapsTo_univ _ _)).sub
          (((continuousOn_fderiv_transportedCoord_at A i ht hz_t).mono hsub).clm_apply
            continuousOn_const))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine (hvi.norm.mul_const (max M 0)).mono'
        (hvi.aestronglyMeasurable.smul (hc.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ₂ hτ₂
      exact (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_left ((hM τ₂ hτ₂).trans (le_max_left M 0)) (norm_nonneg _))
    refine hsum.congr_fun (fun τ₂ hτ₂ ↦ ?_) measurableSet_Icc
    dsimp only [Z]
    have hfd1 : fderiv ℝ (fun x ↦ ∑ i : Fin d, v τ₁ i • transportedCoord A i t τ₁ x) z_t =
        ∑ i : Fin d, v τ₁ i • fderiv ℝ (transportedCoord A i t τ₁) z_t :=
      (HasFDerivAt.fun_sum fun i _ ↦ (differentiableAt_transportedCoord A i ht
        ⟨hτ₁.1, hτ₁.2.trans ht.2⟩ hz_t).hasFDerivAt.fun_const_smul _).fderiv
    have hfd2 : fderiv ℝ (fun x ↦ ∑ i : Fin d, v τ₂ i • transportedCoord A i t τ₂ x) z_t =
        ∑ i : Fin d, v τ₂ i • fderiv ℝ (transportedCoord A i t τ₂) z_t :=
      (HasFDerivAt.fun_sum fun i _ ↦ (differentiableAt_transportedCoord A i ht
        ⟨(hsub hτ₂).1, (hsub hτ₂).2.trans ht.2⟩ hz_t).hasFDerivAt.fun_const_smul _).fderiv
    simp_rw [← transportedCoord_apply]
    simp only [VectorField.lieBracket_eq, hfd1, hfd2, sum_apply, smul_apply, map_sum, map_smul,
      Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_smul, smul_smul, mul_comm]
  have h_out : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁,
      VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t) volume 0 t := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
    have h_ioc : Integrable (Function.uncurry fun τ₂ τ₁ ↦
        VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict]
      exact h_lie_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h_ind : Integrable (S.indicator (Function.uncurry fun τ₂ τ₁ ↦
        VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t))
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
      h_ioc.indicator (measurableSet_le measurable_fst measurable_snd)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine h_ind.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ₁ hτ₁ ↦ ?_))
    dsimp only
    rw [intervalIntegral.integral_of_le hτ₁.1.le,
      show (fun τ₂ ↦ S.indicator (Function.uncurry fun a b ↦
        VectorField.lieBracket ℝ (Z a) (Z b) z_t) (τ₂, τ₁)) =
        (Iic τ₁).indicator (fun τ₂ ↦ VectorField.lieBracket ℝ (Z τ₂) (Z τ₁) z_t) from
        funext fun τ₂ ↦ by simp [S, Set.indicator],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_eq hτ₁.2]
  rw [simplex2Integral_apply, ← (A.chartCovector t).intervalIntegral_comp_comm h_out,
    reducedHessian_def, simplex2Integral_apply]
  refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ ?_
  have hτ₁_t : τ₁ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ₁
  rw [← (A.chartCovector t).intervalIntegral_comp_comm (h_in τ₁ hτ₁_t)]
  refine intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ ?_
  have hτ₂_t : τ₂ ∈ Icc 0 t :=
    have h' : τ₂ ∈ Icc 0 τ₁ := uIcc_of_le hτ₁_t.1 ▸ hτ₂
    ⟨h'.1, h'.2.trans hτ₁_t.2⟩
  have hτ₁_t₀ : τ₁ ∈ Icc 0 A.t₀ := ⟨hτ₁_t.1, hτ₁_t.2.trans ht.2⟩
  have hτ₂_t₀ : τ₂ ∈ Icc 0 A.t₀ := ⟨hτ₂_t.1, hτ₂_t.2.trans ht.2⟩
  have h_cd2 : ContDiffAt ℝ 1 (Z τ₂) z_t := by
    have hsum_cd : ContDiffAt ℝ 1 (fun w ↦ ∑ i : Fin d, v τ₂ i • transportedCoord A i t τ₂ w) z_t :=
      ContDiffAt.sum fun i _ ↦ (contDiffAt_transportedCoord A i ht hτ₂_t₀ hz_t).const_smul (v τ₂ i)
    exact hsum_cd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Z, transportedCoord_apply])
  have h_cd1 : ContDiffAt ℝ 1 (Z τ₁) z_t := by
    have hsum_cd : ContDiffAt ℝ 1 (fun w ↦ ∑ i : Fin d, v τ₁ i • transportedCoord A i t τ₁ w) z_t :=
      ContDiffAt.sum fun i _ ↦ (contDiffAt_transportedCoord A i ht hτ₁_t₀ hz_t).const_smul (v τ₁ i)
    exact hsum_cd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Z, transportedCoord_apply])
  exact chartCovector_lieBracket_eq_of_eventuallyEq A ht
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun w hw ↦ by
      have h := (chartFieldCoord_controlField_transported_eq A ht hτ₂_t₀ (v τ₂) hw).symm
      simpa only [Z, transportedCoord_apply] using h)
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun w hw ↦ by
      have h := (chartFieldCoord_controlField_transported_eq A ht hτ₁_t₀ (v τ₁) hw).symm
      simpa only [Z, transportedCoord_apply] using h)
    h_cd2 h_cd1

private lemma integral_smul_hasDerivAt_eq_sub_integral' {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf_ac : AbsolutelyContinuousOnInterval f a b)
    (hf_deriv : ∀ᵐ τ ∂volume.restrict (Icc a b), HasDerivAt f (f' τ) τ)
    (hf'_int : IntegrableOn f' (Icc a b)) {g g' : ℝ → F} (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ τ ∈ Icc a b, HasDerivAt g (g' τ) τ) (hg'_cont : ContinuousOn g' (Icc a b)) :
    ∫ τ in a..b, f' τ • g τ = f b • g b - f a • g a - ∫ τ in a..b, f τ • g' τ := by
  have hg_ac := ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (by rwa [uIcc_of_le hab]) countable_empty (fun τ hτ ↦ hg_deriv τ
      ⟨min_eq_left hab ▸ hτ.1.1.le, max_eq_right hab ▸ hτ.1.2.le⟩)
    (hg'_cont.intervalIntegrable_of_Icc hab)
  have hprod_ac := (hf_ac.prodMk hg_ac).comp_of_contDiffAt (φ := fun p : ℝ × F ↦ p.1 • p.2)
    fun _ _ ↦ contDiff_smul.contDiffAt
  have hprod_deriv : ∀ᵐ τ ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ f r • g r) (f' τ • g τ + f τ • g' τ) τ := by
    filter_upwards [hf_deriv, ae_restrict_mem measurableSet_Icc] with τ hfd hτ
    exact (hfd.smul (hg_deriv τ hτ)).congr_deriv (add_comm _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have h1_int : IntegrableOn (fun τ ↦ f' τ • g τ) (Icc a b) := by
    refine (hf'_int.norm.mul_const (max M 0)).mono'
      (hf'_int.aestronglyMeasurable.smul (hg_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))
  have h2_int : IntegrableOn (fun τ ↦ f τ • g' τ) (Icc a b) :=
    ((uIcc_of_le hab ▸ hf_ac.continuousOn : ContinuousOn f (Icc a b)).smul
      hg'_cont).integrableOn_Icc
  have hres := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab (h1_int.add h2_int)).mp ⟨hprod_ac, hprod_deriv⟩) b (right_mem_Icc.mpr hab)
  simp only [Pi.add_apply, Function.comp_def] at hres
  rw [intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h1_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h2_int)] at hres
  rw [sub_sub, eq_sub_iff_add_eq, hres]; abel

private lemma hasDerivAt_fderiv_transportedCoord (A : AdaptedNormalization X q₀ u q lam c)
    (i : Fin d) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 t)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    HasDerivAt (fun s ↦ fderiv ℝ (transportedCoord A i t s) z)
      (fderiv ℝ (dTransportedCoord A i t τ) z) τ := by
  have hIt_open : IsOpen {s : ℝ | s - t ∈ A.U_t} := shiftedUt_isOpen A t
  have hτ_It : τ ∈ {s : ℝ | s - t ∈ A.U_t} :=
    Icc_subset_shiftedUt' A ht ⟨hτ.1, hτ.2.trans ht.2⟩
  have hG_at : ContDiffAt ℝ (minSmoothness ℝ 2)
      (uncurry (transportedCoord A i t)) (τ, z) := by
    have h := ((contDiffOn_transportedCoord A i t).of_le
      (by simp : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞)).contDiffAt
      ((hIt_open.prod A.hUB_open).mem_nhds (mk_mem_prod hτ_It hz))
    simpa only [minSmoothness_of_isRCLikeNormedField] using h
  exact hG_at.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
    (Eventually.mono (A.hUB_open.mem_nhds hz) fun w hw ↦
      hasDerivAt_transportedCoord A i hτ_It hw)

lemma exists_bound_fderiv_transported_and_dTransported
    (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ Λ_D > 0, ∀ i : Fin d, ∀ t ∈ Icc 0 A.t₀, ∀ τ ∈ Icc 0 t,
      ∀ z ∈ adaptedBaseChart I q₀ '' closure A.O₁,
        ‖fderiv ℝ (transportedCoord A i t τ) z‖ ≤ Λ_D ∧
        ‖fderiv ℝ (dTransportedCoord A i t τ) z‖ ≤ Λ_D := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let K_img : Set F_κ := adaptedBaseChart I q₀ '' closure A.O₁
  have hκ_cont : ContinuousOn (adaptedBaseChart I q₀) (closure A.O₁) := by
    rw [adaptedBaseChart_def]
    exact (modelChartEquiv E).continuous.comp_continuousOn
      ((continuousOn_extChartAt q₀).mono (A.hO₁_sub.trans A.hO_src))
  have hK_compact : IsCompact (Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ K_img) :=
    isCompact_Icc.prod (A.hK₁_compact.image_of_continuousOn hκ_cont)
  have hK_sub : Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ K_img ⊆ A.U_t ×ˢ A.U_B :=
    prod_mono A.hUt_sub (hκ_cont.image_closure.trans A.hUB_sub)
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  let D₀ : Fin d → ℝ × F_κ → (F_κ →L[ℝ] F_κ) := fun i p ↦
    (fderiv ℝ (H_joint A i) p).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)
  let D₁ : Fin d → ℝ × F_κ → (F_κ →L[ℝ] F_κ) := fun i p ↦
    (fderiv ℝ (fun q : ℝ × F_κ ↦ fderiv ℝ (H_joint A i) q (1, 0)) p).comp
      (ContinuousLinearMap.inr ℝ ℝ F_κ)
  have hD₀_cont : ∀ i, ContinuousOn (D₀ i) (A.U_t ×ˢ A.U_B) := fun i ↦
    ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
      (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp
      ((contDiffOn_H_joint' A i).continuousOn_fderiv_of_isOpen hU_open (by simp))
      (mapsTo_univ _ _)
  have hD₁_cont : ∀ i, ContinuousOn (D₁ i) (A.U_t ×ˢ A.U_B) := fun i ↦ by
    have hd_cd : ContDiffOn ℝ 2 (fun q : ℝ × F_κ ↦ fderiv ℝ (H_joint A i) q (1, 0))
        (A.U_t ×ˢ A.U_B) :=
      (((contDiffOn_H_joint' A i).of_le (by simp : ((2 : ℕ∞ω) + 1) ≤ ∞)).fderiv_of_isOpen
        hU_open le_rfl).clm_apply contDiffOn_const
    exact ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
      (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp
      (hd_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)) (mapsTo_univ _ _)
  choose B₀ hB₀ using fun i ↦ hK_compact.exists_bound_of_continuousOn ((hD₀_cont i).mono hK_sub)
  choose B₁ hB₁ using fun i ↦ hK_compact.exists_bound_of_continuousOn ((hD₁_cont i).mono hK_sub)
  let Λ_D : ℝ := 1 + ∑ i : Fin d, (max (B₀ i) 0 + max (B₁ i) 0)
  refine ⟨Λ_D, by positivity, fun i t ht τ hτ z hz ↦ ?_⟩
  have hp_mem : (τ - t, z) ∈ Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ K_img :=
    ⟨shifted_time_mem_Icc' A ht hτ, hz⟩
  have hp_open : (τ - t, z) ∈ A.U_t ×ˢ A.U_B := hK_sub hp_mem
  have h0_eq : fderiv ℝ (transportedCoord A i t τ) z = D₀ i (τ - t, z) := by
    have hdiff : DifferentiableAt ℝ (H_joint A i) (τ - t, z) :=
      ((contDiffOn_H_joint' A i).contDiffAt (hU_open.mem_nhds hp_open)).differentiableAt (by simp)
    rw [transportedCoord_def]
    exact (hdiff.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (τ - t) z)).fderiv
  have h1_eq : fderiv ℝ (dTransportedCoord A i t τ) z = D₁ i (τ - t, z) := by
    have hd_cd : ContDiffOn ℝ 2 (fun q : ℝ × F_κ ↦ fderiv ℝ (H_joint A i) q (1, 0))
        (A.U_t ×ˢ A.U_B) :=
      (((contDiffOn_H_joint' A i).of_le (by simp : ((2 : ℕ∞ω) + 1) ≤ ∞)).fderiv_of_isOpen
        hU_open le_rfl).clm_apply contDiffOn_const
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × F_κ ↦ fderiv ℝ (H_joint A i) q (1, 0))
        (τ - t, z) :=
      (hd_cd.contDiffAt (hU_open.mem_nhds hp_open)).differentiableAt (by simp)
    have hfn : dTransportedCoord A i t τ =
        fun w ↦ fderiv ℝ (H_joint A i) (τ - t, w) (1, 0) :=
      funext fun w ↦ dTransportedCoord_apply A i t τ w
    rw [hfn]
    exact (hdiff.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (τ - t) z)).fderiv
  have hb0 := (hB₀ i (τ - t, z) hp_mem).trans (le_max_left (B₀ i) 0)
  have hb1 := (hB₁ i (τ - t, z) hp_mem).trans (le_max_left (B₁ i) 0)
  have hsum_le : ∀ j, max (B₀ j) 0 + max (B₁ j) 0 ≤ Λ_D := fun j ↦ by
    have h1 := Finset.single_le_sum
      (f := fun k ↦ max (B₀ k) 0 + max (B₁ k) 0)
      (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ j)
    dsimp only [Λ_D]; linarith
  exact ⟨h0_eq ▸ hb0.trans ((le_add_of_nonneg_right (le_max_right _ _)).trans (hsum_le i)),
    h1_eq ▸ hb1.trans ((le_add_of_nonneg_left (le_max_right _ _)).trans (hsum_le i))⟩

private lemma norm_fderiv_perturbationVectorField_le (A : AdaptedNormalization X q₀ u q lam c)
    {Λ_D : ℝ} (hΛ_pos : 0 < Λ_D)
    (hΛ_D : ∀ i : Fin d, ∀ t ∈ Icc 0 A.t₀, ∀ τ ∈ Icc 0 t,
      ∀ z ∈ adaptedBaseChart I q₀ '' closure A.O₁,
        ‖fderiv ℝ (transportedCoord A i t τ) z‖ ≤ Λ_D ∧
        ‖fderiv ℝ (dTransportedCoord A i t τ) z‖ ≤ Λ_D)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    ‖fderiv ℝ (perturbationVectorField A t v) (adaptedBaseChart I q₀ (q t))‖ ≤
      2 * (√(d : ℝ) * Λ_D) * hNorm t (primitive v) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let z_t := adaptedBaseChart I q₀ (q t)
  let V := primitive v
  have ht_nonneg : 0 ≤ t := ht.1.le
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht_nonneg, ht.2⟩
  have hz_t_img : z_t ∈ adaptedBaseChart I q₀ '' closure A.O₁ :=
    ⟨q t, subset_closure (A.hq_O₁ t ht_icc), rfl⟩
  have hz_t_UB : z_t ∈ A.U_B := qt_chart_mem_UB A ht_icc
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).mp hv |>.1
  have hv_int : IntegrableOn v (Icc 0 t) := hv_mem.integrable one_le_two
  have hfd_pv := hasFDerivAt_perturbationVectorField A ht_icc hv_int hz_t_UB
  rw [hfd_pv.fderiv]
  have hterm_int : ∀ i : Fin d, IntervalIntegrable
      (fun τ ↦ v τ i • fderiv ℝ (transportedCoord A i t τ) z_t) volume 0 t := fun i ↦ by
    have hvi := integrableOn_coord hv_int i
    have hci : ContinuousOn (fun τ ↦ fderiv ℝ (transportedCoord A i t τ) z_t) (Icc 0 t) :=
      ((continuousOn_fderiv_transportedCoord_prod A i ht_icc).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hz_t_UB⟩).congr
        fun τ _ ↦ by dsimp only [Function.comp_apply, id_eq]; rw [transportedCoord_def]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hci
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg]
    refine (hvi.norm.mul_const (max B 0)).mono'
      (hvi.aestronglyMeasurable.smul (hci.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hterm_int i]
  have hV_ac : ∀ i : Fin d, AbsolutelyContinuousOnInterval (fun τ ↦ V τ i) 0 t ∧
      ∀ᵐ τ ∂volume.restrict (Icc 0 t), HasDerivAt (fun τ ↦ V τ i) (v τ i) τ := fun i ↦
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun τ ↦ V τ i) ht_nonneg (integrableOn_coord hv_int i)).mpr fun s hs ↦ by
        dsimp only [V]; rw [primitive_zero, PiLp.zero_apply, zero_add, primitive_apply]
        exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hv_int.mono_set (Icc_subset_Icc_right hs.2)))).symm
  have hibp_i : ∀ i : Fin d,
      (∫ τ in (0 : ℝ)..t, v τ i • fderiv ℝ (transportedCoord A i t τ) z_t) =
        V t i • fderiv ℝ (transportedCoord A i t t) z_t -
          ∫ τ in (0 : ℝ)..t, V τ i • fderiv ℝ (dTransportedCoord A i t τ) z_t := fun i ↦ by
    have hcont_g : ContinuousOn (fun τ ↦ fderiv ℝ (transportedCoord A i t τ) z_t) (Icc 0 t) :=
      ((continuousOn_fderiv_transportedCoord_prod A i ht_icc).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hτ ↦ ⟨hτ, hz_t_UB⟩).congr
        fun τ _ ↦ by dsimp only [Function.comp_apply, id_eq]; rw [transportedCoord_def]
    have hcont_g' : ContinuousOn (fun τ ↦ fderiv ℝ (dTransportedCoord A i t τ) z_t) (Icc 0 t) := by
      have hIt := shiftedUt_isOpen A t
      have hD := A.contDiffOn_dTransportedCoord i t
      have hD_fd : ContinuousOn
          (fderiv ℝ (uncurry (dTransportedCoord A i t))) ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) :=
        ((hD.of_le (le_of_eq one_add_one_eq_two)).fderiv_of_isOpen (hIt.prod A.hUB_open)
          le_rfl).continuousOn
      have hsub : Icc 0 t ⊆ {τ : ℝ | τ - t ∈ A.U_t} :=
        (Icc_subset_Icc_right ht.2).trans (Icc_subset_shiftedUt' A ht_icc)
      have hcomp := (((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
        (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp
        (hD_fd.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hτ ↦ mk_mem_prod (hsub hτ) hz_t_UB) (mapsTo_univ _ _))
      refine hcomp.congr fun τ hτ ↦ ?_
      have h_at := (hD.contDiffAt ((hIt.prod A.hUB_open).mem_nhds
        (mk_mem_prod (hsub hτ) hz_t_UB))).differentiableAt (by simp)
      exact (h_at.hasFDerivAt.comp z_t (hasFDerivAt_prodMk_right τ z_t)).fderiv
    have h_eq := integral_smul_hasDerivAt_eq_sub_integral' ht_nonneg (hV_ac i).1 (hV_ac i).2
      (integrableOn_coord hv_int i) hcont_g
      (fun τ hτ ↦ hasDerivAt_fderiv_transportedCoord A i ht_icc hτ hz_t_UB) hcont_g'
    have hV0i : V 0 i = 0 := by simp [V]
    rw [hV0i] at h_eq
    have h0_smul : (0 : ℝ) • fderiv ℝ (transportedCoord A i t 0) z_t = 0 := by module
    rw [h0_smul, sub_zero] at h_eq
    exact h_eq
  have hnorm_i : ∀ i : Fin d,
      ‖∫ τ in (0 : ℝ)..t, v τ i • fderiv ℝ (transportedCoord A i t τ) z_t‖ ≤
        Λ_D * (|V t i| + ∫ τ in (0 : ℝ)..t, |V τ i|) := fun i ↦ by
    rw [hibp_i i]
    have h1 : ‖V t i • fderiv ℝ (transportedCoord A i t t) z_t‖ ≤ |V t i| * Λ_D := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hΛ_D i t ht_icc t (right_mem_Icc.mpr ht_nonneg) z_t hz_t_img).1 (abs_nonneg _)
    have hV_cont : ContinuousOn (fun τ ↦ |V τ i|) (Icc 0 t) :=
      (uIcc_of_le ht_nonneg ▸ (hV_ac i).1.continuousOn).abs
    have h_iv_bnd : IntervalIntegrable (fun τ ↦ |V τ i| * Λ_D) volume 0 t :=
      (hV_cont.mul continuousOn_const).intervalIntegrable_of_Icc ht_nonneg
    have h2 : ‖∫ τ in (0 : ℝ)..t, V τ i • fderiv ℝ (dTransportedCoord A i t τ) z_t‖ ≤
        Λ_D * ∫ τ in (0 : ℝ)..t, |V τ i| := by
      calc ‖∫ τ in (0 : ℝ)..t, V τ i • fderiv ℝ (dTransportedCoord A i t τ) z_t‖
        _ ≤ ∫ τ in (0 : ℝ)..t, |V τ i| * Λ_D :=
            intervalIntegral.norm_integral_le_of_norm_le ht_nonneg
              (Eventually.of_forall fun τ hτ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left
                  (hΛ_D i t ht_icc τ ⟨hτ.1.le, hτ.2⟩ z_t hz_t_img).2 (abs_nonneg _))
              h_iv_bnd
        _ = Λ_D * ∫ τ in (0 : ℝ)..t, |V τ i| := by
            rw [intervalIntegral.integral_mul_const, mul_comm]
    calc ‖V t i • fderiv ℝ (transportedCoord A i t t) z_t -
          ∫ τ in (0 : ℝ)..t, V τ i • fderiv ℝ (dTransportedCoord A i t τ) z_t‖
      _ ≤ ‖V t i • fderiv ℝ (transportedCoord A i t t) z_t‖ +
          ‖∫ τ in (0 : ℝ)..t, V τ i • fderiv ℝ (dTransportedCoord A i t τ) z_t‖ :=
          norm_sub_le _ _
      _ ≤ |V t i| * Λ_D + Λ_D * ∫ τ in (0 : ℝ)..t, |V τ i| := add_le_add h1 h2
      _ = Λ_D * (|V t i| + ∫ τ in (0 : ℝ)..t, |V τ i|) := by ring
  have hsum_abs_le : ∀ w : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, |w i| ≤ √(d : ℝ) * ‖w‖ :=
    fun w ↦ by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
        (fun i ↦ |w i|)
      have h1 : √(∑ _ : Fin d, (1 : ℝ) ^ 2) = √(d : ℝ) := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
      have h2 : √(∑ i : Fin d, |w i| ^ 2) = ‖w‖ := by
        rw [EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm ▸ rfl)
      rw [h1, h2] at hcs; simp only [one_mul] at hcs; exact hcs
  have hV_cont : ContinuousOn V (Icc 0 t) := by
    have hp := (intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht_nonneg ▸ hv_int))
    rw [uIcc_of_le ht_nonneg] at hp
    exact hp.congr fun τ _ ↦ primitive_apply v τ
  have hV_mem : MemLp V 2 (volume.restrict (Icc 0 t)) := memLp_of_continuousOn_Icc hV_cont
  have hVt_le : ‖V t‖ ≤ hNorm t V := by
    rw [hNorm_apply]; refine Real.le_sqrt_of_sq_le ?_; rw [hNormSq_apply]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (f := fun τ ↦ ‖V τ‖ ^ 2)
      ht_nonneg fun _ _ ↦ sq_nonneg _]
  have hVL1_le : ∫ τ in (0 : ℝ)..t, ‖V τ‖ ≤ hNorm t V := by
    have h1 := l1_norm_le_sqrt_mul_l2 ht_nonneg hV_mem
    have hsqrt_le : √t ≤ 1 := (Real.sqrt_le_sqrt (ht.2.trans A.ht₀_le)).trans_eq Real.sqrt_one
    have hl2_le : √(∫ τ in (0 : ℝ)..t, ‖V τ‖ ^ 2) ≤ hNorm t V := by
      rw [hNorm_apply]; refine Real.sqrt_le_sqrt ?_; rw [hNormSq_apply]
      linarith [sq_nonneg ‖V t‖]
    calc ∫ τ in (0 : ℝ)..t, ‖V τ‖
      _ ≤ √t * √(∫ τ in (0 : ℝ)..t, ‖V τ‖ ^ 2) := h1
      _ ≤ 1 * hNorm t V := mul_le_mul hsqrt_le hl2_le (Real.sqrt_nonneg _) zero_le_one
      _ = hNorm t V := one_mul _
  have hsum_V_int : (∑ i : Fin d, ∫ τ in (0 : ℝ)..t, |V τ i|) ≤ √(d : ℝ) * hNorm t V := by
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦
      ((uIcc_of_le ht_nonneg ▸ (hV_ac i).1.continuousOn).abs).intervalIntegrable_of_Icc ht_nonneg]
    calc ∫ τ in (0 : ℝ)..t, ∑ i : Fin d, |V τ i|
      _ ≤ ∫ τ in (0 : ℝ)..t, √(d : ℝ) * ‖V τ‖ :=
          intervalIntegral.integral_mono_on ht_nonneg
            ((continuousOn_finsetSum Finset.univ fun i _ ↦
              (uIcc_of_le ht_nonneg ▸ (hV_ac i).1.continuousOn).abs).intervalIntegrable_of_Icc
              ht_nonneg)
            ((hV_cont.norm.const_mul √(d : ℝ)).intervalIntegrable_of_Icc ht_nonneg)
            (fun τ _ ↦ hsum_abs_le (V τ))
      _ = √(d : ℝ) * ∫ τ in (0 : ℝ)..t, ‖V τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ √(d : ℝ) * hNorm t V := mul_le_mul_of_nonneg_left hVL1_le (Real.sqrt_nonneg _)
  calc ‖∑ i : Fin d, ∫ τ in (0 : ℝ)..t, v τ i • fderiv ℝ (transportedCoord A i t τ) z_t‖
    _ ≤ ∑ i : Fin d, ‖∫ τ in (0 : ℝ)..t, v τ i • fderiv ℝ (transportedCoord A i t τ) z_t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin d, Λ_D * (|V t i| + ∫ τ in (0 : ℝ)..t, |V τ i|) :=
        Finset.sum_le_sum fun i _ ↦ hnorm_i i
    _ = Λ_D * ((∑ i : Fin d, |V t i|) + ∑ i : Fin d, ∫ τ in (0 : ℝ)..t, |V τ i|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Λ_D * (√(d : ℝ) * hNorm t V + √(d : ℝ) * hNorm t V) :=
        mul_le_mul_of_nonneg_left (add_le_add ((hsum_abs_le (V t)).trans
          (mul_le_mul_of_nonneg_left hVt_le (Real.sqrt_nonneg _))) hsum_V_int) hΛ_pos.le
    _ = 2 * (√(d : ℝ) * Λ_D) * hNorm t V := by ring

lemma secondOrderChartTerm_le (A : AdaptedNormalization X q₀ u q lam c)
    {C_Q : ℝ} (hCQ : ∀ t ∈ Ioc 0 A.t₀, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
      IsAdmissibleVariation t v →
        ‖centeredEndpoint A t v - centeredEndpointDiff A t v‖ ≤ C_Q * t * hNorm t (primitive v))
    {Λ_D : ℝ} (hΛ_pos : 0 < Λ_D)
    (hΛ_D : ∀ i : Fin d, ∀ t ∈ Icc 0 A.t₀, ∀ τ ∈ Icc 0 t,
      ∀ z ∈ adaptedBaseChart I q₀ '' closure A.O₁,
        ‖fderiv ℝ (transportedCoord A i t τ) z‖ ≤ Λ_D ∧
        ‖fderiv ℝ (dTransportedCoord A i t τ) z‖ ≤ Λ_D)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    |secondOrderChartTerm A t v| ≤
      (A.C_ell * (√(d : ℝ) * Λ_D)) * hNorm t (primitive v) *
        (‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v)) := by
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  let z_t := adaptedBaseChart I q₀ (q t)
  have hpv_eq : perturbationVectorField A t v z_t = centeredEndpointDiff A t v := by
    rw [perturbationVectorField_apply, centeredEndpointDiff_apply]
  have hdiff_le : ‖perturbationVectorField A t v z_t‖ ≤
      ‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v) := by
    rw [hpv_eq]
    calc ‖centeredEndpointDiff A t v‖
      _ = ‖centeredEndpoint A t v - (centeredEndpoint A t v - centeredEndpointDiff A t v)‖ := by
          abel_nf
      _ ≤ ‖centeredEndpoint A t v‖ + ‖centeredEndpoint A t v - centeredEndpointDiff A t v‖ :=
          norm_sub_le _ _
      _ ≤ ‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v) :=
          add_le_add le_rfl (hCQ t ht v hv)
  have hfd_le := norm_fderiv_perturbationVectorField_le A hΛ_pos hΛ_D ht hv
  rw [secondOrderChartTerm_def, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * |A.chartCovector t (fderiv ℝ (perturbationVectorField A t v) z_t
        (perturbationVectorField A t v z_t))|
    _ ≤ (1 / 2 : ℝ) * (‖A.chartCovector t‖ * ‖fderiv ℝ (perturbationVectorField A t v) z_t
        (perturbationVectorField A t v z_t)‖) :=
        mul_le_mul_of_nonneg_left ((A.chartCovector t).le_opNorm _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (A.C_ell * (‖fderiv ℝ (perturbationVectorField A t v) z_t‖ *
        ‖perturbationVectorField A t v z_t‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (A.hC_ell_bnd t ht_icc)
          ((fderiv ℝ (perturbationVectorField A t v) z_t).le_opNorm _)
          (norm_nonneg _) A.hC_ell_pos.le) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (A.C_ell * ((2 * (√(d : ℝ) * Λ_D) * hNorm t (primitive v)) *
        (‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hfd_le hdiff_le (norm_nonneg _)
            (mul_nonneg (by positivity) (hNorm_nonneg t (primitive v))))
          A.hC_ell_pos.le) (by positivity)
    _ = (A.C_ell * (√(d : ℝ) * Λ_D)) * hNorm t (primitive v) *
        (‖centeredEndpoint A t v‖ + C_Q * t * hNorm t (primitive v)) := by ring

end
end Papers.arxiv_2610_10813

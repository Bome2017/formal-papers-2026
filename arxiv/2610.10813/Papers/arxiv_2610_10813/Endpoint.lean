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

public import Papers.arxiv_2610_10813.Algebra
public import Papers.arxiv_2610_10813.Defs
public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent
public import TauCeti.Geometry.Manifold.Flow.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Endpoint Map Chronological Calculus and Volterra Expansions (`arXiv:2610.10813`)

Carathéodory uniqueness, restriction, frame change, and short-time localization of controlled
curves on smooth manifolds; adjoint pairing derivative, Hörmander condition, Pontryagin
multipliers, and singular / strictly singular controls; diffeomorphism-flow chronological
calculus (variation of constants and Lie derivatives of transported fields); and Volterra
expansions with second-order bracket integration by parts, using standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### Helpers and coordinate pullback `chartField` -/

section Helpers

private lemma eq_of_forall_strongDual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (h : ∀ ℓ : StrongDual ℝ E, ℓ x = ℓ y) : x = y := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (x - y)
  have h0 : g (x - y) = 0 := by rw [map_sub, h g, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (by simpa only [RCLike.ofReal_real_eq_id, id_eq] using hg.symm.trans h0))

private lemma integrableOn_finset_sum_univ {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {s : Set ℝ} {g : ι → ℝ → F} (hg : ∀ i, IntegrableOn (g i) s) :
    IntegrableOn (fun τ ↦ ∑ i : ι, g i τ) s :=
  integrable_finsetSum Finset.univ fun i _ ↦ hg i

private lemma continuousOn_finset_sum_univ {ι : Type*} [Fintype ι] {s : Set ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ i, ContinuousOn (g i) s) :
    ContinuousOn (fun τ ↦ ∑ i : ι, g i τ) s := by
  classical
  have hsum : ∀ t : Finset ι, ContinuousOn (fun τ ↦ ∑ i ∈ t, g i τ) s := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousOn_const
    | insert a t ha ih =>
      simpa only [Finset.sum_insert ha] using (hg a).fun_add ih
  exact hsum Finset.univ

private lemma integrableOn_coord {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hu : IntegrableOn u s) (i : Fin d) : IntegrableOn (fun τ ↦ u τ i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hu

private lemma integrableOn_sum_u_smul_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {V : Fin d → ℝ → F}
    {a b : ℝ} (hu : IntegrableOn u (Icc a b)) (hV : ∀ i, ContinuousOn (V i) (Icc a b)) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, u τ i • V i τ) (Icc a b) := by
  refine integrableOn_finset_sum_univ fun i ↦ ?_
  have hui := integrableOn_coord hu i
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV i)
  refine (hui.norm.mul_const (max B 0)).mono'
    (hui.aestronglyMeasurable.smul ((hV i).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _)

private lemma integrableOn_mvfderiv_controlField {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hu : MemLp u 2 (volume.restrict (Icc a b)))
    {γ : ℝ → M} (hγcont : ContinuousOn γ (Icc a b)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IntegrableOn (fun τ ↦ mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))) (Icc a b) := by
  have hcont_i : ∀ i, ContinuousOn (fun τ ↦ mvfderiv I f (γ τ) (X i (γ τ))) (Icc a b) :=
    fun i ↦ (hf.mvfderiv (hX i) (by simp)).continuous.continuousOn.comp hγcont (mapsTo_univ _ _)
  rw [show (fun τ ↦ mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))) =
      fun τ ↦ ∑ i : Fin d, u τ i • mvfderiv I f (γ τ) (X i (γ τ)) by
    ext τ; simp [controlField_apply]]
  exact integrableOn_sum_u_smul_continuousOn (hu.integrable one_le_two) hcont_i

private lemma eqOn_zero_of_continuousOn_of_ae_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hae : g =ᵐ[volume.restrict (Icc a b)] 0) :
    ∀ t ∈ Icc a b, g t = 0 :=
  Measure.eqOn_of_ae_eq hae hg continuousOn_const (by rw [interior_Icc, closure_Ioo hab.ne])

end Helpers

section ChartFieldDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Coordinate pullback of a vector field on `M` into the model space `E` via `extChartAt`. -/
def chartField (I : ModelWithCorners ℝ E H) (x₀ : M) (V : (x : M) → TangentSpace I x)
    (z : E) : E :=
  VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm V z

lemma chartField_def (I : ModelWithCorners ℝ E H) (x₀ : M) (V : (x : M) → TangentSpace I x) :
    chartField I x₀ V =
      fun z ↦ VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm V z := by rfl

@[simp, grind =]
lemma chartField_apply (I : ModelWithCorners ℝ E H) (x₀ : M)
    (V : (x : M) → TangentSpace I x) (z : E) :
    chartField I x₀ V z = VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm V z := by rfl

end ChartFieldDef

/-! ### Controlled curves: invariance, restriction, uniqueness, frame change, localization -/

section ControlledCurveBasic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Invariance of `IsControlledCurve` under a.e. equality of controls on `[a, b]`. -/
theorem IsControlledCurve.congr_ae {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {q₀ : M} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ u₁ a b γ) (hae : u₁ =ᵐ[volume.restrict (Icc a b)] u₂) :
    IsControlledCurve X q₀ u₂ a b γ := by
  rw [isControlledCurve_iff] at hγ ⊢
  rcases hγ with ⟨hab, hu₁, hq₀, hcont, heq⟩
  refine ⟨hab, hu₁.ae_eq hae, hq₀, hcont, fun f hf s hs ↦ ?_⟩
  rw [heq f hf s hs]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with τ hτ hτs
  rw [hτ (Icc_subset_Icc_right hs.2 (Ioc_subset_Icc_self (uIoc_of_le hs.1 ▸ hτs)))]

/-- Restriction of a controlled curve on `[a, b]` to a subinterval `[c, e] ⊆ [a, b]`. -/
theorem IsControlledCurve.mono [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b c e : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ u a b γ) (hca : a ≤ c) (hce : c ≤ e) (heb : e ≤ b) :
    IsControlledCurve X (γ c) u c e γ := by
  rw [isControlledCurve_iff] at hγ ⊢
  rcases hγ with ⟨_, hu, _, hcont, heq⟩
  have hsub : Icc c e ⊆ Icc a b := Icc_subset_Icc hca heb
  refine ⟨hce, hu.mono_measure (Measure.restrict_mono hsub le_rfl), rfl, hcont.mono hsub,
    fun f hf s hs ↦ ?_⟩
  have hint := integrableOn_mvfderiv_controlField hX hu hcont hf
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hca).mpr
      (hint.mono_set (Icc_subset_Icc_right (hce.trans heb))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hint.mono_set (Icc_subset_Icc hca (hs.2.trans heb))))
  linarith [heq f hf c ⟨hca, hce.trans heb⟩, heq f hf s (hsub hs), hadj]

end ControlledCurveBasic

section ControlledCurveTheory

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contDiffOn_chartField {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartField I x₀ V) ((extChartAt I x₀).target) := by
  rw [chartField_def]
  exact ((hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm (x := x₀)
    (n := ∞) (m := ∞) le_rfl).congr_mono (fun _ _ ↦ rfl)
    (by rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq])

/-- In an extended chart whose open source contains a controlled curve on `[c, e] ⊆ [a, b]`,
the chart image satisfies the Carathéodory integral equation of the pulled-back frame. -/
theorem extChartAt_controlledCurve_eq_add_integral {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b c e : ℝ} {γ : ℝ → M} (x₀ : M)
    (hγ : IsControlledCurve X q₀ u a b γ) (hca : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (hsrc : ∀ τ ∈ Icc c e, γ τ ∈ (extChartAt I x₀).source) :
    ∀ s ∈ Icc c e, extChartAt I x₀ (γ s) = extChartAt I x₀ (γ c) +
      ∫ τ in c..s, ∑ i : Fin d, u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ)) := by
  rw [isControlledCurve_iff] at hγ
  rcases hγ with ⟨_, hu, -, hγcont, hγeq⟩
  have hsub : Icc c e ⊆ Icc a b := Icc_subset_Icc hca heb
  have hK : IsCompact ((extChartAt I x₀) '' (γ '' Icc c e)) :=
    (isCompact_Icc.image_of_continuousOn (hγcont.mono hsub)).image_of_continuousOn
      ((continuousOn_extChartAt x₀).mono fun _ ⟨τ, hτ, hy⟩ ↦ hy ▸ hsrc τ hτ)
  have hKt : (extChartAt I x₀) '' (γ '' Icc c e) ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩; exact (extChartAt I x₀).map_source (hsrc τ hτ)
  obtain ⟨σ, hσ_sm, hσ_one, hσ_comp, hσ_supp, -⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) (isOpen_extChartAt_target x₀) hKt
  obtain ⟨U_nhds, hU_open, hKU, hU1⟩ := mem_nhdsSet_iff_exists.mp hσ_one
  have hsum_int : IntegrableOn (fun τ ↦ ∑ i : Fin d,
      u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) (Icc c e) :=
    integrableOn_sum_u_smul_continuousOn (IntegrableOn.mono_set (hu.integrable one_le_two) hsub)
      fun i ↦ (contDiffOn_chartField (hX i) x₀).continuousOn.comp
        ((continuousOn_extChartAt x₀).comp (hγcont.mono hsub) hsrc)
        fun τ hτ ↦ (extChartAt I x₀).map_source (hsrc τ hτ)
  intro s hs
  refine eq_of_forall_strongDual_eq fun ℓ ↦ ?_
  obtain ⟨f, hf_sm, -, -, hf_eq⟩ := TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq
    ((contMDiff_iff_contDiff.mp hσ_sm).mul ℓ.contDiff) hσ_comp.mul_right
    ((tsupport_mul_subset_left (f := σ) (g := ℓ)).trans hσ_supp)
  have hf_on : ∀ τ ∈ Icc c e, f (γ τ) = ℓ (extChartAt I x₀ (γ τ)) := fun τ hτ ↦ by
    have hm : extChartAt I x₀ (γ τ) ∈ (extChartAt I x₀) '' (γ '' Icc c e) :=
      ⟨γ τ, ⟨τ, hτ, rfl⟩, rfl⟩
    have h1 := hf_eq (extChartAt I x₀ (γ τ)) (hKt hm)
    have hσ_eq : σ (extChartAt I x₀ (γ τ)) = 1 := hU1 (hKU hm)
    rw [(extChartAt I x₀).left_inv (hsrc τ hτ)] at h1
    rw [h1, hσ_eq, one_mul]
  have hf_der : ∀ τ ∈ Icc c e, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ)) =
      ℓ (∑ i : Fin d, u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) := fun τ hτ ↦ by
    have hzm : extChartAt I x₀ (γ τ) ∈ (extChartAt I x₀) '' (γ '' Icc c e) :=
      ⟨γ τ, ⟨τ, hτ, rfl⟩, rfl⟩
    have hf_ev : (f ∘ (extChartAt I x₀).symm) =ᶠ[𝓝 (extChartAt I x₀ (γ τ))] ℓ := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (hKt hzm),
        hU_open.mem_nhds (hKU hzm)] with y hy_tar hy_U
      change f ((extChartAt I x₀).symm y) = ℓ y
      have hσy : σ y = 1 := hU1 hy_U
      rw [hf_eq y hy_tar, hσy, one_mul]
    rw [controlField_apply, map_sum (mvfderiv I f (γ τ)), map_sum ℓ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    have hc := TauCeti.fderivWithin_chart_apply_mpullbackWithin (p := f) (U := X i) (x := x₀)
      (hKt hzm)
    rw [(extChartAt I x₀).left_inv (hsrc τ hτ), I.range_eq_univ, fderivWithin_univ,
      VectorField.mpullbackWithin_univ] at hc
    rw [← hc, hf_ev.fderiv_eq, ℓ.fderiv, chartField_apply]
  have hint_ab := integrableOn_mvfderiv_controlField hX hu hγcont hf_sm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hca).mpr
      (hint_ab.mono_set (Icc_subset_Icc_right (hce.trans heb))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hint_ab.mono_set (Icc_subset_Icc hca (hs.2.trans heb))))
  have hsub_fc : f (γ s) - f (γ c) =
      ∫ τ in c..s, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ)) := by
    rw [hγeq f hf_sm s (hsub hs), hγeq f hf_sm c (hsub ⟨le_rfl, hce⟩), ← hadj]; ring
  have hcongr : (∫ τ in c..s, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ))) =
      ∫ τ in c..s, ℓ (∑ i : Fin d, u τ i •
        chartField I x₀ (X i) (extChartAt I x₀ (γ τ))) :=
    intervalIntegral.integral_congr fun τ hτ ↦
      hf_der τ ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩
  rw [hf_on s hs, hf_on c ⟨le_rfl, hce⟩, hcongr, ℓ.intervalIntegral_comp_comm
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hsum_int.mono_set (Icc_subset_Icc_right hs.2)))] at hsub_fc
  rw [map_add, ← hsub_fc]; ring

omit [T2Space M] in
private lemma contDiff_bump_smul_chartField {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) (ρ : ContDiffBump (extChartAt I x₀ x₀))
    (hρ : closedBall (extChartAt I x₀ x₀) ρ.rOut ⊆ (extChartAt I x₀).target) :
    ContDiff ℝ ∞ (fun z : E ↦ ρ z • chartField I x₀ V z) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : E ↦ ρ z • chartField I x₀ V z) (extChartAt I x₀).target :=
    ρ.contDiff.contDiffOn.smul (contDiffOn_chartField hV x₀)
  have h2 : ContDiffOn ℝ ∞ (fun z : E ↦ ρ z • chartField I x₀ V z)
      (closedBall (extChartAt I x₀ x₀) ρ.rOut)ᶜ :=
    (contDiffOn_const (c := (0 : E))).congr fun z hz ↦ by
      rw [ρ.zero_of_le_dist (le_of_not_ge (by simpa using hz)), zero_smul]
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z ∈ closedBall (extChartAt I x₀ x₀) ρ.rOut
  · exact h1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hρ hz))
  · exact h2.contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hz)

/-- Carathéodory uniqueness of controlled curves on `[a, b]` driven by the same control `u`. -/
theorem controlledCurve_eqOn {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) {q₀ : M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {γ₁ γ₂ : ℝ → M}
    (h₁ : IsControlledCurve X q₀ u a b γ₁) (h₂ : IsControlledCurve X q₀ u a b γ₂) :
    EqOn γ₁ γ₂ (Icc a b) := by
  rcases (isControlledCurve_iff X q₀ u a b γ₁).mp h₁ with ⟨hab, hu, hγ₁a, hγ₁c, -⟩
  rcases (isControlledCurve_iff X q₀ u a b γ₂).mp h₂ with ⟨-, -, hγ₂a, hγ₂c, -⟩
  by_contra hne
  let S' : Set ℝ := {t ∈ Icc a b | γ₁ t ≠ γ₂ t}
  have hS'_ne : S'.Nonempty := by
    by_contra h
    exact hne fun t ht ↦ by_contra fun hneq ↦ h ⟨t, ht, hneq⟩
  have hS'_bdd : BddBelow S' := ⟨a, fun _ ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf S'
  have ht₀_a : a ≤ t₀ := le_csInf hS'_ne fun _ ht ↦ ht.1.1
  have ht₀_b : t₀ ≤ b := (csInf_le hS'_bdd hS'_ne.some_mem).trans hS'_ne.some_mem.1.2
  have h_ico : ∀ τ ∈ Ico a t₀, γ₁ τ = γ₂ τ := fun τ hτ ↦ by
    by_contra hneq; exact (not_le_of_gt hτ.2) (csInf_le hS'_bdd ⟨⟨hτ.1, hτ.2.le.trans ht₀_b⟩, hneq⟩)
  have ht₀_eq : γ₁ t₀ = γ₂ t₀ := by
    rcases ht₀_a.eq_or_lt with hEq | hlt
    · rw [← hEq, hγ₁a, hγ₂a]
    · have hev := Ico_mem_nhdsLT hlt
      have hm : ∀ᶠ τ in 𝓝[<] t₀, τ ∈ Icc a b :=
        eventually_of_mem hev fun τ hτ ↦ ⟨hτ.1, hτ.2.le.trans ht₀_b⟩
      exact tendsto_nhds_unique (((hγ₁c t₀ ⟨ht₀_a, ht₀_b⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr hm)).congr' (eventually_of_mem hev h_ico))
        ((hγ₂c t₀ ⟨ht₀_a, ht₀_b⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hm))
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_b fun hEq ↦ by
    obtain ⟨s, hs⟩ := hS'_ne
    exact hs.2 ((le_antisymm hs.1.2 (hEq ▸ csInf_le hS'_bdd hs)) ▸ hEq ▸ ht₀_eq)
  set x₀ : M := γ₁ t₀
  obtain ⟨ρ, hρ_tar, -⟩ := TauCeti.exists_contDiffBump_extChartAt_subset (I := I) (x := x₀)
    (isOpen_extChartAt_source (I := I) x₀) (mem_extChartAt_source (I := I) x₀)
  let V₀ : Set M :=
    {y ∈ (extChartAt I x₀).source | extChartAt I x₀ y ∈ ball (extChartAt I x₀ x₀) ρ.rIn}
  have hV₀_open : IsOpen V₀ := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  obtain ⟨δ₁, hδ₁, hγ₁V⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hγ₁c t₀ ⟨ht₀_a, ht₀_b⟩).preimage_mem_nhdsWithin
      (hV₀_open.mem_nhds ⟨mem_extChartAt_source x₀, mem_ball_self ρ.rIn_pos⟩))
  obtain ⟨δ₂, hδ₂, hγ₂V⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hγ₂c t₀ ⟨ht₀_a, ht₀_b⟩).preimage_mem_nhdsWithin
      (ht₀_eq ▸ hV₀_open.mem_nhds ⟨mem_extChartAt_source x₀, mem_ball_self ρ.rIn_pos⟩))
  set t₁ : ℝ := min b (t₀ + min δ₁ δ₂ / 2)
  have ht₀_t₁ : t₀ < t₁ := lt_min ht₀_lt (by linarith [lt_min hδ₁ hδ₂])
  have ht₁_b : t₁ ≤ b := min_le_left _ _
  have hmem_V₀ : ∀ τ ∈ Icc t₀ t₁, γ₁ τ ∈ V₀ ∧ γ₂ τ ∈ V₀ := fun τ hτ ↦ by
    have hτ_ab : τ ∈ Icc a b := ⟨ht₀_a.trans hτ.1, hτ.2.trans ht₁_b⟩
    have hdist : dist τ t₀ < min δ₁ δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      exact (sub_le_sub_right (hτ.2.trans (min_le_right _ _)) t₀).trans_lt
        (by linarith [lt_min hδ₁ hδ₂])
    exact ⟨hγ₁V ⟨hdist.trans_le (min_le_left _ _), hτ_ab⟩,
      hγ₂V ⟨hdist.trans_le (min_le_right _ _), hτ_ab⟩⟩
  let g : Fin d → E → E := fun i z ↦ ρ z • chartField I x₀ (X i) z
  have hg_lip : ∀ i, ∃ C : ℝ≥0, ∀ z₁ z₂ : E, ‖g i z₁ - g i z₂‖ ≤ (C : ℝ) * ‖z₁ - z₂‖ := by
    intro i; have hcd := contDiff_bump_smul_chartField (hX i) x₀ ρ hρ_tar
    obtain ⟨B, hB⟩ := (isCompact_closedBall (extChartAt I x₀ x₀) ρ.rOut)
      |>.exists_bound_of_continuousOn (hcd.continuous_fderiv (by simp)).norm.continuousOn
    refine ⟨Real.toNNReal (max B 0), fun z₁ z₂ ↦ ?_⟩
    have hbound : ∀ z : E, ‖fderiv ℝ (g i) z‖₊ ≤ Real.toNNReal (max B 0) := fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right B 0)]
      by_cases hz : z ∈ closedBall (extChartAt I x₀ x₀) ρ.rOut
      · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hB z hz).trans (le_max_left B 0)
      · have h0 : g i =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
          have hρy : ρ y = 0 := ρ.zero_of_le_dist (le_of_not_ge (by simpa using hy))
          change ρ y • chartField I x₀ (X i) y = 0
          rw [hρy, zero_smul]
        rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right B 0
    exact (lipschitzWith_of_nnNorm_fderiv_le
      (hcd.differentiable (by simp)) hbound).norm_sub_le z₁ z₂
  choose C hC using hg_lip
  have hu_int : IntegrableOn u (Icc t₀ t₁) :=
    IntegrableOn.mono_set (hu.integrable one_le_two) (Icc_subset_Icc ht₀_a ht₁_b)
  have hF_ode : ODE.IsCaratheodoryLipschitzOn (fun τ z ↦ ∑ i : Fin d, u τ i • g i z) t₀ t₁
      (fun τ ↦ ∑ i : Fin d, ‖u τ i‖ * (C i : ℝ)) := by
    refine ⟨ht₀_t₁.le, integrableOn_finset_sum_univ fun i ↦
        (integrableOn_coord hu_int i).norm.mul_const _,
      Eventually.of_forall fun τ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (norm_nonneg _) (C i).coe_nonneg,
      fun z ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (integrableOn_coord hu_int i).aestronglyMeasurable.smul_const (g i z),
      integrableOn_finset_sum_univ fun i ↦ (integrableOn_coord hu_int i).smul_const (g i 0),
      Eventually.of_forall fun τ z₁ z₂ ↦ ?_⟩
    dsimp only; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i z₁ z₂) (abs_nonneg _)
  have hsol_eq : ∀ {γ : ℝ → M}, IsControlledCurve X q₀ u a b γ → (∀ τ ∈ Icc t₀ t₁, γ τ ∈ V₀) →
      γ t₀ = x₀ → EqOn (fun τ ↦ extChartAt I x₀ (γ τ)) (hF_ode.forwardSol (extChartAt I x₀ x₀))
        (Icc t₀ t₁) := fun {γ} hγ hγV hγt₀ ↦ by
    refine hF_ode.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuousOn_extChartAt x₀).comp
        (((isControlledCurve_iff X q₀ u a b _).mp hγ).2.2.2.1.mono (Icc_subset_Icc ht₀_a ht₁_b))
        fun τ hτ ↦ (hγV τ hτ).1) fun s hs ↦ ?_
    have heq := extChartAt_controlledCurve_eq_add_integral hX x₀ hγ ht₀_a ht₀_t₁.le ht₁_b
      (fun τ hτ ↦ (hγV τ hτ).1) s hs
    rw [hγt₀] at heq; rw [heq]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hρ1 : ρ (extChartAt I x₀ (γ τ)) = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall
      (hγV τ ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩).2)
    change u τ i • chartField I x₀ (X i) (extChartAt I x₀ (γ τ)) =
      u τ i • (ρ (extChartAt I x₀ (γ τ)) • chartField I x₀ (X i) (extChartAt I x₀ (γ τ)))
    rw [hρ1, one_smul]
  have h1_sol := hsol_eq h₁ (fun τ hτ ↦ (hmem_V₀ τ hτ).1) rfl
  have h2_sol := hsol_eq h₂ (fun τ hτ ↦ (hmem_V₀ τ hτ).2) ht₀_eq.symm
  have h_eq : ∀ τ ∈ Icc t₀ t₁, γ₁ τ = γ₂ τ := fun τ hτ ↦ by
    calc γ₁ τ = (extChartAt I x₀).symm (extChartAt I x₀ (γ₁ τ)) :=
        ((extChartAt I x₀).left_inv (hmem_V₀ τ hτ).1.1).symm
      _ = (extChartAt I x₀).symm (extChartAt I x₀ (γ₂ τ)) :=
        congrArg _ ((h1_sol hτ).trans (h2_sol hτ).symm)
      _ = γ₂ τ := (extChartAt I x₀).left_inv (hmem_V₀ τ hτ).2.1
  have ht₁_le_sInf : t₁ ≤ t₀ := le_csInf hS'_ne fun τ hτ ↦ by
    by_contra hlt; by_cases hτ_t₀ : τ < t₀
    · exact hτ.2 (h_ico τ ⟨hτ.1.1, hτ_t₀⟩)
    · exact hτ.2 (h_eq τ ⟨le_of_not_gt hτ_t₀, (lt_of_not_ge hlt).le⟩)
  exact not_lt_of_ge ht₁_le_sInf ht₀_t₁

/-- Any curve satisfying `IsControlledCurve` coincides on `[a, b]` with `controlledTrajectory`. -/
theorem controlledTrajectory_eq_of_isControlledCurve {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ u a b γ) {s : ℝ} (hs : s ∈ Icc a b) :
    controlledTrajectory X q₀ u a b s = γ s :=
  controlledCurve_eqOn hX
    (isControlledCurve_controlledTrajectory ((hasControlledTrajectory_iff _ _ _ _ _).mpr ⟨γ, hγ⟩))
    hγ hs

/-- Any curve satisfying `IsControlledCurve` on `[0, t]` evaluates `endpointMap` at `t`. -/
theorem endpointMap_eq_of_isControlledCurve {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ u 0 t γ) :
    endpointMap X q₀ u t = γ t := by
  rw [endpointMap_def]
  exact controlledTrajectory_eq_of_isControlledCurve hX hγ
    (right_mem_Icc.mpr ((isControlledCurve_iff X q₀ u 0 t γ).mp hγ).1)

/-- Short-length localization: if a controlled curve starting at `q₀` has `controlLength ≤ t`
with `t > 0` sufficiently small, the entire curve stays inside a prescribed open neighborhood
`O₁` of `q₀`. -/
theorem controlledCurve_mem_open_of_short_length {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (q₀ : M) {O₁ : Set M} (hO₁ : IsOpen O₁) (hq₀ : q₀ ∈ O₁) :
    ∃ ρ > 0, ∀ t ∈ Ioc (0 : ℝ) ρ, ∀ (u_tilde : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → M),
      IsControlledCurve X q₀ u_tilde 0 t γ → controlLength t u_tilde ≤ t →
        ∀ τ ∈ Icc (0 : ℝ) t, γ τ ∈ O₁ := by
  obtain ⟨b, hb_tar, hb_sub⟩ := TauCeti.exists_contDiffBump_extChartAt_subset (I := I) (x := q₀)
    (hO₁.inter (isOpen_extChartAt_source (I := I) q₀)) ⟨hq₀, mem_extChartAt_source (I := I) q₀⟩
  set r : ℝ := b.rOut
  have hK_tar : closedBall (extChartAt I q₀ q₀) (r / 2) ⊆ (extChartAt I q₀).target :=
    (closedBall_subset_closedBall (half_le_self b.rOut_pos.le)).trans hb_tar
  let K : Set M := (extChartAt I q₀).symm '' closedBall (extChartAt I q₀ q₀) (r / 2)
  have hK_closed : IsClosed K :=
    (TauCeti.isCompact_extChartAt_symm_image_closedBall hK_tar).isClosed
  have hK_O₁ : K ⊆ O₁ ∩ (extChartAt I q₀).source :=
    (image_mono (closedBall_subset_closedBall (half_le_self b.rOut_pos.le))).trans hb_sub
  let V : Set M :=
    {y ∈ (extChartAt I q₀).source | extChartAt I q₀ y ∈ ball (extChartAt I q₀ q₀) (r / 2)}
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt q₀).isOpen_inter_preimage (isOpen_extChartAt_source q₀) isOpen_ball
  have hV_K : V ⊆ K :=
    fun y hy ↦ ⟨extChartAt I q₀ y, ball_subset_closedBall hy.2, (extChartAt I q₀).left_inv hy.1⟩
  have hi_bnd : ∀ i : Fin d, ∃ M_i : ℝ, ∀ z ∈ closedBall (extChartAt I q₀ q₀) (r / 2),
      ‖chartField I q₀ (X i) z‖ ≤ M_i := fun i ↦
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((contDiffOn_chartField (hX i) q₀).continuousOn.mono hK_tar)
  choose M_i hM_i using hi_bnd
  set M_X : ℝ := ∑ i : Fin d, max (M_i i) 0
  set C : ℝ := ((d : ℝ) + 1) * max M_X 1
  have hC : 0 < C := mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨r / (4 * C), div_pos b.rOut_pos (by positivity), fun t ht u_tilde γ hγ hlen τ hτ ↦ ?_⟩
  by_contra hnot_O₁
  let S_bad : Set ℝ := {s ∈ Icc (0 : ℝ) t | γ s ∉ K}
  have hS_ne : S_bad.Nonempty := ⟨τ, hτ, fun hK ↦ hnot_O₁ (hK_O₁ hK).1⟩
  have hS_bdd : BddBelow S_bad := ⟨0, fun _ hs ↦ hs.1.1⟩
  set τ₁ : ℝ := sInf S_bad
  have hτ₁_mem : τ₁ ∈ Icc (0 : ℝ) t :=
    ⟨le_csInf hS_ne fun _ hs ↦ hs.1.1, (csInf_le hS_bdd hS_ne.some_mem).trans hS_ne.some_mem.1.2⟩
  rcases (isControlledCurve_iff X q₀ u_tilde 0 t γ).mp hγ with ⟨_, hu, hγ0, hγc, -⟩
  have h_ico : ∀ s ∈ Ico (0 : ℝ) τ₁, γ s ∈ K := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hτ₁_mem.2⟩, hnot⟩)
  have hτ₁_K : γ τ₁ ∈ K := by
    rcases hτ₁_mem.1.eq_or_lt with h0 | hpos
    · rw [← h0, hγ0]; exact hV_K ⟨mem_extChartAt_source q₀, mem_ball_self (half_pos b.rOut_pos)⟩
    · have hev := Ico_mem_nhdsLT hpos
      exact hK_closed.mem_of_tendsto ((hγc τ₁ hτ₁_mem).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (eventually_of_mem hev fun s hs ↦ ⟨hs.1, hs.2.le.trans hτ₁_mem.2⟩)))
        (eventually_of_mem hev h_ico)
  have h_src : ∀ s ∈ Icc (0 : ℝ) τ₁, γ s ∈ K := fun s hs ↦
    hs.2.eq_or_lt.elim (fun he ↦ he ▸ hτ₁_K) fun hlt ↦ h_ico s ⟨hs.1, hlt⟩
  have heq := extChartAt_controlledCurve_eq_add_integral hX q₀ hγ le_rfl hτ₁_mem.1 hτ₁_mem.2
    (fun s hs ↦ (hK_O₁ (h_src s hs)).2) τ₁ ⟨hτ₁_mem.1, le_rfl⟩
  rw [hγ0] at heq
  have hu_int : IntegrableOn u_tilde (Icc 0 t) := hu.integrable one_le_two
  have hnorm_le_C : ∀ s ∈ Icc (0 : ℝ) τ₁,
      ‖∑ i : Fin d, u_tilde s i • chartField I q₀ (X i) (extChartAt I q₀ (γ s))‖ ≤
        C * ‖u_tilde s‖ := fun s hs ↦ by
    obtain ⟨z, hz, hzy⟩ := h_src s hs
    have hmem_cb : extChartAt I q₀ (γ s) ∈ closedBall (extChartAt I q₀ q₀) (r / 2) := by
      rw [← hzy, (extChartAt I q₀).right_inv (hK_tar hz)]; exact hz
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin d, ‖u_tilde s i • chartField I q₀ (X i) (extChartAt I q₀ (γ s))‖
      _ ≤ ∑ _i : Fin d, ‖u_tilde s‖ * max M_X 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u_tilde s) i)
            ((hM_i i _ hmem_cb).trans ((le_max_left (M_i i) 0).trans ((Finset.single_le_sum
              (fun j _ ↦ le_max_right (M_i j) 0) (Finset.mem_univ i)).trans (le_max_left _ _))))
            (norm_nonneg _) (norm_nonneg _)
      _ ≤ C * ‖u_tilde s‖ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, C]
          have hM1 : 0 ≤ max M_X 1 := le_trans zero_le_one (le_max_right _ _)
          nlinarith [norm_nonneg (u_tilde s)]
  have hdist_lt : dist (extChartAt I q₀ (γ τ₁)) (extChartAt I q₀ q₀) < r / 2 := by
    rw [dist_eq_norm, heq, add_sub_cancel_left]
    have hnorm_iv : IntervalIntegrable (fun s ↦ C * ‖u_tilde s‖) volume 0 τ₁ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁_mem.1).mpr
        (hu_int.mono_set (Icc_subset_Icc_right hτ₁_mem.2)).norm).const_mul C
    calc ‖∫ s in (0 : ℝ)..τ₁, ∑ i : Fin d,
          u_tilde s i • chartField I q₀ (X i) (extChartAt I q₀ (γ s))‖
      _ ≤ ∫ s in (0 : ℝ)..τ₁, C * ‖u_tilde s‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hτ₁_mem.1
            (Eventually.of_forall fun s hs ↦ hnorm_le_C s ⟨hs.1.le, hs.2⟩) hnorm_iv
      _ = C * ∫ s in (0 : ℝ)..τ₁, ‖u_tilde s‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ C * controlLength t u_tilde := by
          gcongr; rw [controlLength_apply]
          exact intervalIntegral.integral_mono_interval le_rfl hτ₁_mem.1 hτ₁_mem.2
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr hu_int.norm)
      _ ≤ C * (r / (4 * C)) := mul_le_mul_of_nonneg_left (hlen.trans ht.2) hC.le
      _ = r / 4 := by field_simp [hC.ne']
      _ < r / 2 := by linarith [b.rOut_pos]
  obtain ⟨δ, hδ, hγV⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hγc τ₁ hτ₁_mem).preimage_mem_nhdsWithin (hV_open.mem_nhds ⟨(hK_O₁ hτ₁_K).2, hdist_lt⟩))
  have hle_sInf : min (t + 1) (τ₁ + δ) ≤ τ₁ := le_csInf hS_ne fun s hs ↦ by
    by_contra hlt; by_cases hle : s < τ₁
    · exact hs.2 (h_ico s ⟨hs.1.1, hle⟩)
    · have hd : dist s τ₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hle))]
        exact sub_lt_iff_lt_add'.mpr ((lt_of_not_ge hlt).trans_le (min_le_right _ _))
      exact hs.2 (hV_K (hγV ⟨hd, hs.1⟩))
  exact not_lt_of_ge hle_sInf (lt_min (by linarith [hτ₁_mem.2]) (by linarith))

end ControlledCurveTheory

section ControlledCurveFrameChange

open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace

private lemma mul_transpose_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ * A = 1) (w : Fin d → ℝ) : A *ᵥ (Aᵀ *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hA, Matrix.one_mulVec]

/-- Orthogonal matrices preserve the Euclidean norm under transpose multiplication. -/
theorem norm_frameChangeControl_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1)
    (w : EuclideanSpace ℝ (Fin d)) : ‖WithLp.toLp 2 (Aᵀ *ᵥ w.ofLp)‖ = ‖w‖ := by
  have hAt : (Aᵀ)ᵀ * Aᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hA
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAt,
    Matrix.one_mulVec]

/-- Length preservation under a pointwise orthogonal change of control frame along `γ`. -/
theorem controlLength_frameChange {M : Type*} {d : ℕ} {O : Set M}
    {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hR_orth : ∀ x ∈ O, (R x)ᵀ * R x = 1) {γ : ℝ → M} {t : ℝ} (ht : 0 ≤ t)
    (hγO : ∀ τ ∈ Icc (0 : ℝ) t, γ τ ∈ O) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    controlLength t (fun τ ↦ WithLp.toLp 2 ((R (γ τ))ᵀ *ᵥ (u τ).ofLp)) = controlLength t u := by
  simp only [controlLength_apply]
  exact intervalIntegral.integral_congr fun τ hτ ↦
    norm_frameChangeControl_eq (hR_orth (γ τ) (hγO τ (uIcc_of_le ht ▸ hτ))) (u τ)

private lemma aestronglyMeasurable_matrix_mulVec {d : ℕ} {a b : ℝ}
    {M_fn : ℝ → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, ContinuousOn (fun τ ↦ M_fn τ i j) (Icc a b))
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw : AEStronglyMeasurable w (volume.restrict (Icc a b))) :
    AEStronglyMeasurable (fun τ ↦ (WithLp.toLp 2 (M_fn τ *ᵥ (w τ).ofLp) :
      EuclideanSpace ℝ (Fin d))) (volume.restrict (Icc a b)) := by
  have heq : (fun τ ↦ (WithLp.toLp 2 (M_fn τ *ᵥ (w τ).ofLp) : EuclideanSpace ℝ (Fin d))) =
      fun τ ↦ ∑ i : Fin d, (∑ j : Fin d, M_fn τ i j * w τ j) •
        EuclideanSpace.single i (1 : ℝ) := funext fun τ ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    ((hM i j).aestronglyMeasurable measurableSet_Icc).mul
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
        |>.comp_aestronglyMeasurable hw)).smul_const _

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Frame-change equivalence for controlled curves: a curve `γ` lying in `O` is controlled by
`u` relative to `X` iff it is controlled by `τ ↦ (R (γ τ))ᵀ u(τ)` relative to
`frameChangeField X R`. -/
theorem isControlledCurve_frameChange {d : ℕ} {O : Set M}
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hR_orth : ∀ x ∈ O, (R x)ᵀ * R x = 1) {q₀ : M} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} {γ : ℝ → M} (hγO : ∀ τ ∈ Icc a b, γ τ ∈ O) :
    IsControlledCurve X q₀ u a b γ ↔
      IsControlledCurve (frameChangeField X R) q₀
        (fun τ ↦ WithLp.toLp 2 ((R (γ τ))ᵀ *ᵥ (u τ).ofLp)) a b γ := by
  let u' : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ WithLp.toLp 2 ((R (γ τ))ᵀ *ᵥ (u τ).ofLp)
  have hRe : ∀ i j, ContinuousOn (fun x ↦ R x i j) O := fun i j ↦ by
    let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (L.contMDiff.comp_contMDiffOn hR).continuousOn
  have hcontrol_eq : ∀ τ ∈ Icc a b,
      controlField (frameChangeField X R) (u' τ) (γ τ) = controlField X (u τ) (γ τ) := fun τ hτ ↦ by
    rw [controlField_apply, controlField_apply]
    simp only [frameChangeField_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    simpa only [Matrix.mulVec, dotProduct, u', PiLp.toLp_apply, mul_comm] using
      congrFun (mul_transpose_mulVec (hR_orth (γ τ) (hγO τ hτ)) (u τ).ofLp) i
  have hmemLp_iff : ContinuousOn γ (Icc a b) →
      (MemLp u 2 (volume.restrict (Icc a b)) ↔
        MemLp u' 2 (volume.restrict (Icc a b))) := fun hγc ↦ by
    have hR_cont : ∀ i j, ContinuousOn (fun τ ↦ R (γ τ) i j) (Icc a b) := fun i j ↦
      (hRe i j).comp hγc fun τ hτ ↦ hγO τ hτ
    have hnorm_ae : ∀ᵐ τ ∂volume.restrict (Icc a b), ‖u' τ‖ = ‖u τ‖ :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦
        norm_frameChangeControl_eq (hR_orth (γ τ) (hγO τ hτ)) (u τ))
    refine ⟨fun hu ↦ hu.norm.mono' (aestronglyMeasurable_matrix_mulVec (fun i j ↦ hR_cont j i)
      hu.aestronglyMeasurable) (hnorm_ae.mono fun _ h ↦ h.le), fun hu' ↦ ?_⟩
    have hae_eq : (fun τ ↦ (WithLp.toLp 2 (R (γ τ) *ᵥ (u' τ).ofLp) :
        EuclideanSpace ℝ (Fin d))) =ᵐ[volume.restrict (Icc a b)] u :=
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦ by
        ext i; simpa only [u', PiLp.toLp_apply] using
          congrFun (mul_transpose_mulVec (hR_orth (γ τ) (hγO τ hτ)) (u τ).ofLp) i)
    exact hu'.norm.mono'
      ((aestronglyMeasurable_matrix_mulVec hR_cont hu'.aestronglyMeasurable).congr hae_eq)
      (hnorm_ae.mono fun _ h ↦ h.symm.le)
  rw [isControlledCurve_iff, isControlledCurve_iff]
  constructor <;> rintro ⟨hab, hu, hq₀, hγc, heq⟩ <;>
    refine ⟨hab, by first | exact (hmemLp_iff hγc).mp hu | exact (hmemLp_iff hγc).mpr hu,
      hq₀, hγc, fun f hf s hs ↦ ?_⟩ <;> rw [heq f hf s hs] <;> congr 1 <;>
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  · exact congrArg (mvfderiv I f (γ τ))
      (hcontrol_eq τ ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩).symm
  · exact congrArg (mvfderiv I f (γ τ))
      (hcontrol_eq τ ⟨(uIcc_of_le hs.1 ▸ hτ).1, (uIcc_of_le hs.1 ▸ hτ).2.trans hs.2⟩)

end ControlledCurveFrameChange

/-! ### Adjoint pairing derivative, Hörmander condition, and singular controls -/

section AdjointAndHormander

section AdjointLiftTheory

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma mlieBracket_controlField_left [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (w : EuclideanSpace ℝ (Fin d)) (Y : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mlieBracket I (controlField X w) Y x =
      ∑ i : Fin d, w i • VectorField.mlieBracket I (X i) Y x := by
  classical
  have hcf : controlField X w = ∑ i : Fin d, (w i • X i) := by
    ext y; rw [controlField_apply, Finset.sum_apply]; rfl
  rw [hcf]
  suffices ∀ s : Finset (Fin d), VectorField.mlieBracket I (∑ i ∈ s, (w i • X i)) Y x =
      ∑ i ∈ s, w i • VectorField.mlieBracket I (X i) Y x from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [VectorField.mlieBracket_zero_left]
  | insert a s ha ih =>
    have hs_d : MDiffAt (T% (∑ i ∈ s, (w i • X i))) x := by
      rw [show (T% (∑ i ∈ s, (w i • X i))) = fun y ↦ ⟨y, ∑ i ∈ s, (w i • X i) y⟩ from
        funext fun y ↦ congrArg (TotalSpace.mk' E y) (Finset.sum_apply y s _)]
      exact (ContMDiffAt.sum_section (V := TangentSpace I) fun i _ ↦
        (hX i).const_smul_section x).mdifferentiableAt (by simp)
    rw [Finset.sum_insert ha, VectorField.mlieBracket_add_left
        (((hX a).const_smul_section x).mdifferentiableAt (by simp)) hs_d,
      VectorField.mlieBracket_const_smul_left ((hX a x).mdifferentiableAt (by simp)),
      Finset.sum_insert ha, ih]

private lemma cotangent_mlieBracket_controlField [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d))
    (Y : (x : M) → TangentSpace I x) {x : M} (hx : z.proj = x) :
    z.2 (VectorField.mlieBracket I (controlField X w) Y x) =
      ∑ i : Fin d, w i • z.2 (VectorField.mlieBracket I (X i) Y x) := by
  rcases z with ⟨p, φ⟩; dsimp only at hx; subst hx
  rw [mlieBracket_controlField_left hX, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.map_smul]

private lemma cotangent_apply_eq_zero_of_eq_zero {z : TauCeti.CotangentBundle I M}
    (hz : z.2 = 0) {x : M} (hx : z.proj = x) (v : TangentSpace I x) : z.2 v = 0 := by
  rcases z with ⟨p, φ⟩; dsimp only at hz hx; subst hx; rw [hz]; rfl

private lemma cotangent_eq_sum_of_proj {z : TauCeti.CotangentBundle I M} {p : M} (hp : z.proj = p)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → TangentSpace I p) :
    z.2 (∑ i, c i • v i) = ∑ i, c i • z.2 (v i) := by
  rcases z with ⟨x, φ⟩; dsimp only at hp; subst hp
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul φ _ _

private lemma cotangent_eq_zero_of_localFrame [IsManifold I ∞ M]
    (z : TauCeti.CotangentBundle I M) {x : M} (hx : z.proj = x)
    {b_E : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E}
    {e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)}
    [MemTrivializationAtlas e] [Trivialization.IsLinear ℝ e]
    (hx_base : x ∈ e.baseSet) (Y : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y)
    (hYx : ∀ k, Y k x = e.localFrame b_E k x)
    (hzero : ∀ k, z.2 (Y k x) = 0) : z.2 = 0 := by
  rcases z with ⟨p, φ⟩; dsimp only at hx; subst hx; ext v
  have hv_eq : v = ∑ k, b_E.repr (e.continuousLinearMapAt ℝ p v) k • Y k p :=
    (b_E.eq_sum_repr_continuousLinearMapAt_smul_localFrame hx_base v).trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [hYx k])
  change φ v = 0; rw [hv_eq, map_sum]
  simp only [map_smul, smul_eq_mul, hzero, mul_zero, Finset.sum_const_zero]

private lemma continuousOn_cotangent_apply [IsManifold I 1 M]
    {lam : ℝ → TauCeti.CotangentBundle I M} {q : ℝ → M} {a b : ℝ}
    (hcont : ContinuousOn lam (Icc a b)) (hproj : ∀ t ∈ Icc a b, (lam t).proj = q t)
    {Z : (x : M) → TangentSpace I x} (hZ : Continuous (T% Z)) :
    ContinuousOn (fun τ ↦ (lam τ).2 (Z (q τ))) (Icc a b) := by
  have hphi : ContinuousOn (fun τ ↦ (lam τ).2 (Z (lam τ).proj)) (Icc a b) := fun τ hτ ↦ by
    have hZ_c : ContinuousWithinAt (fun s ↦ (T% Z) (lam s).proj) (Icc a b) τ :=
      (hZ.comp (FiberBundle.continuous_proj _ _)).continuousAt.continuousWithinAt.comp
        (hcont τ hτ) (mapsTo_univ _ _)
    exact (continuous_snd.comp
      (Bundle.Trivial.homeomorphProd M ℝ).continuous).continuousAt.comp_continuousWithinAt
      ((hcont τ hτ).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hZ_c)
  exact hphi.congr fun τ hτ ↦ by rw [← hproj τ hτ]

/-- Adjoint pairing derivative: for any smooth vector field `Y`,
`t ↦ ⟨λ(t), Y(q(t))⟩` has derivative `⟨λ(t), [X_{u(t)}, Y](q(t))⟩` a.e. on `[a, b]`. -/
theorem ae_hasDerivAt_isAdjointLift [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam : IsAdjointLift X q u a b lam)
    {Y : (x : M) → TangentSpace I x} (hY : ContMDiff I I.tangent ∞ (T% Y)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (fun s ↦ (lam s).2 (Y (q s)))
      ((lam t).2 (VectorField.mlieBracket I (controlField X (u t)) Y (q t))) t := by
  rcases (isAdjointLift_def X q u a b lam).mp hlam with ⟨hab, hu, hproj, hcont, heq⟩
  have hint : IntegrableOn
      (fun τ ↦ (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Y (q τ))) (Icc a b) := by
    have hsum := integrableOn_sum_u_smul_continuousOn (hu.integrable one_le_two) fun i ↦
      continuousOn_cotangent_apply hcont hproj
        (VectorField.contMDiff_mlieBracket (hX i) hY).continuous
    refine hsum.congr ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun τ hτ ↦ ?_))
    exact (cotangent_mlieBracket_controlField hX (lam τ) (u τ) Y (hproj τ hτ)).symm
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hint).mpr (heq Y hY)).2

/-- Vanishing propagation for adjoint lifts: if `λ(t₀) = 0` at some `t₀ ∈ [a, b]`, then
`λ(t) = 0` for all `t ∈ [a, b]`. -/
theorem eqOn_zero_of_isAdjointLift_eq_zero [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam : IsAdjointLift X q u a b lam)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (h0 : (lam t₀).2 = 0) :
    ∀ t ∈ Icc a b, (lam t).2 = 0 := by
  rcases (isAdjointLift_def X q u a b lam).mp hlam with ⟨hab, hu, hproj, hcont, heq⟩
  have hq_cont : ContinuousOn q (Icc a b) :=
    ((FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).continuousOn.comp hcont
        (mapsTo_univ _ _)).congr fun t ht ↦ (hproj t ht).symm
  let b_E := Module.finBasis ℝ E
  let S : Set (Icc a b) := {t | (lam t.1).2 = 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨t₁, ht₁⟩ ht₁_S
    change (lam t₁).2 = 0 at ht₁_S
    set e := trivializationAt E (TangentSpace I) (q t₁)
    obtain ⟨Y, hY, hY_ev⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b_E
      (FiberBundle.mem_baseSet_trivializationAt' (q t₁))
    obtain ⟨W, hW_sub, hW_open, hqW⟩ := mem_nhds_iff.mp <| Filter.inter_mem
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
      (Filter.eventually_all.mpr hY_ev)
    obtain ⟨δ, hδ, hqδ⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hq_cont t₁ ht₁).preimage_mem_nhdsWithin (hW_open.mem_nhds hqW))
    set c : ℝ := max a (t₁ - δ / 2)
    set d' : ℝ := min b (t₁ + δ / 2)
    have ht₁_mem : t₁ ∈ Icc c d' := ⟨max_le ht₁.1 (by linarith), le_min ht₁.2 (by linarith)⟩
    have hcd_sub : Icc c d' ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hcd_W : ∀ τ ∈ Icc c d', q τ ∈ W := fun τ hτ ↦ hqδ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1, le_max_right a (t₁ - δ / 2)],
        by linarith [hτ.2, min_le_right b (t₁ + δ / 2)]⟩, hcd_sub hτ⟩
    have hcd_base : ∀ τ ∈ Icc c d', q τ ∈ e.baseSet := fun τ hτ ↦ (hW_sub (hcd_W τ hτ)).1
    let Z : Fin d → Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x :=
      fun i k ↦ VectorField.mlieBracket I (X i) (Y k)
    have hZ_sm : ∀ i k, ContMDiff I I.tangent ∞ (T% (Z i k)) := fun i k ↦
      VectorField.contMDiff_mlieBracket (hX i) (hY k)
    let coef : Fin d → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ → ℝ :=
      fun i k l τ ↦ b_E.repr (e.continuousLinearMapAt ℝ (q τ) (Z i k (q τ))) l
    have hcoef_cont : ∀ i k l, ContinuousOn (coef i k l) (Icc c d') := fun i k l ↦ by
      have hcont_e : ContinuousOn
          (fun τ ↦ (e (TotalSpace.mk' E (q τ) (Z i k (q τ)))).2) (Icc c d') :=
        continuous_snd.continuousOn.comp (e.continuousOn.comp
          ((hZ_sm i k).continuous.continuousOn.comp (hq_cont.mono hcd_sub) (mapsTo_univ _ _))
          fun τ hτ ↦ by rw [e.mem_source]; exact hcd_base τ hτ) (mapsTo_univ _ _)
      refine ((LinearMap.toContinuousLinearMap (b_E.coord l)).continuous.continuousOn.comp
        hcont_e (mapsTo_univ _ _)).congr fun τ hτ ↦ ?_
      dsimp only [coef, Function.comp_apply]
      rw [LinearMap.coe_toContinuousLinearMap', b_E.coord_apply,
        ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hcd_base τ hτ)]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_finset_sum_univ fun i ↦ continuousOn_finset_sum_univ fun k ↦
        continuousOn_finset_sum_univ fun l ↦ (hcoef_cont i k l).abs)
    have hC_nonneg : 0 ≤ C := by
      have h0 := hC t₁ ht₁_mem
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h0
      exact (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans h0
    have hcoef_le : ∀ i k l, ∀ τ ∈ Icc c d', |coef i k l τ| ≤ C := fun i k l τ hτ ↦ by
      have hC' := hC τ hτ
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hC'
      have h1 : |coef i k l τ| ≤ ∑ l', |coef i k l' τ| :=
        Finset.single_le_sum (f := fun l' ↦ |coef i k l' τ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
      have h2 : ∑ l', |coef i k l' τ| ≤ ∑ k', ∑ l', |coef i k' l' τ| :=
        Finset.single_le_sum (f := fun k' ↦ ∑ l', |coef i k' l' τ|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
      have h3 : ∑ k', ∑ l', |coef i k' l' τ| ≤ ∑ i', ∑ k', ∑ l', |coef i' k' l' τ| :=
        Finset.single_le_sum (f := fun i' ↦ ∑ k', ∑ l', |coef i' k' l' τ|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      exact h1.trans (h2.trans (h3.trans hC'))
    let ψ : ℝ → ℝ := fun τ ↦ ∑ k, |(lam τ).2 (Y k (q τ))|
    have hψ_cont : ContinuousOn ψ (Icc c d') := continuousOn_finset_sum_univ fun k ↦
      ((continuousOn_cotangent_apply hcont hproj (hY k).continuous).mono hcd_sub).abs
    have hlam_eq : ∀ k, ∀ τ ∈ Icc c d', (lam τ).2 (Y k (q τ)) =
        ∫ s in t₁..τ, (lam s).2 (VectorField.mlieBracket I (controlField X (u s)) (Y k) (q s)) :=
      fun k τ hτ ↦ by
        have hint_k : IntegrableOn (fun s ↦
            (lam s).2 (VectorField.mlieBracket I (controlField X (u s)) (Y k) (q s)))
            (Icc a b) := by
          have hsum := integrableOn_sum_u_smul_continuousOn (hu.integrable one_le_two) fun i ↦
            continuousOn_cotangent_apply hcont hproj (hZ_sm i k).continuous
          exact hsum.congr ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall fun s hs ↦
              (cotangent_mlieBracket_controlField hX (lam s) (u s) (Y k) (hproj s hs)).symm))
        have hint_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint_k
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hint_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht₁)))
          (hint_iv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ ht₁) (uIcc_of_le hab ▸ hcd_sub hτ)))
        have h2 := heq (Y k) (hY k) t₁ ht₁
        rw [cotangent_apply_eq_zero_of_eq_zero ht₁_S (hproj t₁ ht₁) _] at h2
        linarith [heq (Y k) (hY k) τ (hcd_sub hτ), hadj]
    let k_fn : ℝ → ℝ := fun s ↦ (Module.finrank ℝ E : ℝ) * C * ∑ i : Fin d, ‖u s i‖
    have hk_int : IntegrableOn k_fn (Icc c d') :=
      ((integrableOn_finset_sum_univ fun i ↦
        (integrableOn_coord (hu.integrable one_le_two) i).norm).mono_set hcd_sub).const_mul _
    have hk_nonneg : ∀ s, 0 ≤ k_fn s := fun s ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hstep_le : ∀ s ∈ Icc c d', ∀ k,
        |(lam s).2 (VectorField.mlieBracket I (controlField X (u s)) (Y k) (q s))| ≤
          (C * ∑ i : Fin d, ‖u s i‖) * ψ s := fun s hs k ↦ by
      rw [cotangent_mlieBracket_controlField hX (lam s) (u s) (Y k) (hproj s (hcd_sub hs))]
      calc |∑ i : Fin d, u s i • (lam s).2 (Z i k (q s))|
        _ ≤ ∑ i : Fin d, ‖u s i‖ * |(lam s).2 (Z i k (q s))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [smul_eq_mul, abs_mul, Real.norm_eq_abs])
        _ ≤ ∑ i : Fin d, ‖u s i‖ * (C * ψ s) := Finset.sum_le_sum fun i _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hdecomp : Z i k (q s) = ∑ l, coef i k l s • Y l (q s) :=
              (b_E.eq_sum_repr_continuousLinearMapAt_smul_localFrame (hcd_base s hs) _).trans
                (Finset.sum_congr rfl fun l _ ↦ by rw [(hW_sub (hcd_W s hs)).2 l])
            have hlam_s : (lam s).2 (Z i k (q s)) =
                ∑ l, coef i k l s • (lam s).2 (Y l (q s)) := by
              rw [hdecomp]
              exact cotangent_eq_sum_of_proj (hproj s (hcd_sub hs)) _ _
            rw [hlam_s]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ l, |coef i k l s • (lam s).2 (Y l (q s))|
              _ ≤ ∑ l, C * |(lam s).2 (Y l (q s))| := Finset.sum_le_sum fun l _ ↦ by
                  rw [smul_eq_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hcoef_le i k l s hs) (abs_nonneg _)
              _ = C * ψ s := by rw [← Finset.mul_sum]
        _ = (C * ∑ i : Fin d, ‖u s i‖) * ψ s := by rw [← Finset.sum_mul]; ring
    have hcd_le : c ≤ d' := ht₁_mem.1.trans ht₁_mem.2
    have hcu_iv : IntervalIntegrable (fun s ↦ (C * ∑ i : Fin d, ‖u s i‖) * ψ s) volume c d' :=
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hcd_le).mpr
        ((integrableOn_finset_sum_univ fun i ↦
          (integrableOn_coord (hu.integrable one_le_two) i).norm).mono_set
          hcd_sub)).const_mul C).mul_continuousOn (by rw [uIcc_of_le hcd_le]; exact hψ_cont)
    have hbound_dir : ∀ r₁ r₂, c ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d' →
        (∑ k, ‖∫ s in r₁..r₂, (lam s).2
            (VectorField.mlieBracket I (controlField X (u s)) (Y k) (q s))‖) ≤
          ∫ s in r₁..r₂, k_fn s * ψ s := fun r₁ r₂ hr₁ hle hr₂ ↦ by
      have hcu_r := hcu_iv.mono_set (uIcc_subset_uIcc (a₁ := r₁) (b₁ := r₂) (a₂ := c) (b₂ := d')
        (by rw [uIcc_of_le hcd_le]; exact ⟨hr₁, hle.trans hr₂⟩)
        (by rw [uIcc_of_le hcd_le]; exact ⟨hr₁.trans hle, hr₂⟩))
      calc ∑ k, ‖∫ s in r₁..r₂, (lam s).2
            (VectorField.mlieBracket I (controlField X (u s)) (Y k) (q s))‖
        _ ≤ ∑ _k, ∫ s in r₁..r₂, (C * ∑ i : Fin d, ‖u s i‖) * ψ s :=
            Finset.sum_le_sum fun k _ ↦ intervalIntegral.norm_integral_le_of_norm_le hle
              (Eventually.of_forall fun s hs ↦ by
                rw [Real.norm_eq_abs]
                exact hstep_le s ⟨hr₁.trans hs.1.le, hs.2.trans hr₂⟩ k) hcu_r
        _ = ∫ s in r₁..r₂, k_fn s * ψ s := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← intervalIntegral.integral_const_mul, k_fn]
            exact intervalIntegral.integral_congr fun s _ ↦ by ring
    have hψ_zero : ∀ τ ∈ Icc c d', ψ τ = 0 := fun τ hτ ↦ by
      refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rcases le_total t₁ τ with hle | hle
      · have hsub : Icc t₁ d' ⊆ Icc c d' := Icc_subset_Icc_left ht₁_mem.1
        simpa only [zero_mul] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0)
          (hψ_cont.mono hsub) (hk_int.mono_set hsub) (Eventually.of_forall hk_nonneg)
          (fun r hr ↦ by
            rw [zero_add]
            exact (Finset.sum_congr rfl fun k _ ↦ by
              rw [hlam_eq k r (hsub hr), Real.norm_eq_abs]).symm.trans_le
              (hbound_dir t₁ r ht₁_mem.1 hr.1 hr.2)) τ ⟨hle, hτ.2⟩
      · have hsub : Icc c t₁ ⊆ Icc c d' := Icc_subset_Icc_right ht₁_mem.2
        simpa only [zero_mul] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := 0)
          (hψ_cont.mono hsub) (hk_int.mono_set hsub) (Eventually.of_forall hk_nonneg)
          (fun r hr ↦ by
            rw [zero_add]
            exact (Finset.sum_congr rfl fun k _ ↦ by
              rw [hlam_eq k r (hsub hr), intervalIntegral.integral_symm, norm_neg,
                Real.norm_eq_abs]).symm.trans_le (hbound_dir r t₁ hr.1 hr.2 ht₁_mem.2))
          τ ⟨hτ.1, hle⟩
    refine ⟨Subtype.val ⁻¹' Ioo (t₁ - δ / 2) (t₁ + δ / 2), fun ⟨τ, hτ_ab⟩ hτ_oo ↦ ?_,
      isOpen_Ioo.preimage continuous_subtype_val, ⟨by linarith, by linarith⟩⟩
    have hτ_cd : τ ∈ Icc c d' := ⟨max_le hτ_ab.1 hτ_oo.1.le, le_min hτ_ab.2 hτ_oo.2.le⟩
    have hY_zero : ∀ k, (lam τ).2 (Y k (q τ)) = 0 := fun k ↦ abs_eq_zero.mp <| le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k)).trans (hψ_zero τ hτ_cd).le)
      (abs_nonneg _)
    exact cotangent_eq_zero_of_localFrame (lam τ) (hproj τ hτ_ab) (hcd_base τ hτ_cd) Y
      (fun k ↦ (hW_sub (hcd_W τ hτ_cd)).2 k) hY_zero
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨t₁, ht₁⟩ ht₁_ne
    change (lam t₁).2 ≠ 0 at ht₁_ne
    set e := trivializationAt E (TangentSpace I) (q t₁)
    obtain ⟨Y, hY, hY_ev⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b_E
      (FiberBundle.mem_baseSet_trivializationAt' (q t₁))
    have hk_ne : ∃ k, (lam t₁).2 (Y k (q t₁)) ≠ 0 := by
      by_contra h_all; push Not at h_all
      exact ht₁_ne (cotangent_eq_zero_of_localFrame (lam t₁) (hproj t₁ ht₁)
        (FiberBundle.mem_baseSet_trivializationAt' _) Y (fun k ↦ (hY_ev k).self_of_nhds) h_all)
    obtain ⟨k, hk⟩ := hk_ne
    refine ⟨{t : Icc a b | (lam t.1).2 (Y k (q t.1)) ≠ 0}, fun t ht h0t ↦ ?_,
      isOpen_ne.preimage (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_cotangent_apply hcont hproj (hY k).continuous)), hk⟩
    exact ht (cotangent_apply_eq_zero_of_eq_zero h0t (hproj t.1 t.2) (Y k (q t.1)))
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S = Set.univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨⟨t₀, ht₀⟩, h0⟩)
  intro t ht; exact Set.ext_iff.mp hS_univ ⟨t, ht⟩ |>.mpr trivial

end AdjointLiftTheory

section HormanderAndMultipliers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Inductive set of iterated Lie brackets of the generating vector fields `X₁, …, X_d`. -/
def iteratedLieSet {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) :
    ℕ → Set ((x : M) → TangentSpace I x)
  | 0 => Set.range X
  | k + 1 => iteratedLieSet X k ∪
      {W | ∃ i, ∃ V ∈ iteratedLieSet X k, W = VectorField.mlieBracket I (X i) V}

@[simp]
lemma iteratedLieSet_zero {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) :
    iteratedLieSet X 0 = Set.range X := by rfl

@[simp]
lemma iteratedLieSet_succ {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (k : ℕ) :
    iteratedLieSet X (k + 1) = iteratedLieSet X k ∪
      {W | ∃ i, ∃ V ∈ iteratedLieSet X k, W = VectorField.mlieBracket I (X i) V} := by rfl

/-- Lie algebra span `Lie(X₁, …, X_d)(p) ⊆ T_p M` generated by iterated brackets at `p`. -/
def iteratedLieSpan {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (p : M) :
    Submodule ℝ (TangentSpace I p) :=
  Submodule.span ℝ {v : TangentSpace I p | ∃ k, ∃ V ∈ iteratedLieSet X k, V p = v}

lemma iteratedLieSpan_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (p : M) :
    iteratedLieSpan X p =
      Submodule.span ℝ {v : TangentSpace I p | ∃ k, ∃ V ∈ iteratedLieSet X k, V p = v} := by rfl

/-- Hörmander bracket-generating condition:
`Lie{X₁, …, X_d}(p) = T_p M` for every `p ∈ M`. -/
def SatisfiesHormander {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) : Prop :=
  ∀ p : M, iteratedLieSpan X p = ⊤

lemma satisfiesHormander_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) :
    SatisfiesHormander X = ∀ p : M, iteratedLieSpan X p = ⊤ := by rfl

@[simp, grind =]
lemma satisfiesHormander_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) :
    SatisfiesHormander X ↔ ∀ p : M,
      Submodule.span ℝ {v : TangentSpace I p | ∃ k, ∃ V ∈ iteratedLieSet X k, V p = v} = ⊤ := by
  rfl

section MultiplierDefs

variable [IsManifold I 1 M]

/-- Pontryagin multiplier `(λ, λ₀)` along `(q, u)` on `[0, 1]`: `λ` is an adjoint lift and
`⟨λ(t), X_i(q(t))⟩ + λ₀ u_i(t) = 0` for a.e. `t ∈ [0, 1]`. -/
def IsPontryaginMultiplier {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (lam₀ : ℝ) : Prop :=
  IsAdjointLift X q u 0 1 lam ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ i : Fin d, (lam t).2 (X i (q t)) + lam₀ * u t i = 0

lemma isPontryaginMultiplier_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (lam₀ : ℝ) :
    IsPontryaginMultiplier X q u lam lam₀ = (IsAdjointLift X q u 0 1 lam ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ∀ i : Fin d, (lam t).2 (X i (q t)) + lam₀ * u t i = 0) := by rfl

@[simp, grind =]
lemma isPontryaginMultiplier_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (lam₀ : ℝ) :
    IsPontryaginMultiplier X q u lam lam₀ ↔ IsAdjointLift X q u 0 1 lam ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ∀ i : Fin d, (lam t).2 (X i (q t)) + lam₀ * u t i = 0 := by rfl

/-- Singular control predicate: `u` admits a nonzero abnormal adjoint lift along `q`. -/
def IsSingularControl {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ lam, IsAbnormalLift X q u lam

lemma isSingularControl_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSingularControl X q u = ∃ lam, IsAbnormalLift X q u lam := by rfl

@[simp, grind =]
lemma isSingularControl_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsSingularControl X q u ↔ ∃ lam, IsAbnormalLift X q u lam := by rfl

/-- Strictly singular control predicate: `u` is singular and
every Pontryagin multiplier `(λ, λ₀)` along `(q, u)` has `λ₀ = 0`. -/
def IsStrictlySingularControl {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsSingularControl X q u ∧ ∀ lam lam₀, IsPontryaginMultiplier X q u lam lam₀ → lam₀ = 0

lemma isStrictlySingularControl_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsStrictlySingularControl X q u = (IsSingularControl X q u ∧
      ∀ lam lam₀, IsPontryaginMultiplier X q u lam lam₀ → lam₀ = 0) := by rfl

@[simp, grind =]
lemma isStrictlySingularControl_iff {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (q : ℝ → M)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsStrictlySingularControl X q u ↔ IsSingularControl X q u ∧
      ∀ lam lam₀, IsPontryaginMultiplier X q u lam lam₀ → lam₀ = 0 := by rfl

end MultiplierDefs

/-- A Pontryagin multiplier with `λ₀ = 0` and `(λ(1)) ≠ 0` is equivalently an abnormal lift
along `(q, u)`. -/
theorem isPontryaginMultiplier_zero_iff_isAbnormalLift [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) {q : ℝ → M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M} :
    IsPontryaginMultiplier X q u lam 0 ∧ (lam 1).2 ≠ 0 ↔ IsAbnormalLift X q u lam := by
  rw [isPontryaginMultiplier_iff, isAbnormalLift_def]
  constructor
  · rintro ⟨⟨hlam, hae⟩, h1_ne⟩
    refine ⟨hlam, fun t ht h0 ↦ h1_ne (eqOn_zero_of_isAdjointLift_eq_zero hX hlam ht h0 1
      ⟨zero_le_one, le_rfl⟩), fun t ht i ↦ ?_⟩
    rcases (isAdjointLift_def X q u 0 1 lam).mp hlam with ⟨_, _, hproj, hcont, _⟩
    exact eqOn_zero_of_continuousOn_of_ae_zero zero_lt_one
      (continuousOn_cotangent_apply hcont hproj (hX i).continuous)
      (hae.mono fun τ hτ ↦ by simpa only [zero_mul, add_zero, Pi.zero_apply] using hτ i) t ht
  · rintro ⟨hlam, hne, hperp⟩
    exact ⟨⟨hlam, (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht i ↦ by
      rw [hperp t ht i, zero_mul, add_zero])⟩, hne 1 ⟨zero_le_one, le_rfl⟩⟩

end HormanderAndMultipliers

section EuclideanLinearization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time-dependent Jacobian `A(t) = ∑ i, u_i(t) Df(X_i)(q(t))` of the controlled ODE
along `(q, u)`. -/
def linearizedFlowOp {d : ℕ} (X : Fin d → F → F) (q : ℝ → F)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : F →L[ℝ] F :=
  ∑ i : Fin d, u t i • fderiv ℝ (X i) (q t)

lemma linearizedFlowOp_def {d : ℕ} (X : Fin d → F → F) (q : ℝ → F)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearizedFlowOp X q u t = ∑ i : Fin d, u t i • fderiv ℝ (X i) (q t) := by rfl

section EuclideanSol

variable [CompleteSpace F]

/-- Linearized state variation `y` on `[0, 1]` driven by `v` with initial state `y(0) = 0`. -/
def linearizedControlSol {d : ℕ} (X : Fin d → F → F) (q : ℝ → F)
    (u v : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ → F := by
  classical
  exact if h : ODE.IsCaratheodoryLipschitzOn
      (fun t y ↦ linearizedFlowOp X q u t y + ∑ i : Fin d, v t i • X i (q t)) 0 1
      (fun t ↦ ‖linearizedFlowOp X q u t‖)
    then h.forwardSol 0 else 0

/-- Linearized endpoint map `d_u F^1_{q₀}(v)` on `[0, 1]`. -/
def linearizedEndpoint {d : ℕ} (X : Fin d → F → F) (q : ℝ → F)
    (u v : ℝ → EuclideanSpace ℝ (Fin d)) : F :=
  linearizedControlSol X q u v 1

lemma linearizedEndpoint_def {d : ℕ} (X : Fin d → F → F) (q : ℝ → F)
    (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    linearizedEndpoint X q u v = linearizedControlSol X q u v 1 := by rfl

omit [CompleteSpace F] in
private lemma linearized_ode_hyp {d : ℕ} {X : Fin d → F → F} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    {q : ℝ → F} (hq : ContinuousOn q (Icc (0 : ℝ) 1)) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hv : MemLp v 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (linearizedFlowOp X q u) (volume.restrict (Icc (0 : ℝ) 1)) ∧
      IntegrableOn (fun t ↦ ‖linearizedFlowOp X q u t‖) (Icc (0 : ℝ) 1) ∧
      IntegrableOn (fun t ↦ ∑ i : Fin d, v t i • X i (q t)) (Icc (0 : ℝ) 1) ∧
      ODE.IsCaratheodoryLipschitzOn
        (fun t y ↦ linearizedFlowOp X q u t y + ∑ i : Fin d, v t i • X i (q t)) 0 1
        (fun t ↦ ‖linearizedFlowOp X q u t‖) := by
  have hA_int : IntegrableOn (linearizedFlowOp X q u) (Icc (0 : ℝ) 1) :=
    integrableOn_sum_u_smul_continuousOn (hu.integrable one_le_two) fun i ↦
      ((hX i).continuous_fderiv (by simp)).continuousOn.comp hq (mapsTo_univ _ _)
  have hg_int : IntegrableOn (fun t ↦ ∑ i : Fin d, v t i • X i (q t)) (Icc (0 : ℝ) 1) :=
    integrableOn_sum_u_smul_continuousOn (hv.integrable one_le_two) fun i ↦
      (hX i).continuous.continuousOn.comp hq (mapsTo_univ _ _)
  exact ⟨hA_int.aestronglyMeasurable, hA_int.norm, hg_int,
    ODE.isCaratheodoryLipschitzOn_linear zero_le_one hA_int.aestronglyMeasurable hA_int.norm hg_int⟩

/-- The linearized trajectory solves `y(t) = ∫₀ᵗ (A(s) y(s) + ∑ i v_i(s) X_i(q(s))) ds`
continuously on `[0, 1]`. -/
theorem linearizedControlSol_eq_add_intervalIntegral {d : ℕ} {X : Fin d → F → F}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) {q : ℝ → F} (hq : ContinuousOn q (Icc (0 : ℝ) 1))
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hv : MemLp v 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ContinuousOn (linearizedControlSol X q u v) (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, linearizedControlSol X q u v t =
        ∫ s in (0 : ℝ)..t,
          (linearizedFlowOp X q u s (linearizedControlSol X q u v s) +
            ∑ i : Fin d, v s i • X i (q s)) := by
  classical
  have h_ode := (linearized_ode_hyp hX hq hu hv).2.2.2
  simp only [linearizedControlSol, h_ode, ↓reduceDIte]
  refine ⟨h_ode.continuousOn_forwardSol 0, fun t ht ↦ ?_⟩
  simpa only [zero_add] using h_ode.forwardSol_eq_add_intervalIntegral 0 t ht

end EuclideanSol

end EuclideanLinearization

section EuclideanMultiplierBridge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On Euclidean space, any covector `(ℓ₁, λ₀)` orthogonal to the extended linearized endpoint map
induces a Pontryagin multiplier `(λ, λ₀)` with `λ(1) = ℓ₁`. -/
theorem isPontryaginMultiplier_of_orthogonal_linearizedEndpoint {d : ℕ} {X : Fin d → F → F}
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) {q₀ : F} {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → F}
    (hq : IsControlledCurve (I := 𝓘(ℝ, F)) X q₀ u 0 1 q) (ℓ₁ : F →L[ℝ] ℝ) (lam₀ : ℝ)
    (horth : ∀ v : ℝ → EuclideanSpace ℝ (Fin d), MemLp v 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      ℓ₁ (linearizedEndpoint X q u v) + lam₀ * ∫ τ in (0 : ℝ)..1, ⟪u τ, v τ⟫_ℝ = 0) :
    ∃ lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, F) F,
      IsPontryaginMultiplier (I := 𝓘(ℝ, F)) X q u lam lam₀ ∧ (lam 1).2 = ℓ₁ := by
  let X' : Fin d → (x : F) → TangentSpace 𝓘(ℝ, F) x :=
    fun i x ↦ (X i x : TangentSpace 𝓘(ℝ, F) x)
  have hq' : IsControlledCurve (I := 𝓘(ℝ, F)) X' q₀ u 0 1 q := hq
  rcases (isControlledCurve_iff (I := 𝓘(ℝ, F)) X' q₀ u 0 1 q).mp hq' with
    ⟨-, hu, hq0, hq_cont, hq_eq⟩
  have hX_md : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (T% (X' i)) := fun i ↦
    (contMDiff_vectorSpace_iff_contDiff (V := X' i)).mpr (hX i)
  have hq_vec_int : IntegrableOn (fun τ ↦ ∑ i : Fin d, u τ i • X i (q τ)) (Icc (0 : ℝ) 1) :=
    integrableOn_sum_u_smul_continuousOn (hu.integrable one_le_two) fun i ↦
      (hX i).continuous.continuousOn.comp hq_cont (mapsTo_univ _ _)
  have hq_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := q) zero_le_one hq_vec_int).mpr fun t ht ↦ by
      rw [hq0]; refine eq_of_forall_strongDual_eq fun ℓ ↦ ?_
      have hℓ_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hq_vec_int.mono_set (Icc_subset_Icc_right ht.2))
      rw [map_add, ← ℓ.intervalIntegral_comp_comm hℓ_int, hq_eq ℓ ℓ.contMDiff t ht]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [controlField_apply, TauCeti.mvfderiv_eq_fderiv_apply, ℓ.fderiv]
      rfl
  obtain ⟨hA_meas, hA_norm, -, _⟩ := linearized_ode_hyp hX hq_cont hu hu
  obtain ⟨p, hp_ac, hp1, hp_sol, hp_deriv, -⟩ := ODE.existsUnique_backwardAdjointSol
    zero_le_one hA_meas hA_norm integrableOn_zero ((InnerProductSpace.toDual ℝ F).symm ℓ₁)
  let lam : ℝ → TauCeti.CotangentBundle 𝓘(ℝ, F) F := fun t ↦
    TotalSpace.mk' (F →L[ℝ] ℝ) (q t) (InnerProductSpace.toDual ℝ F (p t))
  have hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1) := fun t₀ ht₀ ↦ by
    rw [continuousWithinAt_hom_bundle]
    refine ⟨hq_cont t₀ ht₀, ?_⟩
    have hcoord : (fun t ↦ ContinuousLinearMap.inCoordinates F (TangentSpace 𝓘(ℝ, F)) ℝ
        (Bundle.Trivial F ℝ) (lam t₀).1 (lam t).1 (lam t₀).1 (lam t).1 (lam t).2) =
        fun t ↦ InnerProductSpace.toDual ℝ F (p t) := by
      ext t v
      simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space, lam]
      change ((Bundle.Trivial.trivialization F ℝ).continuousLinearMapAt ℝ (q t) ∘SL
        (InnerProductSpace.toDual ℝ F (p t) ∘SL ContinuousLinearMap.id ℝ F)) v = ⟪p t, v⟫_ℝ
      rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
      simp [InnerProductSpace.toDual_apply_apply]
    rw [hcoord]
    have hp_cont : ContinuousOn p (Icc (0 : ℝ) 1) :=
      by simpa only [uIcc_of_le zero_le_one] using hp_ac.continuousOn
    exact (InnerProductSpace.toDual ℝ F).continuous.continuousWithinAt.comp
      (hp_cont t₀ ht₀) (mapsTo_univ _ _)
  have hlam_lift : IsAdjointLift (I := 𝓘(ℝ, F)) X' q u 0 1 lam := by
    rw [isAdjointLift_def]
    refine ⟨zero_le_one, hu, fun _ _ ↦ rfl, hlam_cont, fun Y hY t ht ↦ ?_⟩
    let Y₀ : F → F := fun x ↦ (Y x : F)
    have hY_cd : ContDiff ℝ ∞ Y₀ := contMDiff_vectorSpace_iff_contDiff.mp hY
    have hYq_ac : AbsolutelyContinuousOnInterval (fun s ↦ Y₀ (q s)) 0 1 :=
      hq_ac.1.comp_of_contDiffAt fun _ _ ↦ (hY_cd.of_le (by simp)).contDiffAt
    have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ ⟪p s, Y (q s)⟫_ℝ) 0 1 :=
      (hp_ac.prodMk hYq_ac).comp_of_contDiffAt fun _ _ ↦ (contDiff_inner (n := 1)).contDiffAt
    have hφ_int : IntegrableOn (fun τ ↦ (lam τ).2 (VectorField.mlieBracket 𝓘(ℝ, F)
        (controlField X' (u τ)) Y (q τ))) (Icc (0 : ℝ) 1) := by
      rw [show (fun τ ↦ (lam τ).2 (VectorField.mlieBracket 𝓘(ℝ, F)
            (controlField X' (u τ)) Y (q τ))) =
          fun τ ↦ ∑ i : Fin d, u τ i •
            (lam τ).2 (VectorField.mlieBracket 𝓘(ℝ, F) (X' i) Y (q τ)) by
        ext τ; rw [mlieBracket_controlField_left hX_md, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]]
      exact integrableOn_sum_u_smul_continuousOn (hu.integrable one_le_two) fun i ↦
        continuousOn_cotangent_apply hlam_cont (fun _ _ ↦ rfl)
          (VectorField.contMDiff_mlieBracket (hX_md i) hY).continuous
    have hφ_deriv : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt (fun s ↦ ⟪p s, Y (q s)⟫_ℝ)
        ((lam τ).2 (VectorField.mlieBracket 𝓘(ℝ, F) (controlField X' (u τ)) Y (q τ))) τ := by
      filter_upwards [hp_deriv, hq_ac.2] with τ hpt hqt
      have hYq_d : HasDerivAt (fun s ↦ Y₀ (q s))
          (fderiv ℝ Y₀ (q τ) (∑ i : Fin d, u τ i • X i (q τ))) τ :=
        (hY_cd.differentiable (by simp) (q τ)).hasFDerivAt.comp_hasDerivAt τ hqt
      refine (hpt.inner ℝ hYq_d).congr_deriv ?_
      simp only [sub_zero, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      have hlie : (VectorField.mlieBracket 𝓘(ℝ, F) (controlField X' (u τ)) Y (q τ) : F) =
          fderiv ℝ Y₀ (q τ) (∑ i : Fin d, u τ i • X i (q τ)) -
            linearizedFlowOp X q u τ (Y₀ (q τ)) := by
        rw [mlieBracket_controlField_left hX_md, linearizedFlowOp_def, sum_apply, map_sum]
        simp only [smul_apply, map_smul, VectorField.mlieBracket_eq_lieBracket]
        have hlb : ∀ i : Fin d, (VectorField.lieBracket ℝ (X' i) Y (q τ) : F) =
            fderiv ℝ Y₀ (q τ) (X i (q τ)) - fderiv ℝ (X i) (q τ) (Y₀ (q τ)) := fun i ↦
          congrFun (VectorField.lieBracket_eq (𝕜 := ℝ) (V := X i) (W := Y₀)) (q τ)
        change (∑ i : Fin d, (u τ i • (VectorField.lieBracket ℝ (X' i) Y (q τ) : F) : F)) = _
        rw [Finset.sum_congr rfl fun i _ ↦ congrArg (fun v : F ↦ u τ i • v) (hlb i)]
        simp only [smul_sub, Finset.sum_sub_distrib]
      change ⟪p τ, fderiv ℝ Y₀ (q τ) (∑ i : Fin d, u τ i • X i (q τ))⟫_ℝ +
          -⟪p τ, linearizedFlowOp X q u τ (Y₀ (q τ))⟫_ℝ =
        ⟪p τ, (VectorField.mlieBracket 𝓘(ℝ, F) (controlField X' (u τ)) Y (q τ) : F)⟫_ℝ
      rw [hlie, inner_sub_right]; abel
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hφ_int).mp ⟨hφ_ac, hφ_deriv⟩) t ht
  let g_lam : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    WithLp.toLp 2 (fun i : Fin d ↦ (lam t).2 (X' i (q t)))
  have hg_cont : ContinuousOn g_lam (Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_cotangent_apply hlam_cont (fun _ _ ↦ rfl) (hX_md i).continuous))
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hg_mem : MemLp g_lam 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hg_cont.aestronglyMeasurable measurableSet_Icc) M_g
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hM_g))
  let w : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ g_lam t + lam₀ • u t
  have hw_mem : MemLp w 2 (volume.restrict (Icc (0 : ℝ) 1)) := hg_mem.add (hu.const_smul lam₀)
  have hw_sq_int : IntervalIntegrable (fun τ ↦ ‖w τ‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq hw_mem.norm.aestronglyMeasurable).mp hw_mem.norm)
  have h1 := horth w hw_mem
  obtain ⟨hy_cont, hy_sol⟩ := linearizedControlSol_eq_add_intervalIntegral hX hq_cont hu hw_mem
  have hdual := ODE.inner_adjoint_sub_eq_integral zero_le_one hA_meas hA_norm
    (linearized_ode_hyp hX hq_cont hu hw_mem).2.2.1 integrableOn_zero hy_cont
    (by simpa only [uIcc_of_le zero_le_one] using hp_ac.continuousOn)
    (fun t ht ↦ by
      rw [hy_sol 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, zero_add]
      exact hy_sol t ht)
    (fun t ht ↦ by rw [hp1]; simpa only [add_zero] using hp_sol t ht)
  rw [hy_sol 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, inner_zero_right, sub_zero,
    ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := p 1), hp1,
    LinearIsometryEquiv.apply_symm_apply] at hdual
  have h_inner_int : ∀ {a b : ℝ → EuclideanSpace ℝ (Fin d)},
      MemLp a 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      MemLp b 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      IntervalIntegrable (fun τ ↦ ⟪a τ, b τ⟫_ℝ) volume 0 1 := fun {a b} ha hb ↦ by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
    refine ((((memLp_two_iff_integrable_sq ha.norm.aestronglyMeasurable).mp ha.norm).add
      ((memLp_two_iff_integrable_sq hb.norm.aestronglyMeasurable).mp hb.norm)).const_mul
      (1 / 2 : ℝ)).mono' (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪a τ, b τ⟫_ℝ| ≤ 1 / 2 * (‖a τ‖ ^ 2 + ‖b τ‖ ^ 2)
    nlinarith [abs_real_inner_le_norm (a τ) (b τ), sq_nonneg (‖a τ‖ - ‖b τ‖)]
  have hg_eq : (∫ τ in (0 : ℝ)..1,
        (⟪p τ, ∑ i : Fin d, w τ i • X i (q τ)⟫_ℝ -
          ⟪(0 : F), linearizedControlSol X q u w τ⟫_ℝ)) =
      ∫ τ in (0 : ℝ)..1, ⟪g_lam τ, w τ⟫_ℝ := intervalIntegral.integral_congr fun τ _ ↦ by
    simp only [inner_zero_left, sub_zero, inner_sum, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w τ i * ⟪p τ, X i (q τ)⟫_ℝ = w τ i * (InnerProductSpace.toDual ℝ F (p τ)) (X i (q τ))
    rw [InnerProductSpace.toDual_apply_apply]
  have hu_eq : lam₀ * ∫ τ in (0 : ℝ)..1, ⟪u τ, w τ⟫_ℝ =
      ∫ τ in (0 : ℝ)..1, ⟪(lam₀ • u) τ, w τ⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [Pi.smul_apply, real_inner_smul_left]
  rw [linearizedEndpoint_def, hdual, hg_eq, hu_eq,
    ← intervalIntegral.integral_add (h_inner_int hg_mem hw_mem)
      (h_inner_int (hu.const_smul lam₀) hw_mem)] at h1
  have hw_ae : (fun τ ↦ ‖w τ‖ ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hw_sq_int).mp
      (Eq.trans (intervalIntegral.integral_congr fun τ _ ↦ by
        rw [← real_inner_self_eq_norm_sq, ← inner_add_left]; rfl) h1)
  refine ⟨lam, ⟨hlam_lift, ?_⟩, ?_⟩
  · filter_upwards [hw_ae] with τ hτ i
    simpa only [w, g_lam, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
      PiLp.zero_apply] using
      congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hτ))) i
  · change InnerProductSpace.toDual ℝ F (p 1) = ℓ₁
    rw [hp1, LinearIsometryEquiv.apply_symm_apply]

end EuclideanMultiplierBridge

end AdjointAndHormander

end
end Papers.arxiv_2610_10813

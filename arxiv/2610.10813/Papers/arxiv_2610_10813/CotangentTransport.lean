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

public import Papers.arxiv_2610_10813.AdaptedChart
public import Papers.arxiv_2610_10813.AdaptedFrame
public import Papers.arxiv_2610_10813.TransportedFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cotangent Flow Transport and Crucial Vanishing (`arXiv:2610.10813`)

Formalization of cotangent transport along transported vector fields
(`cotangent_transportedField_eq`), transport of the Legendre quadratic form (`lem:transport`),
coordinate time-derivative vanishing (`eq:X1_identity`), and second-order vanishing of brackets
with `Y₀` along abnormal lifts (`eq:cruc_vanishing`) of Boarotto (*Strong Legendre regularity and
short-time analysis of abnormal curves*, `arXiv:2610.10813`), using standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 4.1 (`eq:cruc_vanishing`,
  `eq:X1_identity`) and Section 4.4 (`lem:transport`).
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

public section

/-! ### 1. Private local chart, frame, and bracket helpers -/

section Helpers

private lemma cotangent_eq_sum_of_proj {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {z : TauCeti.CotangentBundle I M} {p : M} (hp : z.proj = p)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → TangentSpace I p) :
    z.2 (∑ i, c i • v i) = ∑ i, c i * z.2 (v i) := by
  rcases z with ⟨x, φ⟩
  dsimp only at hp
  subst hp
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

private lemma continuousOn_cotangent_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {lam : ℝ → TauCeti.CotangentBundle I M} {q : ℝ → M}
    {a b : ℝ} (hcont : ContinuousOn lam (Icc a b))
    (hproj : ∀ t ∈ Icc a b, (lam t).proj = q t) {Z : (x : M) → TangentSpace I x}
    (hZ : Continuous (T% Z)) :
    ContinuousOn (fun τ ↦ (lam τ).2 (Z (q τ))) (Icc a b) := by
  have hphi : ContinuousOn (fun τ ↦ (lam τ).2 (Z (lam τ).proj)) (Icc a b) := fun τ hτ ↦ by
    have hZ_c : ContinuousWithinAt (fun s ↦ (T% Z) (lam s).proj) (Icc a b) τ :=
      (hZ.comp (FiberBundle.continuous_proj _ _)).continuousAt.continuousWithinAt.comp
        (hcont τ hτ) (mapsTo_univ _ _)
    exact (continuous_snd.comp
      (Bundle.Trivial.homeomorphProd M ℝ).continuous).continuousAt.comp_continuousWithinAt
      ((hcont τ hτ).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hZ_c)
  exact hphi.congr fun τ hτ ↦ by rw [← hproj τ hτ]

private lemma contDiffOn_chartField_local {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V : (x : M) → TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartField I x₀ V) (extChartAt I x₀).target := by
  rw [chartField_def]
  exact ((hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm (x := x₀)
    (n := ∞) (m := ∞) le_rfl).congr_mono (fun _ _ ↦ rfl)
    (by rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq])

private lemma chartField_eq_mfderiv_local {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (x₀ : M) (V : (x : M) → TangentSpace I x)
    {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    chartField I x₀ V (extChartAt I x₀ x) = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x (V x) := by
  rw [chartField_apply]
  exact VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv (I := I) (x := x₀) V hx
    (by rw [I.range_eq_univ]; exact Filter.univ_mem)

private lemma chartField_self_center {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] (x₀ : M) (V : (x : M) → TangentSpace I x) :
    chartField I x₀ V (extChartAt I x₀ x₀) = V x₀ := by
  rw [chartField_apply, ← VectorField.mpullbackWithin_univ (I := 𝓘(ℝ, E)) (I' := I),
    ← I.range_eq_univ]
  exact VectorField.mpullbackWithin_extChartAt_symm_self V x₀

private lemma chartField_localFrame_eventuallyEq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (x₀ : M) :
    let e := trivializationAt E (TangentSpace I) x₀
    let b_E := Module.finBasis ℝ E
    ∀ (E_k : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x),
      (∀ k, ∀ᶠ y in 𝓝 x₀, E_k k y = e.localFrame b_E k y) →
      ∀ k, chartField I x₀ (E_k k) =ᶠ[𝓝 (extChartAt I x₀ x₀)] fun _ ↦ b_E k := by
  intro e b_E E_k hE_ev k
  let κ := extChartAt I x₀
  have h1 : chartField I x₀ (fun y ↦ e.symm y (b_E k)) =ᶠ[𝓝 (κ x₀)] fun _ ↦ b_E k := by
    have hmp := VectorField.mpullbackWithin_extChartAt_symm_trivializationAt_symm_eventuallyEq
      (I := I) x₀ (b_E k)
    simpa only [I.range_eq_univ, nhdsWithin_univ, VectorField.mpullbackWithin_univ,
      ← chartField_def] using hmp
  have htend : Tendsto κ.symm (𝓝 (κ x₀)) (𝓝 x₀) := by
    have hc := (continuousOn_extChartAt_symm (I := I) x₀).continuousAt
      ((isOpen_extChartAt_target (I := I) x₀).mem_nhds (mem_extChartAt_target (I := I) x₀))
    simpa only [κ, extChartAt_to_inv] using hc.tendsto
  have hbase : ∀ᶠ y in 𝓝 x₀, y ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have h2 : ∀ᶠ z in 𝓝 (κ x₀),
      κ.symm z ∈ e.baseSet ∧ E_k k (κ.symm z) = e.localFrame b_E k (κ.symm z) :=
    htend.eventually (hbase.and (hE_ev k))
  filter_upwards [h1, h2] with z hz1 ⟨hz_base, hz_loc⟩
  rw [chartField_apply, VectorField.mpullback_apply, hz_loc,
    ← TauCeti.Manifold.symmL_basis_eq_localFrame b_E hz_base k, e.symmL_apply hz_base]
  simpa only [chartField_apply, VectorField.mpullback_apply] using hz1

private lemma localFrame_cotangent_decomp {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (x₀ : M) (E_k : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (W : (x : M) → TangentSpace I x) {x : M} (hx : x ∈ (extChartAt I x₀).source)
    (hEk : ∀ k, chartField I x₀ (E_k k) (extChartAt I x₀ x) = Module.finBasis ℝ E k) :
    W x = ∑ k, (Module.finBasis ℝ E).repr
      (chartField I x₀ W (extChartAt I x₀ x)) k • E_k k x := by
  let κ := extChartAt I x₀
  let b_E := Module.finBasis ℝ E
  obtain ⟨eL, heL⟩ := isInvertible_mfderiv_extChartAt (I := I) hx
  have h_ek_mfd : ∀ k, b_E k = mfderiv I 𝓘(ℝ, E) κ x (E_k k x) := fun k ↦
    (hEk k).symm.trans (chartField_eq_mfderiv_local x₀ (E_k k) hx)
  have hL : mfderiv I 𝓘(ℝ, E) κ x (W x) =
      mfderiv I 𝓘(ℝ, E) κ x (∑ k, b_E.repr (chartField I x₀ W (κ x)) k • E_k k x) := by
    rw [← chartField_eq_mfderiv_local x₀ W hx, map_sum]
    conv_lhs => rw [← b_E.sum_repr (chartField I x₀ W (κ x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← h_ek_mfd k]
    rfl
  have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E) κ x) := by
    rw [← heL]; exact eL.injective
  exact hinj hL

private lemma mdifferentiableAt_of_contDiffAt_chartField {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {q₀ : M} {V : (x : M) → TangentSpace I x} {x : M} (hx : x ∈ (extChartAt I q₀).source)
    (hV : ContDiffAt ℝ 1 (chartField I q₀ V) (extChartAt I q₀ x)) :
    MDiffAt (T% V) x := by
  let κ := extChartAt I q₀
  let e := trivializationAt E (TangentSpace I) q₀
  have : IsManifold I (1 + 1 : ℕ∞ω) M := IsManifold.of_le (n := ∞) (by simp)
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)
  have hx' : x ∈ (chartAt H q₀).source := by rwa [← extChartAt_source (I := I) q₀]
  have hmem : (T% V) x ∈ e.source := by simpa [e] using hx'
  have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% V) x := by
    rw [e.contMDiffAt_iff (f := T% V) (x₀ := x) hmem]
    refine ⟨contMDiffAt_id, ?_⟩
    have hcomp : ContMDiffAt I 𝓘(ℝ, E) 1 (fun y ↦ chartField I q₀ V (κ y)) x :=
      hV.contMDiffAt.comp x (contMDiffAt_extChartAt' (n := 1) hx')
    have hev : (fun y ↦ (e ((T% V) y)).2) =ᶠ[𝓝 x] fun y ↦ chartField I q₀ V (κ y) := by
      filter_upwards [(isOpen_extChartAt_source (I := I) q₀).mem_nhds hx] with y hy
      have hmp := (VectorField.mpullbackWithin_extChartAt_symm_apply (I := I) (x := q₀) V hy).symm
      rw [I.range_eq_univ, VectorField.mpullbackWithin_univ] at hmp
      change (e ((T% V) y)).2 = chartField I q₀ V (κ y)
      rw [chartField_apply]
      exact hmp
    exact hcomp.congr_of_eventuallyEq hev
  exact h1.mdifferentiableAt one_ne_zero

lemma chartFieldCoord_lieBracket_at {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {V W : (x : M) → TangentSpace I x} (q₀ : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (modelChartEquiv E).symm z ∈ (extChartAt I q₀).target)
    (hV : ContDiffAt ℝ 1 (chartFieldCoord I q₀ V) z)
    (hW : ContDiffAt ℝ 1 (chartFieldCoord I q₀ W) z) :
    VectorField.lieBracket ℝ (chartFieldCoord I q₀ V) (chartFieldCoord I q₀ W) z =
      chartFieldCoord I q₀ (VectorField.mlieBracket I V W) z := by
  let Φ := modelChartEquiv E
  let y : E := Φ.symm z
  have hV_cf : ContDiffAt ℝ 1 (chartField I q₀ V) y := by
    have h0 : chartField I q₀ V = (Φ.symm ∘ chartFieldCoord I q₀ V) ∘ Φ := by
      ext u
      dsimp only [Function.comp_apply, Φ]
      rw [chartFieldCoord_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [h0]
    exact (((Φ.symm.contDiff (𝕜 := ℝ)).contDiffAt.comp z hV).comp_of_eq y
      (Φ.contDiff (𝕜 := ℝ)).contDiffAt (mapsTo_univ _ _) (Φ.apply_symm_apply z))
  have hW_cf : ContDiffAt ℝ 1 (chartField I q₀ W) y := by
    have h0 : chartField I q₀ W = (Φ.symm ∘ chartFieldCoord I q₀ W) ∘ Φ := by
      ext u
      dsimp only [Function.comp_apply, Φ]
      rw [chartFieldCoord_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [h0]
    exact (((Φ.symm.contDiff (𝕜 := ℝ)).contDiffAt.comp z hW).comp_of_eq y
      (Φ.contDiff (𝕜 := ℝ)).contDiffAt (mapsTo_univ _ _) (Φ.apply_symm_apply z))
  have hV_diff : DifferentiableAt ℝ (chartField I q₀ V) y := hV_cf.differentiableAt one_ne_zero
  have hW_diff : DifferentiableAt ℝ (chartField I q₀ W) y := hW_cf.differentiableAt one_ne_zero
  have hV_md : MDiffAt (T% V) ((extChartAt I q₀).symm y) :=
    mdifferentiableAt_of_contDiffAt_chartField ((extChartAt I q₀).map_target hz)
      (by rwa [(extChartAt I q₀).right_inv hz])
  have hW_md : MDiffAt (T% W) ((extChartAt I q₀).symm y) :=
    mdifferentiableAt_of_contDiffAt_chartField ((extChartAt I q₀).map_target hz)
      (by rwa [(extChartAt I q₀).right_inv hz])
  have hfV : fderiv ℝ (chartFieldCoord I q₀ V) z =
      Φ.toContinuousLinearMap.comp
        ((fderiv ℝ (chartField I q₀ V) y).comp Φ.symm.toContinuousLinearMap) := by
    have h0 : chartFieldCoord I q₀ V = fun u ↦ Φ (chartField I q₀ V (Φ.symm u)) := by
      ext u; rw [chartFieldCoord_apply]
    rw [h0]; exact (Φ.hasFDerivAt.comp z (hV_diff.hasFDerivAt.comp z Φ.symm.hasFDerivAt)).fderiv
  have hfW : fderiv ℝ (chartFieldCoord I q₀ W) z =
      Φ.toContinuousLinearMap.comp
        ((fderiv ℝ (chartField I q₀ W) y).comp Φ.symm.toContinuousLinearMap) := by
    have h0 : chartFieldCoord I q₀ W = fun u ↦ Φ (chartField I q₀ W (Φ.symm u)) := by
      ext u; rw [chartFieldCoord_apply]
    rw [h0]; exact (Φ.hasFDerivAt.comp z (hW_diff.hasFDerivAt.comp z Φ.symm.hasFDerivAt)).fderiv
  have hlb_chart : VectorField.lieBracket ℝ (chartField I q₀ V) (chartField I q₀ W) y =
      chartField I q₀ (VectorField.mlieBracket I V W) y := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I q₀).symm y := by
      simpa only [I.range_eq_univ, contMDiffWithinAt_univ] using
        contMDiffWithinAt_extChartAt_symm_range q₀ hz
    have hmp := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
      hV_md hW_md hsymm_cd (by simp)
    rw [VectorField.mlieBracket_eq_lieBracket] at hmp
    have hch : ∀ U : (x : M) → TangentSpace I x,
        chartField I q₀ U = VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I q₀).symm U :=
      fun U ↦ funext fun _ ↦ chartField_apply I q₀ U _
    rw [hch V, hch W, hch (VectorField.mlieBracket I V W)]
    exact hmp.symm
  change fderiv ℝ (chartFieldCoord I q₀ W) z (chartFieldCoord I q₀ V z) -
      fderiv ℝ (chartFieldCoord I q₀ V) z (chartFieldCoord I q₀ W z) =
    chartFieldCoord I q₀ (VectorField.mlieBracket I V W) z
  rw [hfV, hfW]
  simp only [chartFieldCoord_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, Φ, y]
  rw [← map_sub (modelChartEquiv E)]
  change modelChartEquiv E (fderiv ℝ (chartField I q₀ W) y (chartField I q₀ V y) -
      fderiv ℝ (chartField I q₀ V) y (chartField I q₀ W y)) =
    modelChartEquiv E (chartField I q₀ (VectorField.mlieBracket I V W) y)
  rw [← (congrFun (VectorField.lieBracket_eq (𝕜 := ℝ)
    (V := chartField I q₀ V) (W := chartField I q₀ W)) y), hlb_chart]

private lemma eqOn_zero_of_eqOn_Ioo {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Icc a b)) (hzero : ∀ r ∈ Ioo a b, g r = 0) :
    ∀ r ∈ Icc a b, g r = 0 := by
  intro r hr
  rcases hr.1.eq_or_lt with h_eq | har
  · rw [← h_eq]
    have h_tend := (hcont a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    have h_zero : Tendsto g (𝓝[Ioo a b] a) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ (hzero s hs).symm)
    have : (𝓝[Ioo a b] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
      exact left_mem_Icc.mpr hab.le
    exact tendsto_nhds_unique h_tend h_zero
  · rcases hr.2.eq_or_lt with h_eq | hrb
    · rw [h_eq]
      have h_tend := (hcont b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
      have h_zero : Tendsto g (𝓝[Ioo a b] b) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ (hzero s hs).symm)
      have : (𝓝[Ioo a b] b).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
        exact right_mem_Icc.mpr hab.le
      exact tendsto_nhds_unique h_tend h_zero
    · exact hzero r ⟨har, hrb⟩

end Helpers

/-! ### 2. Cotangent flow transport, Legendre transport (`lem:transport`), `eq:cruc_vanishing` -/

section CotangentTransport

/-- **Flow transport along cotangent lift**: along a trajectory `q` controlled by the constant
drift `e₁` and an adjoint lift `lam` over `q`, the pairing
`t ↦ ⟨lam t, (flowOf Y₀ (τ - t))^* Z (q t)⟩` is constant on `[0, t₀]`. -/
theorem cotangent_transportedField_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (hd : 0 < d) {Y : Fin d → (x : M) → TangentSpace I x}
    (hY : ∀ i, ContMDiff I I.tangent ∞ (T% (Y i))) {q₀ : M} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {q : ℝ → M} (hq_ctrl : IsControlledCurve Y q₀ (fun _ ↦ e1Vec d) 0 t₀ q)
    {lam : ℝ → TauCeti.CotangentBundle I M}
    (hlam : IsAdjointLift Y q (fun _ ↦ e1Vec d) 0 t₀ lam)
    {Z : (x : M) → TangentSpace I x} (hZ : ContMDiff I I.tangent ∞ (T% Z))
    {τ : ℝ} (hτ : τ ∈ Icc 0 t₀)
    (hdom : ∀ s ∈ Icc 0 t₀, (τ - s, q s) ∈ TauCeti.flowDomain (Y ⟨0, hd⟩)) :
    ∀ t ∈ Icc 0 t₀,
      (lam t).2 (transportedField (Y ⟨0, hd⟩) Z t τ (q t)) = (lam τ).2 (Z (q τ)) := by
  let Y₀ := Y ⟨0, hd⟩
  let hY₀ := hY ⟨0, hd⟩
  let φ : ℝ → ℝ := fun s ↦ (lam s).2 (transportedField Y₀ Z s τ (q s))
  have hφ_τ : φ τ = (lam τ).2 (Z (q τ)) := by simp only [φ, transportedField_at_horizon]
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
    exact hφ_τ
  rcases (isAdjointLift_def Y q (fun _ ↦ e1Vec d) 0 t₀ lam).mp hlam with
    ⟨_, _, hproj, hlam_cont, hlam_eq⟩
  rcases (isControlledCurve_iff Y q₀ (fun _ ↦ e1Vec d) 0 t₀ q).mp hq_ctrl with
    ⟨_, _, _, hq_cont, _⟩
  let b_E := Module.finBasis ℝ E
  have h_local_prep : ∀ s₀ ∈ Icc 0 t₀,
      ∃ E_k : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ k, ContMDiff I I.tangent ∞ (T% (E_k k))) ∧
      (∀ k, chartField I (q s₀) (E_k k) =ᶠ[𝓝 (extChartAt I (q s₀) (q s₀))] fun _ ↦ b_E k) ∧
      ∃ δ > 0, ∀ s ∈ Icc 0 t₀, |s - s₀| < δ →
        q s ∈ (extChartAt I (q s₀)).source ∧
        ∀ k, chartField I (q s₀) (E_k k) (extChartAt I (q s₀) (q s)) = b_E k := by
    intro s₀ hs₀
    let x₀ := q s₀
    let κ := extChartAt I x₀
    let e := trivializationAt E (TangentSpace I) x₀
    obtain ⟨E_k, hE_sm, hE_ev⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b_E
      (FiberBundle.mem_baseSet_trivializationAt' x₀)
    have hE_cf := chartField_localFrame_eventuallyEq x₀ E_k hE_ev
    have h_ev_nhds : ∀ᶠ y in 𝓝 x₀,
        y ∈ κ.source ∧ ∀ k, chartField I x₀ (E_k k) (κ y) = b_E k := by
      refine Filter.Eventually.and
        ((isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source (I := I) x₀)) ?_
      have hc : ContinuousAt κ x₀ := (continuousOn_extChartAt (I := I) x₀).continuousAt
        ((isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source (I := I) x₀))
      exact Filter.eventually_all.mpr fun k ↦ hc.eventually (hE_cf k)
    obtain ⟨δ, hδ, hqδ⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hq_cont s₀ hs₀).preimage_mem_nhdsWithin h_ev_nhds)
    refine ⟨E_k, hE_sm, hE_cf, δ, hδ, fun s hs hdist ↦ hqδ ⟨?_, hs⟩⟩
    rwa [Metric.mem_ball, Real.dist_eq]
  have h_W_cd_at : ∀ s₀ ∈ Icc 0 t₀, ∃ J : Set ℝ, ∃ U : Set E, IsOpen J ∧ IsOpen U ∧
      τ - s₀ ∈ J ∧ extChartAt I (q s₀) (q s₀) ∈ U ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦
        chartField I (q s₀) (transportedField Y₀ Z 0 p.1) p.2) (J ×ˢ U) := fun s₀ hs₀ ↦ by
    let x₀ := q s₀
    let κ := extChartAt I x₀
    have hD_open : IsOpen ((univ ×ˢ κ.target) ∩
        ((fun p : ℝ × E ↦ (p.1, κ.symm p.2)) ⁻¹' TauCeti.flowDomain Y₀)) :=
      (continuousOn_fst.prodMk ((continuousOn_extChartAt_symm (I := I) x₀).comp
        (continuousOn_snd (s := univ ×ˢ κ.target)) (fun _ hp ↦ hp.2))).isOpen_inter_preimage
        (isOpen_univ.prod (isOpen_extChartAt_target (I := I) x₀))
        (TauCeti.isOpen_flowDomain (hY₀.of_le (by simp)))
    have h_pt_in : (τ - s₀, κ x₀) ∈ (univ ×ˢ κ.target) ∩
        ((fun p : ℝ × E ↦ (p.1, κ.symm p.2)) ⁻¹' TauCeti.flowDomain Y₀) := by
      refine ⟨⟨mem_univ _, mem_extChartAt_target (I := I) x₀⟩, ?_⟩
      change (τ - s₀, κ.symm (κ x₀)) ∈ TauCeti.flowDomain Y₀
      rw [κ.left_inv (mem_extChartAt_source (I := I) x₀)]
      exact hdom s₀ hs₀
    obtain ⟨J, U, hJ_open, hU_open, hτs₀, hκx₀, hJU⟩ := isOpen_prod_iff.mp hD_open _ _ h_pt_in
    exact ⟨J, U, hJ_open, hU_open, hτs₀, hκx₀, contDiffOn_chartField_transportedField
      (t := 0) hY₀ hZ x₀ hJ_open hU_open (fun z hz ↦ (hJU (mk_mem_prod hτs₀ hz)).1.2)
      (fun r hr z hz ↦ by
        simpa only [sub_zero] using show (r, κ.symm z) ∈ TauCeti.flowDomain (Y ⟨0, hd⟩) from
          (hJU (mk_mem_prod hr hz)).2)⟩
  have hφ_cont : ContinuousOn φ (Icc 0 t₀) := fun s₀ hs₀ ↦ by
    let x₀ := q s₀
    let κ := extChartAt I x₀
    obtain ⟨E_k, hE_sm, -, δ, hδ, h_near⟩ := h_local_prep s₀ hs₀
    obtain ⟨J, U, hJ_open, hU_open, hτs₀, hκx₀, hW_cd⟩ := h_W_cd_at s₀ hs₀
    have h_map_cont : ContinuousWithinAt (fun s ↦ (τ - s, κ (q s))) (Icc 0 t₀) s₀ :=
      (continuousWithinAt_const.sub continuousWithinAt_id).prodMk
        (((continuousOn_extChartAt (I := I) x₀).continuousAt
          ((isOpen_extChartAt_source (I := I) x₀).mem_nhds
            (mem_extChartAt_source (I := I) x₀))).comp_continuousWithinAt (hq_cont s₀ hs₀))
    have hW_cont : ContinuousWithinAt
        (fun s ↦ chartField I x₀ (transportedField Y₀ Z s τ) (κ (q s))) (Icc 0 t₀) s₀ := by
      have h0 : ∀ s, chartField I x₀ (transportedField Y₀ Z s τ) (κ (q s)) =
          chartField I x₀ (transportedField Y₀ Z 0 (τ - s)) (κ (q s)) := fun s ↦ by
        rw [show transportedField Y₀ Z s τ = transportedField Y₀ Z 0 (τ - s) from
          funext fun _ ↦ by simp [transportedField_apply]]
      simp_rw [h0]
      exact (hW_cd.continuousOn.continuousAt
        ((hJ_open.prod hU_open).mem_nhds ⟨hτs₀, hκx₀⟩)).comp_continuousWithinAt h_map_cont
    have hg_cont : ∀ k, ContinuousWithinAt (fun s ↦ (lam s).2 (E_k k (q s))) (Icc 0 t₀) s₀ :=
      fun k ↦ (continuousOn_cotangent_apply hlam_cont hproj (hE_sm k).continuous) s₀ hs₀
    have h_sum_cont : ContinuousWithinAt
        (fun s ↦ ∑ k, b_E.repr (chartField I x₀ (transportedField Y₀ Z s τ) (κ (q s))) k *
          (lam s).2 (E_k k (q s))) (Icc 0 t₀) s₀ :=
      tendsto_finsetSum Finset.univ fun k _ ↦
        ((LinearMap.toContinuousLinearMap
          (b_E.coord k)).continuous.continuousAt.comp_continuousWithinAt hW_cont).mul (hg_cont k)
    refine h_sum_cont.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ))] with s ⟨hs, hdist⟩
      obtain ⟨hq_src, hEk⟩ := h_near s hs
        (by simpa only [Metric.mem_ball, Real.dist_eq] using hdist)
      have hdec := localFrame_cotangent_decomp x₀ E_k (transportedField Y₀ Z s τ) hq_src hEk
      dsimp only [φ]
      conv_lhs => rw [hdec]
      exact cotangent_eq_sum_of_proj (hproj s hs) _ _
    · obtain ⟨hq_src, hEk⟩ := h_near s₀ hs₀ (by simpa using hδ)
      have hdec := localFrame_cotangent_decomp x₀ E_k (transportedField Y₀ Z s₀ τ) hq_src hEk
      dsimp only [φ]
      conv_lhs => rw [hdec]
      exact cotangent_eq_sum_of_proj (hproj s₀ hs₀) _ _
  have hφ_deriv : ∀ s₀ ∈ Ioo 0 t₀, HasDerivAt φ 0 s₀ := fun s₀ hs₀ ↦ by
    have hs₀_icc : s₀ ∈ Icc 0 t₀ := Ioo_subset_Icc_self hs₀
    let x₀ := q s₀
    let κ := extChartAt I x₀
    obtain ⟨E_k, hE_sm, h_ek_ev, δ₁, hδ₁, h_near⟩ := h_local_prep s₀ hs₀_icc
    let δ : ℝ := min δ₁ (min s₀ (t₀ - s₀))
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hs₀.1 (sub_pos.mpr hs₀.2))
    let c : ℝ := s₀ - δ / 2
    let e : ℝ := s₀ + δ / 2
    have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
    have hδ_le_s₀ : δ ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_rem : δ ≤ t₀ - s₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hca : 0 ≤ c := by dsimp [c]; linarith
    have hce : c ≤ e := by dsimp [c, e]; linarith
    have heb : e ≤ t₀ := by dsimp [e]; linarith
    have hsrc : ∀ s ∈ Icc c e, q s ∈ κ.source := fun s hs ↦ by
      have hs_dist : |s - s₀| < δ₁ := by
        rw [abs_lt]
        have ⟨hs1, hs2⟩ := hs
        dsimp [c, e] at hs1 hs2
        constructor <;> linarith
      exact (h_near s ⟨hca.trans hs.1, hs.2.trans heb⟩ hs_dist).1
    have hy_eq := extChartAt_controlledCurve_eq_add_integral hY x₀ hq_ctrl hca hce heb hsrc
    let y : ℝ → E := fun s ↦ κ (q s)
    have hy_cont : ContinuousOn y (Icc c e) :=
      (continuousOn_extChartAt x₀).comp (hq_cont.mono (Icc_subset_Icc hca heb)) hsrc
    let g_y : ℝ → E := fun r ↦ chartField I x₀ Y₀ (y r)
    have hg_y_cont : ContinuousOn g_y (Icc c e) :=
      (contDiffOn_chartField_local hY₀ x₀).continuousOn.comp hy_cont
        fun r hr ↦ κ.map_source (hsrc r hr)
    have hsum_y₀ : ∀ r, ∑ i : Fin d, e1Vec d i • chartField I x₀ (Y i) (y r) =
        chartField I x₀ Y₀ (y r) := fun r ↦ by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp only [e1Vec_def, hd, ↓reduceDIte, EuclideanSpace.single, PiLp.single_apply,
          ↓reduceIte, one_smul, Y₀]
      · intro i _ hi
        have h0 : e1Vec d i = 0 := by
          simp only [e1Vec_def, hd, ↓reduceDIte, EuclideanSpace.single, PiLp.single_apply]
          split_ifs with h
          · exact (hi h).elim
          · rfl
        rw [h0, zero_smul]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    have hs₀_ce : s₀ ∈ Ioo c e := by dsimp [c, e]; exact ⟨by linarith, by linarith⟩
    have hy_deriv : HasDerivAt y (chartField I x₀ Y₀ (y s₀)) s₀ := by
      have h_int : IntervalIntegrable g_y volume c s₀ :=
        (hg_y_cont.mono (Icc_subset_Icc_right hs₀_ce.2.le)).intervalIntegrable_of_Icc
          hs₀_ce.1.le
      have h_meas : StronglyMeasurableAtFilter g_y (𝓝 s₀) volume :=
        (hg_y_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s₀ hs₀_ce
      have h_at : ContinuousAt g_y s₀ :=
        (hg_y_cont s₀ (Ioo_subset_Icc_self hs₀_ce)).continuousAt
          (Icc_mem_nhds hs₀_ce.1 hs₀_ce.2)
      refine ((intervalIntegral.integral_hasDerivAt_right h_int h_meas h_at).const_add
        (y c)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs₀_ce.1 hs₀_ce.2] with s hs
      have h1 := hy_eq s (Ioo_subset_Icc_self hs)
      dsimp only [y]; rw [h1, add_right_inj]
      exact intervalIntegral.integral_congr fun r _ ↦ hsum_y₀ r
    let W_coord : ℝ → E → E := fun s z ↦ chartField I x₀ (transportedField Y₀ Z s τ) z
    obtain ⟨J, U, hJ_open, hU_open, hτs₀, hκx₀, hW_cd⟩ := h_W_cd_at s₀ hs₀_icc
    have hW_at : ContDiffAt ℝ ∞ (Function.uncurry W_coord) (s₀, y s₀) := by
      have hsub_cd : ContDiff ℝ ∞ (fun p : ℝ × E ↦ (τ - p.1, p.2)) :=
        (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
      refine (hW_cd.contDiffAt ((hJ_open.prod hU_open).mem_nhds ⟨hτs₀, hκx₀⟩) |>.comp (s₀, y s₀)
        hsub_cd.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_def, Function.uncurry, W_coord]
      rw [show transportedField Y₀ Z 0 (τ - p.1) = transportedField Y₀ Z p.1 τ from
        funext fun _ ↦ by simp [transportedField_apply]]
    have hW_diff : DifferentiableAt ℝ (Function.uncurry W_coord) (s₀, y s₀) :=
      hW_at.differentiableAt (by simp)
    let v_t : E := -VectorField.mlieBracket I Y₀ (transportedField Y₀ Z s₀ τ) x₀
    have hW_time : HasDerivAt (fun s ↦ W_coord s (y s₀)) v_t s₀ := by
      have ht0 := hasDerivAt_chartField_transportedField hY₀ hZ x₀ (t := 0) (τ := τ - s₀)
        (mem_extChartAt_target (I := I) x₀)
        (by simpa only [sub_zero, extChartAt_to_inv] using hdom s₀ hs₀_icc)
      have hsub : HasDerivAt (fun s : ℝ ↦ τ - s) (-1) s₀ := (hasDerivAt_id s₀).const_sub τ
      have hcomp := ht0.scomp s₀ hsub
      have heq_fn : (fun s ↦ chartField I x₀ (transportedField Y₀ Z 0 s) (κ x₀)) ∘
          (fun s ↦ τ - s) = fun s ↦ W_coord s (y s₀) := funext fun s ↦ by
        dsimp only [Function.comp_def, W_coord, y]
        rw [show transportedField Y₀ Z 0 (τ - s) = transportedField Y₀ Z s τ from
          funext fun _ ↦ by simp [transportedField_apply]]
      rw [heq_fn, neg_one_smul] at hcomp
      refine hcomp.congr_deriv ?_
      rw [show transportedField Y₀ Z 0 (τ - s₀) = transportedField Y₀ Z s₀ τ from
        funext fun _ ↦ by simp [transportedField_apply], chartField_self_center]
      rfl
    have hW_fd10 : fderiv ℝ (Function.uncurry W_coord) (s₀, y s₀) (1, (0 : E)) = v_t := by
      have h1 : HasDerivAt (Function.uncurry W_coord ∘ fun s ↦ (s, y s₀))
          (fderiv ℝ (Function.uncurry W_coord) (s₀, y s₀) (1, (0 : E))) s₀ :=
        hW_diff.hasFDerivAt.comp_hasDerivAt s₀
          (HasDerivAt.prodMk (hasDerivAt_id' s₀) (hasDerivAt_const s₀ (y s₀)))
      exact h1.unique hW_time
    have hW_fd0v : ∀ v : E, fderiv ℝ (Function.uncurry W_coord) (s₀, y s₀) (0, v) =
        fderiv ℝ (W_coord s₀) (y s₀) v := fun v ↦ by
      have h1 : HasFDerivAt (W_coord s₀)
          ((fderiv ℝ (Function.uncurry W_coord) (s₀, y s₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ E)) (y s₀) :=
        hW_diff.hasFDerivAt.comp (y s₀)
          (HasFDerivAt.prodMk (hasFDerivAt_const s₀ (y s₀)) (hasFDerivAt_id _))
      have h2 : DifferentiableAt ℝ (W_coord s₀) (y s₀) := h1.differentiableAt
      exact (DFunLike.congr_fun (h2.hasFDerivAt.unique h1) v).symm
    have hWy_deriv : HasDerivAt (fun s ↦ W_coord s (y s))
        (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀))) s₀ := by
      have h1 := hW_diff.hasFDerivAt.comp_hasDerivAt s₀
        (HasDerivAt.prodMk (hasDerivAt_id' s₀) hy_deriv)
      have hsplit : (1, chartField I x₀ Y₀ (y s₀)) =
          ((1 : ℝ), (0 : E)) + (0, chartField I x₀ Y₀ (y s₀)) := by
        ext
        · simp
        · exact (zero_add _).symm
      have hlb := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm (I := I)
        Y₀ (transportedField Y₀ Z s₀ τ) univ x₀
      simp only [Set.preimage_univ, Set.univ_inter, I.range_eq_univ,
        VectorField.mlieBracketWithin_univ, VectorField.mpullbackWithin_univ, ← chartField_def,
        VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq] at hlb
      have hlb_E : fderiv ℝ (W_coord s₀) (y s₀) (chartField I x₀ Y₀ (y s₀)) -
          fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀)) = -v_t := by
        have h_neg :
            (VectorField.mlieBracket I Y₀ (transportedField Y₀ Z s₀ τ) x₀ : E) = -v_t := by
          change (VectorField.mlieBracket I Y₀ (transportedField Y₀ Z s₀ τ) x₀ : E) =
            -(-(VectorField.mlieBracket I Y₀ (transportedField Y₀ Z s₀ τ) x₀ : E))
          exact (neg_neg _).symm
        rw [← h_neg]
        exact hlb
      refine h1.congr_deriv ?_
      change fderiv ℝ (Function.uncurry W_coord) (s₀, y s₀) (1, chartField I x₀ Y₀ (y s₀)) = _
      rw [hsplit, map_add, hW_fd10, hW_fd0v, sub_eq_iff_eq_add.mp hlb_E, add_neg_cancel_left]
    let c_k : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun k s ↦ b_E.repr (W_coord s (y s)) k
    let c_k' : Fin (Module.finrank ℝ E) → ℝ :=
      fun k ↦ b_E.repr (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀))) k
    have hc_deriv : ∀ k, HasDerivAt (c_k k) (c_k' k) s₀ := fun k ↦
      (LinearMap.toContinuousLinearMap (b_E.coord k)).hasFDerivAt.comp_hasDerivAt s₀ hWy_deriv
    let g_k : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun k s ↦ (lam s).2 (E_k k (q s))
    let g_k' : Fin (Module.finrank ℝ E) → ℝ :=
      fun k ↦ (lam s₀).2 (VectorField.mlieBracket I Y₀ (E_k k) x₀)
    have hg_deriv : ∀ k, HasDerivAt (g_k k) (g_k' k) s₀ := fun k ↦ by
      let f_k : ℝ → ℝ := fun r ↦ (lam r).2 (VectorField.mlieBracket I Y₀ (E_k k) (q r))
      have hf_cont : ContinuousOn f_k (Icc 0 t₀) := continuousOn_cotangent_apply hlam_cont hproj
        (VectorField.contMDiff_mlieBracket hY₀ (hE_sm k)).continuous
      have h_int : IntervalIntegrable f_k volume 0 s₀ :=
        (hf_cont.mono (Icc_subset_Icc_right hs₀.2.le)).intervalIntegrable_of_Icc hs₀.1.le
      have h_meas : StronglyMeasurableAtFilter f_k (𝓝 s₀) volume :=
        (hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s₀ hs₀
      have h_at : ContinuousAt f_k s₀ :=
        (hf_cont s₀ hs₀_icc).continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
      refine ((intervalIntegral.integral_hasDerivAt_right h_int h_meas h_at).const_add
        (g_k k 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
      have h_lam := hlam_eq (E_k k) (hE_sm k) s (Ioo_subset_Icc_self hs)
      have he1 : controlField Y (e1Vec d) = Y₀ := funext fun x ↦ by
        simp only [e1Vec_def, hd, ↓reduceDIte, controlField_single]
        rfl
      dsimp only [g_k]; rw [h_lam, add_right_inj, he1]
    have h_canc : ∑ k, (c_k' k * g_k k s₀ + c_k k s₀ * g_k' k) = 0 := by
      have h_ek_val : ∀ j, E_k j x₀ = b_E j := fun j ↦
        (chartField_self_center x₀ (E_k j)).symm.trans (h_ek_ev j).self_of_nhds
      have h_br_ek : ∀ j, (VectorField.mlieBracket I Y₀ (E_k j) x₀ : E) =
          -fderiv ℝ (chartField I x₀ Y₀) (y s₀) (b_E j) := fun j ↦ by
        have hlb := VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm (I := I)
          Y₀ (E_k j) univ x₀
        simp only [Set.preimage_univ, Set.univ_inter, I.range_eq_univ,
          VectorField.mlieBracketWithin_univ, VectorField.mpullbackWithin_univ, ← chartField_def,
          VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq] at hlb
        have hfd0 : fderiv ℝ (chartField I x₀ (E_k j)) (κ x₀) = 0 :=
          (h_ek_ev j).fderiv_eq.trans (by ext; simp)
        change fderiv ℝ (chartField I x₀ (E_k j)) (κ x₀) (chartField I x₀ Y₀ (κ x₀)) -
            fderiv ℝ (chartField I x₀ Y₀) (κ x₀) (chartField I x₀ (E_k j) (κ x₀)) =
            (VectorField.mlieBracket I Y₀ (E_k j) x₀ : E) at hlb
        rw [← hlb, hfd0, zero_apply, (h_ek_ev j).self_of_nhds, zero_sub]
      have hlam_sum : ∀ (a : Fin (Module.finrank ℝ E) → ℝ)
          (v : Fin (Module.finrank ℝ E) → TangentSpace I x₀),
          ∑ k, a k * (lam s₀).2 (v k) = (lam s₀).2 (∑ k, a k • v k) := fun a v ↦
        (cotangent_eq_sum_of_proj (hproj s₀ hs₀_icc) a v).symm
      have hlam_neg : ∀ v : TangentSpace I x₀, (lam s₀).2 (-v) = -((lam s₀).2 v) := fun v ↦ by
        have hp := hproj s₀ hs₀_icc
        rcases hlam0 : lam s₀ with ⟨p, ψ⟩
        have hp' : p = x₀ := by simpa only [hlam0] using hp
        subst hp'
        exact ψ.map_neg v
      have h1_sum : ∑ k, c_k' k * g_k k s₀ =
          (lam s₀).2 (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀))) := by
        calc ∑ k, c_k' k * g_k k s₀
          _ = (lam s₀).2 (∑ k, c_k' k • E_k k x₀) := hlam_sum c_k' (fun k ↦ E_k k x₀)
          _ = (lam s₀).2 (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀))) := by
              congr 1; simp_rw [h_ek_val]
              exact b_E.sum_repr (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀)))
      have h2_sum : ∑ k, c_k k s₀ * g_k' k =
          -((lam s₀).2 (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀)))) := by
        have h_eq_E : ∑ k, c_k k s₀ • fderiv ℝ (chartField I x₀ Y₀) (y s₀) (b_E k) =
            fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀)) := by
          simp_rw [← map_smul, ← map_sum]
          exact congrArg (fderiv ℝ (chartField I x₀ Y₀) (y s₀)) (b_E.sum_repr (W_coord s₀ (y s₀)))
        calc ∑ k, c_k k s₀ * g_k' k
          _ = ∑ k, c_k k s₀ * -((lam s₀).2 (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (b_E k))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [g_k']
              rw [h_br_ek k]
              exact congrArg (c_k k s₀ * ·) (hlam_neg _)
          _ = -∑ k, c_k k s₀ * (lam s₀).2 (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (b_E k)) := by
              simp only [mul_neg, Finset.sum_neg_distrib]
          _ = -((lam s₀).2 (∑ k, c_k k s₀ • fderiv ℝ (chartField I x₀ Y₀) (y s₀) (b_E k))) := by
              congr 1; exact hlam_sum (fun k ↦ c_k k s₀) _
          _ = -((lam s₀).2 (fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀)))) := by
              have h_eq_proj : (∑ k, c_k k s₀ • fderiv ℝ (chartField I x₀ Y₀) (y s₀) (b_E k) :
                  TangentSpace I (lam s₀).proj) =
                  fderiv ℝ (chartField I x₀ Y₀) (y s₀) (W_coord s₀ (y s₀)) := h_eq_E
              exact congrArg (fun z ↦ -((lam s₀).2 z)) h_eq_proj
      rw [Finset.sum_add_distrib, h1_sum, h2_sum, add_neg_cancel]
    have hsum_deriv : HasDerivAt (fun s ↦ ∑ k, c_k k s * g_k k s) 0 s₀ := by
      rw [← h_canc]
      exact HasDerivAt.fun_sum fun k _ ↦ (hc_deriv k).mul (hg_deriv k)
    refine hsum_deriv.congr_of_eventuallyEq ?_
    filter_upwards [inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2) (Metric.ball_mem_nhds s₀ hδ₁)]
      with s ⟨hs_oo, hdist⟩
    have hs := Ioo_subset_Icc_self hs_oo
    obtain ⟨hq_src, hEk⟩ := h_near s hs
      (by simpa only [Metric.mem_ball, Real.dist_eq] using hdist)
    have hdec := localFrame_cotangent_decomp x₀ E_k (transportedField Y₀ Z s τ) hq_src hEk
    dsimp only [φ]
    conv_lhs => rw [hdec]
    exact cotangent_eq_sum_of_proj (hproj s hs) _ _
  intro t ht
  rcases lt_trichotomy t τ with hlt | rfl | hgt
  · have h_mvt := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hlt
      (hφ_cont.mono (Icc_subset_Icc ht.1 hτ.2))
      (fun s hs ↦ hφ_deriv s ⟨ht.1.trans_lt hs.1, hs.2.trans_le hτ.2⟩)
    obtain ⟨c, -, hc⟩ := h_mvt
    have : φ τ - φ t = 0 := by
      have hd : τ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hd] at hc
      linarith
    linarith
  · exact hφ_τ
  · have h_mvt := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hgt
      (hφ_cont.mono (Icc_subset_Icc hτ.1 ht.2))
      (fun s hs ↦ hφ_deriv s ⟨hτ.1.trans_lt hs.1, hs.2.trans_le ht.2⟩)
    obtain ⟨c, -, hc⟩ := h_mvt
    have : φ t - φ τ = 0 := by
      have hd : t - τ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hd] at hc
      linarith
    linarith

/-- Near any point in `flowDomain Y₀`, the Lie bracket of transported fields agrees with the
transport of their Lie bracket. -/
theorem transportedField_mlieBracket_eventuallyEq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {Y₀ V W : (x : M) → TangentSpace I x} (hY₀ : ContMDiff I I.tangent ∞ (T% Y₀))
    (hV : ContMDiff I I.tangent ∞ (T% V)) (hW : ContMDiff I I.tangent ∞ (T% W))
    {t τ : ℝ} {x : M} (htau : (τ - t, x) ∈ TauCeti.flowDomain Y₀) :
    VectorField.mlieBracket I (transportedField Y₀ V t τ) (transportedField Y₀ W t τ)
      =ᶠ[𝓝 x] transportedField Y₀ (VectorField.mlieBracket I V W) t τ := by
  have hopen := TauCeti.isOpen_flowDomain (hY₀.of_le (by simp))
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
    (hopen.mem_nhds htau)] with y hy
  exact (transportedField_mlieBracket hY₀ hV hW hy).symm

/-- Near any point in `flowDomain Y₀`, `transportedField Y₀ Y₀ t τ` agrees with `Y₀`. -/
theorem transportedField_self_eventuallyEq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {Y₀ : (x : M) → TangentSpace I x} (hY₀ : ContMDiff I I.tangent ∞ (T% Y₀))
    {t τ : ℝ} {x : M} (htau : (τ - t, x) ∈ TauCeti.flowDomain Y₀) :
    transportedField Y₀ Y₀ t τ =ᶠ[𝓝 x] Y₀ := by
  have hopen := TauCeti.isOpen_flowDomain (hY₀.of_le (by simp))
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
    (hopen.mem_nhds htau)] with y hy
  exact transportedField_self hY₀ hy

/-- Near any point in `flowDomain Y₀`, `[Y₀, transportedField Y₀ V t τ]` agrees with
`transportedField Y₀ [Y₀, V] t τ`. -/
theorem transportedField_mlieBracket_self_left_eventuallyEq {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] {Y₀ V : (x : M) → TangentSpace I x}
    (hY₀ : ContMDiff I I.tangent ∞ (T% Y₀)) (hV : ContMDiff I I.tangent ∞ (T% V))
    {t τ : ℝ} {x : M} (htau : (τ - t, x) ∈ TauCeti.flowDomain Y₀) :
    VectorField.mlieBracket I Y₀ (transportedField Y₀ V t τ) =ᶠ[𝓝 x]
      transportedField Y₀ (VectorField.mlieBracket I Y₀ V) t τ := by
  have hopen := TauCeti.isOpen_flowDomain (hY₀.of_le (by simp))
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
    (hopen.mem_nhds htau)] with y hy
  exact ((transportedField_self_eventuallyEq hY₀ hy).symm.mlieBracket_vectorField_eq
    (EventuallyEq.rfl : transportedField Y₀ V t τ =ᶠ[𝓝 y]
      transportedField Y₀ V t τ)).trans (transportedField_mlieBracket hY₀ hY₀ hV hy).symm

end CotangentTransport

namespace AdaptedNormalization

open AdaptedNormalization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

private lemma hY₀_cd (A : AdaptedNormalization X q₀ u q lam c) :
    ContMDiff I I.tangent ∞ (T% A.Y₀) := by
  rw [Y₀_def]
  exact A.hY_cd ⟨0, A.hd_pos⟩

private lemma contMDiff_controlField_adapted (A : AdaptedNormalization X q₀ u q lam c)
    (w : EuclideanSpace ℝ (Fin d)) :
    ContMDiff I I.tangent ∞ (T% (controlField A.Y w)) := fun x ↦ by
  rw [show (T% (controlField A.Y w)) = T% (fun y ↦ ∑ i : Fin d, (w i • A.Y i) y) from
    funext fun y ↦ by simp [controlField_apply]]
  exact ContMDiffAt.sum_section fun i _ ↦ (A.hY_cd i).const_smul_section x

/-- Transport of any smooth vector field `Z` along `A.Y₀` paired with `lam`. -/
theorem lam_transportedField_eq (A : AdaptedNormalization X q₀ u q lam c)
    {Z : (x : M) → TangentSpace I x} (hZ : ContMDiff I I.tangent ∞ (T% Z))
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) :
    (lam t).2 (transportedField A.Y₀ Z t τ (q t)) = (lam τ).2 (Z (q τ)) := by
  rw [Y₀_def]
  exact cotangent_transportedField_eq A.hd_pos A.hY_cd A.ht₀_pos.le A.hq_ctrl A.hlam_lift hZ hτ
    (fun s hs ↦ (A.hq_flow τ hτ s hs).1) t ht

/-- First-order vanishing of transported frame fields paired with `lam t`. -/
theorem lam_transportedField_eq_zero (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) (i : Fin d) :
    (lam t).2 (transportedField A.Y₀ (A.Y i) t τ (q t)) = 0 := by
  rw [A.lam_transportedField_eq (A.hY_cd i) ht hτ, A.hlam_perp τ hτ i]

/-- Transported Goh condition: `⟨λ(t), [X^τ_i, X^τ_j](q(t))⟩ = 0` for `t, τ ∈ [0, t₀]`. -/
theorem lam_transported_mlieBracket_eq_zero (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) (i j : Fin d) :
    (lam t).2 (VectorField.mlieBracket I (transportedField A.Y₀ (A.Y i) t τ)
      (transportedField A.Y₀ (A.Y j) t τ) (q t)) = 0 := by
  rw [(transportedField_mlieBracket_eventuallyEq A.hY₀_cd (A.hY_cd i) (A.hY_cd j)
    (by simpa only [Y₀_def] using (A.hq_flow τ hτ t ht).1)).self_of_nhds,
    A.lam_transportedField_eq (VectorField.contMDiff_mlieBracket (A.hY_cd i) (A.hY_cd j)) ht hτ,
    A.hlam_goh τ hτ i j]

/-- Vanishing of `[Y₀, X^τ_i](q(t))` paired with `lam t`. -/
theorem lam_mlieBracket_Y₀_transported_eq_zero (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) (i : Fin d) :
    (lam t).2 (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t τ) (q t)) = 0 := by
  rw [(transportedField_mlieBracket_self_left_eventuallyEq A.hY₀_cd (A.hY_cd i)
    (by simpa only [Y₀_def] using (A.hq_flow τ hτ t ht).1)).self_of_nhds,
    A.lam_transportedField_eq (VectorField.contMDiff_mlieBracket A.hY₀_cd (A.hY_cd i)) ht hτ,
    Y₀_def, A.hlam_goh τ hτ ⟨0, A.hd_pos⟩ i]

/-- **Transport of the Legendre form**:
`⟨λ(t), [Ẋ^τ_w, X^τ_w](q(t))⟩ = Q^τ(w)` for all `t, τ ∈ [0, t₀]` and `w ∈ ℝ^d`. -/
theorem transport_legendreForm (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) (w : EuclideanSpace ℝ (Fin d)) :
    (lam t).2 (VectorField.mlieBracket I
      (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (controlField A.Y w) t τ))
      (transportedField A.Y₀ (controlField A.Y w) t τ) (q t)) =
      legendreFormAt A.Y (lam τ) (e1Vec d) w := by
  have hW_cd := A.contMDiff_controlField_adapted w
  have hdom : (τ - t, q t) ∈ TauCeti.flowDomain A.Y₀ := by
    simpa only [Y₀_def] using (A.hq_flow τ hτ t ht).1
  have hev1 := transportedField_mlieBracket_self_left_eventuallyEq A.hY₀_cd hW_cd hdom
  have h1 := (hev1.mlieBracket_vectorField_eq
    (EventuallyEq.rfl : transportedField A.Y₀ (controlField A.Y w) t τ =ᶠ[𝓝 (q t)]
      transportedField A.Y₀ (controlField A.Y w) t τ)).trans
    (transportedField_mlieBracket A.hY₀_cd
      (VectorField.contMDiff_mlieBracket A.hY₀_cd hW_cd) hW_cd hdom).symm
  rw [h1, A.lam_transportedField_eq (VectorField.contMDiff_mlieBracket
    (VectorField.contMDiff_mlieBracket A.hY₀_cd hW_cd) hW_cd) ht hτ]
  have hp : (lam τ).proj = q τ :=
    ((isAdjointLift_def A.Y q (fun _ ↦ e1Vec d) 0 A.t₀ lam).mp A.hlam_lift).2.2.1 τ hτ
  have he1 : controlField A.Y (e1Vec d) = A.Y₀ := funext fun x ↦ by
    simp only [e1Vec_def, A.hd_pos, ↓reduceDIte, controlField_single]
    rw [Y₀_def]
  rw [legendreFormAt_def, bracketTrilinear_def, hp, he1]

/-- Coordinate derivative field `d/dτ H_joint A i (τ - t, z)` on the tube. -/
def dTransportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) (t τ : ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  fderiv ℝ (H_joint A i) (τ - t, z) (1, 0)

lemma dTransportedCoord_def (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) (t τ : ℝ) :
    dTransportedCoord A i t τ = fun z ↦ fderiv ℝ (H_joint A i) (τ - t, z) (1, 0) := by rfl

@[simp, grind =]
lemma dTransportedCoord_apply (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) (t τ : ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    dTransportedCoord A i t τ z = fderiv ℝ (H_joint A i) (τ - t, z) (1, 0) := by rfl

private lemma isOpen_shiftedUt (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    IsOpen {τ : ℝ | τ - t ∈ A.U_t} :=
  A.hUt_open.preimage (continuous_id.sub continuous_const)

private lemma Icc_subset_shiftedUt (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) : Icc 0 A.t₀ ⊆ {τ : ℝ | τ - t ∈ A.U_t} := fun _ hτ ↦
  A.hUt_sub ⟨by linarith [hτ.1, ht.2, A.ht₀_pos.le], by linarith [hτ.2, ht.1, A.ht₀_pos.le]⟩

/-- Regularity `ContDiffOn ℝ 2` of `(τ, z) ↦ dTransportedCoord A i t τ z` on the shifted tube. -/
theorem contDiffOn_dTransportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    (t : ℝ) :
    ContDiffOn ℝ 2 (uncurry (dTransportedCoord A i t))
      ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hH_cd : ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
    rw [H_joint_def]
    exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [Y₀_def]
  have hfd_cd : ContDiffOn ℝ 2 (fun p : ℝ × F_κ ↦ fderiv ℝ (H_joint A i) p (1, 0))
      (A.U_t ×ˢ A.U_B) :=
    ((hH_cd.of_le (by simp : ((2 : ℕ∞ω) + 1) ≤ ∞)).fderiv_of_isOpen
      (A.hUt_open.prod A.hUB_open) le_rfl).clm_apply contDiffOn_const
  have hshift : ContDiffOn ℝ 2 (fun p : ℝ × F_κ ↦ (p.1 - t, p.2))
      ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) :=
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
  exact (hfd_cd.comp hshift fun p hp ↦ ⟨hp.1, hp.2⟩).congr fun _ _ ↦ rfl

/-- Identification `dTransportedCoord A i t τ z = chartFieldCoord I q₀ [Y₀, X^τ_i] z` on the
shifted tube. -/
theorem dTransportedCoord_eq_chartFieldCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (hτ : τ - t ∈ A.U_t)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    dTransportedCoord A i t τ z =
      chartFieldCoord I q₀
        (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t τ)) z := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hH_cd : ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
    rw [H_joint_def]
    exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [Y₀_def]
  have hH_diff : DifferentiableAt ℝ (H_joint A i) (τ - t, z) :=
    (hH_cd.contDiffAt ((A.hUt_open.prod A.hUB_open).mem_nhds ⟨hτ, hz⟩)).differentiableAt (by simp)
  have hd1 : HasDerivAt (fun s ↦ H_joint A i (s - t, z)) (dTransportedCoord A i t τ z) τ :=
    hH_diff.hasFDerivAt.comp_hasDerivAt τ
      (HasDerivAt.prodMk ((hasDerivAt_id τ).sub_const t) (hasDerivAt_const τ z))
  have hfn : (fun s ↦ H_joint A i (s - t, z)) =
      fun s ↦ chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) t s) z := funext fun s ↦ by
    rw [H_joint_apply, transportedField_def, transportedField_def, sub_zero]
  have hd2 := hasDerivAt_chartFieldCoord_transportedField A.hY₀_cd (A.hY_cd i) q₀
    (A.hUB_tar hz) (by simpa only [Y₀_def] using A.hU_dom (τ - t) hτ z hz)
  rw [hfn] at hd1
  exact hd1.unique hd2

/-- On the shifted tube, the time derivative of the transported `Y₀` coordinate field vanishes
identically. -/
theorem dTransportedCoord_zero_eq_zero (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ}
    (hτ : τ - t ∈ A.U_t) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    dTransportedCoord A ⟨0, A.hd_pos⟩ t τ z = 0 := by
  rw [A.dTransportedCoord_eq_chartFieldCoord ⟨0, A.hd_pos⟩ hτ hz]
  have h_pt : VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y ⟨0, A.hd_pos⟩) t τ)
      (adaptedBaseChartSymm I q₀ z) = 0 := by
    have hev : VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ A.Y₀ t τ)
          (adaptedBaseChartSymm I q₀ z) =
        VectorField.mlieBracket I A.Y₀ A.Y₀ (adaptedBaseChartSymm I q₀ z) :=
      Filter.EventuallyEq.mlieBracket_vectorField_eq
        (EventuallyEq.rfl : A.Y₀ =ᶠ[𝓝 (adaptedBaseChartSymm I q₀ z)] A.Y₀)
        (transportedField_self_eventuallyEq A.hY₀_cd
          (by simpa only [Y₀_def] using A.hU_dom (τ - t) hτ z hz))
    rw [← Y₀_def A, hev, VectorField.mlieBracket_self]; rfl
  rw [chartFieldCoord_apply, chartField_apply, VectorField.mpullback_apply,
    ← adaptedBaseChartSymm_apply I q₀ z, h_pt, map_zero]
  change modelChartEquiv E (0 : E) = 0
  exact map_zero (modelChartEquiv E)

/-- **Crucial second-order bracket vanishing**:
`⟨λ(t), [Y₀, [Y₀, X^τ_i]](q(t))⟩ = 0` for all `t, τ ∈ [0, t₀]` and `i : Fin d`. -/
theorem crucial_vanishing (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀) (i : Fin d) :
    (lam t).2 (VectorField.mlieBracket I A.Y₀
      (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t τ)) (q t)) = 0 := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let z_t : F_κ := adaptedBaseChart I q₀ (q t)
  have hz_t : z_t ∈ A.U_B := A.hUB_sub (subset_closure ⟨q t, A.hq_O₁ t ht, rfl⟩)
  have hIt_open : IsOpen {s : ℝ | s - t ∈ A.U_t} := A.isOpen_shiftedUt t
  have hIcc_sub : Icc 0 A.t₀ ⊆ {s : ℝ | s - t ∈ A.U_t} := A.Icc_subset_shiftedUt ht
  let Y₀_c : F_κ → F_κ := chartFieldCoord I q₀ A.Y₀
  have hY₀_c_cd : ContDiffAt ℝ 1 Y₀_c z_t :=
    ((contDiffOn_chartFieldCoord A.hY₀_cd q₀).contDiffAt
      (((isOpen_extChartAt_target q₀).preimage (modelChartEquiv E).symm.continuous).mem_nhds
        (A.hUB_tar hz_t))).of_le (by simp)
  let G : ℝ × F_κ → F_κ := fun p ↦ H_joint A i (p.1 - t, p.2)
  have hG_cd : ContDiffOn ℝ ∞ G ({s : ℝ | s - t ∈ A.U_t} ×ˢ A.U_B) := by
    have hH_cd : ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
      rw [H_joint_def]
      exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [Y₀_def]
    exact hH_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨hp.1, hp.2⟩
  let D_fn : ℝ → F_κ → F_κ := fun s z ↦ dTransportedCoord A i t s z
  have hD_cd := A.contDiffOn_dTransportedCoord i t
  have hD_at : ∀ s ∈ Icc 0 A.t₀, ContDiffAt ℝ 1 (D_fn s) z_t := fun s hs ↦
    ((hD_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hz ↦ ⟨hIcc_sub hs, hz⟩).contDiffAt (A.hUB_open.mem_nhds hz_t)).of_le (by simp)
  have hD_cont : ContinuousOn (fun s ↦ A.chartCovector t
      (VectorField.lieBracket ℝ Y₀_c (D_fn s) z_t)) (Icc 0 A.t₀) := by
    have hD_z_cont : ContinuousOn (fun s ↦ D_fn s z_t) (Icc 0 A.t₀) :=
      hD_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hIcc_sub hs, hz_t⟩
    have hD_fd_cont : ContinuousOn (fun s ↦ fderiv ℝ (D_fn s) z_t) (Icc 0 A.t₀) := by
      have hfd_prod : ContinuousOn (fun p : ℝ × F_κ ↦ fderiv ℝ (uncurry D_fn) p)
          ({s : ℝ | s - t ∈ A.U_t} ×ˢ A.U_B) :=
        ((hD_cd.of_le (le_of_eq one_add_one_eq_two)).fderiv_of_isOpen
          (hIt_open.prod A.hUB_open) le_rfl).continuousOn
      have hcomp := ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
        (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp hfd_prod
        (mapsTo_univ _ _)
      refine (hcomp.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hIcc_sub hs, hz_t⟩).congr fun s hs ↦ ?_
      have h_at := (hD_cd.contDiffAt (x := (s, z_t))
        ((hIt_open.prod A.hUB_open).mem_nhds ⟨hIcc_sub hs, hz_t⟩)).differentiableAt (by simp)
      have h_comp := h_at.hasFDerivAt.comp z_t
        (HasFDerivAt.prodMk (hasFDerivAt_const s z_t) (hasFDerivAt_id z_t))
      have h_inr : (0 : F_κ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ F_κ) =
          ContinuousLinearMap.inr ℝ ℝ F_κ := by
        ext x <;> rfl
      have h_eq_fn : uncurry D_fn ∘ Prod.mk s = D_fn s := rfl
      have h_eq_D : uncurry (A.dTransportedCoord i t) = uncurry D_fn := rfl
      rw [h_inr, h_eq_fn, h_eq_D] at h_comp
      change fderiv ℝ (D_fn s) z_t =
        (fderiv ℝ (uncurry D_fn) (s, z_t)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)
      exact h_comp.fderiv
    refine (A.chartCovector t).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
    refine (hD_fd_cont.clm_apply continuousOn_const).sub
      ((fderiv ℝ Y₀_c z_t).continuous.continuousOn.comp hD_z_cont (mapsTo_univ _ _))
  have h_eq_on_Icc : ∀ s ∈ Icc 0 A.t₀, A.chartCovector t
      (VectorField.lieBracket ℝ Y₀_c (D_fn s) z_t) =
      (lam t).2 (VectorField.mlieBracket I A.Y₀
        (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t s)) (q t)) := by
    intro s hs
    have hW_cd : ContDiffAt ℝ 1 (chartFieldCoord I q₀
        (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t s))) z_t :=
      (hD_at s hs).congr_of_eventuallyEq (Eventually.mono (A.hUB_open.mem_nhds hz_t)
        fun w hw ↦ (A.dTransportedCoord_eq_chartFieldCoord i (hIcc_sub hs) hw).symm)
    have h_ev : D_fn s =ᶠ[𝓝 z_t] chartFieldCoord I q₀
        (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t s)) :=
      Eventually.mono (A.hUB_open.mem_nhds hz_t) fun w hw ↦
        A.dTransportedCoord_eq_chartFieldCoord i (hIcc_sub hs) hw
    have h_br_eq : VectorField.lieBracket ℝ Y₀_c (D_fn s) z_t =
        VectorField.lieBracket ℝ Y₀_c (chartFieldCoord I q₀
          (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y i) t s))) z_t := by
      simp only [VectorField.lieBracket_eq, h_ev.fderiv_eq, h_ev.self_of_nhds]
    rw [h_br_eq, chartFieldCoord_lieBracket_at q₀ (A.hUB_tar hz_t) hY₀_c_cd hW_cd,
      A.hchartCovector_apply t ht]
  have h_zero_Ioo : ∀ s ∈ Ioo 0 A.t₀, A.chartCovector t
      (VectorField.lieBracket ℝ Y₀_c (D_fn s) z_t) = 0 := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    have hG_at : ContDiffAt ℝ (minSmoothness ℝ 2) G (s, z_t) := by
      have h := (hG_cd.of_le (by simp : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞)).contDiffAt (x := (s, z_t))
        ((hIt_open.prod A.hUB_open).mem_nhds ⟨hIcc_sub hs_icc, hz_t⟩)
      simpa only [minSmoothness_of_isRCLikeNormedField] using h
    have h_d_slice : ∀ z ∈ A.U_B, HasDerivAt (fun r ↦ G (r, z)) (D_fn s z) s := fun z hz ↦ by
      have hH_cd : ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
        rw [H_joint_def]
        exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [Y₀_def]
      have hH_diff : DifferentiableAt ℝ (H_joint A i) (s - t, z) :=
        (hH_cd.contDiffAt ((A.hUt_open.prod A.hUB_open).mem_nhds
          ⟨hIcc_sub hs_icc, hz⟩)).differentiableAt (by simp)
      exact hH_diff.hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk ((hasDerivAt_id s).sub_const t) (hasDerivAt_const s z))
    have h_fder_der : HasDerivAt (fun r ↦ fderiv ℝ (fun z ↦ G (r, z)) z_t)
        (fderiv ℝ (D_fn s) z_t) s :=
      hG_at.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
        (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun z hz ↦ h_d_slice z hz)
    have h_val_der : HasDerivAt (fun r ↦ G (r, z_t)) (D_fn s z_t) s := h_d_slice z_t hz_t
    have h_br_der : HasDerivAt
        (fun r ↦ fderiv ℝ (fun z ↦ G (r, z)) z_t (Y₀_c z_t) - fderiv ℝ Y₀_c z_t (G (r, z_t)))
        (VectorField.lieBracket ℝ Y₀_c (D_fn s) z_t) s := by
      have h1 := (h_fder_der.clm_apply (hasDerivAt_const s (Y₀_c z_t))).congr_deriv
        (by rw [map_zero, add_zero])
      have h2 := ((fderiv ℝ Y₀_c z_t).hasFDerivAt.comp_hasDerivAt s h_val_der).congr_deriv rfl
      exact h1.sub h2
    have h_ev_const : (fun r ↦ A.chartCovector t
        (fderiv ℝ (fun z ↦ G (r, z)) z_t (Y₀_c z_t) - fderiv ℝ Y₀_c z_t (G (r, z_t))))
        =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hr_icc := Ioo_subset_Icc_self hr
      have hG_eq : (fun z ↦ G (r, z)) =
          chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) t r) := funext fun z ↦ by
        dsimp only [G]; rw [H_joint_apply, transportedField_def, transportedField_def, sub_zero]
      have hG_r_cd : ContDiffAt ℝ 1 (chartFieldCoord I q₀
          (transportedField A.Y₀ (A.Y i) t r)) z_t := by
        rw [← hG_eq]
        exact ((hG_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun _ hz ↦ ⟨hIcc_sub hr_icc, hz⟩).contDiffAt (A.hUB_open.mem_nhds hz_t)).of_le
          (by simp)
      have hG_pt : G (r, z_t) =
          chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) t r) z_t := congrFun hG_eq z_t
      rw [hG_eq, hG_pt]
      change A.chartCovector t (VectorField.lieBracket ℝ Y₀_c
        (chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) t r)) z_t) = 0
      rw [chartFieldCoord_lieBracket_at q₀ (A.hUB_tar hz_t) hY₀_c_cd hG_r_cd,
        A.hchartCovector_apply t ht]
      exact A.lam_mlieBracket_Y₀_transported_eq_zero ht hr_icc i
    have h_ell_der := ((A.chartCovector t).hasFDerivAt.comp_hasDerivAt s h_br_der).congr_deriv rfl
    exact h_ell_der.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h_ev_const)
  rw [← h_eq_on_Icc τ hτ]
  exact eqOn_zero_of_eqOn_Ioo A.ht₀_pos hD_cont h_zero_Ioo τ hτ

end AdaptedNormalization

end

end Papers.arxiv_2610_10813

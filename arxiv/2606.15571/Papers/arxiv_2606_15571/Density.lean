module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2606_15571.Defs
public import Papers.arxiv_2606_15571.TemporalAndRidgeDensity

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Deterministic Trial-Space Universal Density (`arXiv:2606.15571v1`)

This module formalizes the deterministic trial-space universal approximation theorem for Liquid
Random Feature Methods (L-RFM) from Jiale Linghu and Yangshuai Wang, *Liquid Random Feature
Methods for Time-Dependent Partial Differential Equations* (`arXiv:2606.15571v1`), under standard
Lean axioms:

- **Second-countable Borel structure and parameter continuity**: second-countable Borel measurable
  structure on `LiquidParam d` and continuity of `globalFeatureOnCylinder` and
  `localFeatureOnCylinder` away from $\tau = 0$.
- **Stone–Weierstrass slice density and universal trial-space density**: uniform approximation on
  $X \times [0, T]$ by finite linear combinations from `separableSlice`, supremum-norm density in
  $C(Q, \mathbb{R})$, and $L^p(Q, \mu)$ density ($1 \le p < \infty$) for `globalTrialSpace` and
  `localTrialSpace` under `AdmissibleLRFMSetting`.

## Main declarations

- `Papers.arxiv_2606_15571.continuousAt_globalFeatureOnCylinder`,
  `Papers.arxiv_2606_15571.continuousAt_localFeatureOnCylinder`
- `Papers.arxiv_2606_15571.exists_slice_span_approx_compact_prod`,
  `Papers.arxiv_2606_15571.dense_globalTrialSpace_of_slice`
- `Papers.arxiv_2606_15571.dense_globalTrialSpace`,
  `Papers.arxiv_2606_15571.dense_localTrialSpace`
- `Papers.arxiv_2606_15571.dense_toLp_globalTrialSpace`,
  `Papers.arxiv_2606_15571.dense_toLp_localTrialSpace`,
  `Papers.arxiv_2606_15571.lrfm_universal_density`

## Source correspondence

- `sections/04_theory.tex`,
  `sections/08_appendix.tex`:
  `continuousAt_globalFeatureOnCylinder`, `continuousAt_localFeatureOnCylinder`,
  `exists_slice_span_approx_compact_prod`, `dense_globalTrialSpace_of_slice`,
  `dense_globalTrialSpace`, `dense_localTrialSpace`, `cylinderVolume`,
  `dense_toLp_globalTrialSpace`, `dense_toLp_localTrialSpace`, `dense_toLp_cylinderVolume`,
  `lrfm_universal_density`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Second-Countable Borel Structure and Parameter Continuity on $Q$ -/

/-- Second-countable topology on `LiquidParam d` induced by `LiquidParam.homeomorphTuple`. -/
instance instSecondCountableTopologyLiquidParam (d : ℕ) :
    SecondCountableTopology (LiquidParam d) :=
  (LiquidParam.homeomorphTuple d).secondCountableTopology

/-- Canonical Borel measurable space structure on `LiquidParam d`. -/
noncomputable instance instMeasurableSpaceLiquidParam (d : ℕ) : MeasurableSpace (LiquidParam d) :=
  borel (LiquidParam d)

/-- `LiquidParam d` is a `BorelSpace` with respect to its Euclidean product metric. -/
instance instBorelSpaceLiquidParam (d : ℕ) : BorelSpace (LiquidParam d) := ⟨rfl⟩

/-- Compactness of $Q = \overline{\Omega} \times [0, T]$ when $\Omega$ is bounded. -/
theorem isCompact_spaceTimeCylinder {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) : IsCompact (spaceTimeCylinder Ω T) := by
  rw [spaceTimeCylinder_def]; exact hΩ.isCompact_closure.prod isCompact_Icc

/-- `CompactSpace` structure on $Q = \overline{\Omega} \times [0, T]$ induced by boundedness of
$\Omega$. -/
theorem compactSpace_spaceTimeCylinder {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) : CompactSpace (spaceTimeCylinder Ω T) :=
  isCompact_iff_compactSpace.mp (isCompact_spaceTimeCylinder hΩ T)

private lemma continuous_tanh_aux : Continuous Real.tanh := by
  rw [funext Real.tanh_eq]
  exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
    (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) fun _ ↦ by positivity

/-- Joint continuity of $(\theta, \mathbf{x}, t) \mapsto \phi_\theta(\mathbf{x}, t)$ at every
$(\theta_0, \mathbf{x}_0, t_0)$ with $\theta_0.\tau \neq 0$. -/
theorem continuousAt_liquidFeature_prod {d : ℕ}
    {ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hζ : Continuous ζ)
    {θ₀ : LiquidParam d} (hτ : θ₀.tau ≠ 0) (p₀ : EuclideanSpace ℝ (Fin d) × ℝ) :
    ContinuousAt (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      liquidFeature q.1 ζ q.2.1 q.2.2) (θ₀, p₀) := by
  have hg : Continuous (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ridgeG q.1 ζ q.2.1) :=
    show Continuous (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        Real.tanh (⟪q.1.w, ζ q.2.1⟫ + q.1.b)) from
      continuous_tanh_aux.comp (((LiquidParam.continuous_w.comp continuous_fst).inner
        (hζ.comp (continuous_fst.comp continuous_snd))).add
        (LiquidParam.continuous_b.comp continuous_fst))
  have hh0 : Continuous (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ridgeH0 q.1 ζ q.2.1) :=
    show Continuous (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        Real.tanh (⟪q.1.w0, ζ q.2.1⟫ + q.1.b0)) from
      continuous_tanh_aux.comp (((LiquidParam.continuous_w0.comp continuous_fst).inner
        (hζ.comp (continuous_fst.comp continuous_snd))).add
        (LiquidParam.continuous_b0.comp continuous_fst))
  have hrate : ContinuousAt (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      liquidRate q.1 ζ q.2.1) (θ₀, p₀) :=
    show ContinuousAt (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        q.1.tau⁻¹ + ridgeG q.1 ζ q.2.1) (θ₀, p₀) from
      ((continuousAt_inv₀ hτ).comp_of_eq
        (LiquidParam.continuous_tau.comp continuous_fst).continuousAt rfl).add hg.continuousAt
  have hexp : ContinuousAt (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      expFactor q.1 ζ q.2.1 q.2.2) (θ₀, p₀) :=
    show ContinuousAt (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        Real.exp (-liquidRate q.1 ζ q.2.1 * q.2.2)) (θ₀, p₀) from
      Real.continuous_exp.continuousAt.comp
        (hrate.neg.mul (continuous_snd.comp continuous_snd).continuousAt)
  have heta : ContinuousAt (fun q : LiquidParam d × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      eta0 (liquidRate q.1 ζ q.2.1) q.2.2) (θ₀, p₀) :=
    continuous_eta0.continuousAt.comp
      (hrate.prodMk (continuous_snd.comp continuous_snd).continuousAt)
  exact (hh0.continuousAt.mul hexp).add
    ((hg.continuousAt.mul (LiquidParam.continuous_amp.comp continuous_fst).continuousAt).mul heta)

private lemma continuous_comp_subtype_prod {Z₁ Z₂ β : Type*} [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] [TopologicalSpace β] {f : Z₁ × Z₂ → β} (hf : Continuous f)
    (Y : Set (Z₁ × Z₂)) : Continuous (fun q : Y ↦ f (q.1.1, q.1.2)) :=
  hf.comp continuous_subtype_val

private lemma continuousAt_comp_subtype_prod {α Z₁ Z₂ : Type*} [TopologicalSpace α]
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] (Ψ : α → Z₁ → Z₂ → ℝ) {Y : Set (Z₁ × Z₂)}
    {a₀ : α} {q : Y}
    (hΨ : ContinuousAt (fun p : α × (Z₁ × Z₂) ↦ Ψ p.1 p.2.1 p.2.2) (a₀, q.1)) :
    ContinuousAt (fun p : α × Y ↦ Ψ p.1 p.2.1.1 p.2.1.2) (a₀, q) :=
  hΨ.comp_of_eq (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    rfl

private lemma continuousAt_contMap_of_open {α Y : Type*} [TopologicalSpace α]
    [TopologicalSpace Y] (Φ : α → Y → ℝ) (hΦ : ∀ a, Continuous (Φ a)) {U : Set α}
    (hU : IsOpen U) {a₀ : α} (ha₀ : a₀ ∈ U)
    (hjoint : ∀ a ∈ U, ∀ q : Y, ContinuousAt (fun p : α × Y ↦ Φ p.1 p.2) (a, q)) :
    ContinuousAt (fun a : α ↦ (⟨Φ a, hΦ a⟩ : C(Y, ℝ))) a₀ := by
  let F : α → C(Y, ℝ) := fun a ↦ ⟨Φ a, hΦ a⟩
  have hdom : Continuous (U.domRestrict F) :=
    ContinuousMap.continuous_of_continuous_uncurry (U.domRestrict F) <|
      continuous_iff_continuousAt.mpr fun p ↦
        (hjoint p.1.1 p.1.2 p.2).comp_of_eq
          (continuous_subtype_val.prodMap continuous_id).continuousAt rfl
  exact (continuousOn_iff_continuous_domRestrict.mpr hdom).continuousAt (hU.mem_nhds ha₀)

private lemma continuousAt_feature_on_set {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    {ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hζ : Continuous ζ)
    {θ₀ : LiquidParam d} (hτ : θ₀.tau ≠ 0) :
    ContinuousAt (fun θ : LiquidParam d ↦
      (⟨fun q : Y ↦ liquidFeature θ ζ q.1.1 q.1.2,
        continuous_comp_subtype_prod (continuous_liquidFeature θ hζ) Y⟩ : C(Y, ℝ))) θ₀ :=
  continuousAt_contMap_of_open (fun θ (q : Y) ↦ liquidFeature θ ζ q.1.1 q.1.2)
    (fun θ ↦ continuous_comp_subtype_prod (continuous_liquidFeature θ hζ) Y)
    (isOpen_ne.preimage LiquidParam.continuous_tau) hτ fun _ hθ q ↦
      continuousAt_comp_subtype_prod (fun θ x t ↦ liquidFeature θ ζ x t)
        (continuousAt_liquidFeature_prod hζ hθ q.1)

/-- Continuity of `globalFeatureOnCylinder Ω T hz` on $C(Q, \mathbb{R})$ at any parameter
$\theta_0$ with $\theta_0.\tau \neq 0$. -/
theorem continuousAt_globalFeatureOnCylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    {zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hz : Continuous zGlob)
    {θ₀ : LiquidParam d} (hτ : θ₀.tau ≠ 0) :
    ContinuousAt (globalFeatureOnCylinder Ω T hz) θ₀ :=
  continuousAt_feature_on_set (spaceTimeCylinder Ω T) hz hτ

/-- Continuity of `localFeatureOnCylinder Ω T ψk Pk` on $C(Q, \mathbb{R})$ at any parameter
$\theta_0$ with $\theta_0.\tau \neq 0$ when $\Omega$ is bounded. -/
theorem continuousAt_localFeatureOnCylinder {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) (ψk : C(closure Ω, ℝ)) (Pk : PatchGeom d)
    {θ₀ : LiquidParam d} (hτ : θ₀.tau ≠ 0) :
    ContinuousAt (localFeatureOnCylinder Ω T ψk Pk) θ₀ := by
  have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
  let ψCyl : C(spaceTimeCylinder Ω T, ℝ) := ⟨fun q ↦ ψk ⟨q.1.1, q.2.1⟩,
    ψk.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.1)⟩
  have hmul : localFeatureOnCylinder Ω T ψk Pk =
      fun θ ↦ ψCyl * globalFeatureOnCylinder Ω T Pk.continuous_localCoord θ := by ext θ q; rfl
  rw [hmul]
  exact (continuous_const.mul continuous_id).continuousAt.comp
    (continuousAt_globalFeatureOnCylinder Ω T Pk.continuous_localCoord hτ)

/-! ### 2. Stone–Weierstrass Slice Density and Deterministic Trial-Space Density -/

private noncomputable def prodFeatureContMap {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    {ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hζ : Continuous ζ)
    (θ : LiquidParam d) : C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun q ↦ liquidFeature θ ζ q.1.1 q.1.2,
    (continuous_liquidFeature θ hζ).comp continuous_subtype_val⟩

private noncomputable def pureTensorContMap {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (f : C(X, ℝ)) (g : C(Set.Icc (0 : ℝ) T, ℝ)) : C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun q ↦ f ⟨q.1.1, q.2.1⟩ * g ⟨q.1.2, q.2.2⟩,
    (f.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.1)).mul
      (g.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2))⟩

private lemma mul_mem_span_of_gens_prod {α : Type*} [TopologicalSpace α] {G : Set C(α, ℝ)}
    (hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G)
    {p q : C(α, ℝ)} (hp : p ∈ Submodule.span ℝ G) (hq : q ∈ Submodule.span ℝ G) :
    p * q ∈ Submodule.span ℝ G := by
  induction hp using Submodule.span_induction with
  | mem g₁ hg₁ =>
    induction hq using Submodule.span_induction with
    | mem g₂ hg₂ => exact hmul g₁ hg₁ g₂ hg₂
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- Stone–Weierstrass tensor-product approximation on $X \times [0, T]$ by finite linear
combinations from the separable liquid slice under an invertible affine chart $\zeta$. -/
theorem exists_slice_span_approx_compact_prod {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) {T tauMin tauMax amp0 : ℝ} (hT : 0 ≤ T) (htau_pos : 0 < tauMin)
    (htau_lt : tauMin < tauMax) (ζ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (c : Fin N → ℝ) (θ : Fin N → LiquidParam d),
      (∀ i, θ i ∈ separableSlice d tauMin tauMax amp0) ∧
      ∀ q : X ×ˢ Set.Icc (0 : ℝ) T,
        |u q - ∑ i : Fin N, c i * liquidFeature (θ i) ζ q.1.1 q.1.2| < ε := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, le_rfl, 0, fun _ ↦ mkSliceParam tauMin amp0 0 0,
      fun _ ↦ mkSliceParam_mem_separableSlice ⟨le_rfl, htau_lt.le⟩ 0 0, fun q ↦ False.elim q.2.1⟩
  have : Nonempty (X ×ˢ Set.Icc (0 : ℝ) T) := ⟨⟨(x₀, 0), hx₀, le_rfl, hT⟩⟩
  have : CompactSpace (X ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_iff_compactSpace.mp (hX.prod isCompact_Icc)
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hζ : Continuous (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    ζ.continuous_of_finiteDimensional
  let S_TP : Submodule ℝ C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
    Submodule.span ℝ (prodFeatureContMap X T hζ '' separableSlice d tauMin tauMax amp0)
  have htensor_tau : ∀ (f : C(X, ℝ)) {τ : ℝ}, τ ∈ Set.Icc tauMin tauMax →
      pureTensorContMap f (invTauExpContMap T τ) ∈ S_TP.topologicalClosure := by
    intro f τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le htau_pos hτ.1
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨N, c, a, b, hridge⟩ := exists_tanh_ridge_approx_compact hX f hδ
    choose w0 b0 hw0b0 using fun i : Fin N ↦ exists_affineEquiv_inner_add_eq ζ (a i) (b i)
    let θ : Fin N → LiquidParam d := fun i ↦ mkSliceParam τ amp0 (w0 i) (b0 i)
    let v : C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) := ∑ i : Fin N, c i • prodFeatureContMap X T hζ (θ i)
    refine ⟨v, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨θ i, mkSliceParam_mem_separableSlice hτ _ _, rfl⟩),
      ContinuousMap.dist_lt_of_nonempty (α := X ×ˢ Set.Icc (0 : ℝ) T) fun q ↦ ?_⟩
    have hexp_le : |Real.exp (-q.1.2 / τ)| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [q.2.2.1])
        hτ_pos.le))
    have hv_apply : v q = (∑ i : Fin N, c i * Real.tanh (⟪a i, q.1.1⟫ + b i)) *
        Real.exp (-q.1.2 / τ) := by
      simp only [v, ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply,
        prodFeatureContMap, ContinuousMap.coe_mk, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [liquidFeature_eq_of_slice (mkSliceParam_w _ _ _ _) (mkSliceParam_b _ _ _ _)]
      simp only [mkSliceParam_w0, mkSliceParam_b0, mkSliceParam_tau, hw0b0 i]; ring
    simp only [Real.dist_eq, pureTensorContMap, ContinuousMap.coe_mk, invTauExpContMap_apply,
      hv_apply, ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)).trans_lt
      ((mul_one _).trans_lt (hridge ⟨q.1.1, q.2.1⟩))
  have htensor_all : ∀ (f : C(X, ℝ)) (g : C(Set.Icc (0 : ℝ) T, ℝ)),
      pureTensorContMap f g ∈ S_TP.topologicalClosure := by
    intro f g
    have : CompactSpace X := isCompact_iff_compactSpace.mp hX
    let Lf : C(Set.Icc (0 : ℝ) T, ℝ) →ₗ[ℝ] C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
      { toFun := pureTensorContMap f
        map_add' := fun _ _ ↦ by ext q; simp [pureTensorContMap, mul_add]
        map_smul' := fun _ _ ↦ by ext q; simp [pureTensorContMap]; ring }
    have hLf_cont : Continuous Lf := (LinearMap.mkContinuous Lf ‖f‖ fun h ↦
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg h))).mpr fun q ↦ by
        simp only [Lf, LinearMap.coe_mk, AddHom.coe_mk, pureTensorContMap, ContinuousMap.coe_mk,
          Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm f ⟨q.1.1, q.2.1⟩)
          (ContinuousMap.norm_coe_le_norm h ⟨q.1.2, q.2.2⟩) (abs_nonneg _)
          (norm_nonneg f)).continuous
    let E_span := Submodule.span ℝ (invTauExpContMap T '' Set.Icc tauMin tauMax)
    have hsub : (E_span : Set C(Set.Icc (0 : ℝ) T, ℝ)) ⊆ Lf ⁻¹' S_TP.topologicalClosure := by
      intro h hh; induction hh using Submodule.span_induction with
      | mem _ hm => rcases hm with ⟨τ, hτ, rfl⟩; exact htensor_tau f hτ
      | zero => change Lf 0 ∈ S_TP.topologicalClosure; rw [map_zero]; exact zero_mem _
      | add x y _ _ ihx ihy =>
        change Lf (x + y) ∈ S_TP.topologicalClosure; rw [map_add]; exact add_mem ihx ihy
      | smul r x _ ihx =>
        change Lf (r • x) ∈ S_TP.topologicalClosure; rw [map_smul]
        exact Submodule.smul_mem _ r ihx
    have hg_mem : g ∈ E_span.topologicalClosure := by
      rw [invTau_exp_span_topologicalClosure_eq_top htau_pos htau_lt]; trivial
    exact (closure_minimal hsub (S_TP.isClosed_topologicalClosure.preimage hLf_cont)) hg_mem
  let Gpure : Set C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
    {w | ∃ (f : C(X, ℝ)) (g : C(Set.Icc (0 : ℝ) T, ℝ)), w = pureTensorContMap f g}
  let A_alg : Subalgebra ℝ C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
    (Submodule.span ℝ Gpure).toSubalgebra
      (Submodule.subset_span ⟨1, 1, by ext q; simp [pureTensorContMap]⟩)
      (fun _ _ ha hb ↦ mul_mem_span_of_gens_prod
        (by rintro _ ⟨f₁, g₁, rfl⟩ _ ⟨f₂, g₂, rfl⟩
            exact Submodule.subset_span
              ⟨f₁ * f₂, g₁ * g₂, by ext q; simp [pureTensorContMap]; ring⟩)
        ha hb)
  have hsep : A_alg.SeparatesPoints := fun q₁ q₂ hne ↦ by
    by_cases hx : q₁.1.1 = q₂.1.1
    · have ht : q₁.1.2 ≠ q₂.1.2 := fun ht ↦ hne (Subtype.ext (Prod.ext hx ht))
      let gt : C(Set.Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ t.1, continuous_subtype_val⟩
      exact ⟨pureTensorContMap 1 gt,
        ⟨pureTensorContMap 1 gt, Submodule.subset_span ⟨1, gt, rfl⟩, rfl⟩,
        by simpa [pureTensorContMap, gt] using ht⟩
    · have hex : ∃ j : Fin d, q₁.1.1.ofLp j ≠ q₂.1.1.ofLp j := by
        by_contra hall; push Not at hall; exact hx (by ext j; exact hall j)
      rcases hex with ⟨j, hj⟩
      let fj : C(X, ℝ) := ⟨fun x ↦ x.1.ofLp j,
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val⟩
      exact ⟨pureTensorContMap fj 1,
        ⟨pureTensorContMap fj 1, Submodule.subset_span ⟨fj, 1, rfl⟩, rfl⟩,
        by simpa [pureTensorContMap, fj] using hj⟩
  have hu_closure : u ∈ (S_TP.topologicalClosure : Set _) := by
    have hu_alg : u ∈ A_alg.topologicalClosure := by
      rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A_alg hsep]; trivial
    have halg_sub : (A_alg : Set C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ)) ⊆ S_TP.topologicalClosure :=
      Submodule.span_le.mpr (by rintro _ ⟨f, g, rfl⟩; exact htensor_all f g)
    exact (closure_minimal halg_sub S_TP.isClosed_topologicalClosure) hu_alg
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hu_closure
  obtain ⟨v, hv_mem, hvu⟩ := hu_closure ε hε
  have hexp_form : ∀ w ∈ S_TP, ∃ (N : ℕ) (_ : 1 ≤ N) (c : Fin N → ℝ) (θ : Fin N → LiquidParam d),
      (∀ i, θ i ∈ separableSlice d tauMin tauMax amp0) ∧
      w = ∑ i : Fin N, c i • prodFeatureContMap X T hζ (θ i) := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨θ₀, hθ₀, rfl⟩; exact ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ θ₀, fun _ ↦ hθ₀, by simp⟩
    | zero =>
      exact ⟨1, le_rfl, 0, fun _ ↦ mkSliceParam tauMin amp0 0 0,
        fun _ ↦ mkSliceParam_mem_separableSlice ⟨le_rfl, htau_lt.le⟩ 0 0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨N₁, hN₁, c₁, θ₁, hθ₁, rfl⟩; rcases ih₂ with ⟨N₂, _, c₂, θ₂, hθ₂, rfl⟩
      refine ⟨N₁ + N₂, by omega, Fin.addCases c₁ c₂, Fin.addCases θ₁ θ₂, ?_, ?_⟩
      · intro i
        refine Fin.addCases (motive := fun i ↦ Fin.addCases θ₁ θ₂ i ∈
            separableSlice d tauMin tauMax amp0) (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [Fin.addCases_left]; exact hθ₁ j
        · simp only [Fin.addCases_right]; exact hθ₂ j
      · rw [Fin.sum_univ_add]; simp
    | smul r _ _ ih =>
      rcases ih with ⟨N, hN, c, θ, hθ, rfl⟩
      exact ⟨N, hN, fun i ↦ r * c i, θ, hθ,
        by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _⟩
  obtain ⟨N, hN, c, θ, hθ, rfl⟩ := hexp_form v hv_mem
  refine ⟨N, hN, c, θ, hθ, fun q ↦ ?_⟩
  have hpt := (ContinuousMap.dist_lt_iff hε).mp hvu q
  rw [Real.dist_eq] at hpt
  simpa [ContinuousMap.coe_sum, Finset.sum_apply, prodFeatureContMap] using hpt

private lemma exists_closure_param_approx_prod {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) {T tauMin tauMax amp0 : ℝ} (hT : 0 ≤ T) (htau_pos : 0 < tauMin)
    (htau_lt : tauMin < tauMax) (ζ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {Θ : Set (LiquidParam d)} (hΘ : separableSlice d tauMin tauMax amp0 ⊆ closure Θ)
    (u : C(X ×ˢ Set.Icc (0 : ℝ) T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (c : Fin N → ℝ) (θ : Fin N → LiquidParam d),
      (∀ i, θ i ∈ Θ) ∧
      ∀ q : X ×ˢ Set.Icc (0 : ℝ) T,
        |u q - ∑ i : Fin N, c i * liquidFeature (θ i) ζ q.1.1 q.1.2| < ε := by
  have : CompactSpace (X ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_iff_compactSpace.mp (hX.prod isCompact_Icc)
  have hζ : Continuous (ζ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    ζ.continuous_of_finiteDimensional
  obtain ⟨N, hN, c, θs, hθs, happrox⟩ :=
    exists_slice_span_approx_compact_prod (amp0 := amp0) hX hT htau_pos htau_lt ζ u (half_pos hε)
  obtain ⟨θ_def, hθ_def⟩ := closure_nonempty_iff.mp ⟨mkSliceParam tauMin amp0 0 0,
    hΘ (mkSliceParam_mem_separableSlice ⟨le_rfl, htau_lt.le⟩ 0 0)⟩
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpick : ∀ i : Fin N, ∃ θ' ∈ Θ, ∀ q : X ×ˢ Set.Icc (0 : ℝ) T,
      |c i * liquidFeature θ' ζ q.1.1 q.1.2 - c i * liquidFeature (θs i) ζ q.1.1 q.1.2| <
        (ε / 2) / (N : ℝ) := fun i ↦ by
    by_cases hci : c i = 0
    · exact ⟨θ_def, hθ_def, fun _ ↦ by rw [hci]; simpa using div_pos (half_pos hε) hN_pos⟩
    · have hτ_ne : (θs i).tau ≠ 0 := (lt_of_lt_of_le htau_pos (hθs i).1.1).ne'
      have hcont := continuousAt_feature_on_set (X ×ˢ Set.Icc (0 : ℝ) T) hζ hτ_ne
      have hδ_pos : 0 < ((ε / 2) / (N : ℝ)) / |c i| :=
        div_pos (div_pos (half_pos hε) hN_pos) (abs_pos.mpr hci)
      have hnhds := hcont (Metric.ball_mem_nhds _ hδ_pos)
      obtain ⟨θ', hθ'_ball, hθ'_mem⟩ := mem_closure_iff_nhds.mp (hΘ (hθs i)) _ hnhds
      refine ⟨θ', hθ'_mem, fun q ↦ ?_⟩
      have hq := (ContinuousMap.dist_lt_iff hδ_pos).mp (Metric.mem_ball.mp hθ'_ball) q
      rw [Real.dist_eq] at hq; rw [← mul_sub, abs_mul]
      exact (mul_lt_mul_of_pos_left hq (abs_pos.mpr hci)).trans_eq
        (mul_div_cancel₀ _ (abs_ne_zero.mpr hci))
  choose θ' hθ'_mem hθ'_err using hpick
  refine ⟨N, hN, c, θ', hθ'_mem, fun q ↦ ?_⟩
  have hpert : |∑ i : Fin N, c i * liquidFeature (θs i) ζ q.1.1 q.1.2 -
      ∑ i : Fin N, c i * liquidFeature (θ' i) ζ q.1.1 q.1.2| < ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc
      ∑ i : Fin N, |c i * liquidFeature (θs i) ζ q.1.1 q.1.2 -
          c i * liquidFeature (θ' i) ζ q.1.1 q.1.2|
        < ∑ _i : Fin N, (ε / 2) / (N : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ by
            rw [abs_sub_comm]; exact hθ'_err i q
      _ = ε / 2 := by simp [mul_div_cancel₀ _ hN_pos.ne']
  calc
    |u q - ∑ i : Fin N, c i * liquidFeature (θ' i) ζ q.1.1 q.1.2|
      ≤ |u q - ∑ i : Fin N, c i * liquidFeature (θs i) ζ q.1.1 q.1.2| +
          |∑ i : Fin N, c i * liquidFeature (θs i) ζ q.1.1 q.1.2 -
            ∑ i : Fin N, c i * liquidFeature (θ' i) ζ q.1.1 q.1.2| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (u q - ∑ i : Fin N, c i * liquidFeature (θs i) ζ q.1.1 q.1.2)
          (∑ i : Fin N, c i * liquidFeature (θs i) ζ q.1.1 q.1.2 -
            ∑ i : Fin N, c i * liquidFeature (θ' i) ζ q.1.1 q.1.2)
    _ < ε / 2 + ε / 2 := add_lt_add (happrox q) hpert
    _ = ε := add_halves ε

/-- Supremum-norm density of `globalTrialSpace` in $C(Q, \mathbb{R})$ whenever `closure Θglob`
contains `separableSlice d tauMin tauMax amp0` ($0 < \tau_{\min} < \tau_{\max}$). -/
theorem dense_globalTrialSpace_of_slice {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T tauMin tauMax amp0 : ℝ} (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (htau_pos : 0 < tauMin)
    (htau_lt : tauMin < tauMax) (zGlob : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {Θglob : Set (LiquidParam d)} (hslice : separableSlice d tauMin tauMax amp0 ⊆ closure Θglob) :
    Dense (globalTrialSpace Ω T zGlob.continuous_of_finiteDimensional Θglob) := by
  have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
  rw [Metric.dense_iff]; intro u ε hε
  obtain ⟨P, hP, c, θ, hθ, happrox⟩ := exists_closure_param_approx_prod hΩ.isCompact_closure hT
    htau_pos htau_lt zGlob hslice u hε
  let v : C(spaceTimeCylinder Ω T, ℝ) :=
    ∑ i : Fin P, c i • globalFeatureOnCylinder Ω T zGlob.continuous_of_finiteDimensional (θ i)
  refine ⟨v, ⟨?_, Set.mem_iUnion₂.mpr ⟨P, hP, c, θ, hθ, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_comm]; refine (ContinuousMap.dist_lt_iff hε).mpr fun q ↦ ?_
  simp only [v, Real.dist_eq, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    globalFeatureOnCylinder_apply, smul_eq_mul]
  exact happrox q

/-- Supremum-norm density of the deterministic global L-RFM trial space `globalTrialSpace` in
$C(Q, \mathbb{R})$ on $Q = \overline{\Omega} \times [0, T]$. -/
theorem dense_globalTrialSpace {d K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (S : AdmissibleLRFMSetting d K Ω) :
    Dense (globalTrialSpace Ω T S.zGlob.continuous_of_finiteDimensional S.thetaGlob) :=
  dense_globalTrialSpace_of_slice hΩ hT S.tauMin_pos S.tauMin_lt_tauMax S.zGlob
    S.slice_subset_closure_glob

/-- Supremum-norm density of the deterministic PoU-localized L-RFM trial space `localTrialSpace`
in $C(Q, \mathbb{R})$ on $Q = \overline{\Omega} \times [0, T]$. -/
theorem dense_localTrialSpace {d K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (S : AdmissibleLRFMSetting d K Ω) :
    Dense (localTrialSpace Ω T S.pou S.patch S.thetaLoc) := by
  classical
  have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
  rw [Metric.dense_iff]; intro u ε hε
  let Xpatch : Fin K → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ Subtype.val '' tsupport (S.pou k)
  have hX_compact : ∀ k : Fin K, IsCompact (Xpatch k) :=
    fun k ↦ (S.isCompact_tsupport k).image continuous_subtype_val
  have hX_sub : ∀ k : Fin K, Xpatch k ⊆ closure Ω := by rintro k _ ⟨x, _, rfl⟩; exact x.2
  have hpatch_approx : ∀ k : Fin K,
      ∃ (Mk : ℕ) (_ : 1 ≤ Mk) (ck : Fin Mk → ℝ) (θk : Fin Mk → LiquidParam d),
        (∀ i, θk i ∈ S.thetaLoc k) ∧
        ∀ q : Xpatch k ×ˢ Set.Icc (0 : ℝ) T,
          |u ⟨q.1, hX_sub k q.2.1, q.2.2⟩ -
            ∑ i : Fin Mk, ck i * liquidFeature (θk i) (S.patch k).localCoord q.1.1 q.1.2| <
              ε / 2 := fun k ↦ by
    let uk : C(Xpatch k ×ˢ Set.Icc (0 : ℝ) T, ℝ) :=
      ⟨fun q ↦ u ⟨q.1, hX_sub k q.2.1, q.2.2⟩,
        u.continuous.comp (continuous_subtype_val.subtype_mk fun q ↦ ⟨hX_sub k q.2.1, q.2.2⟩)⟩
    exact exists_closure_param_approx_prod (hX_compact k) hT S.tauMin_pos
      S.tauMin_lt_tauMax ((S.patch k).localAffineEquiv (S.patch_nonsingular k))
      (S.slice_subset_closure_loc k) uk (half_pos hε)
  choose Mk hMk ck θk hθk hpatch_err using hpatch_approx
  have hpad : ∀ k : Fin K, (S.thetaLoc k).Nonempty := fun k ↦
    closure_nonempty_iff.mp ⟨mkSliceParam S.tauMin S.amp0 0 0,
      S.slice_subset_closure_loc k
        (mkSliceParam_mem_separableSlice ⟨le_rfl, S.tauMin_lt_tauMax.le⟩ 0 0)⟩
  choose θpad hθpad using hpad
  let M : ℕ := max 1 (Finset.univ.sup Mk)
  have hM : 1 ≤ M := le_max_left 1 _
  have hMk_le : ∀ k : Fin K, Mk k ≤ M :=
    fun k ↦ (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right 1 _)
  let c : Fin M → Fin K → ℝ := fun i k ↦ if hi : (i : ℕ) < Mk k then ck k ⟨i, hi⟩ else 0
  let θ : Fin M → Fin K → LiquidParam d :=
    fun i k ↦ if hi : (i : ℕ) < Mk k then θk k ⟨i, hi⟩ else θpad k
  let v : C(spaceTimeCylinder Ω T, ℝ) :=
    ∑ k : Fin K, ∑ i : Fin M, c i k • localFeatureOnCylinder Ω T (S.pou k) (S.patch k) (θ i k)
  refine ⟨v, ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_comm]; refine (ContinuousMap.dist_lt_iff hε).mpr fun q ↦ ?_
    let x : closure Ω := ⟨q.1.1, q.2.1⟩
    have hpad_eq : ∀ k : Fin K,
        (∑ i : Fin M, c i k *
          (S.pou k x * liquidFeature (θ i k) (S.patch k).localCoord q.1.1 q.1.2)) =
          S.pou k x * ∑ i : Fin (Mk k),
            ck k i * liquidFeature (θk k i) (S.patch k).localCoord q.1.1 q.1.2 := fun k ↦ by
      rw [Finset.mul_sum]
      let emb : Fin (Mk k) ↪ Fin M :=
        ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (hMk_le k)⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_lt : (emb i : ℕ) < Mk k := i.2
        simp only [c, θ, hi_lt, ↓reduceDIte]
        have hidx : (⟨(emb i : ℕ), hi_lt⟩ : Fin (Mk k)) = i := Fin.ext rfl
        rw [hidx]; ring
      · intro j _ hj
        have hnot : ¬ (j : ℕ) < Mk k := fun hlt ↦
          hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [c, hnot]
    have hu_pou : u q = ∑ k : Fin K, S.pou k x * u q := by
      rw [← Finset.sum_mul, S.pou_sum_one x, one_mul]
    have hv_apply : v q = ∑ k : Fin K, S.pou k x * ∑ i : Fin (Mk k),
        ck k i * liquidFeature (θk k i) (S.patch k).localCoord q.1.1 q.1.2 := by
      simp only [v, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        localFeatureOnCylinder_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ hpad_eq k
    have hterm : ∀ k : Fin K, |S.pou k x * (u q - ∑ i : Fin (Mk k),
        ck k i * liquidFeature (θk k i) (S.patch k).localCoord q.1.1 q.1.2)| ≤
          S.pou k x * (ε / 2) := fun k ↦ by
      by_cases hx_supp : x ∈ tsupport (S.pou k)
      · rw [abs_mul, abs_of_nonneg (S.pou_nonneg k x)]
        exact mul_le_mul_of_nonneg_left
          (hpatch_err k ⟨q.1, ⟨x, hx_supp, rfl⟩, q.2.2⟩).le (S.pou_nonneg k x)
      · simp [Function.notMem_support.mp fun hs ↦ hx_supp (subset_tsupport _ hs)]
    rw [Real.dist_eq, hv_apply]
    calc
      |u q - ∑ k : Fin K, S.pou k x * ∑ i : Fin (Mk k),
          ck k i * liquidFeature (θk k i) (S.patch k).localCoord q.1.1 q.1.2|
        = |∑ k : Fin K, S.pou k x * (u q - ∑ i : Fin (Mk k),
            ck k i * liquidFeature (θk k i) (S.patch k).localCoord q.1.1 q.1.2)| := by
          conv_lhs => rw [hu_pou]
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      _ ≤ ∑ k : Fin K, |S.pou k x * (u q - ∑ i : Fin (Mk k),
            ck k i * liquidFeature (θk k i) (S.patch k).localCoord q.1.1 q.1.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin K, S.pou k x * (ε / 2) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ε / 2 := by rw [← Finset.sum_mul, S.pou_sum_one x, one_mul]
      _ < ε := half_lt_self hε
  · rw [localTrialSpace_def]
    refine Set.mem_iUnion₂.mpr ⟨M, hM, c, θ, fun i k ↦ ?_, rfl⟩
    simp only [θ]; split_ifs with hi
    · exact hθk k ⟨i, hi⟩
    · exact hθpad k

/-- Canonical Lebesgue subtype measure on $Q = \overline{\Omega} \times [0, T]$. -/
noncomputable def cylinderVolume {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    MeasureTheory.Measure (spaceTimeCylinder Ω T) :=
  MeasureTheory.volume.comap Subtype.val

lemma cylinderVolume_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    cylinderVolume Ω T = MeasureTheory.volume.comap Subtype.val := rfl

/-- Canonical Lebesgue subtype measure `cylinderVolume Ω T` on
$Q = \overline{\Omega} \times [0, T]$ is finite when $\Omega$ is bounded. -/
theorem isFiniteMeasure_cylinderVolume {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    MeasureTheory.IsFiniteMeasure (cylinderVolume Ω T) := by
  refine ⟨?_⟩
  rw [cylinderVolume_def, MeasureTheory.Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ hs ↦ (isCompact_spaceTimeCylinder hΩ T).isClosed.measurableSet.subtype_image hs)
    _ MeasurableSet.univ, Subtype.coe_image_univ]
  exact (isCompact_spaceTimeCylinder hΩ T).measure_lt_top

/-- Density of `globalTrialSpace` in $L^p(Q, \mu)$ for every $1 \le p < \infty$ and every finite
Borel measure $\mu$ on $Q = \overline{\Omega} \times [0, T]$. -/
theorem dense_toLp_globalTrialSpace {d K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (S : AdmissibleLRFMSetting d K Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : MeasureTheory.Measure (spaceTimeCylinder Ω T)) [MeasureTheory.IsFiniteMeasure μ] :
    have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
    Dense (ContinuousMap.toLp p μ ℝ ''
      globalTrialSpace Ω T S.zGlob.continuous_of_finiteDimensional S.thetaGlob) := by
  have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
  exact (ContinuousMap.toLp_denseRange ℝ μ ℝ hp).dense_image
    (ContinuousMap.toLp p μ ℝ).continuous (dense_globalTrialSpace hΩ hT S)

/-- Density of `localTrialSpace` in $L^p(Q, \mu)$ for every $1 \le p < \infty$ and every finite
Borel measure $\mu$ on $Q = \overline{\Omega} \times [0, T]$. -/
theorem dense_toLp_localTrialSpace {d K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (S : AdmissibleLRFMSetting d K Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : MeasureTheory.Measure (spaceTimeCylinder Ω T)) [MeasureTheory.IsFiniteMeasure μ] :
    have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
    Dense (ContinuousMap.toLp p μ ℝ '' localTrialSpace Ω T S.pou S.patch S.thetaLoc) := by
  have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
  exact (ContinuousMap.toLp_denseRange ℝ μ ℝ hp).dense_image
    (ContinuousMap.toLp p μ ℝ).continuous (dense_localTrialSpace hΩ hT S)

/-- Density of both `globalTrialSpace` and `localTrialSpace` in $L^p(Q)$ with respect to the
canonical Lebesgue subtype measure `cylinderVolume Ω T` on $Q = \overline{\Omega} \times [0, T]$. -/
theorem dense_toLp_cylinderVolume {d K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (S : AdmissibleLRFMSetting d K Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
    have : MeasureTheory.IsFiniteMeasure (cylinderVolume Ω T) :=
      isFiniteMeasure_cylinderVolume hΩ T
    Dense (ContinuousMap.toLp p (cylinderVolume Ω T) ℝ ''
      globalTrialSpace Ω T S.zGlob.continuous_of_finiteDimensional S.thetaGlob) ∧
    Dense (ContinuousMap.toLp p (cylinderVolume Ω T) ℝ ''
      localTrialSpace Ω T S.pou S.patch S.thetaLoc) := by
  have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
  have : MeasureTheory.IsFiniteMeasure (cylinderVolume Ω T) :=
    isFiniteMeasure_cylinderVolume hΩ T
  exact ⟨dense_toLp_globalTrialSpace hΩ hT S p hp (cylinderVolume Ω T),
    dense_toLp_localTrialSpace hΩ hT S p hp (cylinderVolume Ω T)⟩

/-- Combined universal approximation statement for deterministic L-RFM trial spaces: under
`AdmissibleLRFMSetting`, both `globalTrialSpace` and `localTrialSpace` are dense in
$C(Q, \mathbb{R})$ in the supremum norm and in $L^p(Q, \mu)$ for every $1 \le p < \infty$ and
every finite Borel measure $\mu$ on $Q = \overline{\Omega} \times [0, T]$. -/
theorem lrfm_universal_density {d K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hT : 0 ≤ T) (S : AdmissibleLRFMSetting d K Ω) :
    Dense (globalTrialSpace Ω T S.zGlob.continuous_of_finiteDimensional S.thetaGlob) ∧
    Dense (localTrialSpace Ω T S.pou S.patch S.thetaLoc) ∧
    (have : CompactSpace (spaceTimeCylinder Ω T) := compactSpace_spaceTimeCylinder hΩ T
     ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
       ∀ (μ : MeasureTheory.Measure (spaceTimeCylinder Ω T)) [MeasureTheory.IsFiniteMeasure μ],
         Dense (ContinuousMap.toLp p μ ℝ ''
           globalTrialSpace Ω T S.zGlob.continuous_of_finiteDimensional S.thetaGlob) ∧
         Dense (ContinuousMap.toLp p μ ℝ ''
           localTrialSpace Ω T S.pou S.patch S.thetaLoc)) :=
  ⟨dense_globalTrialSpace hΩ hT S, dense_localTrialSpace hΩ hT S, fun p _ hp μ _ ↦
    ⟨dense_toLp_globalTrialSpace hΩ hT S p hp μ, dense_toLp_localTrialSpace hΩ hT S p hp μ⟩⟩

end Papers.arxiv_2606_15571

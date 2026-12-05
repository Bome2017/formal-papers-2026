module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Han, "Global and local error bounds:
   characterizations via directional derivatives and tangent cones", arXiv:2607.29004,
   https://arxiv.org/abs/2607.29004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2607_29004.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Local Error Bounds, Exact Moduli, and Concrete Two-Dimensional Witnesses

This module formalizes, under standard Lean axioms, the local sharp-minimum characterization,
exact optimal local error bound modulus, failure criterion, kernel tangent-cone inclusion,
directional-derivative lower bound via tangent-cone distance, concrete sharpness counterexample,
and joint intended-domain witness for Yu Han, *"Global and local error bounds: characterizations
via directional derivatives and tangent cones"* (`arXiv:2607.29004`).

## Main declarations

- **Local sharp minimum characterization and exact modulus**:
  `unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt`,
  `sharpMinimumModulus_toEReal_eq_unitSphereMinDirDeriv`.
- **Optimal local error bound constant and failure criterion**:
  `hasLocalErrorBoundAt_and_optimalConst_of_unitSphereMinDirDeriv_pos`,
  `not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_zero`,
  `not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_eq_zero`.
- **Two-dimensional sharpness counterexample**:
  `unitSquare2`, `unitSquare2_def`, `mem_unitSquare2_iff`,
  `minCoordEReal`, `minCoordEReal_def`, `minCoordEReal_apply`,
  `isConcaveOnEReal_minCoordEReal`, `isLipschitzWith_one_minCoordEReal`,
  `minCoordEReal_nonneg_on_unitSquare2`, `zeroSet_minCoordEReal_unitSquare2`,
  `zero_mem_zeroSet_minCoordEReal`, `posTangentConeAt_unitSquare2_zero`,
  `hasDirDerivAt_minCoordEReal_zero`, `dirDeriv_minCoordEReal_zero`,
  `unitSphereMinDirDeriv_minCoordEReal_zero`, `infDist_zeroSet_minCoordEReal_eq`,
  `hasErrorBoundOn_minCoordEReal_unitSquare2`, `hasLocalErrorBoundAt_minCoordEReal_zero`,
  `optimalLocalErrorBoundConst_minCoordEReal_zero`,
  `posTangentConeAt_zeroSet_minCoordEReal_zero`,
  `not_exists_dirDeriv_zero_sdiff_tangentCone_minCoordEReal`.
- **Kernel inclusion and tangent-cone distance lower bound**:
  `dirDeriv_eq_zero_subset_posTangentConeAt_zeroSet`,
  `inv_mul_infDist_posTangentConeAt_le_dirDeriv`.
- **Joint intended-domain non-vacuity witness**:
  `normEReal2`, `normEReal2_def`, `normEReal2_apply`,
  `joint_intended_domain_witness_unitSquare2_norm`.

## Source correspondence

Read against `Global_and_local_error_bounds.tex`:

- Section 4 `\label{TRgfd}` (lines 982–1063):
  `unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt`,
  `sharpMinimumModulus_toEReal_eq_unitSphereMinDirDeriv`.
- Section 4 `\label{TYXWs}` (lines 1075–1198):
  `hasLocalErrorBoundAt_and_optimalConst_of_unitSphereMinDirDeriv_pos`,
  `not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_zero`,
  `not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_eq_zero`.
- Section 4 Example 4.1 (lines 1210–1251):
  `unitSquare2`, `minCoordEReal`, `isConcaveOnEReal_minCoordEReal`,
  `isLipschitzWith_one_minCoordEReal`, `minCoordEReal_nonneg_on_unitSquare2`,
  `zeroSet_minCoordEReal_unitSquare2`, `zero_mem_zeroSet_minCoordEReal`,
  `posTangentConeAt_unitSquare2_zero`, `hasDirDerivAt_minCoordEReal_zero`,
  `dirDeriv_minCoordEReal_zero`, `unitSphereMinDirDeriv_minCoordEReal_zero`,
  `infDist_zeroSet_minCoordEReal_eq`, `hasErrorBoundOn_minCoordEReal_unitSquare2`,
  `hasLocalErrorBoundAt_minCoordEReal_zero`, `optimalLocalErrorBoundConst_minCoordEReal_zero`,
  `posTangentConeAt_zeroSet_minCoordEReal_zero`,
  `not_exists_dirDeriv_zero_sdiff_tangentCone_minCoordEReal`.
- Section 4 `\label{CtgXEQ}` (lines 1254–1260):
  `dirDeriv_eq_zero_subset_posTangentConeAt_zeroSet`.
- Section 4 `\label{TnbEQ}` (lines 1266–1336):
  `inv_mul_infDist_posTangentConeAt_le_dirDeriv`.
- Section 4 joint Euclidean witness:
  `normEReal2`, `joint_intended_domain_witness_unitSquare2_norm`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_29004

/-! ### Private analytical helpers for Lipschitz directional derivatives and isolated points -/

section PrivateHelpers

/-- Along a tangent-cone approximating sequence `x_k = x₀ + t_k • w_k` (`t_k > 0`, `t_k → 0`,
`w_k → v`), if `(θ x₀).toReal = 0`, `IsLipschitzWith L θ`, and `HasDirDerivAt θ d x₀ v`, then
`(θ x_k).toReal / t_k → d`. -/
private lemma tendsto_secant_along_tangent_seq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {θ : X → EReal} {L d : ℝ} {x₀ v : X}
    (hx₀0 : (θ x₀).toReal = 0) (hLip : IsLipschitzWith L θ)
    (hDir : HasDirDerivAt θ d x₀ v) {t : ℕ → ℝ} {w : ℕ → X}
    (ht_pos : ∀ k, 0 < t k) (ht_lim : Tendsto t atTop (𝓝 0))
    (hw_lim : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun k ↦ (θ (x₀ + t k • w k)).toReal / t k) atTop (𝓝 d) := by
  have ht_nhdsWithin : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩
  have hray : Tendsto (fun k ↦ (θ (x₀ + t k • v)).toReal / t k) atTop (𝓝 d) := by
    have h1 := hDir.tendsto_div.comp ht_nhdsWithin
    simpa [Function.comp_def, hx₀0] using h1
  have herr : Tendsto
      (fun k ↦ (θ (x₀ + t k • w k)).toReal / t k - (θ (x₀ + t k • v)).toReal / t k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm0 : Tendsto (fun k ↦ L * ‖w k - v‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).const_mul L
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm0
    have htk : 0 < t k := ht_pos k
    have hdiff : (θ (x₀ + t k • w k)).toReal / t k - (θ (x₀ + t k • v)).toReal / t k =
        ((θ (x₀ + t k • w k)).toReal - (θ (x₀ + t k • v)).toReal) / t k := by ring
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos htk, div_le_iff₀ htk]
    calc
      |(θ (x₀ + t k • w k)).toReal - (θ (x₀ + t k • v)).toReal|
        ≤ L * ‖(x₀ + t k • w k) - (x₀ + t k • v)‖ := hLip.abs_toReal_sub_le _ _
      _ = L * ‖t k • (w k - v)‖ := by rw [add_sub_add_left_eq_sub, ← smul_sub]
      _ = L * ‖w k - v‖ * t k := by
        rw [norm_smul, Real.norm_of_nonneg htk.le]
        ring
  simpa using hray.add herr

/-- If `x₀ ∈ zeroSet θ A`, `θ ≥ 0` on `A`, and `IsLipschitzWith L θ`, then `0 ≤ d` whenever
`v ∈ posTangentConeAt A x₀` and `HasDirDerivAt θ d x₀ v`. -/
private lemma dirDeriv_nonneg_of_mem_zeroSet {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {θ : X → EReal} {A : Set X} {L d : ℝ} {x₀ v : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hθ_nonneg : ∀ y ∈ A, 0 ≤ θ y) (hLip : IsLipschitzWith L θ)
    (hv : v ∈ posTangentConeAt A x₀) (hDir : HasDirDerivAt θ d x₀ v) :
    0 ≤ d := by
  rcases mem_posTangentConeAt_iff_exists_seq.mp hv with ⟨t, w, ht_pos, ht_lim, hw_lim, hmem⟩
  have hx₀0 : (θ x₀).toReal = 0 := by simp [hx₀.2]
  have hlim := tendsto_secant_along_tangent_seq hx₀0 hLip hDir ht_pos ht_lim hw_lim
  refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  exact div_nonneg (EReal.toReal_nonneg (hθ_nonneg _ (hmem k))) (ht_pos k).le

/-- In a finite-dimensional normed space, if `{v ∈ posTangentConeAt A x₀ | ‖v‖ = 1}` is empty,
then `x₀` is isolated in `A`. -/
private lemma exists_ball_inter_subset_singleton_of_unitSphereTangent_empty {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set X} {x₀ : X} (hempty : {v ∈ posTangentConeAt A x₀ | ‖v‖ = 1} = ∅) :
    ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ, x = x₀ := by
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ x ∈ A, 0 < ‖x - x₀‖ ∧ ‖x - x₀‖ < 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    rcases hnot (1 / ((m : ℝ) + 1)) hm with ⟨x, ⟨hxA, hxball⟩, hxx₀⟩
    refine ⟨x, hxA, norm_sub_pos_iff.mpr hxx₀, ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hxball
  choose x hxA hpos hlt using hex
  let t : ℕ → ℝ := fun m ↦ ‖x m - x₀‖
  let u : ℕ → X := fun m ↦ (t m)⁻¹ • (x m - x₀)
  have hu_sphere : ∀ m, u m ∈ Metric.sphere (0 : X) 1 := fun m ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, u, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos m).le),
      inv_mul_cancel₀ (hpos m).ne']
  obtain ⟨v, hv_sphere, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : X) 1).tendsto_subseq hu_sphere
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ (hpos (φ m)).le) (fun m ↦ (hlt (φ m)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hv_tan : v ∈ posTangentConeAt A x₀ := by
    refine mem_posTangentConeAt_iff_exists_seq.mpr
      ⟨t ∘ φ, u ∘ φ, fun m ↦ hpos (φ m), ht_lim, hu_lim, fun m ↦ ?_⟩
    simp only [Function.comp_apply, u, t]
    rw [smul_inv_smul₀ (hpos (φ m)).ne', add_sub_cancel]
    exact hxA (φ m)
  have hv_mem : v ∈ {w ∈ posTangentConeAt A x₀ | ‖w‖ = 1} :=
    ⟨hv_tan, by simpa [Metric.mem_sphere] using hv_sphere⟩
  rw [hempty] at hv_mem
  exact hv_mem

/-- Quantitative sharp-minimum lower bound for any real `κ` strictly below
`unitSphereMinDirDeriv θ A x₀` in finite dimensions. -/
private lemma exists_ball_sharpMinimum_of_lt_unitSphereMinDirDeriv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {θ : X → EReal} {A : Set X} {L κ : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v)
    (hκ : (κ : EReal) < unitSphereMinDirDeriv θ A x₀) :
    ∃ δ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ, ((κ * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x := by
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ x ∈ A, 0 < ‖x - x₀‖ ∧ ‖x - x₀‖ < 1 / ((m : ℝ) + 1) ∧
      (θ x).toReal < κ * ‖x - x₀‖ := fun m ↦ by
    have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
    rcases hnot (1 / ((m : ℝ) + 1)) hm with ⟨x, ⟨hxA, hxball⟩, hlt⟩
    have hlt_real : (θ x).toReal < κ * ‖x - x₀‖ := by
      rw [hLip.coe_toReal x, EReal.coe_lt_coe_iff] at hlt
      exact hlt
    have hne : x ≠ x₀ := by
      intro heq
      subst heq
      have h0 : (θ x).toReal = 0 := by simp [hx₀.2]
      simp [h0] at hlt_real
    refine ⟨x, hxA, norm_sub_pos_iff.mpr hne, ?_, hlt_real⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hxball
  choose x hxA hpos hball hlt using hex
  let t : ℕ → ℝ := fun m ↦ ‖x m - x₀‖
  let u : ℕ → X := fun m ↦ (t m)⁻¹ • (x m - x₀)
  have hu_sphere : ∀ m, u m ∈ Metric.sphere (0 : X) 1 := fun m ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, u, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos m).le),
      inv_mul_cancel₀ (hpos m).ne']
  obtain ⟨v, hv_sphere, φ, hφ_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : X) 1).tendsto_subseq hu_sphere
  have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ (hpos (φ m)).le) (fun m ↦ (hball (φ m)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hx_eq : ∀ m, x₀ + t m • u m = x m := fun m ↦ by
    simp only [u, t]
    rw [smul_inv_smul₀ (hpos m).ne', add_sub_cancel]
  have hv_tan : v ∈ posTangentConeAt A x₀ := by
    refine mem_posTangentConeAt_iff_exists_seq.mpr
      ⟨t ∘ φ, u ∘ φ, fun m ↦ hpos (φ m), ht_lim, hu_lim, fun m ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [hx_eq (φ m)]
    exact hxA (φ m)
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_sphere
  have hx₀0 : (θ x₀).toReal = 0 := by simp [hx₀.2]
  have hsec := tendsto_secant_along_tangent_seq hx₀0 hLip (hDir v hv_tan).hasDirDerivAt
    (fun m ↦ hpos (φ m)) ht_lim hu_lim
  have hle_κ : dirDeriv θ x₀ v ≤ κ := by
    refine le_of_tendsto hsec (Eventually.of_forall fun m ↦ ?_)
    change (θ (x₀ + t (φ m) • u (φ m))).toReal / t (φ m) ≤ κ
    rw [hx_eq (φ m)]
    exact (div_lt_iff₀ (hpos (φ m))).mpr (hlt (φ m)) |>.le
  have hφ_le : unitSphereMinDirDeriv θ A x₀ ≤ (κ : EReal) :=
    (unitSphereMinDirDeriv_le_of_mem hv_tan hv_norm).trans (EReal.coe_le_coe_iff.mpr hle_κ)
  exact not_le_of_gt hκ hφ_le

/-- Converse direction of the local sharp minimum bound: if `((κ * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x`
for all `x ∈ A ∩ Metric.ball x₀ δ`, then `(κ : EReal) ≤ unitSphereMinDirDeriv θ A x₀`. -/
private lemma le_unitSphereMinDirDeriv_of_ball_sharpMinimum {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → EReal} {A : Set X} {L κ δ : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v)
    (hδ : 0 < δ)
    (hbound : ∀ x ∈ A ∩ Metric.ball x₀ δ, ((κ * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x) :
    (κ : EReal) ≤ unitSphereMinDirDeriv θ A x₀ := by
  rw [le_unitSphereMinDirDeriv_iff]
  intro v hv hv_norm
  rw [EReal.coe_le_coe_iff]
  rcases mem_posTangentConeAt_iff_exists_seq.mp hv with ⟨t, w, ht_pos, ht_lim, hw_lim, hmem⟩
  have hx₀0 : (θ x₀).toReal = 0 := by simp [hx₀.2]
  have hsec := tendsto_secant_along_tangent_seq hx₀0 hLip (hDir v hv).hasDirDerivAt
    ht_pos ht_lim hw_lim
  have htw0 : Tendsto (fun k ↦ t k • w k) atTop (𝓝 (0 : X)) := by
    simpa using ht_lim.smul hw_lim
  have hball_ev : ∀ᶠ k in atTop, x₀ + t k • w k ∈ Metric.ball x₀ δ := by
    have hnorm_lt : ∀ᶠ k in atTop, ‖t k • w k‖ < δ :=
      (tendsto_zero_iff_norm_tendsto_zero.mp htw0).eventually (Iio_mem_nhds hδ)
    filter_upwards [hnorm_lt] with k hk
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  have hrhs_lim : Tendsto (fun k ↦ κ * ‖w k‖) atTop (𝓝 κ) := by
    simpa [hv_norm] using hw_lim.norm.const_mul κ
  refine le_of_tendsto_of_tendsto hrhs_lim hsec ?_
  filter_upwards [hball_ev] with k hk
  have htk : 0 < t k := ht_pos k
  have hineq := hbound (x₀ + t k • w k) ⟨hmem k, hk⟩
  rw [hLip.coe_toReal (x₀ + t k • w k), EReal.coe_le_coe_iff] at hineq
  have hnorm_eq : ‖(x₀ + t k • w k) - x₀‖ = t k * ‖w k‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htk.le]
  rw [hnorm_eq] at hineq
  rw [le_div_iff₀ htk]
  linarith

end PrivateHelpers

/-! ### Local sharp minimum characterization and exact modulus -/

section LocalSharpMinimum

/-- In a finite-dimensional normed space, for `x₀ ∈ zeroSet θ A` and an `L`-Lipschitz function `θ`
that is directionally differentiable along `posTangentConeAt A x₀`, positivity of the unit-sphere
minimal directional derivative `unitSphereMinDirDeriv θ A x₀` is equivalent to `θ` having a local
sharp minimum on `A` at `x₀`. -/
theorem unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {θ : X → EReal} {A : Set X} {L : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v) :
    0 < unitSphereMinDirDeriv θ A x₀ ↔ HasLocalSharpMinimumAt θ A x₀ := by
  constructor
  · intro hpos
    rcases eq_or_ne (unitSphereMinDirDeriv θ A x₀) ⊤ with htop | hntop
    · have hκ : ((1 : ℝ) : EReal) < unitSphereMinDirDeriv θ A x₀ :=
        htop ▸ EReal.coe_lt_top (1 : ℝ)
      rcases exists_ball_sharpMinimum_of_lt_unitSphereMinDirDeriv hx₀ hLip hDir hκ with
        ⟨δ, hδ, hbound⟩
      exact hasLocalSharpMinimumAt_iff.mpr ⟨1, one_pos, δ, hδ, hbound⟩
    · have hnbot : unitSphereMinDirDeriv θ A x₀ ≠ ⊥ :=
        ne_bot_of_le_ne_bot EReal.zero_ne_bot hpos.le
      set φ : ℝ := (unitSphereMinDirDeriv θ A x₀).toReal
      have hφ_coe : (φ : EReal) = unitSphereMinDirDeriv θ A x₀ := EReal.coe_toReal hntop hnbot
      have hφ_pos : 0 < φ := by
        rw [← EReal.coe_pos, hφ_coe]
        exact hpos
      have hκ : ((φ / 2 : ℝ) : EReal) < unitSphereMinDirDeriv θ A x₀ := by
        rw [← hφ_coe, EReal.coe_lt_coe_iff]
        linarith
      rcases exists_ball_sharpMinimum_of_lt_unitSphereMinDirDeriv hx₀ hLip hDir hκ with
        ⟨δ, hδ, hbound⟩
      exact hasLocalSharpMinimumAt_iff.mpr ⟨φ / 2, by positivity, δ, hδ, hbound⟩
  · intro hsharp
    rcases hasLocalSharpMinimumAt_iff.mp hsharp with ⟨κ, hκ, δ, hδ, hbound⟩
    have hle := le_unitSphereMinDirDeriv_of_ball_sharpMinimum hx₀ hLip hDir hδ hbound
    exact (EReal.coe_pos.mpr hκ).trans_le hle

/-- In a finite-dimensional normed space, when `x₀ ∈ zeroSet θ A`, `θ ≥ 0` on `A`, and `θ` is
`L`-Lipschitz and directionally differentiable along `posTangentConeAt A x₀`, the local
sharp-minimum modulus `(sharpMinimumModulus θ A x₀).toEReal` equals
`unitSphereMinDirDeriv θ A x₀`. -/
theorem sharpMinimumModulus_toEReal_eq_unitSphereMinDirDeriv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {θ : X → EReal} {A : Set X} {L : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hθ_nonneg : ∀ y ∈ A, 0 ≤ θ y) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v) :
    (sharpMinimumModulus θ A x₀).toEReal = unitSphereMinDirDeriv θ A x₀ := by
  have hφ_nonneg : 0 ≤ unitSphereMinDirDeriv θ A x₀ := by
    rw [le_unitSphereMinDirDeriv_iff]
    intro v hv _
    exact EReal.coe_nonneg.mpr
      (dirDeriv_nonneg_of_mem_zeroSet hx₀ hθ_nonneg hLip hv (hDir v hv).hasDirDerivAt)
  rcases hφ_nonneg.eq_or_lt with hφ0 | hφ_pos
  · have hnot : ¬ HasLocalSharpMinimumAt θ A x₀ := by
      rw [← unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt hx₀ hLip hDir, ← hφ0]
      exact lt_irrefl 0
    rw [sharpMinimumModulus_eq_zero_iff.mpr hnot, ← hφ0, EReal.coe_ennreal_zero]
  · rcases eq_or_ne (unitSphereMinDirDeriv θ A x₀) ⊤ with htop | hntop
    · have hmod_top : sharpMinimumModulus θ A x₀ = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
        rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with rfl | hr_pos
        · simp
        · have hr_real : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
          have hκ : ((r : ℝ) : EReal) < unitSphereMinDirDeriv θ A x₀ :=
            htop ▸ EReal.coe_lt_top (r : ℝ)
          rcases exists_ball_sharpMinimum_of_lt_unitSphereMinDirDeriv hx₀ hLip hDir hκ with
            ⟨δ, hδ, hbound⟩
          have hle := le_sharpMinimumModulus_of_bound hr_real hδ hbound
          simpa [ENNReal.ofReal_coe_nnreal] using hle
      rw [hmod_top, htop, EReal.coe_ennreal_top]
    · have hnbot : unitSphereMinDirDeriv θ A x₀ ≠ ⊥ :=
        ne_bot_of_le_ne_bot EReal.zero_ne_bot hφ_pos.le
      set φ : ℝ := (unitSphereMinDirDeriv θ A x₀).toReal
      have hφ_coe : (φ : EReal) = unitSphereMinDirDeriv θ A x₀ := EReal.coe_toReal hntop hnbot
      have hφ_real_pos : 0 < φ := by
        rw [← EReal.coe_pos, hφ_coe]
        exact hφ_pos
      have hmod_eq : sharpMinimumModulus θ A x₀ = ENNReal.ofReal φ := by
        refine le_antisymm ?_ ?_
        · rw [sharpMinimumModulus_def, sSup_le_iff]
          rintro _ ⟨r, -, rfl, δ, hδ, hbound⟩
          have hr_le : (r : EReal) ≤ unitSphereMinDirDeriv θ A x₀ :=
            le_unitSphereMinDirDeriv_of_ball_sharpMinimum hx₀ hLip hDir hδ hbound
          rw [← hφ_coe, EReal.coe_le_coe_iff] at hr_le
          exact ENNReal.ofReal_le_ofReal hr_le
        · refine le_of_forall_lt fun c hc ↦ ?_
          rcases eq_or_lt_of_le (bot_le : 0 ≤ c) with rfl | hc_pos
          · have hsharp :=
              (unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt hx₀ hLip hDir).mp hφ_pos
            exact sharpMinimumModulus_pos_iff.mpr hsharp
          · have hc_top : c ≠ ⊤ := (hc.trans (ENNReal.ofReal_lt_top)).ne
            have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top
            have hc_lt_φ : c.toReal < φ :=
              (ENNReal.toReal_lt_toReal hc_top ENNReal.ofReal_ne_top).mpr hc
                |>.trans_eq (ENNReal.toReal_ofReal hφ_real_pos.le)
            let r : ℝ := (c.toReal + φ) / 2
            have hr_pos : 0 < r := by positivity
            have hκ : (r : EReal) < unitSphereMinDirDeriv θ A x₀ := by
              rw [← hφ_coe, EReal.coe_lt_coe_iff]
              dsimp only [r]
              linarith
            rcases exists_ball_sharpMinimum_of_lt_unitSphereMinDirDeriv hx₀ hLip hDir hκ with
              ⟨δ, hδ, hbound⟩
            have hle := le_sharpMinimumModulus_of_bound hr_pos hδ hbound
            have hc_lt_r : c < ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_toReal hc_top]
              exact ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr (by dsimp only [r]; linarith)
            exact hc_lt_r.trans_le hle
      rw [hmod_eq, EReal.coe_ennreal_ofReal, max_eq_left hφ_real_pos.le, hφ_coe]

end LocalSharpMinimum

/-! ### Optimal local error bound constant and failure criterion -/

section OptimalLocalErrorBound

/-- In a finite-dimensional normed space, if `x₀ ∈ zeroSet θ A`, `θ` is `L`-Lipschitz and
directionally differentiable along `posTangentConeAt A x₀`, and
`0 < unitSphereMinDirDeriv θ A x₀`, then `θ` admits a local error bound on `A` at `x₀` and its
optimal local error bound constant equals `(unitSphereMinDirDeriv θ A x₀).toENNReal⁻¹ < ⊤`. -/
theorem hasLocalErrorBoundAt_and_optimalConst_of_unitSphereMinDirDeriv_pos {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {θ : X → EReal} {A : Set X} {L : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v)
    (hφ : 0 < unitSphereMinDirDeriv θ A x₀) :
    HasLocalErrorBoundAt θ A x₀ ∧
      optimalLocalErrorBoundConst θ A x₀ = (unitSphereMinDirDeriv θ A x₀).toENNReal⁻¹ ∧
      optimalLocalErrorBoundConst θ A x₀ < ⊤ := by
  have hS₀_ne : (zeroSet θ A).Nonempty := ⟨x₀, hx₀⟩
  rcases eq_or_ne (unitSphereMinDirDeriv θ A x₀) ⊤ with htop | hntop
  · have hempty : {v ∈ posTangentConeAt A x₀ | ‖v‖ = 1} = ∅ := by
      by_contra hne_empty
      rcases Set.nonempty_iff_ne_empty.mpr hne_empty with ⟨v, hv, hv_norm⟩
      have hle := unitSphereMinDirDeriv_le_of_mem (θ := θ) hv hv_norm
      rw [htop] at hle
      exact EReal.coe_ne_top (dirDeriv θ x₀ v) (top_le_iff.mp hle)
    rcases exists_ball_inter_subset_singleton_of_unitSphereTangent_empty hempty with ⟨δ, hδ, hiso⟩
    have hall_r : ∀ r > (0 : ℝ), optimalLocalErrorBoundConst θ A x₀ ≤ ENNReal.ofReal r := by
      intro r hr
      refine optimalLocalErrorBoundConst_le_of_bound hr hδ fun x hx ↦ ?_
      have hxx₀ : x = x₀ := hiso x hx
      subst hxx₀
      rw [infEDist_zeroSet_toEReal hS₀_ne x, Metric.infDist_zero_of_mem hx₀, hx₀.2,
        EReal.coe_zero, mul_zero]
    have hopt0 : optimalLocalErrorBoundConst θ A x₀ = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      have hεr : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      simpa [ENNReal.ofReal_coe_nnreal] using hall_r (ε : ℝ) hεr
    have hEB : HasLocalErrorBoundAt θ A x₀ :=
      optimalLocalErrorBoundConst_lt_top_iff.mp (by simp [hopt0])
    refine ⟨hEB, ?_, by simp [hopt0]⟩
    rw [hopt0, htop, EReal.toENNReal_top, ENNReal.inv_top]
  · have hnbot : unitSphereMinDirDeriv θ A x₀ ≠ ⊥ :=
      ne_bot_of_le_ne_bot EReal.zero_ne_bot hφ.le
    set φ : ℝ := (unitSphereMinDirDeriv θ A x₀).toReal
    have hφ_coe : (φ : EReal) = unitSphereMinDirDeriv θ A x₀ := EReal.coe_toReal hntop hnbot
    have hφ_pos : 0 < φ := by
      rw [← EReal.coe_pos, hφ_coe]
      exact hφ
    -- Upper bound: for every `η ∈ (0, φ)`, `1 / (φ - η)` is a valid local error bound constant
    have hub_eta : ∀ η : ℝ, 0 < η → η < φ →
        ∃ δ₀ > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball x₀ δ₀,
          (((φ - η) * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x ∧
          (Metric.infEDist x (zeroSet θ A)).toEReal ≤ ((1 / (φ - η) : ℝ) : EReal) * θ x := by
      intro η hη hηφ
      have hκ_lt : (((φ - η : ℝ)) : EReal) < unitSphereMinDirDeriv θ A x₀ := by
        rw [← hφ_coe, EReal.coe_lt_coe_iff]
        linarith
      rcases exists_ball_sharpMinimum_of_lt_unitSphereMinDirDeriv hx₀ hLip hDir hκ_lt with
        ⟨δ₀, hδ₀, hsharp⟩
      refine ⟨δ₀, hδ₀, fun x hx ↦ ⟨hsharp x hx, ?_⟩⟩
      have hdist_le : Metric.infDist x (zeroSet θ A) ≤ ‖x - x₀‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hx₀
      have hsharp_real : (φ - η) * ‖x - x₀‖ ≤ (θ x).toReal := by
        have h1 := hsharp x hx
        rw [hLip.coe_toReal x, EReal.coe_le_coe_iff] at h1
        exact h1
      have hφε_pos : 0 < φ - η := by linarith
      have hreal_eb : Metric.infDist x (zeroSet θ A) ≤ (1 / (φ - η)) * (θ x).toReal := by
        have h1 : (φ - η) * Metric.infDist x (zeroSet θ A) ≤ (θ x).toReal :=
          (mul_le_mul_of_nonneg_left hdist_le hφε_pos.le).trans hsharp_real
        rw [← le_div_iff₀' hφε_pos] at h1
        exact h1.trans_eq (one_div_mul_eq_div _ _).symm
      rw [infEDist_zeroSet_toEReal hS₀_ne x, hLip.coe_toReal x, ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      exact hreal_eb
    have hEB : HasLocalErrorBoundAt θ A x₀ := by
      rcases hub_eta (φ / 2) (by linarith) (by linarith) with ⟨δ₀, hδ₀, hbound⟩
      have hpos_half : 0 < 1 / (φ - φ / 2) := one_div_pos.mpr (by linarith)
      exact hasLocalErrorBoundAt_iff.mpr
        ⟨1 / (φ - φ / 2), hpos_half, δ₀, hδ₀, fun x hx ↦ (hbound x hx).2⟩
    -- Upper bound `optimalLocalErrorBoundConst θ A x₀ ≤ ENNReal.ofReal (1 / φ)`
    have hopt_le : optimalLocalErrorBoundConst θ A x₀ ≤ ENNReal.ofReal (1 / φ) := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let εr : ℝ := (ε : ℝ)
      have hεr : 0 < εr := NNReal.coe_pos.mpr hε
      let η : ℝ := min (φ / 2) (εr * φ ^ 2 / (2 * (1 + εr * φ)))
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      have hη_lt : η < φ := (min_le_left _ _).trans_lt (by linarith)
      rcases hub_eta η hη_pos hη_lt with ⟨δ₀, hδ₀, hbound⟩
      have hφε_pos : 0 < φ - η := by linarith
      have hle1 := optimalLocalErrorBoundConst_le_of_bound (one_div_pos.mpr hφε_pos) hδ₀
        (fun x hx ↦ (hbound x hx).2)
      have hreal_bound : 1 / (φ - η) ≤ 1 / φ + εr := by
        have hη_le2 : η ≤ εr * φ ^ 2 / (2 * (1 + εr * φ)) := min_le_right _ _
        have hdenom_pos : 0 < 2 * (1 + εr * φ) := by positivity
        have hmul : η * (2 * (1 + εr * φ)) ≤ εr * φ ^ 2 :=
          (le_div_iff₀ hdenom_pos).mp hη_le2
        rw [div_le_iff₀ hφε_pos]
        have hprod : (1 / φ + εr) * (φ - η) = 1 + εr * φ - η / φ - εr * η := by
          field_simp [hφ_pos.ne']
          ring
        rw [hprod]
        have hη_div_le : η / φ ≤ εr * φ / (2 * (1 + εr * φ)) := by
          rw [div_le_iff₀ hφ_pos]
          calc
            η ≤ εr * φ ^ 2 / (2 * (1 + εr * φ)) := hη_le2
            _ = εr * φ / (2 * (1 + εr * φ)) * φ := by ring
        have h1 : η / φ ≤ εr * φ / 2 := by
          have hge1 : 2 ≤ 2 * (1 + εr * φ) := by nlinarith
          exact hη_div_le.trans (div_le_div_of_nonneg_left (by positivity) two_pos hge1)
        have h2 : εr * η ≤ εr * (φ / 2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hεr.le
        linarith
      calc
        optimalLocalErrorBoundConst θ A x₀ ≤ ENNReal.ofReal (1 / (φ - η)) := hle1
        _ ≤ ENNReal.ofReal (1 / φ + εr) := ENNReal.ofReal_le_ofReal hreal_bound
        _ = ENNReal.ofReal (1 / φ) + ε := by
          rw [ENNReal.ofReal_add (by positivity) hεr.le, ENNReal.ofReal_coe_nnreal]
    -- Isolatedness of `x₀` in `zeroSet θ A` and exact distance `d(x, S₀) = ‖x - x₀‖` near `x₀`
    rcases hub_eta (φ / 2) (by linarith) (by linarith) with ⟨δ₀, hδ₀, hbound₀⟩
    have hiso_S₀ : ∀ y ∈ zeroSet θ A, y ∈ Metric.ball x₀ δ₀ → y = x₀ := by
      intro y hyS₀ hyball
      by_contra hne_y
      have hsharp_y := (hbound₀ y ⟨hyS₀.1, hyball⟩).1
      rw [hyS₀.2, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsharp_y
      have hpos_y : 0 < (φ - φ / 2) * ‖y - x₀‖ :=
        mul_pos (by linarith) (norm_sub_pos_iff.mpr hne_y)
      linarith
    have hdist_eq_ball : ∀ x ∈ Metric.ball x₀ (δ₀ / 2),
        Metric.infDist x (zeroSet θ A) = ‖x - x₀‖ := by
      intro x hxball
      have hxlt : ‖x - x₀‖ < δ₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
      refine le_antisymm ?_ ?_
      · rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hx₀
      · rw [Metric.le_infDist hS₀_ne]
        intro y hyS₀
        rcases eq_or_ne y x₀ with rfl | hyne
        · rw [dist_eq_norm]
        · have hy_ge : δ₀ ≤ ‖y - x₀‖ := by
            by_contra hlt_y
            push Not at hlt_y
            have hyball : y ∈ Metric.ball x₀ δ₀ := by
              simpa [Metric.mem_ball, dist_eq_norm] using hlt_y
            exact hyne (hiso_S₀ y hyS₀ hyball)
          have htri : ‖y - x₀‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
            calc
              ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
              _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
              _ = ‖x - x₀‖ + ‖x - y‖ := by rw [norm_sub_rev, add_comm]
          rw [dist_eq_norm]
          linarith
    -- Lower bound `ENNReal.ofReal (1 / φ) ≤ optimalLocalErrorBoundConst θ A x₀`
    have hle_opt : ENNReal.ofReal (1 / φ) ≤ optimalLocalErrorBoundConst θ A x₀ := by
      rw [optimalLocalErrorBoundConst_def, le_sInf_iff]
      rintro _ ⟨τ', hτ', rfl, δ'', hδ'', hτ'_bound⟩
      refine ENNReal.ofReal_le_ofReal ?_
      let δ : ℝ := min (δ₀ / 2) δ''
      have hδ_pos : 0 < δ := lt_min (by positivity) hδ''
      have hsharp_τ' : ∀ x ∈ A ∩ Metric.ball x₀ δ,
          (((1 / τ') * ‖x - x₀‖ : ℝ) : EReal) ≤ θ x := by
        intro x ⟨hxA, hxball⟩
        have hx1 : x ∈ Metric.ball x₀ (δ₀ / 2) :=
          Metric.ball_subset_ball (min_le_left _ _) hxball
        have hx2 : x ∈ A ∩ Metric.ball x₀ δ'' :=
          ⟨hxA, Metric.ball_subset_ball (min_le_right _ _) hxball⟩
        have heb := hτ'_bound x hx2
        rw [infEDist_zeroSet_toEReal hS₀_ne x, hdist_eq_ball x hx1, hLip.coe_toReal x,
          ← EReal.coe_mul, EReal.coe_le_coe_iff] at heb
        rw [hLip.coe_toReal x, EReal.coe_le_coe_iff]
        have h1 : (1 / τ') * ‖x - x₀‖ ≤ (1 / τ') * (τ' * (θ x).toReal) :=
          mul_le_mul_of_nonneg_left heb (by positivity)
        have h2 : (1 / τ') * (τ' * (θ x).toReal) = (θ x).toReal := by field_simp [hτ'.ne']
        linarith
      have hle_φ := le_unitSphereMinDirDeriv_of_ball_sharpMinimum hx₀ hLip hDir hδ_pos hsharp_τ'
      rw [← hφ_coe, EReal.coe_le_coe_iff] at hle_φ
      exact (one_div_le hτ' hφ_pos).mp hle_φ
    have hopt_eq : optimalLocalErrorBoundConst θ A x₀ = ENNReal.ofReal (1 / φ) :=
      le_antisymm hopt_le hle_opt
    have htoENNReal : (unitSphereMinDirDeriv θ A x₀).toENNReal⁻¹ = ENNReal.ofReal (1 / φ) := by
      rw [← hφ_coe, EReal.real_coe_toENNReal, ← ENNReal.ofReal_inv_of_pos hφ_pos, one_div]
    exact ⟨hEB, hopt_eq.trans htoENNReal.symm, hopt_eq ▸ ENNReal.ofReal_lt_top⟩

/-- Failure criterion for local error bounds in arbitrary real normed spaces: if `x₀ ∈ zeroSet θ A`,
`θ` is `L`-Lipschitz, and there exists a direction
`v₀ ∈ posTangentConeAt A x₀ \ posTangentConeAt (zeroSet θ A) x₀` with `HasDirDerivAt θ 0 x₀ v₀`,
then `θ` has no local error bound on `A` at `x₀` and `optimalLocalErrorBoundConst θ A x₀ = ⊤`. -/
theorem not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → EReal} {A : Set X} {L : ℝ} {x₀ v₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hv₀ : v₀ ∈ posTangentConeAt A x₀ \ posTangentConeAt (zeroSet θ A) x₀)
    (hDeriv0 : HasDirDerivAt θ 0 x₀ v₀) :
    ¬ HasLocalErrorBoundAt θ A x₀ ∧ optimalLocalErrorBoundConst θ A x₀ = ⊤ := by
  have hnotEB : ¬ HasLocalErrorBoundAt θ A x₀ := by
    intro hEB
    rcases hasLocalErrorBoundAt_iff.mp hEB with ⟨τ, hτ, δ, hδ, hbound⟩
    have hS₀_ne : (zeroSet θ A).Nonempty := ⟨x₀, hx₀⟩
    rcases exists_infDist_ray_ge_of_notMem_posTangentConeAt hS₀_ne hv₀.2 with
      ⟨α, hα, t₀, ht₀, hray⟩
    rcases mem_posTangentConeAt_iff_exists_seq.mp hv₀.1 with
      ⟨t, w, ht_pos, ht_lim, hw_lim, hmem⟩
    have hx₀0 : (θ x₀).toReal = 0 := by simp [hx₀.2]
    have hsec0 : Tendsto (fun k ↦ (θ (x₀ + t k • w k)).toReal / t k) atTop (𝓝 0) :=
      tendsto_secant_along_tangent_seq hx₀0 hLip hDeriv0 ht_pos ht_lim hw_lim
    have ht_lt_t₀ : ∀ᶠ k in atTop, t k < t₀ := ht_lim.eventually (Iio_mem_nhds ht₀)
    have hw_close : ∀ᶠ k in atTop, ‖w k - v₀‖ < α / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).eventually (Iio_mem_nhds (by positivity))
    have htw0 : Tendsto (fun k ↦ t k • w k) atTop (𝓝 (0 : X)) := by
      simpa using ht_lim.smul hw_lim
    have hx_ball : ∀ᶠ k in atTop, x₀ + t k • w k ∈ Metric.ball x₀ δ := by
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp htw0).eventually (Iio_mem_nhds hδ)]
        with k hk
      simpa [Metric.mem_ball, dist_eq_norm] using hk
    have hsec_small : ∀ᶠ k in atTop, (θ (x₀ + t k • w k)).toReal / t k < α / (2 * τ) :=
      hsec0.eventually (Iio_mem_nhds (by positivity))
    rcases (ht_lt_t₀.and (hw_close.and (hx_ball.and hsec_small))).exists with
      ⟨k, htk_lt, hwk, hxk_ball, hxk_sec⟩
    have htk : 0 < t k := ht_pos k
    have hray_k : α * t k ≤ Metric.infDist (x₀ + t k • v₀) (zeroSet θ A) :=
      hray (t k) ⟨htk, htk_lt⟩
    have hlip_dist :
        Metric.infDist (x₀ + t k • v₀) (zeroSet θ A) ≤
          Metric.infDist (x₀ + t k • w k) (zeroSet θ A) +
            dist (x₀ + t k • v₀) (x₀ + t k • w k) :=
      Metric.infDist_le_infDist_add_dist
    have hstep_dist : dist (x₀ + t k • v₀) (x₀ + t k • w k) = t k * ‖w k - v₀‖ := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg htk.le, norm_sub_rev]
    have hdist_xk : (α / 2) * t k ≤ Metric.infDist (x₀ + t k • w k) (zeroSet θ A) := by
      have h1 : t k * ‖w k - v₀‖ ≤ t k * (α / 2) :=
        mul_le_mul_of_nonneg_left hwk.le htk.le
      linarith
    have heb_k := hbound (x₀ + t k • w k) ⟨hmem k, hxk_ball⟩
    rw [infEDist_zeroSet_toEReal hS₀_ne, hLip.coe_toReal, ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at heb_k
    have hθ_ge : (α / 2) * t k ≤ τ * (θ (x₀ + t k • w k)).toReal := hdist_xk.trans heb_k
    have hquot_ge : α / (2 * τ) ≤ (θ (x₀ + t k • w k)).toReal / t k := by
      rw [div_le_div_iff₀ (by positivity) htk]
      linarith
    linarith
  exact ⟨hnotEB, optimalLocalErrorBoundConst_eq_top_iff.mpr hnotEB⟩

/-- Wrapper failure criterion phrased in terms of `DirDifferentiableAt θ x₀ v₀` and
`dirDeriv θ x₀ v₀ = 0`. -/
theorem not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → EReal} {A : Set X} {L : ℝ} {x₀ v₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hv₀ : v₀ ∈ posTangentConeAt A x₀ \ posTangentConeAt (zeroSet θ A) x₀)
    (hDir : DirDifferentiableAt θ x₀ v₀) (hDeriv0 : dirDeriv θ x₀ v₀ = 0) :
    ¬ HasLocalErrorBoundAt θ A x₀ ∧ optimalLocalErrorBoundConst θ A x₀ = ⊤ :=
  not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_zero hx₀ hLip hv₀
    (hDeriv0 ▸ hDir.hasDirDerivAt)

end OptimalLocalErrorBound

/-! ### Two-dimensional sharpness counterexample on `EuclideanSpace ℝ (Fin 2)` -/

section CounterexampleUnitSquare2

/-- Unit square `[0, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `unitSquare2`. -/
theorem unitSquare2_def :
    unitSquare2 = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitSquare2`. -/
@[simp, grind =]
theorem mem_unitSquare2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare2 ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Coordinate-minimum functional `θ(x) = min (x 0) (x 1)` on `EuclideanSpace ℝ (Fin 2)`, valued
in `EReal`. -/
noncomputable def minCoordEReal (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((min (x 0) (x 1) : ℝ) : EReal)

/-- Definitional equality for `minCoordEReal`. -/
theorem minCoordEReal_def (x : EuclideanSpace ℝ (Fin 2)) :
    minCoordEReal x = ((min (x 0) (x 1) : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `minCoordEReal`. -/
@[simp, grind =]
theorem minCoordEReal_apply (x : EuclideanSpace ℝ (Fin 2)) :
    minCoordEReal x = ((min (x 0) (x 1) : ℝ) : EReal) :=
  rfl

/-- Helper rewriting `unitSquare2` as the preimage of a `Fin 2 → ℝ` product box under
`EuclideanSpace.equiv (Fin 2) ℝ`. -/
private lemma unitSquare2_eq_preimage_pi_Icc :
    unitSquare2 = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  rw [mem_unitSquare2_iff, mem_preimage, mem_univ_pi, Fin.forall_fin_two]
  rfl

/-- Concavity of `minCoordEReal` on the ambient space `Set.univ`. -/
theorem isConcaveOnEReal_minCoordEReal : IsConcaveOnEReal Set.univ minCoordEReal := by
  change IsConcaveOnEReal Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦
    ((min (x 0) (x 1) : ℝ) : EReal))
  rw [isConcaveOnEReal_coe_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine le_min ?_ ?_
  · have h1 : min (x 0) (x 1) ≤ x 0 := min_le_left _ _
    have h2 : min (y 0) (y 1) ≤ y 0 := min_le_left _ _
    nlinarith
  · have h1 : min (x 0) (x 1) ≤ x 1 := min_le_right _ _
    have h2 : min (y 0) (y 1) ≤ y 1 := min_le_right _ _
    nlinarith

/-- Global `1`-Lipschitz continuity of `minCoordEReal` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLipschitzWith_one_minCoordEReal : IsLipschitzWith 1 minCoordEReal := by
  change IsLipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
    ((min (x 0) (x 1) : ℝ) : EReal))
  rw [isLipschitzWith_coe_iff]
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  rw [one_mul, abs_le]
  have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  rw [abs_le] at h0 h1
  constructor
  · have hy : min (y 0) (y 1) ≤ y 0 ∧ min (y 0) (y 1) ≤ y 1 := ⟨min_le_left _ _, min_le_right _ _⟩
    rcases min_cases (x 0) (x 1) with ⟨hx, -⟩ | ⟨hx, -⟩ <;> linarith
  · have hx : min (x 0) (x 1) ≤ x 0 ∧ min (x 0) (x 1) ≤ x 1 := ⟨min_le_left _ _, min_le_right _ _⟩
    rcases min_cases (y 0) (y 1) with ⟨hy, -⟩ | ⟨hy, -⟩ <;> linarith

/-- Nonnegativity of `minCoordEReal` on `unitSquare2`. -/
theorem minCoordEReal_nonneg_on_unitSquare2 :
    ∀ x ∈ unitSquare2, 0 ≤ minCoordEReal x := by
  intro x hx
  rw [minCoordEReal_apply, EReal.coe_nonneg]
  exact le_min hx.1.1 hx.2.1

/-- Explicit characterization of the zero set `zeroSet minCoordEReal unitSquare2`. -/
theorem zeroSet_minCoordEReal_unitSquare2 :
    zeroSet minCoordEReal unitSquare2 = {x ∈ unitSquare2 | x 0 = 0 ∨ x 1 = 0} := by
  ext x
  simp only [mem_zeroSet_iff, minCoordEReal_apply, EReal.coe_eq_zero, mem_unitSquare2_iff]
  change (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧ min (x 0) (x 1) = 0 ↔
    (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧ (x 0 = 0 ∨ x 1 = 0)
  constructor
  · rintro ⟨⟨⟨hx0, hx01⟩, ⟨hx1, hx11⟩⟩, hmin⟩
    refine ⟨⟨⟨hx0, hx01⟩, ⟨hx1, hx11⟩⟩, ?_⟩
    rcases min_cases (x 0) (x 1) with ⟨heq, -⟩ | ⟨heq, -⟩
    · exact Or.inl (heq.symm.trans hmin)
    · exact Or.inr (heq.symm.trans hmin)
  · rintro ⟨⟨⟨hx0, hx01⟩, ⟨hx1, hx11⟩⟩, h0 | h1⟩
    · exact ⟨⟨⟨hx0, hx01⟩, ⟨hx1, hx11⟩⟩, by simp [h0, hx1]⟩
    · exact ⟨⟨⟨hx0, hx01⟩, ⟨hx1, hx11⟩⟩, by simp [h1, hx0]⟩

/-- The origin belongs to `zeroSet minCoordEReal unitSquare2`. -/
theorem zero_mem_zeroSet_minCoordEReal :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet minCoordEReal unitSquare2 := by
  rw [zeroSet_minCoordEReal_unitSquare2]
  simp

/-- The positive tangent cone to `unitSquare2` at `0` is the nonnegative quadrant
`{v | 0 ≤ v 0 ∧ 0 ≤ v 1}`. -/
theorem posTangentConeAt_unitSquare2_zero :
    posTangentConeAt unitSquare2 0 =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ 0 ≤ v 1} := by
  rw [unitSquare2_eq_preimage_pi_Icc,
    VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv]
  have h0_mem : (EuclideanSpace.equiv (Fin 2) ℝ 0) ∈
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    rw [mem_univ_pi]
    intro i
    exact ⟨le_rfl, zero_le_one⟩
  ext v
  change (EuclideanSpace.equiv (Fin 2) ℝ v) ∈
      posTangentConeAt (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
        (EuclideanSpace.equiv (Fin 2) ℝ 0) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1
  rw [VariationalAnalysis.mem_posTangentConeAt_pi_Icc_iff h0_mem, Fin.forall_fin_two]
  change ((0 = (0 : ℝ) → 0 ≤ v 0) ∧ (0 = (1 : ℝ) → v 0 ≤ 0)) ∧
    ((0 = (0 : ℝ) → 0 ≤ v 1) ∧ (0 = (1 : ℝ) → v 1 ≤ 0)) ↔ 0 ≤ v 0 ∧ 0 ≤ v 1
  simp

/-- Right-hand directional derivative of `minCoordEReal` at `0` in every direction `v`. -/
theorem hasDirDerivAt_minCoordEReal_zero (v : EuclideanSpace ℝ (Fin 2)) :
    HasDirDerivAt minCoordEReal (min (v 0) (v 1)) 0 v := by
  change HasDirDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
    ((min (x 0) (x 1) : ℝ) : EReal)) (min (v 0) (v 1)) 0 v
  rw [hasDirDerivAt_coe_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, min_self, sub_zero]
  rw [← mul_min_of_nonneg (v 0) (v 1) ht.le, mul_div_cancel_left₀ _ ht.ne']

/-- Pointwise evaluation `dirDeriv minCoordEReal 0 v = min (v 0) (v 1)`. -/
@[simp]
theorem dirDeriv_minCoordEReal_zero (v : EuclideanSpace ℝ (Fin 2)) :
    dirDeriv minCoordEReal 0 v = min (v 0) (v 1) :=
  (hasDirDerivAt_minCoordEReal_zero v).dirDeriv_eq

/-- At the origin, the unit-sphere minimal directional derivative of `minCoordEReal` on
`unitSquare2` vanishes: `unitSphereMinDirDeriv minCoordEReal unitSquare2 0 = 0`. -/
theorem unitSphereMinDirDeriv_minCoordEReal_zero :
    unitSphereMinDirDeriv minCoordEReal unitSquare2 0 = 0 := by
  refine le_antisymm ?_ ?_
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_tan : e₀ ∈ posTangentConeAt unitSquare2 0 := by
      rw [posTangentConeAt_unitSquare2_zero]
      simp [e₀]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hle := unitSphereMinDirDeriv_le_of_mem (θ := minCoordEReal) he₀_tan he₀_norm
    rw [dirDeriv_minCoordEReal_zero] at hle
    exact hle.trans_eq (by simp [e₀])
  · rw [le_unitSphereMinDirDeriv_iff]
    intro v hv _
    rw [posTangentConeAt_unitSquare2_zero] at hv
    rw [dirDeriv_minCoordEReal_zero, EReal.coe_nonneg]
    exact le_min hv.1 hv.2

/-- Exact Euclidean distance formula `Metric.infDist x (zeroSet minCoordEReal unitSquare2) =
min (x 0) (x 1)` for every `x ∈ unitSquare2`. -/
theorem infDist_zeroSet_minCoordEReal_eq :
    ∀ x ∈ unitSquare2,
      Metric.infDist x (zeroSet minCoordEReal unitSquare2) = min (x 0) (x 1) := by
  intro x hx
  have hS₀_ne : (zeroSet minCoordEReal unitSquare2).Nonempty :=
    ⟨0, zero_mem_zeroSet_minCoordEReal⟩
  refine le_antisymm ?_ ?_
  · rcases le_total (x 0) (x 1) with hle | hle
    · rw [min_eq_left hle]
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, x 1]
      have hyS₀ : y ∈ zeroSet minCoordEReal unitSquare2 := by
        rw [zeroSet_minCoordEReal_unitSquare2]
        exact ⟨⟨⟨le_rfl, zero_le_one⟩, hx.2⟩, Or.inl rfl⟩
      have hdist_xy : dist x y = x 0 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp [y, abs_of_nonneg hx.1.1, Real.sqrt_sq hx.1.1]
      exact (Metric.infDist_le_dist_of_mem hyS₀).trans_eq hdist_xy
    · rw [min_eq_right hle]
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
      have hyS₀ : y ∈ zeroSet minCoordEReal unitSquare2 := by
        rw [zeroSet_minCoordEReal_unitSquare2]
        exact ⟨⟨hx.1, ⟨le_rfl, zero_le_one⟩⟩, Or.inr rfl⟩
      have hdist_xy : dist x y = x 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp [y, abs_of_nonneg hx.2.1, Real.sqrt_sq hx.2.1]
      exact (Metric.infDist_le_dist_of_mem hyS₀).trans_eq hdist_xy
  · rw [Metric.le_infDist hS₀_ne]
    intro y hyS₀
    rw [zeroSet_minCoordEReal_unitSquare2] at hyS₀
    rcases hyS₀.2 with hy0 | hy1
    · calc
        min (x 0) (x 1) ≤ x 0 := min_le_left _ _
        _ = |x 0 - y 0| := by rw [hy0, sub_zero, abs_of_nonneg hx.1.1]
        _ ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
        _ = dist x y := (dist_eq_norm x y).symm
    · calc
        min (x 0) (x 1) ≤ x 1 := min_le_right _ _
        _ = |x 1 - y 1| := by rw [hy1, sub_zero, abs_of_nonneg hx.2.1]
        _ ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
        _ = dist x y := (dist_eq_norm x y).symm

/-- Global error bound on `unitSquare2` for `minCoordEReal` (attained with constant `τ = 1`). -/
theorem hasErrorBoundOn_minCoordEReal_unitSquare2 :
    HasErrorBoundOn minCoordEReal unitSquare2 := by
  have hS₀_ne : (zeroSet minCoordEReal unitSquare2).Nonempty :=
    ⟨0, zero_mem_zeroSet_minCoordEReal⟩
  refine hasErrorBoundOn_iff.mpr ⟨1, one_pos, fun x hx ↦ ?_⟩
  rw [infEDist_zeroSet_toEReal hS₀_ne x, infDist_zeroSet_minCoordEReal_eq x hx,
    minCoordEReal_apply, EReal.coe_one, one_mul]

/-- Local error bound at `0` on `unitSquare2` for `minCoordEReal`. -/
theorem hasLocalErrorBoundAt_minCoordEReal_zero :
    HasLocalErrorBoundAt minCoordEReal unitSquare2 0 :=
  hasErrorBoundOn_minCoordEReal_unitSquare2.hasUniformLocalErrorBound.hasLocalErrorBoundAt
    zero_mem_zeroSet_minCoordEReal

/-- The optimal local error bound constant of `minCoordEReal` on `unitSquare2` at `0` equals `1`.
-/
theorem optimalLocalErrorBoundConst_minCoordEReal_zero :
    optimalLocalErrorBoundConst minCoordEReal unitSquare2 0 = 1 := by
  have hS₀_ne : (zeroSet minCoordEReal unitSquare2).Nonempty :=
    ⟨0, zero_mem_zeroSet_minCoordEReal⟩
  refine le_antisymm ?_ ?_
  · have hle := optimalLocalErrorBoundConst_le_of_bound (θ := minCoordEReal) (A := unitSquare2)
      (x₀ := 0) one_pos one_pos fun x hx ↦ by
        rw [infEDist_zeroSet_toEReal hS₀_ne x, infDist_zeroSet_minCoordEReal_eq x hx.1,
          minCoordEReal_apply, EReal.coe_one, one_mul]
    simpa using hle
  · rw [optimalLocalErrorBoundConst_def, le_sInf_iff]
    rintro _ ⟨r, hr, rfl, δ, hδ, hbound⟩
    suffices 1 ≤ r by simpa using ENNReal.ofReal_le_ofReal this
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
    have hzA : z ∈ unitSquare2 := ⟨⟨ht_pos.le, ht_le1⟩, ⟨ht_pos.le, ht_le1⟩⟩
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, Real.dist_eq,
        sub_zero, abs_of_pos ht_pos]
      have hsq : t ^ 2 + t ^ 2 < (2 * t) ^ 2 := by nlinarith
      have hlt2t : Real.sqrt (t ^ 2 + t ^ 2) < 2 * t :=
        (Real.sqrt_lt' (by positivity)).mpr hsq
      have h2t_le_δ : 2 * t ≤ δ := by
        have ht_δ : t ≤ δ / 2 := min_le_right _ _
        linarith
      linarith
    have heb := hbound z ⟨hzA, hz_ball⟩
    rw [infEDist_zeroSet_toEReal hS₀_ne z, infDist_zeroSet_minCoordEReal_eq z hzA,
      minCoordEReal_apply, ← EReal.coe_mul, EReal.coe_le_coe_iff] at heb
    have hmin_z : min (z 0) (z 1) = t := by simp [z]
    rw [hmin_z] at heb
    nlinarith

/-- Explicit computation of the solution tangent cone
`posTangentConeAt (zeroSet minCoordEReal unitSquare2) 0` as the union of the two nonnegative axes.
-/
theorem posTangentConeAt_zeroSet_minCoordEReal_zero :
    posTangentConeAt (zeroSet minCoordEReal unitSquare2) 0 =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ v 1 = 0} ∪
        {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ 0 ≤ v 1} := by
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 0}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  have hS₀_union : zeroSet minCoordEReal unitSquare2 = S₁ ∪ S₂ := by
    ext x
    rw [zeroSet_minCoordEReal_unitSquare2]
    change (x ∈ unitSquare2 ∧ (x 0 = 0 ∨ x 1 = 0)) ↔
      (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 0) ∨
        (x 0 ∈ Set.Icc (0 : ℝ) 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)
    rw [mem_unitSquare2_iff, Icc_self, mem_singleton_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, h0 | h1⟩
      · exact Or.inr ⟨h0, hx1⟩
      · exact Or.inl ⟨hx0, h1⟩
    · rintro (⟨hx0, h1⟩ | ⟨h0, hx1⟩)
      · exact ⟨⟨hx0, h1.symm ▸ ⟨le_rfl, zero_le_one⟩⟩, Or.inr h1⟩
      · exact ⟨⟨h0.symm ▸ ⟨le_rfl, zero_le_one⟩, hx1⟩, Or.inl h0⟩
  have hS₁_eq : S₁ = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![1, 0] i)) := by
    ext x
    change (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 0) ↔
      (EuclideanSpace.equiv (Fin 2) ℝ x) ∈
        (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![1, 0] i))
    rw [mem_univ_pi, Fin.forall_fin_two]
    rfl
  have hS₂_eq : S₂ = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![0, 1] i)) := by
    ext x
    change (x 0 ∈ Set.Icc (0 : ℝ) 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ↔
      (EuclideanSpace.equiv (Fin 2) ℝ x) ∈
        (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![0, 1] i))
    rw [mem_univ_pi, Fin.forall_fin_two]
    rfl
  have htan₁ : posTangentConeAt S₁ 0 = {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ v 1 = 0} := by
    rw [hS₁_eq, VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv]
    have h0₁ : (EuclideanSpace.equiv (Fin 2) ℝ 0) ∈
        (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![1, 0] i)) := by
      rw [mem_univ_pi, Fin.forall_fin_two]
      exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, le_rfl⟩⟩
    ext v
    change (EuclideanSpace.equiv (Fin 2) ℝ v) ∈
        posTangentConeAt (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![1, 0] i))
          (EuclideanSpace.equiv (Fin 2) ℝ 0) ↔ 0 ≤ v 0 ∧ v 1 = 0
    rw [VariationalAnalysis.mem_posTangentConeAt_pi_Icc_iff h0₁, Fin.forall_fin_two]
    change ((0 = (0 : ℝ) → 0 ≤ v 0) ∧ (0 = (1 : ℝ) → v 0 ≤ 0)) ∧
      ((0 = (0 : ℝ) → 0 ≤ v 1) ∧ (0 = (0 : ℝ) → v 1 ≤ 0)) ↔ 0 ≤ v 0 ∧ v 1 = 0
    simp only [true_imp_iff, zero_ne_one, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨h0, h1, h1'⟩ ↦ ⟨h0, le_antisymm h1' h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨h0, h1.ge, h1.le⟩⟩
  have htan₂ : posTangentConeAt S₂ 0 = {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0 ∧ 0 ≤ v 1} := by
    rw [hS₂_eq, VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv]
    have h0₂ : (EuclideanSpace.equiv (Fin 2) ℝ 0) ∈
        (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![0, 1] i)) := by
      rw [mem_univ_pi, Fin.forall_fin_two]
      exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
    ext v
    change (EuclideanSpace.equiv (Fin 2) ℝ v) ∈
        posTangentConeAt (Set.univ.pi fun i : Fin 2 ↦ Set.Icc (0 : ℝ) (![0, 1] i))
          (EuclideanSpace.equiv (Fin 2) ℝ 0) ↔ v 0 = 0 ∧ 0 ≤ v 1
    rw [VariationalAnalysis.mem_posTangentConeAt_pi_Icc_iff h0₂, Fin.forall_fin_two]
    change ((0 = (0 : ℝ) → 0 ≤ v 0) ∧ (0 = (0 : ℝ) → v 0 ≤ 0)) ∧
      ((0 = (0 : ℝ) → 0 ≤ v 1) ∧ (0 = (1 : ℝ) → v 1 ≤ 0)) ↔ v 0 = 0 ∧ 0 ≤ v 1
    simp only [true_imp_iff, zero_ne_one, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨⟨h0, h0'⟩, h1⟩ ↦ ⟨le_antisymm h0' h0, h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨h0.ge, h0.le⟩, h1⟩⟩
  rw [hS₀_union, VariationalAnalysis.posTangentConeAt_union, htan₁, htan₂]

/-- Nonexistence of any direction `v₀ ∈ posTangentConeAt unitSquare2 0 \ posTangentConeAt (zeroSet
minCoordEReal unitSquare2) 0` with vanishing directional derivative `dirDeriv minCoordEReal 0 v₀ =
0`. -/
theorem not_exists_dirDeriv_zero_sdiff_tangentCone_minCoordEReal :
    ¬ ∃ v₀ ∈ posTangentConeAt unitSquare2 0 \
        posTangentConeAt (zeroSet minCoordEReal unitSquare2) 0,
      dirDeriv minCoordEReal 0 v₀ = 0 := by
  rintro ⟨v₀, ⟨hvA, hvS₀⟩, hv0⟩
  rw [posTangentConeAt_unitSquare2_zero] at hvA
  rw [posTangentConeAt_zeroSet_minCoordEReal_zero] at hvS₀
  rw [dirDeriv_minCoordEReal_zero] at hv0
  rcases min_cases (v₀ 0) (v₀ 1) with ⟨hmin, -⟩ | ⟨hmin, -⟩
  · exact hvS₀ (Or.inr ⟨hmin.symm.trans hv0, hvA.2⟩)
  · exact hvS₀ (Or.inl ⟨hvA.1, hmin.symm.trans hv0⟩)

end CounterexampleUnitSquare2

/-! ### Kernel tangent-cone inclusion and tangent-cone distance lower bound -/

section KernelInclusionAndTangentDistBound

/-- If `x₀ ∈ zeroSet θ A`, `θ` is `L`-Lipschitz and directionally differentiable along
`posTangentConeAt A x₀`, and `θ` admits a local error bound on `A` at `x₀`, then every feasible
tangent direction with zero directional derivative lies in `posTangentConeAt (zeroSet θ A) x₀`. -/
theorem dirDeriv_eq_zero_subset_posTangentConeAt_zeroSet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {θ : X → EReal} {A : Set X} {L : ℝ} {x₀ : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hDir : ∀ v ∈ posTangentConeAt A x₀, DirDifferentiableAt θ x₀ v)
    (hEB : HasLocalErrorBoundAt θ A x₀) :
    {v ∈ posTangentConeAt A x₀ | dirDeriv θ x₀ v = 0} ⊆ posTangentConeAt (zeroSet θ A) x₀ := by
  rintro v ⟨hvA, hv0⟩
  by_contra hvnot
  exact (not_hasLocalErrorBoundAt_of_mem_sdiff_posTangentConeAt_dirDeriv_eq_zero
    hx₀ hLip ⟨hvA, hvnot⟩ (hDir v hvA) hv0).1 hEB

/-- In a finite-dimensional normed space, if `x₀ ∈ zeroSet θ A`, `θ` is `L`-Lipschitz, and `θ`
satisfies the local error bound `(Metric.infEDist x (zeroSet θ A)).toEReal ≤ τ * θ x` on
`A ∩ Metric.ball x₀ δ` (`τ > 0`, `δ > 0`), then for every `v ∈ posTangentConeAt A x₀` where `θ` is
directionally differentiable, `(1 / τ) * Metric.infDist v (posTangentConeAt (zeroSet θ A) x₀) ≤
dirDeriv θ x₀ v`. -/
theorem inv_mul_infDist_posTangentConeAt_le_dirDeriv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {θ : X → EReal} {A : Set X} {L τ δ : ℝ} {x₀ v : X}
    (hx₀ : x₀ ∈ zeroSet θ A) (hLip : IsLipschitzWith L θ)
    (hτ : 0 < τ) (hδ : 0 < δ)
    (hEB : ∀ x ∈ A ∩ Metric.ball x₀ δ,
      (Metric.infEDist x (zeroSet θ A)).toEReal ≤ (τ : EReal) * θ x)
    (hv : v ∈ posTangentConeAt A x₀) (hDir : DirDifferentiableAt θ x₀ v) :
    (1 / τ) * Metric.infDist v (posTangentConeAt (zeroSet θ A) x₀) ≤ dirDeriv θ x₀ v := by
  have hS₀_ne : (zeroSet θ A).Nonempty := ⟨x₀, hx₀⟩
  rcases mem_posTangentConeAt_iff_exists_seq.mp hv with
    ⟨t, u, ht_pos, ht_lim, hu_lim, hmem⟩
  let x : ℕ → X := fun k ↦ x₀ + t k • u k
  have hx₀0 : (θ x₀).toReal = 0 := by simp [hx₀.2]
  have hsec : Tendsto (fun k ↦ (θ (x k)).toReal / t k) atTop (𝓝 (dirDeriv θ x₀ v)) :=
    tendsto_secant_along_tangent_seq hx₀0 hLip hDir.hasDirDerivAt ht_pos ht_lim hu_lim
  have htu0 : Tendsto (fun k ↦ t k • u k) atTop (𝓝 (0 : X)) := by
    simpa using ht_lim.smul hu_lim
  have hx_ball : ∀ᶠ k in atTop, x k ∈ Metric.ball x₀ δ := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp htu0).eventually (Iio_mem_nhds hδ)]
      with k hk
    simpa [x, Metric.mem_ball, dist_eq_norm] using hk
  rcases eventually_atTop.mp hx_ball with ⟨k₀, hk₀⟩
  have hdist_le : Metric.infDist v (posTangentConeAt (zeroSet θ A) x₀) ≤ τ * dirDeriv θ x₀ v := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex_y : ∀ k : ℕ, ∃ y ∈ zeroSet θ A,
        ‖x (k + k₀) - y‖ < Metric.infDist (x (k + k₀)) (zeroSet θ A) + ε * t (k + k₀) := fun k ↦ by
      have hpos_εt : 0 < ε * t (k + k₀) := mul_pos hε (ht_pos (k + k₀))
      rcases (Metric.infDist_lt_iff hS₀_ne).mp
        (lt_add_of_pos_right (Metric.infDist (x (k + k₀)) (zeroSet θ A)) hpos_εt) with ⟨y, hy, hlt⟩
      exact ⟨y, hy, by simpa [dist_eq_norm] using hlt⟩
    choose y hyS₀ hydist using hex_y
    let s : ℕ → ℝ := fun k ↦ t (k + k₀)
    let u' : ℕ → X := fun k ↦ u (k + k₀)
    let w : ℕ → X := fun k ↦ (s k)⁻¹ • (y k - x₀)
    have hs_pos : ∀ k, 0 < s k := fun k ↦ ht_pos (k + k₀)
    have hs_lim : Tendsto s atTop (𝓝 0) := ht_lim.comp (tendsto_add_atTop_nat k₀)
    have hu'_lim : Tendsto u' atTop (𝓝 v) := hu_lim.comp (tendsto_add_atTop_nat k₀)
    have hsec' : Tendsto (fun k ↦ (θ (x (k + k₀))).toReal / s k) atTop (𝓝 (dirDeriv θ x₀ v)) :=
      hsec.comp (tendsto_add_atTop_nat k₀)
    have hxy_le : ∀ k : ℕ, ‖x (k + k₀) - y k‖ ≤ τ * (θ (x (k + k₀))).toReal + ε * s k := fun k ↦ by
      have heb_k := hEB (x (k + k₀)) ⟨hmem (k + k₀), hk₀ (k + k₀) (Nat.le_add_left k₀ k)⟩
      rw [infEDist_zeroSet_toEReal hS₀_ne, hLip.coe_toReal, ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at heb_k
      exact (hydist k).le.trans (add_le_add_left heb_k _)
    have hvw_le : ∀ k : ℕ, ‖u' k - w k‖ ≤ τ * ((θ (x (k + k₀))).toReal / s k) + ε := fun k ↦ by
      have hsk : 0 < s k := hs_pos k
      have heq_sub : u' k - w k = (s k)⁻¹ • (x (k + k₀) - y k) := by
        have hsub : x (k + k₀) - y k = s k • u' k - (y k - x₀) := by
          dsimp only [x, s, u']
          abel
        rw [hsub, smul_sub, inv_smul_smul₀ hsk.ne']
      rw [heq_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsk.le),
        inv_mul_le_iff₀ hsk]
      calc
        ‖x (k + k₀) - y k‖ ≤ τ * (θ (x (k + k₀))).toReal + ε * s k := hxy_le k
        _ = s k * (τ * ((θ (x (k + k₀))).toReal / s k) + ε) := by
          field_simp [hsk.ne']
    have hu'_bdd : ∀ᶠ k in atTop, ‖u' k‖ ≤ ‖v‖ + 1 := by
      have hlt : ∀ᶠ k in atTop, ‖u' k‖ < ‖v‖ + 1 :=
        hu'_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖v‖))
      exact hlt.mono fun _ hk ↦ hk.le
    have hsec'_bdd : ∀ᶠ k in atTop, (θ (x (k + k₀))).toReal / s k ≤ |dirDeriv θ x₀ v| + 1 := by
      have hlt : ∀ᶠ k in atTop, (θ (x (k + k₀))).toReal / s k < |dirDeriv θ x₀ v| + 1 :=
        hsec'.eventually (Iio_mem_nhds (by linarith [le_abs_self (dirDeriv θ x₀ v)]))
      exact hlt.mono fun _ hk ↦ hk.le
    rcases eventually_atTop.mp (hu'_bdd.and hsec'_bdd) with ⟨k₁, hk₁⟩
    let R : ℝ := ‖v‖ + 1 + τ * (|dirDeriv θ x₀ v| + 1) + ε
    let w_shift : ℕ → X := fun k ↦ w (k + k₁)
    have hw_ball : ∀ k : ℕ, w_shift k ∈ Metric.closedBall (0 : X) R := fun k ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right, w_shift]
      rcases hk₁ (k + k₁) (Nat.le_add_left k₁ k) with ⟨hu_k, hsec_k⟩
      have h1 : ‖w (k + k₁)‖ ≤ ‖u' (k + k₁)‖ + ‖u' (k + k₁) - w (k + k₁)‖ := by
        calc
          ‖w (k + k₁)‖ = ‖u' (k + k₁) - (u' (k + k₁) - w (k + k₁))‖ := by abel_nf
          _ ≤ ‖u' (k + k₁)‖ + ‖u' (k + k₁) - w (k + k₁)‖ := norm_sub_le _ _
      have h2 := hvw_le (k + k₁)
      have h3 : τ * ((θ (x (k + k₁ + k₀))).toReal / s (k + k₁)) ≤
          τ * (|dirDeriv θ x₀ v| + 1) :=
        mul_le_mul_of_nonneg_left hsec_k hτ.le
      dsimp only [R]
      linarith
    obtain ⟨w₀, -, ψ, hψ_mono, hw_lim⟩ :=
      (isCompact_closedBall (0 : X) R).tendsto_subseq hw_ball
    have hw₀_tan : w₀ ∈ posTangentConeAt (zeroSet θ A) x₀ := by
      refine mem_posTangentConeAt_iff_exists_seq.mpr
        ⟨fun j ↦ s (ψ j + k₁), fun j ↦ w_shift (ψ j), fun j ↦ hs_pos (ψ j + k₁),
          (hs_lim.comp (tendsto_add_atTop_nat k₁)).comp hψ_mono.tendsto_atTop, hw_lim, fun j ↦ ?_⟩
      dsimp only [w_shift, w]
      rw [smul_inv_smul₀ (hs_pos (ψ j + k₁)).ne', add_sub_cancel]
      exact hyS₀ (ψ j + k₁)
    have hvw₀_lim : Tendsto (fun j ↦ ‖u' (ψ j + k₁) - w_shift (ψ j)‖) atTop (𝓝 ‖v - w₀‖) :=
      (((hu'_lim.comp (tendsto_add_atTop_nat k₁)).comp hψ_mono.tendsto_atTop).sub hw_lim).norm
    have hrhs_lim :
        Tendsto (fun j ↦ τ * ((θ (x (ψ j + k₁ + k₀))).toReal / s (ψ j + k₁)) + ε)
          atTop (𝓝 (τ * dirDeriv θ x₀ v + ε)) :=
      ((((hsec'.comp (tendsto_add_atTop_nat k₁)).comp hψ_mono.tendsto_atTop).const_mul τ).add_const
        ε)
    have hvw₀_le : ‖v - w₀‖ ≤ τ * dirDeriv θ x₀ v + ε :=
      le_of_tendsto_of_tendsto hvw₀_lim hrhs_lim
        (Eventually.of_forall fun j ↦ hvw_le (ψ j + k₁))
    calc
      Metric.infDist v (posTangentConeAt (zeroSet θ A) x₀)
        ≤ dist v w₀ := Metric.infDist_le_dist_of_mem hw₀_tan
      _ = ‖v - w₀‖ := dist_eq_norm v w₀
      _ ≤ τ * dirDeriv θ x₀ v + ε := hvw₀_le
  have h1 : (1 / τ) * Metric.infDist v (posTangentConeAt (zeroSet θ A) x₀) ≤
      (1 / τ) * (τ * dirDeriv θ x₀ v) :=
    mul_le_mul_of_nonneg_left hdist_le (by positivity)
  have h2 : (1 / τ) * (τ * dirDeriv θ x₀ v) = dirDeriv θ x₀ v := by field_simp [hτ.ne']
  linarith

end KernelInclusionAndTangentDistBound

/-! ### Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section JointIntendedDomainWitness

open scoped RealInnerProductSpace

/-- Euclidean norm functional `θ(x) = ‖x‖` on `EuclideanSpace ℝ (Fin 2)`, valued in `EReal`. -/
noncomputable def normEReal2 (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (‖x‖ : EReal)

/-- Definitional equality for `normEReal2`. -/
theorem normEReal2_def (x : EuclideanSpace ℝ (Fin 2)) :
    normEReal2 x = (‖x‖ : EReal) :=
  rfl

/-- Pointwise evaluation of `normEReal2`. -/
@[simp, grind =]
theorem normEReal2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    normEReal2 x = (‖x‖ : EReal) :=
  rfl

/-- Exact directional derivative of `normEReal2` at `0` in every direction `v`:
`HasDirDerivAt normEReal2 ‖v‖ 0 v`. -/
private lemma hasDirDerivAt_normEReal2_zero (v : EuclideanSpace ℝ (Fin 2)) :
    HasDirDerivAt normEReal2 ‖v‖ 0 v := by
  change HasDirDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : EReal)) ‖v‖ 0 v
  rw [hasDirDerivAt_coe_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_cancel_left₀ _ ht.ne']

/-- Exact directional derivative of `normEReal2` at any nonzero `x ≠ 0` in direction `v`:
`HasDirDerivAt normEReal2 (⟪x, v⟫ / ‖x‖) x v`. -/
private lemma hasDirDerivAt_normEReal2_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    HasDirDerivAt normEReal2 (⟪x, v⟫ / ‖x‖) x v := by
  change HasDirDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ : EReal)) (⟪x, v⟫ / ‖x‖) x v
  rw [hasDirDerivAt_coe_iff]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht_cont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim_denom : Tendsto (fun t : ℝ ↦ ‖x + t • v‖ + ‖x‖) (𝓝[>] 0) (𝓝 (2 * ‖x‖)) := by
    have h1 : Tendsto (fun t : ℝ ↦ ‖x + t • v‖ + ‖x‖) (𝓝 0) (𝓝 (‖x + (0 : ℝ) • v‖ + ‖x‖)) :=
      (ht_cont.norm.add continuous_const).tendsto 0
    rw [zero_smul, add_zero, ← two_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim_num : Tendsto (fun t : ℝ ↦ 2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 (2 * ⟪x, v⟫)) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) (𝓝 0)
        (𝓝 (2 * ⟪x, v⟫ + 0 * ‖v‖ ^ 2)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2x_ne : 2 * ‖x‖ ≠ 0 := by positivity
  have hquot : Tendsto (fun t : ℝ ↦ (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) / (‖x + t • v‖ + ‖x‖))
      (𝓝[>] 0) (𝓝 ((2 * ⟪x, v⟫) / (2 * ‖x‖))) :=
    hlim_num.div hlim_denom h2x_ne
  have heq_lim : (2 * ⟪x, v⟫) / (2 * ‖x‖) = ⟪x, v⟫ / ‖x‖ :=
    mul_div_mul_left _ _ two_ne_zero
  rw [heq_lim] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hdenom_pos : 0 < ‖x + t • v‖ + ‖x‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hx_pos
  have hsq : ‖x + t • v‖ ^ 2 - ‖x‖ ^ 2 = t * (2 * ⟪x, v⟫ + t * ‖v‖ ^ 2) := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_right]
    ring
  have hdiff_sq : (‖x + t • v‖ - ‖x‖) * (‖x + t • v‖ + ‖x‖) = ‖x + t • v‖ ^ 2 - ‖x‖ ^ 2 := by
    ring
  rw [div_eq_div_iff hdenom_pos.ne' ht.ne']
  nlinarith

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` simultaneously
inhabiting the compactness, convexity, Lipschitz, lower-semicontinuity, directional
differentiability, global descent, local sharp minimum, and exact optimal error-bound hypotheses on
`unitSquare2` with `normEReal2`. -/
theorem joint_intended_domain_witness_unitSquare2_norm :
    (IsCompact unitSquare2 ∧ Bornology.IsBounded unitSquare2 ∧ IsClosed unitSquare2) ∧
      (IsConvexOnEReal Set.univ normEReal2 ∧ IsConvexOnEReal unitSquare2 normEReal2 ∧
        IsLipschitzWith 1 normEReal2 ∧ LowerSemicontinuousOn normEReal2 unitSquare2) ∧
      (zeroSet normEReal2 unitSquare2 = {0} ∧ (zeroSet normEReal2 unitSquare2).Nonempty ∧
        ∀ x ∈ unitSquare2, 0 ≤ normEReal2 x) ∧
      ((∀ x v, DirDifferentiableAt normEReal2 x v) ∧
        unitSphereMinDirDeriv normEReal2 unitSquare2 0 = 1 ∧
        (⨆ x ∈ unitSquare2 \ zeroSet normEReal2 unitSquare2,
          unitSphereMinDirDeriv normEReal2 unitSquare2 x) = -1) ∧
      (HasErrorBoundOn normEReal2 unitSquare2 ∧
        HasLocalSharpMinimumAt normEReal2 unitSquare2 0 ∧
        optimalLocalErrorBoundConst normEReal2 unitSquare2 0 = 1) := by
  -- 1. Compactness, boundedness, closedness of `unitSquare2`
  have hbox_compact : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcomp : IsCompact unitSquare2 := by
    rw [unitSquare2_eq_preimage_pi_Icc]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr hbox_compact
  have hbdd : Bornology.IsBounded unitSquare2 := hcomp.isBounded
  have hclosed : IsClosed unitSquare2 := hcomp.isClosed
  -- 2. Convexity, Lipschitz continuity, lower semicontinuity
  have hconv_univ : IsConvexOnEReal Set.univ normEReal2 := by
    change IsConvexOnEReal Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : EReal))
    rw [isConvexOnEReal_coe_iff]
    exact convexOn_univ_norm
  have hconv_sq : Convex ℝ unitSquare2 := by
    rintro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · nlinarith [hx.1.1, hy.1.1]
    · nlinarith [hx.1.2, hy.1.2]
    · nlinarith [hx.2.1, hy.2.1]
    · nlinarith [hx.2.2, hy.2.2]
  have hconv_A : IsConvexOnEReal unitSquare2 normEReal2 := by
    change IsConvexOnEReal unitSquare2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : EReal))
    rw [isConvexOnEReal_coe_iff]
    exact convexOn_univ_norm.subset (subset_univ _) hconv_sq
  have hLip : IsLipschitzWith 1 normEReal2 := by
    change IsLipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ : EReal))
    rw [isLipschitzWith_coe_iff]
    refine ⟨zero_le_one, fun x y ↦ ?_⟩
    rw [one_mul]
    exact abs_norm_sub_norm_le x y
  have hlsc : LowerSemicontinuousOn normEReal2 unitSquare2 :=
    hLip.lowerSemicontinuousOn unitSquare2
  -- 3. Zero set and nonnegativity
  have h0_mem_sq : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare2 := by simp
  have hzeroSet : zeroSet normEReal2 unitSquare2 = {0} := by
    ext x
    simp only [mem_zeroSet_iff, normEReal2_apply, EReal.coe_eq_zero, norm_eq_zero,
      mem_singleton_iff]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ h0_mem_sq, hx⟩⟩
  have hS₀_ne : (zeroSet normEReal2 unitSquare2).Nonempty := by simp [hzeroSet]
  have hnonneg : ∀ x ∈ unitSquare2, 0 ≤ normEReal2 x := fun x _ ↦
    EReal.coe_nonneg.mpr (norm_nonneg x)
  -- 4. Directional differentiability everywhere and `φ(0) = 1`, `sup_{A \ S₀} φ = -1`
  have hDir : ∀ x v, DirDifferentiableAt normEReal2 x v := by
    intro x v
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨‖v‖, hasDirDerivAt_normEReal2_zero v⟩
    · exact ⟨⟪x, v⟫ / ‖x‖, hasDirDerivAt_normEReal2_of_ne_zero hx v⟩
  have hφ0 : unitSphereMinDirDeriv normEReal2 unitSquare2 0 = 1 := by
    refine le_antisymm ?_ ?_
    · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
      have he₀_tan : e₀ ∈ posTangentConeAt unitSquare2 0 := by
        rw [posTangentConeAt_unitSquare2_zero]
        simp [e₀]
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hle := unitSphereMinDirDeriv_le_of_mem (θ := normEReal2) he₀_tan he₀_norm
      rw [(hasDirDerivAt_normEReal2_zero e₀).dirDeriv_eq, he₀_norm, EReal.coe_one] at hle
      exact hle
    · rw [le_unitSphereMinDirDeriv_iff]
      intro v _ hv_norm
      rw [(hasDirDerivAt_normEReal2_zero v).dirDeriv_eq, hv_norm, EReal.coe_one]
  have hφ_outside : ∀ x ∈ unitSquare2 \ zeroSet normEReal2 unitSquare2,
      unitSphereMinDirDeriv normEReal2 unitSquare2 x = -1 := by
    rintro x ⟨hxA, hxS₀⟩
    have hx_ne : x ≠ 0 := by
      rw [hzeroSet, mem_singleton_iff] at hxS₀
      exact hxS₀
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let v_neg : EuclideanSpace ℝ (Fin 2) := (-‖x‖⁻¹) • x
    have hv_neg_tan : v_neg ∈ posTangentConeAt unitSquare2 x := by
      have h0_sub : 0 - x ∈ posTangentConeAt unitSquare2 x :=
        VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hconv_sq hxA h0_mem_sq
      rw [zero_sub] at h0_sub
      have hsmul := VariationalAnalysis.smul_mem_posTangentConeAt h0_sub (inv_nonneg.mpr hx_pos.le)
      simpa [v_neg, smul_neg, neg_smul] using hsmul
    have hv_neg_norm : ‖v_neg‖ = 1 := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    refine le_antisymm ?_ ?_
    · have hle := unitSphereMinDirDeriv_le_of_mem (θ := normEReal2) hv_neg_tan hv_neg_norm
      have hd : dirDeriv normEReal2 x v_neg = -1 := by
        rw [(hasDirDerivAt_normEReal2_of_ne_zero hx_ne v_neg).dirDeriv_eq]
        simp only [v_neg, inner_smul_right, real_inner_self_eq_norm_mul_norm]
        field_simp [hx_pos.ne']
      rw [hd] at hle
      exact hle
    · rw [le_unitSphereMinDirDeriv_iff]
      intro v _ hv_norm
      rw [(hasDirDerivAt_normEReal2_of_ne_zero hx_ne v).dirDeriv_eq, ← EReal.coe_one,
        ← EReal.coe_neg, EReal.coe_le_coe_iff, le_div_iff₀ hx_pos]
      have hcs : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
      rw [hv_norm, mul_one, abs_le] at hcs
      linarith [hcs.1]
  have hsup_φ : (⨆ x ∈ unitSquare2 \ zeroSet normEReal2 unitSquare2,
      unitSphereMinDirDeriv normEReal2 unitSquare2 x) = -1 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_mem : e₀ ∈ unitSquare2 \ zeroSet normEReal2 unitSquare2 := by
      refine ⟨?_, ?_⟩
      · simp [e₀]
      · rw [hzeroSet, mem_singleton_iff]
        intro h0
        have : e₀ 0 = 0 := by rw [h0]; simp
        simp [e₀] at this
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun x hx ↦ ?_
      rw [hφ_outside x hx]
    · exact le_iSup₂_of_le e₀ he₀_mem (by rw [hφ_outside e₀ he₀_mem])
  -- 5. Global error bound, local sharp minimum at `0`, and optimal local constant `= 1`
  have hEB : HasErrorBoundOn normEReal2 unitSquare2 := by
    refine hasErrorBoundOn_iff.mpr ⟨1, one_pos, fun x _ ↦ ?_⟩
    rw [infEDist_zeroSet_toEReal hS₀_ne x, hzeroSet, Metric.infDist_singleton, dist_zero_right,
      normEReal2_apply, EReal.coe_one, one_mul]
  have h0S₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet normEReal2 unitSquare2 := by
    simp [hzeroSet]
  have hpos_φ0 : 0 < unitSphereMinDirDeriv normEReal2 unitSquare2 0 := by
    rw [hφ0]
    exact zero_lt_one
  have hSharp : HasLocalSharpMinimumAt normEReal2 unitSquare2 0 :=
    (unitSphereMinDirDeriv_pos_iff_hasLocalSharpMinimumAt h0S₀ hLip
      (fun v _ ↦ hDir 0 v)).mp hpos_φ0
  have hOpt : optimalLocalErrorBoundConst normEReal2 unitSquare2 0 = 1 := by
    have hres := hasLocalErrorBoundAt_and_optimalConst_of_unitSphereMinDirDeriv_pos
      h0S₀ hLip (fun v _ ↦ hDir 0 v) hpos_φ0
    rw [hres.2.1, hφ0, ← EReal.coe_one, EReal.real_coe_toENNReal, ENNReal.ofReal_one, inv_one]
  exact ⟨⟨hcomp, hbdd, hclosed⟩, ⟨hconv_univ, hconv_A, hLip, hlsc⟩,
    ⟨hzeroSet, hS₀_ne, hnonneg⟩, ⟨hDir, hφ0, hsup_φ⟩, ⟨hEB, hSharp, hOpt⟩⟩

end JointIntendedDomainWitness

end Papers.arxiv_2607_29004

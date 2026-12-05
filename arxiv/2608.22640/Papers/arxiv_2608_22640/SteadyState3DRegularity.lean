module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.SteadyState3DInterface
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.W1p.LogLogTraceExample
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Interior Smoothness, Strict Positivity, and Boundary Sharpness

Completes the steady-state regularity and positivity analysis of the three-dimensional continuum
bacterial-colony model (`arXiv:2608.22640v1`, Section 2.2):
1. **Interior `C^∞` regularity, local `H²` regularity, and pointwise elliptic PDEs**: every weak
   solution agrees a.e. on `ΩMinus` with a unique `C^∞` harmonic representative (`d₀ * Δ gMinus`)
   and, for `d ≤ 3`, agrees a.e. on `ΩPlus` with a unique `C^∞` representative solving
   `Δ gPlus - monodRate ∘ gPlus = 0`.
2. **Strict pointwise positivity**: under preconnectedness, domain covering, and positive-measure
   nutrient supply on `ΓD` whose intersection with `closure ΩPlus` is surface-null, `gPlus` and
   `gMinus` are strictly positive.
3. **Concrete 2D split-disk witnesses and boundary `H²(ΩMinus)` counterexample**: instantiates the
   interface and minimizer/positivity theorems on the split unit disk and constructs a `W^{1,2}`
   datum `c₀ ≥ 1` with a `log log` singularity on `ΓD` whose minimizer is not in `W^{2,2}(ΩMinus)`.

## Main declarations

* `exists_smooth_agar_rep`, `exists_agar_colony_h2_loc`, `exists_smooth_colony_rep`.
* `agar_and_colony_rep_pos`, `steadyState3D_minimizer_and_positivity`.
* `splitUnitDisk`, `splitColonyRegion`, `splitAgarRegion`, `splitDirichletArc`,
  `isBoundedLipschitzDomain_splitUnitDisk`, `euclideanSurfaceMeasure_splitDirichletArc_pos`.
* `isClassicalInterfaceSolution_splitUnitDisk_zero`,
  `existsUnique_steadyMinimizer_splitUnitDisk_const`, `exists_steadyMinimizer_not_h2_agar`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`, Section 2.2):
  `\label{t:3Dminimizer}`, `\label{GammaDN}` (lines 992–1220).

## Formalization notes

* In `\label{t:3Dminimizer}` item `(iii)` and Step 2 (lines 1012 and 1152–1154 of
  `arXiv:2608.22640v1`), interior elliptic regularity is cited to assert global `H²(Ω_±)`
  membership for arbitrary `c₀ ∈ H¹(Ω)` (`c₀ ≥ 0`) and Lipschitz `Ω_±`. While `H²_loc(Ω_±)` and
  `C^∞(Ω_±)` hold unconditionally (`exists_agar_colony_h2_loc`, `exists_smooth_agar_rep`,
  `exists_smooth_colony_rep`), global `H²(Ω_-)` can fail when `c₀ ∈ H¹(Ω)` has an unbounded trace
  on `Γ_D ⊂ ∂Ω_-`, because `H²(Ω_-) ↪ C⁰(closure Ω_-)` in dimensions `d ∈ {2, 3}`; see
  `exists_steadyMinimizer_not_h2_agar`.
-/
public section
noncomputable section
open Bornology Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
namespace Papers.arxiv_2608_22640
open TauCeti
/-! ### Section 1: Interior `C^∞` Regularity, Local `H²` Regularity, and Pointwise PDEs -/
private theorem divMatrixGradient_one_eq_laplacian {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ 2 g U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    PDE.divMatrixGradient (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) g x = Δ g x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_of_isOpen U.isOpen (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (U.isOpen.mem_nhds hx)
  rw [PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply hg hx,
    laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdf]
  refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_eq_single j
    (fun i _ hij ↦ by simp [hij.symm]) fun hj ↦ absurd (Finset.mem_univ j) hj).trans (by simp)
private theorem one_elliptic_bound {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    1 * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ) ξ) := by
  rw [Matrix.one_mulVec, one_mul, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
private theorem energyFormH1_one_eq_grad_inner {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))} (u v : W1p volume U 2) :
    PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 u v =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))), ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [PDE.energyFormH1_def]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [PDE.jetField_apply, PDE.jetField_apply]
  simp [PDE.energyIntegrand_apply, EuclideanSpace.inner_eq_star_dotProduct]
private theorem extendByZero_mem_testSubspace {d : ℕ} (hd : 0 < d)
    {Ω U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : U ≤ Ω) (ΓD : Set (EuclideanSpace ℝ (Fin d))) (v : W1p0 volume U 2) :
    (W1p0.extendByZeroL hU v : W1p volume Ω 2) ∈ TestSubspace hd hΩ ΓD :=
  w1p0Submodule_le_testSubspace hd hΩ ΓD (W1p0.extendByZeroL hU v).property
private theorem integrable_monodRate_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u g : α → ℝ} (hu : AEStronglyMeasurable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hg : Integrable g μ) : Integrable (fun x ↦ monodRate (u x) * g x) μ := by
  refine hg.norm.mono' ?_ (hu0.mono fun x hx ↦ by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_monodRate_le_one hx))
  exact ((continuous_monodRateClamp.comp_aestronglyMeasurable hu).fun_mul
    hg.aestronglyMeasurable).congr (hu0.mono fun x hx ↦ by
      dsimp only [Function.comp_apply]; rw [monodRateClamp_of_nonneg hx])
private theorem integral_weak_extendByZero {d : ℕ} (hd : 0 < d)
    {Ω U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsub : U ≤ Ω) (d₀ : ℝ) (ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {c₀ c : W1p volume Ω 2} (hc : IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c)
    (v : W1p0 volume U 2) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient (v : W1p volume U 2) x⟫_ℝ +
        ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) *
          W1p.value (v : W1p volume U 2) x) x) = 0 := by
  have hUm := U.isOpen.measurableSet; have hUn := hUm.nullMeasurableSet (μ := volume)
  have hUO : (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω := SetLike.coe_subset_coe.mpr hsub
  obtain ⟨_, hc_weak⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ ΩPlus ΓD c₀ c).mp hc
  have hw := hc_weak (W1p0.extendByZeroL hsub v) (extendByZero_mem_testSubspace hd hΩ hsub ΓD v)
  generalize hv₀ : (W1p0.extendByZeroL hsub v : W1p volume Ω 2) = v₀ at hw
  have hgrad_v₀ : W1p.gradient v₀ =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (W1p.gradient (v : W1p volume U 2)) := by
    rw [← hv₀, W1p0.gradient_extendByZeroL]; exact coeFn_extendByZeroLpₗᵢ ℝ hUn hUO _
  have hval_v₀ : W1p.value v₀ =ᵐ[volume.restrict (Ω : Set _)]
      (U : Set _).indicator (W1p.value (v : W1p volume U 2)) := by
    rw [← hv₀, W1p0.value_extendByZeroL]; exact coeFn_extendByZeroLpₗᵢ ℝ hUn hUO _
  generalize (W1p.gradient c : EuclideanSpace ℝ (Fin d) → _) = gc at hw ⊢
  generalize (W1p.value c : EuclideanSpace ℝ (Fin d) → ℝ) = vc at hw ⊢
  generalize (W1p.gradient (v : W1p volume U 2) : EuclideanSpace ℝ (Fin d) → _) = gv at hgrad_v₀ ⊢
  generalize (W1p.value (v : W1p volume U 2) : EuclideanSpace ℝ (Fin d) → ℝ) = vv at hval_v₀ ⊢
  generalize (W1p.gradient v₀ : EuclideanSpace ℝ (Fin d) → _) = gv₀ at hw hgrad_v₀
  generalize (W1p.value v₀ : EuclideanSpace ℝ (Fin d) → ℝ) = vv₀ at hw hval_v₀
  have hcongr : (fun x ↦ jumpDiffusion d₀ ΩPlus x * ⟪gc x, gv₀ x⟫_ℝ +
        ΩPlus.indicator (fun _ ↦ monodRate (vc x) * vv₀ x) x)
      =ᵐ[volume.restrict (Ω : Set _)] (U : Set _).indicator fun x ↦
        jumpDiffusion d₀ ΩPlus x * ⟪gc x, gv x⟫_ℝ +
          ΩPlus.indicator (fun _ ↦ monodRate (vc x) * vv x) x := by
    filter_upwards [hgrad_v₀, hval_v₀] with x hg hv
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin d)))
    · simp [hxU, hg, hv]
    · simp only [hg, hv, indicator_of_notMem hxU, inner_zero_right, mul_zero, zero_add]
      by_cases hxP : x ∈ ΩPlus <;> simp [hxP]
  replace hw := (integral_congr_ae hcongr).symm.trans hw
  rwa [integral_indicator hUm, Measure.restrict_restrict hUm, inter_eq_left.mpr hUO] at hw
private theorem weakSol_restrict_agar {d : ℕ} (hd : 0 < d)
    {Ω ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubM : ΩMinus ≤ Ω) {d₀ : ℝ} (hd₀ : 0 < d₀) {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint ΩPlus (ΩMinus : Set (EuclideanSpace ℝ (Fin d))))
    {c₀ c : W1p volume Ω 2} (hc : IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c)
    (v : W1p0 volume ΩMinus 2) : PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (W1p.restrictL hsubM c) (v : W1p volume ΩMinus 2) = 0 := by
  have hw := integral_weak_extendByZero hd hΩ hsubM d₀ ΩPlus ΓD hc v
  have hcongr : (fun x ↦ d₀ * ⟪W1p.gradient (W1p.restrictL hsubM c) x,
        W1p.gradient (v : W1p volume ΩMinus 2) x⟫_ℝ) =ᵐ[volume.restrict (ΩMinus : Set _)]
      fun x ↦ jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x,
          W1p.gradient (v : W1p volume ΩMinus 2) x⟫_ℝ +
        ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) *
          W1p.value (v : W1p volume ΩMinus 2) x) x := by
    filter_upwards [W1p.gradient_restrictL_ae hsubM c,
      ae_restrict_mem ΩMinus.isOpen.measurableSet] with x hxg hxM
    have hxP : x ∉ ΩPlus := Disjoint.notMem_of_mem_right hdisj hxM
    rw [hxg, jumpDiffusion_of_notMem d₀ hxP, indicator_of_notMem hxP, add_zero]
  have hw' := (integral_congr_ae hcongr).trans hw; rw [integral_const_mul, mul_eq_zero] at hw'
  exact (energyFormH1_one_eq_grad_inner _ _).trans (hw'.resolve_left hd₀.ne')
private theorem weakSol_restrict_colony {d : ℕ} (hd : 0 < d)
    {Ω ΩPlus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (d₀ : ℝ) (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {c₀ c : W1p volume Ω 2} (hc : IsSteadyWeakSolution hd hΩ d₀ (ΩPlus : Set _) ΓD c₀ c)
    (v : W1p0 volume ΩPlus 2) : PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (W1p.restrictL hsubP c) (v : W1p volume ΩPlus 2) =
      ∫ x in (ΩPlus : Set (EuclideanSpace ℝ (Fin d))),
        (-monodRate (W1p.value (W1p.restrictL hsubP c) x)) *
          W1p.value (v : W1p volume ΩPlus 2) x := by
  have : IsFiniteMeasure (volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (((isBoundedLipschitzDomain_iff.mp hΩ).1).subset
      (SetLike.coe_subset_coe.mpr hsubP)).measure_lt_top.ne
  obtain ⟨hc_adm, _⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ (ΩPlus : Set _) ΓD c₀ c).mp hc
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  have hw := integral_weak_extendByZero hd hΩ hsubP d₀ (ΩPlus : Set _) ΓD hc v
  let uP := W1p.restrictL hsubP c
  have hcongr : (fun x ↦ ⟪W1p.gradient uP x, W1p.gradient (v : W1p volume ΩPlus 2) x⟫_ℝ +
        monodRate (W1p.value uP x) * W1p.value (v : W1p volume ΩPlus 2) x)
      =ᵐ[volume.restrict (ΩPlus : Set _)] fun x ↦ jumpDiffusion d₀ (ΩPlus : Set _) x *
          ⟪W1p.gradient c x, W1p.gradient (v : W1p volume ΩPlus 2) x⟫_ℝ +
        (ΩPlus : Set _).indicator (fun _ ↦ monodRate (W1p.value c x) *
          W1p.value (v : W1p volume ΩPlus 2) x) x := by
    filter_upwards [W1p.gradient_restrictL_ae hsubP c, W1p.value_restrictL_ae hsubP c,
      ae_restrict_mem ΩPlus.isOpen.measurableSet] with x hxg hxv hxP
    dsimp only [uP]; rw [hxg, hxv, jumpDiffusion_of_mem d₀ hxP, one_mul, indicator_of_mem hxP]
  have hw' := (integral_congr_ae hcongr).trans hw
  have huP_nonneg : ∀ᵐ x ∂volume.restrict (ΩPlus : Set _), 0 ≤ W1p.value uP x := by
    filter_upwards [W1p.value_restrictL_ae hsubP c, hc_nonneg.filter_mono (ae_mono
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hsubP) le_rfl))] with x h1 h2; rwa [h1]
  have hint_g := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient uP)
    (W1p.gradient (v : W1p volume ΩPlus 2))
  have hint_m := integrable_monodRate_mul (Lp.aestronglyMeasurable (W1p.value uP)) huP_nonneg
    ((Lp.memLp (W1p.value (v : W1p volume ΩPlus 2))).integrable one_le_two)
  rw [integral_add hint_g hint_m] at hw'
  have hneg : ∫ x in (ΩPlus : Set _),
      (-monodRate (W1p.value uP x)) * W1p.value (v : W1p volume ΩPlus 2) x =
      -∫ x in (ΩPlus : Set _),
        monodRate (W1p.value uP x) * W1p.value (v : W1p volume ΩPlus 2) x := by
    simp_rw [neg_mul]; exact integral_neg _
  exact (energyFormH1_one_eq_grad_inner _ _).trans
    ((eq_neg_of_add_eq_zero_left hw').trans hneg.symm)
private theorem nonneg_on_open_of_ae_nonneg {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hg : ContinuousOn g U) {u : E → ℝ} (hu : ∀ᵐ x ∂μ.restrict U, 0 ≤ u x)
    (hug : u =ᵐ[μ.restrict U] g) : ∀ x ∈ U, 0 ≤ g x := by
  have hmax : EqOn (fun x ↦ max 0 (g x)) g U := Measure.eqOn_open_of_ae_eq
    ((hu.and hug).mono fun x ⟨hx0, hxg⟩ ↦ max_eq_right (hxg ▸ hx0)) hU
    (continuousOn_const.sup hg) hg
  intro x hx; rw [← hmax hx]; exact le_max_left 0 (g x)
/-- Interior smoothness and harmonicity in the agar region: on any open `ΩMinus ≤ Ω` disjoint
from `ΩPlus`, a steady-state weak solution `c` with `0 < d₀` agrees a.e. on `ΩMinus` with a
`C^∞` representative `gMinus ≥ 0` solving `d₀ * Δ gMinus = 0` pointwise on `ΩMinus`, unique on
`ΩMinus`. -/
theorem exists_smooth_agar_rep {d : ℕ} (hd : 0 < d)
    {Ω ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubM : ΩMinus ≤ Ω) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {ΩPlus ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint ΩPlus (ΩMinus : Set (EuclideanSpace ℝ (Fin d))))
    {c₀ c : W1p volume Ω 2} (hc : IsSteadyWeakSolution hd hΩ d₀ ΩPlus ΓD c₀ c) :
    ∃ gMinus : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ ∞ gMinus ΩMinus ∧ W1p.value c =ᵐ[volume.restrict (ΩMinus : Set _)] gMinus ∧
      W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set _)] ∇ gMinus ∧
      (∀ x ∈ ΩMinus, 0 ≤ gMinus x) ∧ (∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0) ∧
      ∀ g' : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g' ΩMinus →
        W1p.value c =ᵐ[volume.restrict (ΩMinus : Set _)] g' → EqOn g' gMinus ΩMinus := by
  obtain ⟨hc_adm, _⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ ΩPlus ΓD c₀ c).mp hc
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  obtain ⟨g, hg, hug, hgrad, hdiv⟩ :=
    PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero zero_lt_one
      one_elliptic_bound (weakSol_restrict_agar hd hΩ hsubM hd₀ hdisj hc)
  have hug_c := (W1p.value_restrictL_ae hsubM c).symm.trans hug
  have hgrad_c := (W1p.gradient_restrictL_ae hsubM c).symm.trans hgrad
  have hnonneg := nonneg_on_open_of_ae_nonneg ΩMinus.isOpen hg.continuousOn
    (hc_nonneg.filter_mono (ae_mono (Measure.restrict_mono
      (SetLike.coe_subset_coe.mpr hsubM) le_rfl))) hug_c
  refine ⟨g, hg, hug_c, hgrad_c, hnonneg, fun x hx ↦ ?_, fun g' hg' hug' ↦
    Measure.eqOn_open_of_ae_eq (hug'.symm.trans hug_c) ΩMinus.isOpen hg' hg.continuousOn⟩
  rw [← divMatrixGradient_one_eq_laplacian (hg.of_le (by simp)) hx, hdiv x hx, mul_zero]
private def monodNegExt (s : ℝ) : ℝ := -s / (1 + |s|)
private theorem monodNegExt_of_nonneg {s : ℝ} (hs : 0 ≤ s) : monodNegExt s = -monodRate s := by
  rw [monodNegExt, abs_of_nonneg hs, monodRate_def, neg_div]
private theorem hasDerivAt_monodNegExt (s : ℝ) :
    HasDerivAt monodNegExt (-(1 + |s|)⁻¹ ^ 2) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : monodNegExt =ᶠ[𝓝 s] fun t ↦ -t / (1 - t) :=
      Filter.Eventually.mono (Iio_mem_nhds hs) fun t ht ↦ by
        dsimp only; rw [monodNegExt, abs_of_neg ht, ← sub_eq_add_neg]
    have hne : 1 - s ≠ 0 := by linarith
    refine (((hasDerivAt_id s).neg.div (by simpa using (hasDerivAt_id s).const_sub (1 : ℝ))
      hne).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_neg hs, ← sub_eq_add_neg]; simp only [Pi.neg_apply, id_eq]; field_simp [hne]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • (monodNegExt (0 + t) - monodNegExt 0)) =ᶠ[𝓝[≠] 0]
        fun t ↦ -(1 + |t|)⁻¹ := Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t ≠ 0) ↦ by
      simp only [monodNegExt, zero_add, neg_zero, zero_div, sub_zero, smul_eq_mul]
      field_simp [ht, show 1 + |t| ≠ 0 by linarith [abs_nonneg t]]
    have hcont : ContinuousAt (fun t : ℝ ↦ -(1 + |t|)⁻¹) 0 :=
      ((continuous_const.add continuous_abs).continuousAt.inv₀ (by norm_num)).neg
    rw [← (by norm_num : -(1 + |(0 : ℝ)|)⁻¹ = -(1 + |(0 : ℝ)|)⁻¹ ^ 2)]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hsl.symm
  · have heq : monodNegExt =ᶠ[𝓝 s] fun t ↦ -t / (1 + t) :=
      Filter.Eventually.mono (Ioi_mem_nhds hs) fun t ht ↦ by
        dsimp only; rw [monodNegExt, abs_of_pos ht]
    have hne : 1 + s ≠ 0 := by linarith
    refine (((hasDerivAt_id s).neg.div (by simpa using (hasDerivAt_id s).const_add (1 : ℝ))
      hne).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [abs_of_pos hs]; simp only [Pi.neg_apply, id_eq]; field_simp [hne]; ring
private theorem contDiff_monodNegExt : ContDiff ℝ 1 monodNegExt := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_monodNegExt s).differentiableAt, ?_⟩
  rw [show deriv monodNegExt = fun s ↦ -(1 + |s|)⁻¹ ^ 2 from
    funext fun s ↦ (hasDerivAt_monodNegExt s).deriv]
  exact ((((continuous_const (y := (1 : ℝ))).add continuous_abs).inv₀
    fun s ↦ (by linarith [abs_nonneg s] : 1 + |s| ≠ 0)).pow 2).neg
private theorem nnnorm_deriv_monodNegExt_le (s : ℝ) : ‖deriv monodNegExt s‖₊ ≤ (1 : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hasDerivAt_monodNegExt s).deriv, norm_neg,
    Real.norm_of_nonneg (sq_nonneg _), inv_pow]
  exact inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg s])
private theorem value_wkpCast {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {B : Opens E} {k m : ℕ} (h : k = m) (u : Wkp μ B 2 k) :
    Wkp.value m (h ▸ u) = Wkp.value k u := by subst h; rfl
private theorem exists_wkp_mul_of_contDiffOn_nat {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {B : Opens E} {U : Set E} (hU : IsOpen U) (hB : IsCompact (closure (B : Set E)))
    (hBU : closure (B : Set E) ⊆ U) :
    ∀ (k : ℕ) {psi : E → ℝ}, ContDiffOn ℝ k psi U → ∀ u : Wkp volume B 2 k,
      ∃ w : Wkp volume B 2 k,
        (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (B : Set E)]
          fun x ↦ psi x * Wkp.value k u x := by
  have hLp : ∀ {phi : E → ℝ}, ContinuousOn phi U → ∀ f : Lp ℝ 2 (volume.restrict (B : Set E)),
      ∃ g : Lp ℝ 2 (volume.restrict (B : Set E)), (g : E → ℝ) =ᵐ[volume.restrict (B : Set E)]
        fun x ↦ phi x * f x := fun {phi} hphi f ↦ by
    obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (f := phi) (hphi.mono hBU)
    have hphi_m := ContinuousOn.aestronglyMeasurable (μ := volume)
      (hphi.mono (subset_closure.trans hBU)) B.isOpen.measurableSet
    have h : MemLp (fun x ↦ phi x * f x) 2 (volume.restrict (B : Set E)) :=
      ((Lp.memLp f).norm.const_mul C).mono' (hphi_m.fun_mul (Lp.aestronglyMeasurable f))
        ((ae_restrict_mem B.isOpen.measurableSet).mono fun x hx ↦ (norm_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg (f x))))
    exact ⟨h.toLp _, h.coeFn_toLp⟩
  intro k; induction k with
  | zero =>
    intro psi hpsi u; simpa only [Wkp.value_zero] using hLp hpsi.continuousOn (Wkp.value 0 u)
  | succ k ih =>
    intro psi hpsi u; obtain ⟨g, hg⟩ := hLp hpsi.continuousOn (Wkp.value (k + 1) u)
    let b := stdOrthonormalBasis ℝ E
    refine (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b g k fun i ↦ ?_).imp
      fun w (hw : Wkp.value (k + 1) w = g) ↦ hw ▸ hg
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value k u (b i)
    obtain ⟨w₁, hw₁⟩ := ih (hpsi.of_le (by exact_mod_cast Nat.le_succ k)) d
    obtain ⟨w₂, hw₂⟩ := ih ((hpsi.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply
      (contDiffOn_const (c := b i))) (Wkp.lowerOrder k u)
    refine ⟨w₁ + w₂, ((hd.contDiffOn_smul_of_ne_zero (hpsi.mono (subset_closure.trans hBU))
      (by positivity : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0)).congr_ae
      (hg.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [smul_eq_mul, hx])).congr_ae_deriv ?_⟩
    filter_upwards [Wkp.value_add k w₁ w₂ ▸ Lp.coeFn_add (Wkp.value k w₁) (Wkp.value k w₂),
      hw₁, hw₂] with x hx h₁ h₂
    rw [hx, Pi.add_apply, h₁, h₂, ← Wkp.value_succ, smul_eq_mul, smul_eq_mul]
private theorem colony_h2_loc_aux {d : ℕ} (hd : 0 < d)
    {Ω ΩPlus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (d₀ : ℝ) {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {c₀ c : W1p volume Ω 2}
    (hc : IsSteadyWeakSolution hd hΩ d₀ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΓD c₀ c)
    (V : Opens (EuclideanSpace ℝ (Fin d)))
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))))
    (hVP : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ U : Wkp volume V 2 2,
      (Wkp.value 2 U : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] W1p.value c := by
  have : IsFiniteMeasure (volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr
      (((isBoundedLipschitzDomain_iff.mp hΩ).1).subset
        (SetLike.coe_subset_coe.mpr hsubP)).measure_lt_top.ne
  obtain ⟨hc_adm, _⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ (ΩPlus : Set _) ΓD c₀ c).mp hc
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  have hVP' : V ≤ ΩPlus := SetLike.coe_subset_coe.mp (subset_closure.trans hVP)
  let uP := W1p.restrictL hsubP c
  have huP_nonneg : ∀ᵐ x ∂volume.restrict (ΩPlus : Set _), 0 ≤ W1p.value uP x := by
    filter_upwards [W1p.value_restrictL_ae hsubP c,
      hc_nonneg.filter_mono (ae_mono (Measure.restrict_mono
        (SetLike.coe_subset_coe.mpr hsubP) le_rfl))] with x h1 h2; rwa [h1]
  have hf_lp : MemLp (fun x ↦ -monodRate (W1p.value uP x)) 2
      (volume.restrict (ΩPlus : Set _)) :=
    MemLp.mono' (memLp_const (1 : ℝ))
      ((continuous_monodRateClamp.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.value uP))).neg.congr
        (huP_nonneg.mono fun x hx ↦ by simp [monodRateClamp_of_nonneg hx]))
      (huP_nonneg.mono fun x hx ↦ by rw [norm_neg, Real.norm_eq_abs]; exact abs_monodRate_le_one hx)
  let F0 : Wkp volume ΩPlus 2 0 := hf_lp.toLp _
  have hF0 : (Wkp.value 0 F0 : _ → ℝ) =ᵐ[volume.restrict (ΩPlus : Set _)]
      fun x ↦ -monodRate (W1p.value uP x) := by rw [Wkp.value_zero]; exact hf_lp.coeFn_toLp
  obtain ⟨U, hU⟩ := PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL zero_lt_one
    one_elliptic_bound (b := 0) (c := 0) contDiffOn_const contDiffOn_const 0 (F := F0) (u := uP)
    (fun v ↦ by
      rw [weakSol_restrict_colony hd hΩ hsubP d₀ ΓD hc v]
      exact integral_congr_ae (hF0.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])) hVc hVP
  exact ⟨U, hU ▸ EventuallyEq.trans (W1p.value_restrictL_ae hVP' _)
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVP')
      (W1p.value_restrictL_ae hsubP c))⟩

/-- Local `H²` regularity on both `ΩMinus` and `ΩPlus`: on every open set `V` whose closure is
compact and contained in `ΩMinus` (respectively `ΩPlus`), a steady-state weak solution `c` restricts
to an element of `Wkp volume V 2 2`. -/
theorem exists_agar_colony_h2_loc {d : ℕ} (hd : 0 < d)
    {Ω ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))
      (ΩMinus : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ c : W1p volume Ω 2}
    (hc : IsSteadyWeakSolution hd hΩ d₀ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΓD c₀ c) :
    (∀ V : Opens (EuclideanSpace ℝ (Fin d)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (ΩMinus : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ U : Wkp volume V 2 2,
        (Wkp.value 2 U : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] W1p.value c) ∧
    (∀ V : Opens (EuclideanSpace ℝ (Fin d)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ U : Wkp volume V 2 2,
        (Wkp.value 2 U : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] W1p.value c) := by
  refine ⟨fun V hVc hVM ↦ ?_, colony_h2_loc_aux hd hΩ hsubP d₀ hc⟩
  have hVM' : V ≤ ΩMinus := SetLike.coe_subset_coe.mp (subset_closure.trans hVM)
  obtain ⟨U, hU⟩ := PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL zero_lt_one
    one_elliptic_bound (b := 0) (c := 0) contDiffOn_const contDiffOn_const 0
    (F := (0 : Wkp volume ΩMinus 2 0)) (u := W1p.restrictL hsubM c) (fun v ↦ by
      rw [weakSol_restrict_agar hd hΩ hsubM hd₀ hdisj hc v]
      have hz : (Wkp.value 0 (0 : Wkp volume ΩMinus 2 0) : _ → ℝ) =ᵐ[
          volume.restrict (ΩMinus : Set _)] 0 := by
        rw [← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
      exact (integral_eq_zero_of_ae (hz.mono fun x hx ↦ by
        rw [hx, Pi.zero_apply, zero_mul])).symm) hVc hVM
  exact ⟨U, hU ▸ EventuallyEq.trans (W1p.value_restrictL_ae hVM' _)
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVM')
      (W1p.value_restrictL_ae hsubM c))⟩

/-- Interior smoothness and semilinear reaction-diffusion PDE in the colony region (`d ≤ 3`): on any
open `ΩPlus ≤ Ω` in ambient dimension `1 ≤ d ≤ 3`, a steady-state weak solution `c` agrees a.e. on
`ΩPlus` with a `C^∞` representative `gPlus ≥ 0` solving `Δ gPlus x - monodRate (gPlus x) = 0`
pointwise on `ΩPlus`, unique on `ΩPlus`. -/
theorem exists_smooth_colony_rep {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω ΩPlus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (d₀ : ℝ) {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    {c₀ c : W1p volume Ω 2}
    (hc : IsSteadyWeakSolution hd hΩ d₀ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΓD c₀ c) :
    ∃ gPlus : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ ∞ gPlus ΩPlus ∧
      W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus ∧
      W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] ∇ gPlus ∧
      (∀ x ∈ ΩPlus, 0 ≤ gPlus x) ∧ (∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0) ∧
      ∀ g' : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g' ΩPlus →
        W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] g' →
          EqOn g' gPlus ΩPlus := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdim : finrank ℝ E < 2 * 2 := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨hc_adm, _⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ (ΩPlus : Set E) ΓD c₀ c).mp hc
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  let uP := W1p.restrictL hsubP c
  have huP_nonneg : ∀ᵐ x ∂volume.restrict (ΩPlus : Set E), 0 ≤ W1p.value uP x := by
    filter_upwards [W1p.value_restrictL_ae hsubP c,
      hc_nonneg.filter_mono (ae_mono (Measure.restrict_mono
        (SetLike.coe_subset_coe.mpr hsubP) le_rfl))] with x h1 h2; rwa [h1]
  have hsol := weakSol_restrict_colony hd hΩ hsubP d₀ ΓD hc
  have hcont_loc : ∃ g₀ : E → ℝ, ContDiffOn ℝ 0 g₀ ΩPlus ∧
      (W1p.value uP : E → ℝ) =ᵐ[volume.restrict (ΩPlus : Set E)] g₀ := by
    refine exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (ΩPlus.isOpen.mem_nhds hx)
    let B : Opens E := ⟨ball x (R / 2), isOpen_ball⟩
    have hBc : closure (B : Set E) ⊆ closedBall x (R / 2) := closure_ball_subset_closedBall
    have hBP : closure (B : Set E) ⊆ (ΩPlus : Set E) :=
      hBc.trans ((closedBall_subset_ball (half_lt_self hR)).trans
        (ball_subset_closedBall.trans hRΩ))
    have hBP' : B ≤ ΩPlus := SetLike.coe_subset_coe.mp (subset_closure.trans hBP)
    obtain ⟨U, hU⟩ := colony_h2_loc_aux hd hΩ hsubP d₀ hc B
      ((isCompact_closedBall x (R / 2)).of_isClosed_subset isClosed_closure hBc) hBP
    obtain ⟨gB, hgB, hUgB⟩ := Wkp.exists_continuousOn_ae_eq hdim U
    exact ⟨(B : Set E), isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), gB,
      contDiffOn_zero.mpr hgB, EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hBP') (W1p.value_restrictL_ae hsubP c))
        (hU.symm.trans hUgB)⟩
  obtain ⟨g₀, hg₀_cd, hug₀⟩ := hcont_loc
  have hg₀_cont : ContinuousOn g₀ ΩPlus := contDiffOn_zero.mp hg₀_cd
  have hg₀_nonneg := nonneg_on_open_of_ae_nonneg ΩPlus.isOpen hg₀_cont huP_nonneg hug₀
  let f : E → ℝ := fun x ↦ -monodRate (g₀ x)
  have hf_cont : ContinuousOn f ΩPlus :=
    (continuous_monodRateClamp.comp_continuousOn hg₀_cont).neg.congr fun y hy ↦ by
      change -monodRate (g₀ y) = -monodRateClamp (g₀ y)
      rw [monodRateClamp_of_nonneg (hg₀_nonneg y hy)]
  have hf_ae : (fun x ↦ -monodRate (W1p.value uP x)) =ᵐ[volume.restrict (ΩPlus : Set E)] f :=
    hug₀.mono fun x hx ↦ by simp [f, hx]
  have hsol_f : ∀ v : W1p0 volume ΩPlus 2,
      PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 uP (v : W1p volume ΩPlus 2) =
        ∫ x in (ΩPlus : Set E), f x * W1p.value (v : W1p volume ΩPlus 2) x := fun v ↦
    (hsol v).trans (integral_congr_ae (hf_ae.mono fun x hx ↦ by dsimp only [uP] at hx ⊢; rw [hx]))
  let wF := W1p.contDiffComp (by norm_num) contDiff_monodNegExt nnnorm_deriv_monodNegExt_le
    (by simp [monodNegExt]) uP
  have hwF_val : (W1p.value wF : E → ℝ) =ᵐ[volume.restrict (ΩPlus : Set E)] f := by
    filter_upwards [W1p.value_contDiffComp_ae (by norm_num) contDiff_monodNegExt
      nnnorm_deriv_monodNegExt_le (by simp [monodNegExt]) uP, hug₀,
      ae_restrict_mem ΩPlus.isOpen.measurableSet] with x hx1 hx2 hxP
    rw [hx1, hx2, monodNegExt_of_nonneg (hg₀_nonneg x hxP)]
  have hwF_grad : (W1p.gradient wF : E → E) =ᵐ[volume.restrict (ΩPlus : Set E)]
      fun x ↦ (-(1 + g₀ x)⁻¹ ^ 2) • W1p.gradient uP x := by
    filter_upwards [W1p.gradient_contDiffComp_ae (by norm_num) contDiff_monodNegExt
      nnnorm_deriv_monodNegExt_le (by simp [monodNegExt]) uP, hug₀,
      ae_restrict_mem ΩPlus.isOpen.measurableSet] with x hx1 hx2 hxP
    rw [hx1, hx2, (hasDerivAt_monodNegExt (g₀ x)).deriv, abs_of_nonneg (hg₀_nonneg x hxP)]
  have hloc_step : ∀ (k : ℕ) {x : E} {V : Opens E}, x ∈ V → V ≤ ΩPlus →
      ∀ Fk : Wkp volume V 2 k,
        (Wkp.value k Fk : E → ℝ) =ᵐ[volume.restrict (V : Set E)] f →
        ∃ (R : ℝ) (hRpos : 0 < R) (hB₁P : (⟨ball x (R / 2), isOpen_ball⟩ : Opens E) ≤ ΩPlus)
          (U₁ : Wkp volume ⟨ball x (R / 2), isOpen_ball⟩ 2 (k + 2)),
          (Wkp.value (k + 2) U₁ : E → ℝ)
            =ᵐ[volume.restrict (ball x (R / 2))] W1p.value (W1p.restrictL hB₁P uP) ∧
          ContDiffOn ℝ k g₀ (ball x (R / 2)) := by
    intro k x V hxV hVP Fk hFk
    obtain ⟨R, hR, hRV⟩ := nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hxV)
    let W : Opens E := ⟨ball x R, isOpen_ball⟩
    have hWV : W ≤ V := ball_subset_closedBall.trans hRV; have hWP : W ≤ ΩPlus := hWV.trans hVP
    let B₁ : Opens E := ⟨ball x (R / 2), isOpen_ball⟩
    have hB₁c := (isCompact_closedBall x (R / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
    have hB₁W : closure (B₁ : Set E) ⊆ (W : Set E) :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hR))
    have hB₁W' : B₁ ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hB₁W)
    have hB₁P : B₁ ≤ ΩPlus := hB₁W'.trans hWP
    have hFW := (Wkp.value_restrictL_ae hWV k Fk).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hWV) hFk)
    have huW : ∀ v : W1p0 volume W 2,
        PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
          (W1p.restrictL hWP uP) (v : W1p volume W 2) =
          ∫ y in (W : Set E),
            Wkp.value k (Wkp.restrictL hWV k Fk) y * W1p.value (v : W1p volume W 2) y := fun v ↦
      (PDE.energyFormH1_restrictL_eq_setIntegral hWP hsol_f v).trans
        (integral_congr_ae (hFW.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]))
    obtain ⟨U₁, hU₁⟩ := PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL zero_lt_one
      one_elliptic_bound contDiffOn_const contDiffOn_const k huW hB₁c hB₁W
    have hU₁_uP : (Wkp.value (k + 2) U₁ : E → ℝ) =ᵐ[volume.restrict (B₁ : Set E)]
        W1p.value (W1p.restrictL hB₁P uP) := hU₁ ▸ (W1p.value_restrictL_ae hB₁W' _).trans
      (EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₁W')
        (W1p.value_restrictL_ae hWP uP)) (W1p.value_restrictL_ae hB₁P uP).symm)
    have hU₁_g₀ : (Wkp.value (2 + k) (Nat.add_comm k 2 ▸ U₁) : E → ℝ)
        =ᵐ[volume.restrict (B₁ : Set E)] g₀ := by
      rw [value_wkpCast (Nat.add_comm k 2) U₁]
      exact hU₁_uP.trans ((W1p.value_restrictL_ae hB₁P uP).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₁P) hug₀))
    obtain ⟨g₁, hg₁_cd, hU₁_g₁⟩ := Wkp.exists_contDiffOn_ae_eq hdim k (Nat.add_comm k 2 ▸ U₁)
    exact ⟨R, hR, hB₁P, U₁, hU₁_uP, hg₁_cd.congr (Measure.eqOn_open_of_ae_eq
      (hU₁_g₁.symm.trans hU₁_g₀) B₁.isOpen hg₁_cd.continuousOn
      (hg₀_cont.mono (SetLike.coe_subset_coe.mpr hB₁P))).symm⟩
  have hf_boot : ∀ (k : ℕ) (x : E), x ∈ ΩPlus → ∃ B : Opens E, x ∈ B ∧ B ≤ ΩPlus ∧
        ∃ F : Wkp volume B 2 k, (Wkp.value k F : E → ℝ) =ᵐ[volume.restrict (B : Set E)] f := by
    intro k; induction k with
    | zero =>
      intro x hx; obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp ΩPlus.isOpen x hx
      let B : Opens E := ⟨ball x R, isOpen_ball⟩
      have : IsFiniteMeasure (volume.restrict (B : Set E)) :=
        isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := volume) (x := x) (r := R)).ne
      have hfm : MemLp f 2 (volume.restrict (B : Set E)) := MemLp.mono' (memLp_const (1 : ℝ))
        (ContinuousOn.aestronglyMeasurable (μ := volume) (hf_cont.mono hRΩ)
          isOpen_ball.measurableSet)
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy ↦ by
          rw [norm_neg, Real.norm_eq_abs]; exact abs_monodRate_le_one (hg₀_nonneg y (hRΩ hy)))
      exact ⟨B, mem_ball_self hR, hRΩ, hfm.toLp f, by rw [Wkp.value_zero]; exact hfm.coeFn_toLp⟩
    | succ k ih =>
      intro x hx; obtain ⟨V, hxV, hVP, Fk, hFk⟩ := ih x hx
      obtain ⟨R, hR, hB₁P, U₁, hU₁_uP, hg₀_B₁⟩ := hloc_step k hxV hVP Fk hFk
      let B₁ : Opens E := ⟨ball x (R / 2), isOpen_ball⟩
      have hpsi_cd : ContDiffOn ℝ k (fun y ↦ -(1 + g₀ y)⁻¹ ^ 2) B₁ :=
        (((contDiffOn_const.add hg₀_B₁).inv fun y hy ↦ by
          linarith [hg₀_nonneg y (hB₁P hy)]).pow 2).neg
      let B₂ : Opens E := ⟨ball x (R / 4), isOpen_ball⟩
      have hB₂c := (isCompact_closedBall x (R / 4)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
      have hB₂B₁ : closure (B₂ : Set E) ⊆ (B₁ : Set E) :=
        closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (by linarith : R / 4 < R / 2))
      have hB₂B₁' : B₂ ≤ B₁ := SetLike.coe_subset_coe.mp (subset_closure.trans hB₂B₁)
      have hB₂P : B₂ ≤ ΩPlus := hB₂B₁'.trans hB₁P
      let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
      let fLp := W1p.value (W1p.restrictL hB₂P wF)
      have hfLp_ae := (W1p.value_restrictL_ae hB₂P wF).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₂P) hwF_val)
      have hderiv : ∀ i, ∃ Z : Wkp volume B₂ 2 k,
          HasWeakLineDerivOn volume B₂ fLp (Wkp.value k Z) (b i) := fun i ↦ by
        obtain ⟨D, hD⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) U₁ (b i)
        have hD_B₂ := (hD.mono hB₂B₁').congr_ae <|
          EventuallyEq.trans
            (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₂B₁') hU₁_uP)
            (EventuallyEq.trans
              (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₂B₁')
                (W1p.value_restrictL_ae hB₁P uP))
              (W1p.value_restrictL_ae hB₂P uP).symm)
        have hu_grad_i : HasWeakLineDerivOn volume B₂ (W1p.value (W1p.restrictL hB₂P uP))
            (fun y ↦ ⟪W1p.gradient uP y, b i⟫_ℝ) (b i) :=
          ((W1p.hasWeakFDerivOn (W1p.restrictL hB₂P uP)).hasWeakLineDerivOn (b i)).congr_ae_deriv
            ((W1p.gradient_restrictL_ae hB₂P uP).mono fun y hy ↦ by
              dsimp only; rw [innerSL_apply_apply, hy])
        have hD_eq : (Wkp.value k (Wkp.lowerOrder k (Wkp.restrictL hB₂B₁' (k + 1) D)) : E → ℝ)
            =ᵐ[volume.restrict (B₂ : Set E)] fun y ↦ ⟪W1p.gradient uP y, b i⟫_ℝ := by
          rw [← Wkp.value_succ]
          exact (Wkp.value_restrictL_ae hB₂B₁' (k + 1) D).trans (hD_B₂.ae_eq hu_grad_i)
        obtain ⟨Z, hZ⟩ := exists_wkp_mul_of_contDiffOn_nat B₁.isOpen hB₂c hB₂B₁ k hpsi_cd
          (Wkp.lowerOrder k (Wkp.restrictL hB₂B₁' (k + 1) D))
        refine ⟨Z, ((W1p.hasWeakFDerivOn (W1p.restrictL hB₂P wF)).hasWeakLineDerivOn
          (b i)).congr_ae_deriv ?_⟩
        filter_upwards [W1p.gradient_restrictL_ae hB₂P wF,
          ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hB₂P) hwF_grad,
          hZ, hD_eq] with y hy1 hy2 hy3 hy4
        rw [innerSL_apply_apply, hy1, hy2, inner_smul_left, RCLike.conj_to_real, hy3, hy4]
      obtain ⟨Fsucc, hFsucc⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b fLp k hderiv
      exact ⟨B₂, mem_ball_self (by positivity), hB₂P, Fsucc, hFsucc ▸ hfLp_ae⟩
  have hg₀_smooth : ContDiffOn ℝ ∞ g₀ ΩPlus := by
    refine contDiffOn_infty.mpr fun k ↦ contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
    obtain ⟨V, hxV, hVP, Fk, hFk⟩ := hf_boot k x hx
    obtain ⟨R, hR, _, _, _, hg₀_B₁⟩ := hloc_step k hxV hVP Fk hFk
    exact ⟨ball x (R / 2), isOpen_ball, mem_ball_self (half_pos hR),
      hg₀_B₁.mono inter_subset_right⟩
  have hug₀_c := (W1p.value_restrictL_ae hsubP c).symm.trans hug₀
  have hderiv := ((W1p.hasWeakFDerivOn uP).congr_ae hug₀).ae_eq
    (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (hg₀_smooth.of_le (by simp)))
  have hgrad_c : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set E)] ∇ g₀ :=
    (W1p.gradient_restrictL_ae hsubP c).symm.trans (hderiv.mono fun _ hx ↦ innerSL_inj.mp hx)
  have hpde := PDE.divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (hg₀_smooth.of_le (by simp)) hf_cont hug₀ fun φ ↦
      (hsol_f ⟨W1p.ofTestFunctionₗ volume ΩPlus 2 φ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans (integral_congr_ae
          ((W1p.value_ofTestFunctionₗ (mu := volume) (p := 2) φ ▸
            testFunctionLp_apply_ae (mu := volume) 2 φ).mono fun x hx ↦ congrArg (f x * ·) hx))
  refine ⟨g₀, hg₀_smooth, hug₀_c, hgrad_c, hg₀_nonneg, fun x hx ↦ ?_, fun g' hg' hug' ↦
    Measure.eqOn_open_of_ae_eq (hug'.symm.trans hug₀_c) ΩPlus.isOpen hg' hg₀_cont⟩
  have hlap := divMatrixGradient_one_eq_laplacian (hg₀_smooth.of_le (by simp)) hx
  have hp := hpde x hx; simp only [f, neg_neg] at hp; linarith

/-! ### Section 2: Strict Pointwise Positivity and Combined Steady-State Minimizer Theorem -/

private theorem frontierTraceEuclidL_contDiffSMul_ae {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |ψ x| ≤ M)
    (hgM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ ψ x‖ ≤ M) (u : W1p volume Ω 2) :
    (frontierTraceEuclidL hd hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM u) :
        EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ψ x * frontierTraceEuclidL hd hΩ u x := by
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hB : MemLp ψ ∞ σ := by
    refine memLp_top_of_bound hψ.continuous.aestronglyMeasurable M ?_
    dsimp only [σ]; rw [PDE.euclideanSurfaceMeasure_def]
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
      closure_minimal (fun y hy ↦ (Real.norm_eq_abs _).trans_le (hψM y hy))
        (isClosed_le hψ.continuous.norm continuous_const) (frontier_subset_closure hx)
  let T : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ := (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ ∞ 2 2 (hB.toLp ψ)
  have hT (f : Lp ℝ 2 σ) : T f =ᵐ[σ] fun x ↦ ψ x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, hψx, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] using hx
  have heq : frontierTraceEuclidL hd hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM u) =
      T (frontierTraceEuclidL hd hΩ u) := by
    refine (denseRange_restrict_testFunction hd hΩ).induction_on u
      (isClosed_eq (((frontierTraceEuclidL hd hΩ).continuous.comp
          (W1p.contDiffSMulL ψ hψ hM hψM hgM).continuous).congr fun v ↦
            congrArg _ (W1p.contDiffSMulL_apply hψ hM hψM hgM v))
        (T.continuous.comp (frontierTraceEuclidL hd hΩ).continuous)) fun φ ↦ ?_
    have hφ := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) le_top φ)
    have hψφ_val : W1p.value (W1p.contDiffSMul ψ hψ hM hψM hgM
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)))
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ψ x * φ x := by
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
        W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) le_top φ] with x h1 h2
      rw [h1, smul_eq_mul, h2]
    exact Lp.ext ((frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (hψ.continuous.mul φ.continuous).continuousOn hψφ_val).trans
      ((hT _).trans (EventuallyEq.rfl.mul hφ)).symm)
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 σ ↦ (f : _ → ℝ)) heq)).trans (hT _)
private theorem w1p_eq_zero_of_value_ae_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω 2} (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set _)] 0) : u = 0 := by
  refine W1p.ext_value ?_; rw [← W1p.valueL_apply 0, map_zero]
  exact Lp.eq_zero_iff_ae_eq_zero.mpr hu
private theorem partialBoundaryTraceL_eq_zero_of_ae_zero_away {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K ΓD : Set (EuclideanSpace ℝ (Fin d))} (hK : IsClosed K)
    (hΓD_null : PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (K ∩ ΓD) = 0)
    {u : W1p volume Ω 2} (hu0 : W1p.value u =ᵐ[volume.restrict ((Ω : Set _) \ K)] 0) :
    partialBoundaryTraceL hd hΩ ΓD u = 0 := by
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let ν := σ.restrict ΓD; set tr := partialBoundaryTraceL hd hΩ ΓD u
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hνK : ν K = 0 := (Measure.restrict_apply hK.measurableSet).trans hΓD_null
  have hloc : ν ({x | (tr : EuclideanSpace ℝ (Fin d) → ℝ) x ≠ 0} \ K) = 0 := by
    refine measure_null_of_locally_null _ fun z hz ↦ ?_
    obtain ⟨R, hR, hRK⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz.2
    let Klip : ℝ≥0 := ⟨2 / R + 1, by positivity⟩
    have hKlip : (R - R / 2)⁻¹ < (Klip : ℝ) := by
      rw [show R - R / 2 = R / 2 by ring, inv_div]; change 2 / R < 2 / R + 1; linarith
    obtain ⟨ψ, hψ, hψ01, hψ1, hψsupp, hψL⟩ :=
      exists_contDiff_cutoff_closedBall_lipschitzWith z (half_lt_self hR) hKlip
    let M : ℝ := max 1 (Klip : ℝ); have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |ψ x| ≤ M := fun x _ ↦
      (abs_of_nonneg (hψ01 (mem_range_self x)).1).trans_le
        ((hψ01 (mem_range_self x)).2.trans (le_max_left _ _))
    have hgM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ ψ x‖ ≤ M := fun x _ ↦
      (norm_gradient_eq_norm_fderiv ψ x).trans_le
        ((norm_fderiv_le_of_lipschitz ℝ hψL).trans (le_max_right _ _))
    have hsmul0 : W1p.contDiffSMul ψ hψ hM hψM hgM u = 0 := by
      refine w1p_eq_zero_of_value_ae_zero ?_
      have hu0' : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∉ K → W1p.value u x = 0 := by
        have hres : volume.restrict ((Ω : Set _) \ K) =
            (volume.restrict (Ω : Set _)).restrict Kᶜ := by
          rw [Measure.restrict_restrict hK.isOpen_compl.measurableSet, inter_comm]; rfl
        exact (ae_restrict_iff' hK.isOpen_compl.measurableSet).mp (hres ▸ hu0)
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM u, hu0'] with x h1 h2
      rw [h1, Pi.zero_apply, smul_eq_mul]
      by_cases hxK : x ∈ K
      · rw [notMem_support.mp fun hxs ↦ hRK (hψsupp hxs) hxK, zero_mul]
      · rw [h2 hxK, mul_zero]
    have htr_ψ : ∀ᵐ x ∂ν, ψ x * (tr : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      have h1 := (frontierTraceEuclidL_contDiffSMul_ae hd hΩ hψ hM hψM hgM u).filter_mono
        (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD)))
      have h2 : (frontierTraceEuclidL hd hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM u) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[ν] 0 := by
        rw [hsmul0, map_zero]
        exact (Lp.coeFn_zero ℝ 2 σ).filter_mono
          (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD)))
      filter_upwards [h1, h2, partialBoundaryTraceL_ae_eq hd hΩ ΓD u] with x hx1 hx2 hx3
      rw [hx3, ← hx1]; exact hx2
    have hball0 : ν ({x | (tr : EuclideanSpace ℝ (Fin d) → ℝ) x ≠ 0} ∩ ball z (R / 2)) = 0 := by
      have hae : ∀ᵐ x ∂ν,
          x ∉ {x | (tr : EuclideanSpace ℝ (Fin d) → ℝ) x ≠ 0} ∩ ball z (R / 2) :=
        htr_ψ.mono fun x hx hmem ↦ hmem.1 <| by
          rwa [hψ1 (ball_subset_closedBall hmem.2), Pi.one_apply, one_mul] at hx
      exact measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp hae)
    exact ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z (half_pos hR)),
      measure_mono_null (by rintro x ⟨⟨hx1, _⟩, hx2⟩; exact ⟨hx1, hx2⟩) hball0⟩
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x (hx : tr x ≠ 0) ↦ ?_) (measure_union_null hνK hloc)
  exact (em (x ∈ K)).elim Or.inl fun hxK ↦ Or.inr ⟨hx, hxK⟩
private theorem energyFormH1_jumpDiffusionMatrix_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (d₀ : ℝ)
    (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    PDE.energyFormH1 (jumpDiffusionMatrix d₀ ΩPlus) 0 0 u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [PDE.energyFormH1_def]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [PDE.jetField_apply, PDE.jetField_apply]
  simp only [PDE.energyIntegrand_apply, PDE.matrixBilinearForm_apply, PDE.driftForm_apply,
    inner_zero_left, zero_mul, add_zero, PDE.massForm_apply]
  rw [jumpDiffusionMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
private theorem not_partialBoundaryTraceL_eq_zero_of_pos_measure {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {c₀ : W1p volume Ω 2}
    (hc₀_pos : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      {x ∈ ΓD | 0 < partialBoundaryTraceL hd hΩ ΓD c₀ x}) :
    partialBoundaryTraceL hd hΩ ΓD c₀ ≠ 0 := fun h0 ↦ by
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set tr₀ := partialBoundaryTraceL hd hΩ ΓD c₀
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 < tr₀ x} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable tr₀).measurable
  have hae0 : ∀ᵐ x ∂σ.restrict ΓD, tr₀ x = 0 := h0 ▸ Lp.coeFn_zero ℝ 2 (σ.restrict ΓD)
  have hnull : (σ.restrict ΓD) {x | 0 < tr₀ x} = 0 :=
    measure_mono_null (fun x (hx : 0 < tr₀ x) ↦ hx.ne') (ae_iff.mp hae0)
  rw [Measure.restrict_apply hmeas, inter_comm] at hnull
  exact hc₀_pos.ne' hnull
/-- Strict pointwise positivity on both the agar substrate `ΩMinus` and the bacterial colony
`ΩPlus`: when `Ω`, `ΩPlus`, and `ΩMinus` are preconnected open domains covering `Ω` up to the
interface `closure ΩPlus ∩ closure ΩMinus`, `closure ΩPlus ∩ ΓD` has zero surface measure on `∂Ω`,
and `c₀` has strictly positive trace on a subset of `ΓD` of positive surface measure, the smooth
interior representatives `gMinus` and `gPlus` of any steady-state weak solution `c` are strictly
positive everywhere on `ΩMinus` and `ΩPlus`. -/
theorem agar_and_colony_rep_pos {d : ℕ} (hd : 0 < d)
    {Ω ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hP_conn : IsPreconnected (ΩPlus : Set (EuclideanSpace ℝ (Fin d))))
    (hM_conn : IsPreconnected (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))) (hsubP : ΩPlus ≤ Ω)
    (hcover : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∪ ΩMinus ∪
        (closure (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩
          closure (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_null : PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (closure (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩ ΓD) = 0)
    {d₀ : ℝ} (hd₀ : 0 < d₀) {c₀ c : W1p volume Ω 2}
    (hc₀_pos : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      {x ∈ ΓD | 0 < partialBoundaryTraceL hd hΩ ΓD c₀ x})
    (hc : IsSteadyWeakSolution hd hΩ d₀ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΓD c₀ c)
    {gMinus gPlus : EuclideanSpace ℝ (Fin d) → ℝ} (hgM : ContDiffOn ℝ ∞ gMinus ΩMinus)
    (hugM : W1p.value c =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] gMinus)
    (hnonnegM : ∀ x ∈ ΩMinus, 0 ≤ gMinus x) (hlapM : ∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0)
    (hgP : ContDiffOn ℝ ∞ gPlus ΩPlus)
    (hugP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus)
    (hnonnegP : ∀ x ∈ ΩPlus, 0 ≤ gPlus x)
    (hpdeP : ∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0) :
    (∀ x ∈ ΩMinus, 0 < gMinus x) ∧ (∀ x ∈ ΩPlus, 0 < gPlus x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨hc_adm, hc_weak⟩ := (isSteadyWeakSolution_iff hd hΩ d₀ (ΩPlus : Set E) ΓD c₀ c).mp hc
  obtain ⟨hc_nonneg, hc_tr⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  have htr_ne := not_partialBoundaryTraceL_eq_zero_of_pos_measure hd hΩ hc₀_pos
  have haway : (Ω : Set E) \ closure (ΩPlus : Set E) ⊆ (ΩMinus : Set E) := fun x ⟨hxΩ, hxcl⟩ ↦ by
    rcases hcover hxΩ with (hxP | hxM) | ⟨hxclP, _⟩
    · exact absurd (subset_closure hxP) hxcl
    · exact hxM
    · exact absurd hxclP hxcl
  constructor
  · intro x₀ hx₀; by_contra hx₀_le
    have hx₀0 : gMinus x₀ = 0 := le_antisymm (not_lt.mp hx₀_le) (hnonnegM x₀ hx₀)
    have hmin : IsMinOn gMinus ΩMinus x₀ := fun y hy ↦ hx₀0 ▸ hnonnegM y hy
    have hcd : ∀ y ∈ (ΩMinus : Set E), ContDiffAt ℝ 2 gMinus y := fun y hy ↦
      (hgM.of_le (by simp)).contDiffAt (ΩMinus.isOpen.mem_nhds hy)
    have hlap : ∀ y ∈ (ΩMinus : Set E), Δ gMinus y ≤ 0 := fun y hy ↦
      ((mul_eq_zero.mp (hlapM y hy)).resolve_left hd₀.ne').le
    have hzeroM := eqOn_const_of_laplacian_nonpos_of_isMinOn ΩMinus.isOpen hx₀ hM_conn hcd hlap hmin
    have hc0_M : W1p.value c =ᵐ[volume.restrict (ΩMinus : Set E)] 0 :=
      hugM.trans ((ae_restrict_mem ΩMinus.isOpen.measurableSet).mono fun y hy ↦
        (hzeroM hy).trans hx₀0)
    exact htr_ne (hc_tr.symm.trans (partialBoundaryTraceL_eq_zero_of_ae_zero_away hd hΩ
      isClosed_closure hΓD_null (ae_restrict_of_ae_restrict_of_subset haway hc0_M)))
  · intro x₀ hx₀; by_contra hx₀_le
    have hx₀0 : gPlus x₀ = 0 := le_antisymm (not_lt.mp hx₀_le) (hnonnegP x₀ hx₀)
    have hmin : IsMinOn gPlus ΩPlus x₀ := fun y hy ↦ hx₀0 ▸ hnonnegP y hy
    let q : E → ℝ := fun y ↦ (1 + max 0 (gPlus y))⁻¹
    have hcd : ∀ y ∈ (ΩPlus : Set E), ContDiffAt ℝ 2 gPlus y := fun y hy ↦
      (hgP.of_le (by simp)).contDiffAt (ΩPlus.isOpen.mem_nhds hy)
    have hq_nonneg : ∀ y ∈ (ΩPlus : Set E), 0 ≤ q y := fun y _ ↦
      inv_nonneg.mpr (by linarith [le_max_left 0 (gPlus y)])
    have hq_bdd : ∀ y ∈ (ΩPlus : Set E), (𝓝 y).IsBoundedUnder (· ≤ ·) q := fun _ _ ↦
      ⟨1, eventually_map.mpr (Eventually.of_forall fun z ↦
        inv_le_one_of_one_le₀ (by linarith [le_max_left 0 (gPlus z)]))⟩
    have hb_bdd : ∀ y ∈ (ΩPlus : Set E), (𝓝 y).IsBoundedUnder (· ≤ ·)
        fun _ : E ↦ ‖(0 : E)‖ :=
      fun _ _ ↦ ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ by simp)⟩
    have hsuper : ∀ y ∈ (ΩPlus : Set E), Δ gPlus y + fderiv ℝ gPlus y 0 ≤ q y * gPlus y :=
      fun y hy ↦ by
        rw [map_zero, add_zero, sub_eq_zero.mp (hpdeP y hy), monodRate_def]
        dsimp only [q]; rw [max_eq_right (hnonnegP y hy), div_eq_inv_mul]
    have hzeroP := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn ΩPlus.isOpen hx₀ hP_conn hcd
      hq_nonneg hq_bdd hb_bdd hsuper hx₀0.le hmin
    have hc0_P : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set E)] 0 :=
      hugP.trans ((ae_restrict_mem ΩPlus.isOpen.measurableSet).mono fun y hy ↦
        (hzeroP hy).trans hx₀0)
    have hc0_Ω : ∀ᵐ y ∂volume.restrict (Ω : Set E), y ∈ (ΩPlus : Set E) → W1p.value c y = 0 := by
      have hres : volume.restrict (ΩPlus : Set E) =
          (volume.restrict (Ω : Set E)).restrict (ΩPlus : Set E) := by
        rw [Measure.restrict_restrict ΩPlus.isOpen.measurableSet,
          inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hsubP)]
      exact (ae_restrict_iff' ΩPlus.isOpen.measurableSet).mp (hres ▸ hc0_P)
    have hsol_hom : ∀ v : W1p0 volume Ω 2,
        (∀ᵐ y ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value (v : W1p volume Ω 2) y) →
        0 ≤ PDE.energyFormH1 (jumpDiffusionMatrix d₀ (ΩPlus : Set E)) 0 0
          c (v : W1p volume Ω 2) := fun v _ ↦ by
      have hw := hc_weak (v : W1p volume Ω 2) (w1p0Submodule_le_testSubspace hd hΩ ΓD v.property)
      have hcongr : (fun y ↦ jumpDiffusion d₀ (ΩPlus : Set E) y *
            ⟪W1p.gradient c y, W1p.gradient (v : W1p volume Ω 2) y⟫_ℝ)
          =ᵐ[volume.restrict (Ω : Set E)]
          fun y ↦ jumpDiffusion d₀ (ΩPlus : Set E) y *
              ⟪W1p.gradient c y, W1p.gradient (v : W1p volume Ω 2) y⟫_ℝ +
            (ΩPlus : Set E).indicator
              (fun _ ↦ monodRate (W1p.value c y) * W1p.value (v : W1p volume Ω 2) y) y :=
        hc0_Ω.mono fun y hy ↦ by
          dsimp only
          by_cases hyP : y ∈ (ΩPlus : Set E)
          · rw [indicator_of_mem hyP, hy hyP, monodRate_zero, zero_mul, add_zero]
          · rw [indicator_of_notMem hyP, add_zero]
      rw [energyFormH1_jumpDiffusionMatrix_eq, integral_congr_ae hcongr, hw]
    have ha_meas : AEStronglyMeasurable
        (jumpDiffusionMatrix (n := Fin d) d₀ (ΩPlus : Set E)) (volume.restrict (Ω : Set E)) :=
      (funext fun x ↦ jumpDiffusionMatrix_def (n := Fin d) d₀ (ΩPlus : Set E) x) ▸
        (measurable_jumpDiffusion d₀ ΩPlus.isOpen.measurableSet).aestronglyMeasurable.smul_const _
    have hfreq : ∀ ρ > 0, ball x₀ ρ ⊆ (Ω : Set E) → ∀ ε > 0,
        ∃ᵐ y ∂volume.restrict (ball x₀ ρ), W1p.value c y < 0 + ε := fun ρ hρ _ ε hε ↦ by
      obtain ⟨r₀, hr₀, hr₀P⟩ := Metric.isOpen_iff.mp ΩPlus.isOpen x₀ hx₀
      let r := min ρ r₀; have hr : 0 < r := lt_min hρ hr₀
      have : (ae (volume.restrict (ball x₀ r))).NeBot :=
        ae_restrict_neBot.mpr (measure_ball_pos volume x₀ hr).ne'
      exact ((ae_restrict_of_ae_restrict_of_subset
        ((ball_subset_ball (min_le_right ρ r₀)).trans hr₀P) hc0_P).mono fun y hy ↦ by
        rw [hy, zero_add]; exact hε).frequently.filter_mono
        (ae_mono (Measure.restrict_mono (ball_subset_ball (min_le_left ρ r₀)) le_rfl))
    have hc_zero_ae :=
      (uniformlyEllipticOn_jumpDiffusionMatrix (n := Fin d) (Ω : Set E) hd₀
        (ΩPlus : Set E)).ae_value_eq_of_frequently_lt_add
        ha_meas hΩ_conn hsol_hom hc_nonneg (SetLike.coe_subset_coe.mpr hsubP hx₀) hfreq
    rw [w1p_eq_zero_of_value_ae_zero hc_zero_ae, map_zero] at hc_tr
    exact htr_ne hc_tr.symm
/-- Combined steady-state existence, uniqueness, interior `C^∞` regularity, local `H²` regularity,
and strict pointwise positivity (`1 ≤ d ≤ 3`): under positive nutrient supply on `ΓD` whose
intersection with `closure ΩPlus` is surface-null, `steadyEnergy` admits a unique minimizer `cHat`
in `AdmissibleConc`, which is also the unique weak solution and agrees a.e. on `ΩMinus` and `ΩPlus`
with strictly positive `C^∞` classical PDE solutions `gMinus` and `gPlus`. -/
theorem steadyState3D_minimizer_and_positivity {d : ℕ} (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hP_conn : IsPreconnected (ΩPlus : Set (EuclideanSpace ℝ (Fin d))))
    (hM_conn : IsPreconnected (ΩMinus : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hcover : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∪ ΩMinus ∪
        (closure (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩
          closure (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_null : PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (closure (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ∩ ΓD) = 0)
    {d₀ : ℝ} (hd₀ : 0 < d₀) {c₀ : W1p volume Ω 2}
    (hc₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value c₀ x)
    (hc₀_pos : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      {x ∈ ΓD | 0 < partialBoundaryTraceL hd hΩ ΓD c₀ x}) :
    ∃! cHat : W1p volume Ω 2,
      IsSteadyMinimizer hd hΩ d₀ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΓD c₀ cHat ∧
      IsSteadyWeakSolution hd hΩ d₀ (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΓD c₀ cHat ∧
      ∃ gMinus gPlus : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ ∞ gMinus ΩMinus ∧ ContDiffOn ℝ ∞ gPlus ΩPlus ∧
        W1p.value cHat =ᵐ[volume.restrict (ΩMinus : Set (EuclideanSpace ℝ (Fin d)))] gMinus ∧
        W1p.value cHat =ᵐ[volume.restrict (ΩPlus : Set (EuclideanSpace ℝ (Fin d)))] gPlus ∧
        (∀ x ∈ ΩMinus, 0 < gMinus x) ∧ (∀ x ∈ ΩPlus, 0 < gPlus x) ∧
        (∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0) ∧
        (∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0) := by
  have hΓD : 0 < PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD :=
    hc₀_pos.trans_le (measure_mono fun _ hx ↦ hx.1)
  obtain ⟨cHat, hcHat_min, hcHat_uniq⟩ := existsUnique_steadyEnergy_minimizer hd hΩ hΩ_conn hd₀
    ΩPlus.isOpen.measurableSet hΓD hc₀
  have hcHat_weak := isSteadyWeakSolution_of_isSteadyMinimizer hd hΩ hd₀.le
    ΩPlus.isOpen.measurableSet hcHat_min
  obtain ⟨gM, hgM_cd, hugM, _, hnonnegM, hlapM, _⟩ :=
    exists_smooth_agar_rep hd hΩ hsubM hd₀ hdisj hcHat_weak
  obtain ⟨gP, hgP_cd, hugP, _, hnonnegP, hpdeP, _⟩ :=
    exists_smooth_colony_rep hd hd3 hΩ hsubP d₀ hcHat_weak
  obtain ⟨hposM, hposP⟩ := agar_and_colony_rep_pos hd hΩ hΩ_conn hP_conn hM_conn hsubP
    hcover hΓD_null hd₀ hc₀_pos hcHat_weak hgM_cd hugM hnonnegM hlapM hgP_cd hugP hnonnegP hpdeP
  refine ⟨cHat, ⟨hcHat_min, hcHat_weak, gM, gP, hgM_cd, hgP_cd, hugM, hugP, hposM, hposP, hlapM,
    hpdeP⟩, fun c' hc' ↦ hcHat_uniq c' hc'.1⟩

/-! ### Section 3: Split Unit Disk Witnesses and `H²(ΩMinus)` Boundary Counterexample -/

/-- Open unit disk `B(0, 1) ⊂ ℝ²` serving as the combined colony-agar domain. -/
def splitUnitDisk : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
/-- Upper open half-disk `{x ∈ B(0, 1) | 0 < x₁}` modeling the bacterial colony `ΩPlus`. -/
def splitColonyRegion : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1 ∩ {x | 0 < x.ofLp 1},
    isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))⟩
/-- Lower open half-disk `{x ∈ B(0, 1) | x₁ < 0}` modeling the agar substrate `ΩMinus`. -/
def splitAgarRegion : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1 ∩ {x | x.ofLp 1 < 0},
    isOpen_ball.inter (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)⟩
/-- Lower boundary arc `{x ∈ ∂B(0, 1) | x₁ ≤ -1 / 2}` carrying the Dirichlet nutrient supply. -/
def splitDirichletArc : Set (EuclideanSpace ℝ (Fin 2)) :=
  sphere 0 1 ∩ {x | x.ofLp 1 ≤ -1 / 2}
/-- The split unit disk `B(0, 1) ⊂ ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_splitUnitDisk :
    IsBoundedLipschitzDomain (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  (PDE.isBoundedCkHolderDomain_ball (by decide) le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain
private theorem lowerCap_surfaceMeasure_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    0 < PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
      {x ∈ sphere 0 1 | |x.ofLp 0| ≤ a ∧ x.ofLp 1 ≤ -Real.sqrt (1 - a ^ 2)} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ sphere 0 1 | |x.ofLp 0| ≤ a ∧ x.ofLp 1 ≤ -Real.sqrt (1 - a ^ 2)}
  have hSm : MeasurableSet S := (isClosed_sphere.inter
    ((isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs
      (continuous_const (y := a))).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
        (continuous_const (y := -Real.sqrt (1 - a ^ 2)))))).measurableSet
  rw [PDE.euclideanSurfaceMeasure_apply _ hSm, splitUnitDisk, Opens.coe_mk,
    frontier_ball 0 one_ne_zero, (inter_eq_left.mpr fun _ (hx : _ ∈ S) ↦ hx.1 : S ∩ sphere 0 1 = S),
    pos_iff_ne_zero, ne_eq, Measure.euclideanHausdorffMeasure_eq_zero_iff, ← ne_eq,
    ← pos_iff_ne_zero]
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0
  have hlip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - y) 0)
  have hsub : Icc (-a) a ⊆ proj '' S := fun t ht ↦ by
    have hta : |t| ≤ a := abs_le.mpr ht
    have ht1 : t ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha0])
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -Real.sqrt (1 - t ^ 2)]
    have hx_norm : ‖x‖ = 1 := (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [x, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq,
        Real.sq_sqrt h1t]; ring
    refine ⟨x, ⟨by simpa [mem_sphere_zero_iff_norm] using hx_norm, by simpa [x] using hta, ?_⟩, rfl⟩
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, neg_le_neg_iff]
    exact Real.sqrt_le_sqrt (by linarith)
  have hposI : 0 < (μH[(1 : ℝ)] : Measure ℝ) (Icc (-a) a) := by
    rw [hausdorffMeasure_real, Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have himg := hlip.hausdorffMeasure_image_le (d := (1 : ℝ)) zero_le_one S
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
  rw [show (((2 - 1 : ℕ) : ℝ)) = 1 by norm_num]
  exact hposI.trans_le ((measure_mono hsub).trans himg)
/-- `splitDirichletArc` has strictly positive surface measure on `∂B(0, 1)`. -/
theorem euclideanSurfaceMeasure_splitDirichletArc_pos :
    0 < PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
      splitDirichletArc := by
  refine (lowerCap_surfaceMeasure_pos (a := 1 / 2) (by norm_num) le_rfl).trans_le
    (measure_mono fun x hx ↦ ⟨hx.1, hx.2.2.trans ?_⟩)
  rw [show (-1 / 2 : ℝ) = -Real.sqrt ((1 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num,
    neg_le_neg_iff]
  exact Real.sqrt_le_sqrt (by norm_num)
private theorem splitUnitDisk_partition_props :
    IsPreconnected (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsPreconnected (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsPreconnected (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Disjoint (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) splitAgarRegion ∧
    volume ((splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) \
      (↑splitColonyRegion ∪ ↑splitAgarRegion)) = 0 ∧
    (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) ∪ splitAgarRegion ∪
        (closure (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) ∩
          closure (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    Disjoint (closure (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2)))) splitDirichletArc ∧
    perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↑splitColonyRegion < ⊤ ∧
    perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ↑splitAgarRegion < ⊤ := by
  let p1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  have hconvP : Convex ℝ (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball 0 1).inter (convex_halfSpace_gt p1.isLinear 0)
  have hconvM : Convex ℝ (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball 0 1).inter (convex_halfSpace_lt p1.isLinear 0)
  refine ⟨(convex_ball 0 1).isPreconnected, hconvP.isPreconnected, hconvM.isPreconnected,
    disjoint_left.mpr fun x hxP hxM ↦ lt_asymm (α := ℝ) hxP.2 hxM.2, ?_, ?_, ?_,
    hconvP.perimeter_lt_top (isBounded_ball.subset inter_subset_left),
    hconvM.perimeter_lt_top (isBounded_ball.subset inter_subset_left)⟩
  · refine measure_mono_null (fun x hx ↦ ?_)
      (Measure.addHaar_submodule volume (LinearMap.ker p1) fun htop ↦
        one_ne_zero (htop ▸ Submodule.mem_top :
          (WithLp.toLp 2 ![0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker p1))
    rcases lt_trichotomy (x.ofLp 1) 0 with hlt | heq | hgt
    · exact absurd (Or.inr ⟨hx.1, hlt⟩) hx.2
    · exact heq
    · exact absurd (Or.inl ⟨hx.1, hgt⟩) hx.2
  · intro x hx; rcases lt_trichotomy (x.ofLp 1) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hx, hlt⟩)
    · have hr : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
      have hpt : ∀ (ε : ℝ), 0 < ε → ∀ (sgn : ℝ), |sgn| = 1 →
          let δ := min (ε / 2) ((1 - ‖x‖) / 2)
          let y : EuclideanSpace ℝ (Fin 2) := x + (sgn * δ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ)
          y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ dist x y < ε ∧ y.ofLp 1 = sgn * δ := by
        intro ε hε sgn hsgn δ y
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hr)
        have hδ1 : δ ≤ (1 - ‖x‖) / 2 := min_le_right _ _; have hδ2 : δ ≤ ε / 2 := min_le_left _ _
        have hsnorm : ‖((sgn * δ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))‖ = δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hδ,
            PiLp.norm_single, norm_one, mul_one]
        refine ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt
          (by rw [hsnorm]; linarith)), ?_, by simp [y, PiLp.add_apply, PiLp.smul_apply, heq]⟩
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hsnorm]; linarith
      refine Or.inr ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
        Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
      · obtain ⟨hb, hd, hy1⟩ := hpt ε hε 1 (by norm_num); refine ⟨_, ⟨hb, ?_⟩, hd⟩
        change 0 < _; rw [hy1, one_mul]; exact lt_min (half_pos hε) (half_pos hr)
      · obtain ⟨hb, hd, hy1⟩ := hpt ε hε (-1) (by norm_num); refine ⟨_, ⟨hb, ?_⟩, hd⟩
        change _ < 0; rw [hy1, neg_one_mul, neg_lt_zero]; exact lt_min (half_pos hε) (half_pos hr)
    · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  · refine disjoint_left.mpr fun x hxP hxD ↦ ?_
    have hsub0 : (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {z | 0 ≤ z.ofLp 1} := fun z hz ↦ show 0 ≤ z.ofLp 1 from le_of_lt hz.2
    have hx0 : 0 ≤ x.ofLp 1 := closure_minimal hsub0 (isClosed_le (continuous_const (y := (0 : ℝ)))
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)) hxP
    have hxD1 : x.ofLp 1 ≤ -1 / 2 := hxD.2; linarith
/-- Zero-supply witness instantiating `IsClassicalInterfaceSolution` on `splitUnitDisk`. -/
theorem isClassicalInterfaceSolution_splitUnitDisk_zero (d₀ : ℝ) :
    IsClassicalInterfaceSolution (by decide : 0 < 2) splitColonyRegion splitAgarRegion
      isBoundedLipschitzDomain_splitUnitDisk d₀ splitDirichletArc 0 0 0 0 := by
  let E := EuclideanSpace ℝ (Fin 2); let μD := volume.restrict (splitUnitDisk : Set E)
  rw [isClassicalInterfaceSolution_iff]
  have hval0 : W1p.value (0 : W1p volume splitUnitDisk 2) = 0 := by simp [← W1p.valueL_apply]
  have hgrad0 : W1p.gradient (0 : W1p volume splitUnitDisk 2) = 0 := by simp [← W1p.gradientL_apply]
  have hg0 : ∇ (0 : E → ℝ) = 0 := funext fun x ↦ ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left]; change fderiv ℝ (fun _ : E ↦ (0 : ℝ)) x v = ⟪(0 : E), v⟫_ℝ; simp
  have hv0_ae : (W1p.value (0 : W1p volume splitUnitDisk 2) : E → ℝ) =ᵐ[μD] 0 :=
    hval0 ▸ Lp.coeFn_zero ℝ 2 μD
  have hgr0_ae : (W1p.gradient (0 : W1p volume splitUnitDisk 2) : E → E) =ᵐ[μD] ∇ (0 : E → ℝ) :=
    hg0.symm ▸ hgrad0 ▸ Lp.coeFn_zero E 2 μD
  refine ⟨(mem_admissibleConc_iff _ _ _ _ _).mpr ⟨hv0_ae.mono fun _ hx ↦ hx.symm.le, rfl⟩,
    contDiff_const, contDiff_const,
    hv0_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    hgr0_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    hv0_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    hgr0_ae.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    fun x _ ↦ by change Δ (fun _ : E ↦ (0 : ℝ)) x - monodRate 0 = 0; simp [monodRate_zero],
    fun x _ ↦ by change d₀ * Δ (fun _ : E ↦ (0 : ℝ)) x = 0; simp,
    fun _ _ ↦ by rw [interfaceFluxJump_def]; simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
private theorem pos_surfaceMeasure_of_ae_ge_one (c₀ : W1p volume splitUnitDisk 2)
    (htr : ∀ᵐ x ∂(PDE.euclideanSurfaceMeasure
        (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))).restrict splitDirichletArc,
      1 ≤ partialBoundaryTraceL (by decide) isBoundedLipschitzDomain_splitUnitDisk
        splitDirichletArc c₀ x) :
    0 < PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
      {x ∈ splitDirichletArc |
        0 < partialBoundaryTraceL (by decide) isBoundedLipschitzDomain_splitUnitDisk
          splitDirichletArc c₀ x} := by
  let σ := PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
  set tr := partialBoundaryTraceL (by decide) isBoundedLipschitzDomain_splitUnitDisk
    splitDirichletArc c₀
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < tr x}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable tr).measurable
  have hnull : (σ.restrict splitDirichletArc) Sᶜ = 0 :=
    measure_mono_null (fun x hx ↦ show ¬ 1 ≤ tr x from
      fun h1 ↦ (hx : ¬ 0 < tr x) (zero_lt_one.trans_le h1)) (ae_iff.mp htr)
  have hpos : 0 < (σ.restrict splitDirichletArc) S := by
    have hle : σ splitDirichletArc ≤ (σ.restrict splitDirichletArc) S +
        (σ.restrict splitDirichletArc) Sᶜ := by
      rw [← Measure.restrict_apply_univ splitDirichletArc, ← union_compl_self S]
      exact measure_union_le S Sᶜ
    rw [hnull, add_zero] at hle; exact euclideanSurfaceMeasure_splitDirichletArc_pos.trans_le hle
  rwa [Measure.restrict_apply hSm, inter_comm] at hpos
/-- Positive non-vacuity witness on the 2D split unit disk with constant supply `c₀ = 1` on
`splitDirichletArc` and diffusivity ratio `d₀ = 1 / 2`: there exists a unique steady energy
minimizer `cHat`, which is also the unique weak solution and has strictly positive `C^∞`
representatives on both `splitAgarRegion` and `splitColonyRegion`. -/
theorem existsUnique_steadyMinimizer_splitUnitDisk_const :
    let hΩ := isBoundedLipschitzDomain_splitUnitDisk
    let hfin : volume (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) < (⊤ : ℝ≥0∞) := by
      rw [splitUnitDisk, Opens.coe_mk]; exact measure_ball_lt_top
    let c₀ := PDE.constW1p hfin 1
    ∃! cHat : W1p volume splitUnitDisk 2,
      IsSteadyMinimizer (by decide) hΩ (1 / 2)
          (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) splitDirichletArc c₀ cHat ∧
        IsSteadyWeakSolution (by decide) hΩ (1 / 2)
          (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) splitDirichletArc c₀ cHat ∧
        ∃ gMinus gPlus : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffOn ℝ ∞ gMinus splitAgarRegion ∧ ContDiffOn ℝ ∞ gPlus splitColonyRegion ∧
          W1p.value cHat
            =ᵐ[volume.restrict (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2)))] gMinus ∧
          W1p.value cHat
            =ᵐ[volume.restrict (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2)))] gPlus ∧
          (∀ x ∈ splitAgarRegion, 0 < gMinus x) ∧ (∀ x ∈ splitColonyRegion, 0 < gPlus x) ∧
          (∀ x ∈ splitAgarRegion, (1 / 2 : ℝ) * Δ gMinus x = 0) ∧
          (∀ x ∈ splitColonyRegion, Δ gPlus x - monodRate (gPlus x) = 0) := by
  intro hΩ hfin c₀
  obtain ⟨hconn, hPconn, hMconn, hdisj, _, hcover, hdisjD, _, _⟩ := splitUnitDisk_partition_props
  have hc₀ : ∀ᵐ x ∂volume.restrict (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ W1p.value c₀ x := (PDE.value_constW1p_ae hfin 1).mono fun _ hx ↦ by linarith
  have hc₀_pos := pos_surfaceMeasure_of_ae_ge_one c₀ <| by
    filter_upwards [partialBoundaryTraceL_ae_eq (by decide) hΩ splitDirichletArc c₀,
      (frontierTraceEuclidL_constW1p_ae (by decide) hΩ hfin 1).filter_mono
        (ae_mono (Measure.restrict_le_self
          (μ := PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))))
          (s := splitDirichletArc)))] with x h1 h2; rw [h1, h2]
  exact steadyState3D_minimizer_and_positivity (by decide) (by decide) hΩ hconn hPconn hMconn
    inter_subset_left inter_subset_left hdisj hcover
    (by rw [hdisjD.inter_eq, measure_empty]) (by norm_num) hc₀ hc₀_pos
private theorem exists_wkp2_comp_lie {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F'] (e : F ≃ₗᵢ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = e ⁻¹' (V : Set F')) (u : Wkp volume V 2 2) :
    ∃ w : Wkp volume U 2 2,
      (Wkp.value 2 w : F → ℝ) =ᵐ[volume.restrict (U : Set F)] fun x ↦ Wkp.value 2 u (e x) := by
  let g := e.toAffineIsometryEquiv
  let v : Wkp volume U 2 1 := W1p.compAffineIsometryEquivL g hUV (Wkp.lowerOrder 1 u)
  have hv : (Wkp.value 1 v : F → ℝ) =ᵐ[volume.restrict (U : Set F)]
      fun x ↦ Wkp.value 1 (Wkp.lowerOrder 1 u) (e x) := by
    rw [Wkp.value_one, Wkp.value_one]
    exact W1p.value_compAffineIsometryEquivL_ae g hUV (Wkp.lowerOrder 1 u)
  have hDv : (Wkp.iteratedGradient 0 v : F → F) =ᵐ[volume.restrict (U : Set F)]
      fun x ↦ e.symm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x)) := by
    rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero]
    exact W1p.gradient_compAffineIsometryEquivL_ae g hUV (Wkp.lowerOrder 1 u)
  have hmp : MeasurePreserving e (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have h := e.measurePreserving.restrict_preimage V.isOpen.measurableSet; rwa [← hUV] at h
  let L : (F' →L[ℝ] F') →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ F F' F e.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ F F' F').flip e.toContinuousLinearMap)
  let D : Lp (IteratedGradient F 1) 2 (volume.restrict (U : Set F)) :=
    L.compLp (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient 1 u))
  have hD : (D : F → (F →L[ℝ] F)) =ᵐ[volume.restrict (U : Set F)]
       fun x ↦ e.symm.toContinuousLinearMap.comp
         ((Wkp.iteratedGradient 1 u (e x)).comp e.toContinuousLinearMap) := by
    filter_upwards [L.coeFn_compLp (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient 1 u)),
      Lp.coeFn_compMeasurePreserving (Wkp.iteratedGradient 1 u) hmp] with x hx1 hx2
    change (D : F → _) x = _ at hx1 ⊢; rw [hx1, hx2]; rfl
  have hweak0 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).comp_continuousLinearEquiv
    e.toContinuousLinearEquiv e.measurePreserving (hUV ▸ Set.mapsTo_preimage e (V : Set F'))
  have hweak : HasWeakFDerivOn volume U (Wkp.iteratedGradient 0 v) D :=
    ((hweak0.clm_comp e.symm.toContinuousLinearMap).congr_ae hDv.symm).congr_ae_deriv hD.symm
  refine ⟨Wkp.mk 0 v D hweak, ?_⟩
  rw [show Wkp.value 2 (Wkp.mk 0 v D hweak) = Wkp.value 1 v from Wkp.value_mk 0 v D hweak]
  exact hv.mono fun x hx ↦ hx.trans (by rw [← Wkp.value_succ])
private theorem frontierTraceEuclidL_le_of_value_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u v : W1p volume Ω 2}
    (huv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x ≤ W1p.value v x) :
    ∀ᵐ x ∂PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      frontierTraceEuclidL hd hΩ u x ≤ frontierTraceEuclidL hd hΩ v x := by
  have hsub_val : W1p.value (u - v) = W1p.value u - W1p.value v := by simp [← W1p.valueL_apply]
  have hpos0 : W1p.posPart (by norm_num) (u - v) = 0 := by
    refine w1p_eq_zero_of_value_ae_zero ?_; rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (u - v)),
      EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hsub_val),
      Lp.coeFn_sub (W1p.value u) (W1p.value v), huv] with x h1 h2 h3 hle
    rw [h1, h2, h3, Pi.sub_apply, Pi.zero_apply, max_eq_right (sub_nonpos.mpr hle)]
  have htr_sub : frontierTraceEuclidL hd hΩ (u - v) =
      frontierTraceEuclidL hd hΩ u - frontierTraceEuclidL hd hΩ v := map_sub _ u v
  have htr_pos := frontierTraceEuclidL_posPart hd hΩ (u - v); rw [hpos0, map_zero] at htr_pos
  filter_upwards [EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) htr_pos.symm),
    Lp.coeFn_zero ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    Lp.coeFn_posPart (frontierTraceEuclidL hd hΩ (u - v)),
    EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) htr_sub),
    Lp.coeFn_sub (frontierTraceEuclidL hd hΩ u) (frontierTraceEuclidL hd hΩ v)]
    with x h1 h2 h3 h4 h5
  have hle0 : (frontierTraceEuclidL hd hΩ (u - v) : _ → ℝ) x ≤ 0 :=
    max_eq_right_iff.mp (h3.symm.trans (h1.trans h2))
  rw [h4, h5, Pi.sub_apply, sub_nonpos] at hle0; exact hle0
private def diskRotC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨-x.ofLp 1, x.ofLp 0⟩
  invFun z := WithLp.toLp 2 ![z.im, -z.re]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := Complex.ext (by simp) (by simp)
  map_add' x y := Complex.ext (by simp [PiLp.add_apply]; ring) (by simp [PiLp.add_apply])
  map_smul' r x := Complex.ext (by simp [PiLp.smul_apply]) (by simp [PiLp.smul_apply])
  norm_map' x := by
    change ‖(⟨-x.ofLp 1, x.ofLp 0⟩ : ℂ)‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; ring
@[simp] private theorem diskRotC_apply (x : EuclideanSpace ℝ (Fin 2)) :
    diskRotC x = ⟨-x.ofLp 1, x.ofLp 0⟩ := rfl
private def halfDiscFlip : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2 ![y.snd, -y.fst]
  invFun x := WithLp.toLp 2 (-x.ofLp 1, x.ofLp 0)
  left_inv y := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' y₁ y₂ := by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
  map_smul' r y := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  norm_map' y := by
    change ‖(WithLp.toLp 2 ![y.snd, -y.fst] : EuclideanSpace ℝ (Fin 2))‖ = ‖y‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [Real.norm_eq_abs, sq_abs]; ring
private theorem exists_logLog_boundaryDatum :
    ∃ c₀ : W1p volume splitUnitDisk 2,
      (W1p.value c₀ =ᵐ[volume.restrict (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ max (logLogTraceExample (diskRotC x)) 0 + 1) ∧
      (∀ᵐ x ∂volume.restrict (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        1 ≤ W1p.value c₀ x) ∧
      0 < PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
        {x ∈ splitDirichletArc |
          0 < partialBoundaryTraceL (by decide) isBoundedLipschitzDomain_splitUnitDisk
            splitDirichletArc c₀ x} := by
  let E := EuclideanSpace ℝ (Fin 2); let hΩ := isBoundedLipschitzDomain_splitUnitDisk
  have hfin : volume (splitUnitDisk : Set E) < ⊤ := by
    rw [splitUnitDisk, Opens.coe_mk]; exact measure_ball_lt_top
  have hball_pre : (splitUnitDisk : Set E) =
      diskRotC.toAffineIsometryEquiv ⁻¹' (⟨ball (0 : ℂ) 1, isOpen_ball⟩ : Opens ℂ) := by
    ext x; simp [splitUnitDisk]
  obtain ⟨Ulog, hUlog_val, _, _⟩ := W1p.exists_logLogTraceExample
  let uLog := W1p.compAffineIsometryEquivL diskRotC.toAffineIsometryEquiv hball_pre Ulog
  let oneW : W1p volume splitUnitDisk 2 := PDE.constW1p hfin 1
  let c₀ : W1p volume splitUnitDisk 2 := W1p.posPart (by norm_num) uLog + oneW
  have huLog_ae : W1p.value uLog =ᵐ[volume.restrict (splitUnitDisk : Set E)]
      fun x ↦ logLogTraceExample (diskRotC x) := by
    have hmp : MeasurePreserving diskRotC (volume.restrict (splitUnitDisk : Set E))
        (volume.restrict (ball (0 : ℂ) 1)) := by
      rw [show (splitUnitDisk : Set E) = diskRotC ⁻¹' ball (0 : ℂ) 1 by ext; simp [splitUnitDisk]]
      exact diskRotC.measurePreserving.restrict_preimage isOpen_ball.measurableSet
    exact (W1p.value_compAffineIsometryEquivL_ae diskRotC.toAffineIsometryEquiv hball_pre
      Ulog).trans (hmp.quasiMeasurePreserving.ae hUlog_val)
  have hc₀_val : W1p.value c₀ =ᵐ[volume.restrict (splitUnitDisk : Set E)]
      fun x ↦ max (logLogTraceExample (diskRotC x)) 0 + 1 := by
    have hadd : W1p.value c₀ = W1p.value (W1p.posPart (by norm_num) uLog) + W1p.value oneW := by
      simp [c₀, ← W1p.valueL_apply]
    have hpos_v : W1p.value (W1p.posPart (by norm_num) uLog) = Lp.posPart (W1p.value uLog) :=
      W1p.value_posPart _ _
    filter_upwards [EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : E → ℝ)) hadd),
      Lp.coeFn_add (W1p.value (W1p.posPart (by norm_num) uLog)) (W1p.value oneW),
      EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : E → ℝ)) hpos_v),
      Lp.coeFn_posPart (W1p.value uLog), huLog_ae, PDE.value_constW1p_ae hfin 1]
      with x h1 h2 h3 h4 h5 h6
    dsimp only [oneW] at h1 h2 ⊢; rw [h1, h2, Pi.add_apply, h3, h4, h5, h6]
  have hc₀_ge1 : ∀ᵐ x ∂volume.restrict (splitUnitDisk : Set E), 1 ≤ W1p.value c₀ x :=
    hc₀_val.mono fun x hx ↦ by
      dsimp only at hx; rw [hx]; linarith [le_max_right (logLogTraceExample (diskRotC x)) 0]
  let σ := PDE.euclideanSurfaceMeasure (splitUnitDisk : Set E)
  refine ⟨c₀, hc₀_val, hc₀_ge1, pos_surfaceMeasure_of_ae_ge_one c₀ ?_⟩
  have h1 : frontierTraceEuclidL (by decide) hΩ c₀ =
      Lp.posPart (frontierTraceEuclidL (by decide) hΩ uLog) +
        frontierTraceEuclidL (by decide) hΩ oneW := by
    rw [map_add, frontierTraceEuclidL_posPart]
  have h2 : ∀ᵐ x ∂σ, 1 ≤ frontierTraceEuclidL (by decide) hΩ c₀ x := by
    filter_upwards [EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 σ ↦ (f : E → ℝ)) h1),
      Lp.coeFn_add (Lp.posPart (frontierTraceEuclidL (by decide) hΩ uLog))
        (frontierTraceEuclidL (by decide) hΩ oneW),
      Lp.coeFn_posPart (frontierTraceEuclidL (by decide) hΩ uLog),
      frontierTraceEuclidL_constW1p_ae (by decide) hΩ hfin 1] with x ha hb hc hd
    dsimp only [oneW] at ha hb; rw [ha, hb, Pi.add_apply, hc, hd]
    linarith [le_max_right ((frontierTraceEuclidL (by decide) hΩ uLog : E → ℝ) x) 0]
  filter_upwards [partialBoundaryTraceL_ae_eq (by decide) hΩ splitDirichletArc c₀,
    h2.filter_mono (ae_mono (Measure.restrict_le_self (μ := σ) (s := splitDirichletArc)))]
    with x hx1 hx2
  rwa [hx1]
private theorem exists_ae_bound_of_wkp2_splitAgarRegion {cHat : W1p volume splitUnitDisk 2}
    {w : Wkp volume splitAgarRegion 2 2}
    (hw : (Wkp.value 2 w : _ → ℝ)
      =ᵐ[volume.restrict (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value cHat) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume.restrict (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2))),
      W1p.value cHat x ≤ B := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hhd_pre : (halfDisc 1 : Set (WithLp 2 (ℝ × ℝ))) =
      halfDiscFlip ⁻¹' (splitAgarRegion : Set E) := by
    ext y; rw [Set.mem_preimage, coe_halfDisc, splitAgarRegion, Opens.coe_mk, mem_inter_iff,
      mem_inter_iff, mem_ball_zero_iff, mem_ball_zero_iff, halfDiscFlip.norm_map]
    exact and_congr_right fun _ ↦ neg_lt_zero.symm
  obtain ⟨w', hw'⟩ := exists_wkp2_comp_lie halfDiscFlip hhd_pre w
  obtain ⟨Llip, hLD⟩ := exists_isLipschitzDomainWith_halfDisc 1
  have hfr_hd : (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) < 2 * (2 : ℝ≥0) := by
    rw [halfDiscFlip.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]; norm_num
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨Tembed, hTembed⟩ := Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith
    (p := 2) (k := 2) hfr_hd hLD (isBounded_halfDisc 1)
  let B : ℝ := ‖(Tembed w').toBoundedContinuousFunction‖
  refine ⟨B, norm_nonneg _, ?_⟩
  have hmp_symm : MeasurePreserving halfDiscFlip.symm (volume.restrict (splitAgarRegion : Set E))
      (volume.restrict (halfDisc 1 : Set (WithLp 2 (ℝ × ℝ)))) := by
    rw [show (splitAgarRegion : Set E) =
        halfDiscFlip.symm ⁻¹' (halfDisc 1 : Set (WithLp 2 (ℝ × ℝ))) by rw [hhd_pre]; ext x; simp]
    exact halfDiscFlip.symm.measurePreserving.restrict_preimage (halfDisc 1).isOpen.measurableSet
  have hw'_le : ∀ᵐ y ∂volume.restrict (halfDisc 1 : Set (WithLp 2 (ℝ × ℝ))),
      Wkp.value 2 w' y ≤ B := by
    filter_upwards [ae_restrict_mem (halfDisc 1).isOpen.measurableSet,
      ae_restrict_of_ae (hTembed w')] with y hy hTy
    have hTy' : (Tembed w') ⟨y, subset_closure hy⟩ = Wkp.value 2 w' y := hTy hy
    rw [← hTy', ← HolderSpace.toBoundedContinuousFunction_apply]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((Tembed w').toBoundedContinuousFunction.norm_coe_le_norm ⟨y, subset_closure hy⟩))
  have hw_le : ∀ᵐ y ∂volume.restrict (halfDisc 1 : Set (WithLp 2 (ℝ × ℝ))),
      Wkp.value 2 w (halfDiscFlip y) ≤ B :=
    (hw'.and hw'_le).mono fun y ⟨h1, h2⟩ ↦ by dsimp only at h1; rwa [← h1]
  filter_upwards [hw.symm, hmp_symm.quasiMeasurePreserving.ae hw_le] with x hx1 hx2
  have hx2' : Wkp.value 2 w (halfDiscFlip (halfDiscFlip.symm x)) ≤ B := hx2
  rw [halfDiscFlip.apply_symm_apply] at hx2'; rwa [hx1]
/-- Boundary-regularity counterexample on the 2D split unit disk: there exists an admissible
boundary datum `c₀ ∈ W^{1,2}(B(0, 1))` with `c₀ ≥ 1` a.e. (so every hypothesis of the steady-state
minimizer theorem holds for `d₀ = 1 / 2` and `splitDirichletArc`), yet the unique minimizer `cHat`
does not admit a global `W^{2,2}(splitAgarRegion)` representative because `W^{2,2} ↪ C⁰(closure)`
in dimension 2 while `c₀` has a `log log` singularity at `(0, -1) ∈ splitDirichletArc`. -/
theorem exists_steadyMinimizer_not_h2_agar :
    let hΩ := isBoundedLipschitzDomain_splitUnitDisk
    ∃ c₀ cHat : W1p volume splitUnitDisk 2,
      (∀ᵐ x ∂volume.restrict (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
        1 ≤ W1p.value c₀ x) ∧
      0 < PDE.euclideanSurfaceMeasure (splitUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))
        {x ∈ splitDirichletArc |
          0 < partialBoundaryTraceL (by decide) hΩ splitDirichletArc c₀ x} ∧
      IsSteadyMinimizer (by decide) hΩ (1 / 2)
        (splitColonyRegion : Set (EuclideanSpace ℝ (Fin 2))) splitDirichletArc c₀ cHat ∧
      ¬ ∃ w : Wkp volume splitAgarRegion 2 2,
          (Wkp.value 2 w : _ → ℝ)
            =ᵐ[volume.restrict (splitAgarRegion : Set (EuclideanSpace ℝ (Fin 2)))]
            W1p.value cHat := by
  let E := EuclideanSpace ℝ (Fin 2); intro hΩ
  have hfin : volume (splitUnitDisk : Set E) < ⊤ := by
    rw [splitUnitDisk, Opens.coe_mk]; exact measure_ball_lt_top
  obtain ⟨c₀, hc₀_val, hc₀_ge1, hc₀_pos⟩ := exists_logLog_boundaryDatum
  obtain ⟨hconn, _, _, _, _, _, _, _, _⟩ := splitUnitDisk_partition_props
  obtain ⟨cHat, hcHat_min, _⟩ := existsUnique_steadyEnergy_minimizer (by decide) hΩ hconn
    (by norm_num : (0 : ℝ) < 1 / 2) splitColonyRegion.isOpen.measurableSet
    euclideanSurfaceMeasure_splitDirichletArc_pos (hc₀_ge1.mono fun _ hx ↦ zero_le_one.trans hx)
  refine ⟨c₀, cHat, hc₀_ge1, hc₀_pos, hcHat_min, ?_⟩; rintro ⟨w, hw⟩
  obtain ⟨B, hB0, hcHat_le_B⟩ := exists_ae_bound_of_wkp2_splitAgarRegion hw
  let σ := PDE.euclideanSurfaceMeasure (splitUnitDisk : Set E)
  let p₀ : E := WithLp.toLp 2 ![0, -1]
  have hp₀_rot : diskRotC p₀ = 1 := Complex.ext (by simp [p₀]) (by simp [p₀])
  have htend : Tendsto (fun x ↦ logLogTraceExample (diskRotC x))
      (𝓝[(splitUnitDisk : Set E)] p₀) atTop := by
    refine tendsto_logLogTraceExample.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact (diskRotC.continuous.tendsto p₀ |>.mono_left nhdsWithin_le_nhds).trans_eq
        (by rw [hp₀_rot])
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ by
        rw [mem_ball_zero_iff, diskRotC.norm_map]; exact mem_ball_zero_iff.mp hx
  obtain ⟨V, hVo, hp₀V, hVB⟩ := mem_nhdsWithin.mp (htend.eventually_gt_atTop (B + 1))
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.isOpen_iff.mp hVo p₀ hp₀V
  let r : ℝ := min r₀ (1 / 4); have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hball_agar : ball p₀ r ∩ (splitUnitDisk : Set E) ⊆ (splitAgarRegion : Set E) := by
    rintro x ⟨hxb, hxd⟩; refine ⟨hxd, ?_⟩; change x.ofLp 1 < 0
    have h1 : |x.ofLp 1 - (-1)| < 1 / 4 :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - p₀) 1)).trans_lt
        ((mem_ball.mp hxb).trans_le hr4)
    rw [abs_lt] at h1; linarith
  let Klip : ℝ≥0 := ⟨2 / r + 1, by positivity⟩
  have hKlip : (r - r / 2)⁻¹ < (Klip : ℝ) := by
    rw [show r - r / 2 = r / 2 by ring, inv_div]; change 2 / r < 2 / r + 1; linarith
  obtain ⟨ψ, hψ, hψ01, hψ1, hψsupp, hψL⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith p₀ (half_lt_self hr) hKlip
  let M : ℝ := max 1 (Klip : ℝ); have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hψM : ∀ x ∈ (splitUnitDisk : Set E), |ψ x| ≤ M := fun x _ ↦
    (abs_of_nonneg (hψ01 (mem_range_self x)).1).trans_le
      ((hψ01 (mem_range_self x)).2.trans (le_max_left _ _))
  have hgM : ∀ x ∈ (splitUnitDisk : Set E), ‖∇ ψ x‖ ≤ M := fun x _ ↦ by
    rw [norm_gradient_eq_norm_fderiv]
    exact (norm_fderiv_le_of_lipschitz ℝ hψL).trans (le_max_right _ _)
  obtain ⟨hcHat_nonneg, hcHat_tr⟩ := (mem_admissibleConc_iff (by decide) hΩ splitDirichletArc c₀
    cHat).mp ((isSteadyMinimizer_iff (by decide) hΩ (1 / 2) (splitColonyRegion : Set E)
      splitDirichletArc c₀ cHat).mp hcHat_min).1
  have hcHat_agar_Ω : ∀ᵐ x ∂volume.restrict (splitUnitDisk : Set E),
      x ∈ (splitAgarRegion : Set E) → W1p.value cHat x ≤ B := by
    have hres : volume.restrict (splitAgarRegion : Set E) =
        (volume.restrict (splitUnitDisk : Set E)).restrict (splitAgarRegion : Set E) := by
      rw [Measure.restrict_restrict splitAgarRegion.isOpen.measurableSet,
        (inter_eq_left.mpr inter_subset_left :
          (splitAgarRegion : Set E) ∩ splitUnitDisk = splitAgarRegion)]
    exact (ae_restrict_iff' splitAgarRegion.isOpen.measurableSet).mp (hres ▸ hcHat_le_B)
  have htr_le_B : ∀ᵐ x ∂σ, ψ x * frontierTraceEuclidL (by decide) hΩ cHat x ≤ B := by
    have hv_le : ∀ᵐ x ∂volume.restrict (splitUnitDisk : Set E),
        W1p.value (W1p.contDiffSMul ψ hψ hM hψM hgM cHat) x ≤
          W1p.value (PDE.constW1p hfin B) x := by
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM cHat, PDE.value_constW1p_ae hfin B,
        ae_restrict_mem splitUnitDisk.isOpen.measurableSet, hcHat_nonneg, hcHat_agar_Ω]
        with x h1 h2 hxΩ hnn hleB
      rw [h1, smul_eq_mul, h2]
      by_cases hxb : x ∈ ball p₀ r
      · exact (mul_le_of_le_one_left hnn (hψ01 (mem_range_self x)).2).trans
          (hleB (hball_agar ⟨hxb, hxΩ⟩))
      · rw [notMem_support.mp fun hs ↦ hxb (hψsupp hs), zero_mul]; exact hB0
    filter_upwards [frontierTraceEuclidL_le_of_value_le (by decide) hΩ hv_le,
      frontierTraceEuclidL_contDiffSMul_ae (by decide) hΩ hψ hM hψM hgM cHat,
      frontierTraceEuclidL_constW1p_ae (by decide) hΩ hfin B] with x h1 h2 h3
    exact (h2.symm.trans_le h1).trans_eq h3
  have htr_ge_B1 : ∀ᵐ x ∂σ, (B + 1) * ψ x ≤ ψ x * frontierTraceEuclidL (by decide) hΩ c₀ x := by
    have hv_le : ∀ᵐ x ∂volume.restrict (splitUnitDisk : Set E),
        W1p.value (W1p.contDiffSMul ψ hψ hM hψM hgM (PDE.constW1p hfin (B + 1))) x ≤
          W1p.value (W1p.contDiffSMul ψ hψ hM hψM hgM c₀) x := by
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM (PDE.constW1p hfin (B + 1)),
        PDE.value_constW1p_ae hfin (B + 1), W1p.value_contDiffSMul_ae hψ hM hψM hgM c₀, hc₀_val,
        ae_restrict_mem splitUnitDisk.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
      rw [h1, smul_eq_mul, h2, h3, smul_eq_mul, h4, mul_comm (ψ x) (B + 1)]
      by_cases hxb : x ∈ ball p₀ r
      · have hgt : B + 1 < logLogTraceExample (diskRotC x) :=
          hVB ⟨hr₀V (ball_subset_ball (min_le_left _ _) hxb), hxΩ⟩
        have hle : B + 1 ≤ max (logLogTraceExample (diskRotC x)) 0 + 1 := by
          linarith [le_max_left (logLogTraceExample (diskRotC x)) 0]
        exact mul_comm (B + 1) (ψ x) ▸ mul_le_mul_of_nonneg_left hle (hψ01 (mem_range_self x)).1
      · rw [notMem_support.mp fun hs ↦ hxb (hψsupp hs)]; simp
    filter_upwards [frontierTraceEuclidL_le_of_value_le (by decide) hΩ hv_le,
      frontierTraceEuclidL_contDiffSMul_ae (by decide) hΩ hψ hM hψM hgM
        (PDE.constW1p hfin (B + 1)),
      frontierTraceEuclidL_constW1p_ae (by decide) hΩ hfin (B + 1),
      frontierTraceEuclidL_contDiffSMul_ae (by decide) hΩ hψ hM hψM hgM c₀] with x h1 h2 h3 h4
    have h1' : frontierTraceEuclidL (by decide) hΩ
          (W1p.contDiffSMul ψ hψ hM hψM hgM (PDE.constW1p hfin (B + 1))) x ≤
        frontierTraceEuclidL (by decide) hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM c₀) x := h1
    rw [h2, h3, h4, mul_comm (ψ x) (B + 1)] at h1'; exact h1'
  let Cap : Set E :=
    {x ∈ sphere 0 1 | |x.ofLp 0| ≤ r / 4 ∧ x.ofLp 1 ≤ -Real.sqrt (1 - (r / 4) ^ 2)}
  have hCap_pos : 0 < σ Cap := lowerCap_surfaceMeasure_pos (by positivity) (by linarith)
  have hCap_arc : Cap ⊆ splitDirichletArc := fun x hx ↦ ⟨hx.1, hx.2.2.trans <| by
    rw [show (-1 / 2 : ℝ) = -Real.sqrt ((1 / 2 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]; norm_num, neg_le_neg_iff]
    exact Real.sqrt_le_sqrt (by nlinarith)⟩
  have hCap_ball : Cap ⊆ closedBall p₀ (r / 2) := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have hsq1 : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := by
      have hn : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hx.1, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa only [Real.norm_eq_abs, sq_abs] using hn
    have hx1_neg : x.ofLp 1 ≤ 0 := hx.2.2.trans (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hx1_ge : -1 ≤ x.ofLp 1 := by nlinarith
    have hx0_sq : (x.ofLp 0) ^ 2 ≤ (r / 4) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < r / 4)]; exact hx.2.1)
    have hdiff_sq : ‖x - p₀‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1 + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      change (x.ofLp 0 - 0) ^ 2 + (x.ofLp 1 - (-1)) ^ 2 = _; ring
    rw [hdiff_sq]; nlinarith
  have hCap_m : MeasurableSet Cap := (isClosed_sphere.inter
    ((isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs
      (continuous_const (y := r / 4))).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
        (continuous_const (y := -Real.sqrt (1 - (r / 4) ^ 2)))))).measurableSet
  have hneBot : (ae ((σ.restrict splitDirichletArc).restrict Cap)).NeBot := by
    rw [ae_restrict_neBot, Measure.restrict_apply hCap_m, inter_eq_left.mpr hCap_arc]
    exact hCap_pos.ne'
  have hfalse : ∀ᵐ x ∂(σ.restrict splitDirichletArc).restrict Cap, False := by
    have hmono : ae ((σ.restrict splitDirichletArc).restrict Cap) ≤ ae σ :=
      ae_mono ((Measure.restrict_le_self (μ := σ.restrict splitDirichletArc) (s := Cap)).trans
        (Measure.restrict_le_self (μ := σ) (s := splitDirichletArc)))
    have hmonoD : ae ((σ.restrict splitDirichletArc).restrict Cap) ≤
        ae (σ.restrict splitDirichletArc) :=
      ae_mono (Measure.restrict_le_self (μ := σ.restrict splitDirichletArc) (s := Cap))
    have key : ∀ a b c : ℝ, a = 1 → a * b ≤ B → (B + 1) * a ≤ a * c → b = c → False :=
      fun a b c ha hb hc hd ↦ by subst ha hd; linarith
    filter_upwards [ae_restrict_mem hCap_m, htr_le_B.filter_mono hmono,
      htr_ge_B1.filter_mono hmono,
      (partialBoundaryTraceL_ae_eq (by decide) hΩ splitDirichletArc cHat).filter_mono hmonoD,
      (partialBoundaryTraceL_ae_eq (by decide) hΩ splitDirichletArc c₀).filter_mono hmonoD,
      (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : E → ℝ)) hcHat_tr)).filter_mono hmonoD]
      with x hxCap hleB hgeB1 htrH htr0 htr_eq
    let trH : ℝ := frontierTraceEuclidL (by decide) hΩ cHat x
    let tr0 : ℝ := frontierTraceEuclidL (by decide) hΩ c₀ x
    have hab : trH = tr0 :=
      (htrH : partialBoundaryTraceL (by decide) hΩ splitDirichletArc cHat x = trH).symm.trans
        ((htr_eq : _ = partialBoundaryTraceL (by decide) hΩ splitDirichletArc c₀ x).trans htr0)
    exact key (ψ x) trH tr0 (hψ1 (hCap_ball hxCap)) (hleB : ψ x * trH ≤ B)
      (hgeB1 : (B + 1) * ψ x ≤ ψ x * tr0) hab
  exact hneBot.ne (eventually_false_iff_eq_bot.mp hfalse)
end Papers.arxiv_2608_22640

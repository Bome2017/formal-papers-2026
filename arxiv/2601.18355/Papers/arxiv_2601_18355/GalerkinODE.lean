/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.DirichletEigenbasis
public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2601_18355.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Finite-Dimensional Galerkin--Carathéodory Wave ODEs and Exact Energy Balance

Spectral Galerkin approximations, Carathéodory ODE well-posedness, time-integrated variational
identities, exact damped energy balance, and initial energy convergence for
$\ddot{u} + (-\Delta)^s u + \nabla W(u) + \gamma \mathscr{P}(t) \dot{u} = f$ on
$[a, b] \times \Omega$ (Section 5, Steps 2--4 and Appendix A of `arXiv:2601.18355v3`), under
standard Lean axioms.

## Main declarations

* `penaltySlice`, `measurableSet_penaltySlice`, `slicePenaltyCLM`, `slicePenaltyCLM_ae`,
  `norm_slicePenaltyCLM_apply_le`, `inner_slicePenaltyCLM_symm`, `inner_slicePenaltyCLM_self`,
  `slicePenaltyCLM_empty`, `slicePenaltyCLM_eq_zero_of_ae_zero`,
  `slicePenaltyCLM_eq_zero_of_disjoint`, `aestronglyMeasurable_inner_slicePenaltyCLM_const`,
  `aestronglyMeasurable_slicePenaltyCLM_const`, `integrable_slicePenaltyCLM_comp`.
* `galerkinReconstruct`, `galerkinReconstruct_mem`, `toL2DomainCLM_galerkinReconstruct`,
  `norm_toL2DomainCLM_galerkinReconstruct`, `fracSeminormSq_galerkinReconstruct`,
  `galerkinLipschitzConst`, `galerkinInitialPair`, `galerkinVectorField`,
  `isCaratheodoryLipschitzOn_galerkinVectorField`, `galerkinCoeffSol`, `galerkinApprox`,
  `galerkinApproxDeriv`, `galerkinApproxSecondDeriv`.
* `galerkinApprox_initial`, `toL2DomainCLM_galerkinApproxDeriv_initial`,
  `continuousOn_galerkinApprox`, `continuousOn_galerkinApproxDeriv`,
  `memLp_galerkinApproxSecondDeriv_top`, `hasWeakLineDerivOn_galerkinApprox`,
  `hasWeakLineDerivOn_galerkinApproxDeriv`, `galerkinApprox_variational_eq`,
  `ae_galerkinApprox_variational_eq`, `galerkinApprox_weakIdentity`,
  `cylEnergy_galerkinApprox_eq`, `cylEnergy_galerkinApprox_le`, `tendsto_cylEnergy_galerkinProj`,
  `exists_cylEnergy_galerkinProj_le_two_mul`.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):
* `\label{eq:peneq}`, `\label{eq: weak u eps penalized}`: `penaltySlice`, `slicePenaltyCLM`,
  `integrable_slicePenaltyCLM_comp`.
* `\label{eq: def u M eps}`, `\label{eq:u0M}`, `\label{eq:v0M}`, `\label{ODEs}`:
  `galerkinReconstruct`, `galerkinVectorField`, `isCaratheodoryLipschitzOn_galerkinVectorField`,
  `galerkinCoeffSol`, `galerkinApprox`, `galerkinApproxDeriv`, `galerkinApproxSecondDeriv`.
* `\label{eq:weakeq}`, `\label{approidentity}`, `\label{energyestimates1}`,
  `\label{energyestimates2}`: `galerkinApprox_variational_eq`, `galerkinApprox_weakIdentity`,
  `cylEnergy_galerkinApprox_eq`, `cylEnergy_galerkinApprox_le`, `tendsto_cylEnergy_galerkinProj`,
  `exists_cylEnergy_galerkinProj_le_two_mul`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Spatial Slice Penalty Multiplication Operator -/

/-- Spatial time-slice `{ x | (t, x) ∈ S_pen }` of a space-time penalty set `S_pen`. -/
def penaltySlice {d : ℕ} (S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := { x | WithLp.toLp 2 (t, x) ∈ S_pen }
theorem penaltySlice_def {d : ℕ} (S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (t : ℝ) :
    penaltySlice S_pen t = { x | WithLp.toLp 2 (t, x) ∈ S_pen } := by rfl

section PenaltyOperator
variable {d m : ℕ}

@[simp, grind =] theorem mem_penaltySlice_iff
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ penaltySlice S_pen t ↔ WithLp.toLp 2 (t, x) ∈ S_pen := by rfl
@[simp, grind =] theorem penaltySlice_empty (t : ℝ) :
    penaltySlice (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) t = ∅ := by rfl
/-- Every spatial slice `penaltySlice S_pen t` of a measurable space-time set is measurable. -/
theorem measurableSet_penaltySlice {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hS_pen : MeasurableSet S_pen) (t : ℝ) : MeasurableSet (penaltySlice S_pen t) :=
  ((WithLp.prod_continuous_toLp 2 ℝ _).comp (continuous_const.prodMk continuous_id)).measurable
    hS_pen

section SliceAux
variable {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
private def slicePenaltyFun (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
  ((Lp.memLp g).indicator (measurableSet_penaltySlice hS_pen t).nullMeasurableSet).toLp
    ((penaltySlice S_pen t).indicator g)
private theorem slicePenaltyFun_ae (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    (slicePenaltyFun hS_pen Ω t g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
      =ᵐ[volume.restrict Ω] (penaltySlice S_pen t).indicator g :=
  ((Lp.memLp g).indicator (measurableSet_penaltySlice hS_pen t).nullMeasurableSet).coeFn_toLp
private theorem slicePenaltyFun_add (g₁ g₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    slicePenaltyFun hS_pen Ω t (g₁ + g₂) =
      slicePenaltyFun hS_pen Ω t g₁ + slicePenaltyFun hS_pen Ω t g₂ := Lp.ext <| by
  filter_upwards [slicePenaltyFun_ae hS_pen Ω t (g₁ + g₂),
    Lp.coeFn_add (slicePenaltyFun hS_pen Ω t g₁) (slicePenaltyFun hS_pen Ω t g₂),
    slicePenaltyFun_ae hS_pen Ω t g₁, slicePenaltyFun_ae hS_pen Ω t g₂,
    Lp.coeFn_add g₁ g₂] with x h12 hadd h1 h2 hg
  rw [h12, hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ penaltySlice S_pen t
  · simp only [indicator_of_mem hx, hg, Pi.add_apply]
  · simp only [indicator_of_notMem hx, add_zero]
private theorem slicePenaltyFun_smul (c : ℝ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    slicePenaltyFun hS_pen Ω t (c • g) = c • slicePenaltyFun hS_pen Ω t g := Lp.ext <| by
  filter_upwards [slicePenaltyFun_ae hS_pen Ω t (c • g),
    Lp.coeFn_smul c (slicePenaltyFun hS_pen Ω t g),
    slicePenaltyFun_ae hS_pen Ω t g, Lp.coeFn_smul c g] with x hcg hsm hg hcs
  rw [hcg, hsm, Pi.smul_apply, hg]
  by_cases hx : x ∈ penaltySlice S_pen t
  · simp only [indicator_of_mem hx, hcs, Pi.smul_apply]
  · simp only [indicator_of_notMem hx, smul_zero]
private theorem norm_slicePenaltyFun_le (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖slicePenaltyFun hS_pen Ω t g‖ ≤ 1 * ‖g‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (slicePenaltyFun_ae hS_pen Ω t g)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top g).ne
    (eLpNorm_indicator_le g (measurableSet_penaltySlice hS_pen t).nullMeasurableSet)
end SliceAux

/-- Spatial `L²(Ω; ℝ^m)` indicator multiplication operator `g ↦ 1_{penaltySlice S_pen t} · g`. -/
def slicePenaltyCLM (m : ℕ) (S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
    (hS_pen : MeasurableSet S_pen) (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := slicePenaltyFun hS_pen Ω t, map_add' := slicePenaltyFun_add hS_pen Ω t
      map_smul' c g := by simp only [RingHom.id_apply, slicePenaltyFun_smul] }
    1 (norm_slicePenaltyFun_le hS_pen Ω t)
theorem slicePenaltyCLM_def (m : ℕ) (S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
    (hS_pen : MeasurableSet S_pen) (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    slicePenaltyCLM m S_pen hS_pen Ω t g =
      ((Lp.memLp g).indicator (measurableSet_penaltySlice hS_pen t).nullMeasurableSet).toLp
        ((penaltySlice S_pen t).indicator g) := by rfl

section SliceProps
variable {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
  (Ω : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
/-- Almost-everywhere indicator evaluation of `slicePenaltyCLM`. -/
theorem slicePenaltyCLM_ae (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    (slicePenaltyCLM m S_pen hS_pen Ω t g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
      =ᵐ[volume.restrict Ω] (penaltySlice S_pen t).indicator g := slicePenaltyFun_ae hS_pen Ω t g
@[simp, grind =] theorem slicePenaltyCLM_idem
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    slicePenaltyCLM m S_pen hS_pen Ω t (slicePenaltyCLM m S_pen hS_pen Ω t g) =
      slicePenaltyCLM m S_pen hS_pen Ω t g := Lp.ext <| by
  filter_upwards [slicePenaltyCLM_ae hS_pen Ω t (slicePenaltyCLM m S_pen hS_pen Ω t g),
    slicePenaltyCLM_ae hS_pen Ω t g] with x h2 h1
  rw [h2]; by_cases hx : x ∈ penaltySlice S_pen t <;> simp [hx, h1]
/-- Contraction bound `‖slicePenaltyCLM m S_pen hS_pen Ω t g‖ ≤ ‖g‖` on `L²(Ω; ℝ^m)`. -/
theorem norm_slicePenaltyCLM_apply_le (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖slicePenaltyCLM m S_pen hS_pen Ω t g‖ ≤ ‖g‖ := by
  change ‖slicePenaltyFun hS_pen Ω t g‖ ≤ ‖g‖
  simpa only [one_mul] using norm_slicePenaltyFun_le hS_pen Ω t g
/-- Symmetry of `slicePenaltyCLM` with respect to the `L²(Ω; ℝ^m)` inner product. -/
theorem inner_slicePenaltyCLM_symm
    (g₁ g₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ⟪slicePenaltyCLM m S_pen hS_pen Ω t g₁, g₂⟫_ℝ =
      ⟪g₁, slicePenaltyCLM m S_pen hS_pen Ω t g₂⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [slicePenaltyCLM_ae hS_pen Ω t g₁, slicePenaltyCLM_ae hS_pen Ω t g₂] with x h1 h2
  rw [h1, h2]; by_cases hx : x ∈ penaltySlice S_pen t <;> simp [hx]
/-- Orthogonal-projection coercivity identity `⟪P(t) g, g⟫ = ‖P(t) g‖²`. -/
theorem inner_slicePenaltyCLM_self (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ⟪slicePenaltyCLM m S_pen hS_pen Ω t g, g⟫_ℝ = ‖slicePenaltyCLM m S_pen hS_pen Ω t g‖ ^ 2 := by
  conv_lhs => rw [← slicePenaltyCLM_idem hS_pen Ω t g, inner_slicePenaltyCLM_symm]
  exact real_inner_self_eq_norm_sq _
end SliceProps

@[simp, grind =] theorem slicePenaltyCLM_empty (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : slicePenaltyCLM m (∅ : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
      MeasurableSet.empty Ω t = 0 :=
  ContinuousLinearMap.ext fun g ↦ Lp.ext <| by
    filter_upwards [slicePenaltyCLM_ae MeasurableSet.empty Ω t g,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)] with x hx h0
    change (slicePenaltyCLM m ∅ MeasurableSet.empty Ω t g : _ → _) x = ((0 : Lp _ 2 _) : _ → _) x
    rw [hx, h0, penaltySlice_empty, indicator_empty, Pi.zero_apply]
/-- `slicePenaltyCLM` vanishes on `g` whenever `g` vanishes a.e. on `Ω ∩ penaltySlice S_pen t`. -/
theorem slicePenaltyCLM_eq_zero_of_ae_zero {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hS_pen : MeasurableSet S_pen) {Ω : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hg : ∀ᵐ x ∂volume.restrict Ω, x ∈ penaltySlice S_pen t → g x = 0) :
    slicePenaltyCLM m S_pen hS_pen Ω t g = 0 := Lp.ext <| by
  filter_upwards [slicePenaltyCLM_ae hS_pen Ω t g, hg,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)] with x hx hgx h0
  rw [hx, h0, Pi.zero_apply]; by_cases hm : x ∈ penaltySlice S_pen t <;> simp [hm, hgx]
/-- `slicePenaltyCLM` vanishes when `g = 0` a.e. outside `A` disjoint from `penaltySlice`. -/
theorem slicePenaltyCLM_eq_zero_of_disjoint {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hS_pen : MeasurableSet S_pen) {Ω A : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    {g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hdisj : Disjoint A (penaltySlice S_pen t))
    (hg : ∀ᵐ x ∂volume.restrict Ω, x ∉ A → g x = 0) :
    slicePenaltyCLM m S_pen hS_pen Ω t g = 0 :=
  slicePenaltyCLM_eq_zero_of_ae_zero hS_pen <|
    hg.mono fun _ hx hmem ↦ hx (hdisj.notMem_of_mem_right hmem)
/-- Fubini measurability of `t ↦ ⟪slicePenaltyCLM m S_pen hS_pen Ω t g₁, g₂⟫_ℝ`. -/
theorem aestronglyMeasurable_inner_slicePenaltyCLM_const
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g₁ g₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) {μ : Measure ℝ} :
    AEStronglyMeasurable (fun t ↦ ⟪slicePenaltyCLM m S_pen hS_pen Ω t g₁, g₂⟫_ℝ) μ := by
  let S_prod : Set (ℝ × EuclideanSpace ℝ (Fin d)) := { p | WithLp.toLp 2 p ∈ S_pen }
  have hS_prod : MeasurableSet S_prod := (WithLp.prod_continuous_toLp 2 ℝ _).measurable hS_pen
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := S_prod.indicator fun p ↦ ⟪g₁ p.2, g₂ p.2⟫_ℝ
  have hF : AEStronglyMeasurable F (μ.prod (volume.restrict Ω)) :=
    (((Lp.aestronglyMeasurable g₁).inner (Lp.aestronglyMeasurable g₂)).comp_snd).indicator hS_prod
  refine hF.integral_prod_right'.congr (.of_forall fun t ↦ ?_)
  dsimp only; rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [slicePenaltyCLM_ae hS_pen Ω t g₁] with x hx; rw [hx]
  by_cases hm : WithLp.toLp 2 (t, x) ∈ S_pen <;> simp [F, S_prod, penaltySlice, hm]
/-- Strong measurability of `t ↦ slicePenaltyCLM m S_pen hS_pen Ω t g` via spectral expansion. -/
theorem aestronglyMeasurable_slicePenaltyCLM_const {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) {μ : Measure ℝ} :
    AEStronglyMeasurable (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t g) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N t ↦
    eb.galerkinL2Proj N (slicePenaltyCLM m S_pen hS_pen Ω t g)) (fun N ↦ ?_)
    (.of_forall fun _ ↦ eb.tendsto_galerkinL2Proj _)
  simp_rw [eb.galerkinL2Proj_def]
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    (aestronglyMeasurable_inner_slicePenaltyCLM_const hS_pen Ω g (eb.basis k)).smul_const _
/-- Bochner integrability of `t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (φ t)`. -/
theorem integrable_slicePenaltyCLM_comp {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {μ : Measure ℝ} {φ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hφ : Integrable φ μ) :
    Integrable (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (φ t)) μ := by
  have hmeas_N : ∀ N : ℕ, AEStronglyMeasurable
      (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (eb.galerkinL2Proj N (φ t))) μ := fun N ↦ by
    have heq : (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (eb.galerkinL2Proj N (φ t))) =
        fun t ↦ ∑ k ∈ Finset.range N,
          ⟪φ t, eb.basis k⟫_ℝ • slicePenaltyCLM m S_pen hS_pen Ω t (eb.basis k) := by
      funext t; rw [eb.galerkinL2Proj_def, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_smul (slicePenaltyCLM m S_pen hS_pen Ω t) _ _
    rw [heq]; refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    exact ((hφ.aestronglyMeasurable.inner (𝕜 := ℝ)
      (aestronglyMeasurable_const (b := eb.basis k))).smul
      (aestronglyMeasurable_slicePenaltyCLM_const eb hS_pen (eb.basis k))).congr
      (.of_forall fun _ ↦ Pi.smul_apply _ _ _)
  have htend : ∀ t, Tendsto
      (fun N ↦ slicePenaltyCLM m S_pen hS_pen Ω t (eb.galerkinL2Proj N (φ t))) atTop
      (𝓝 (slicePenaltyCLM m S_pen hS_pen Ω t (φ t))) := fun t ↦
    ((slicePenaltyCLM m S_pen hS_pen Ω t).continuous.tendsto (φ t)).comp
      (eb.tendsto_galerkinL2Proj (φ t))
  exact hφ.norm.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas_N (.of_forall htend))
    (.of_forall fun t ↦ norm_slicePenaltyCLM_apply_le hS_pen Ω t (φ t))
end PenaltyOperator

/-! ### Section 2: Galerkin Reconstruction and First-Order Carathéodory Wave ODE -/

section GalerkinReconstruct
variable {d m : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ)

/-- Spectral reconstruction operator mapping `y ∈ ℝ^M` to `∑ j : Fin M, y j • eb.eigvec j.1`. -/
def galerkinReconstruct : EuclideanSpace ℝ (Fin M) →L[ℝ]
    VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
  ∑ j : Fin M, (ContinuousLinearMap.toSpanSingleton ℝ (eb.eigvec j.1)).comp (EuclideanSpace.proj j)
theorem galerkinReconstruct_def : galerkinReconstruct eb M = ∑ j : Fin M,
    (ContinuousLinearMap.toSpanSingleton ℝ (eb.eigvec j.1)).comp (EuclideanSpace.proj j) := by rfl
@[simp, grind =] theorem galerkinReconstruct_apply (y : EuclideanSpace ℝ (Fin M)) :
    galerkinReconstruct eb M y = ∑ j : Fin M, y j • eb.eigvec j.1 := by
  rw [galerkinReconstruct_def, sum_apply]; rfl
/-- Every reconstructed combination `galerkinReconstruct eb M y` lies in `eb.galerkinSubmodule`. -/
theorem galerkinReconstruct_mem (y : EuclideanSpace ℝ (Fin M)) :
    galerkinReconstruct eb M y ∈ eb.galerkinSubmodule M := by
  rw [galerkinReconstruct_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (eb.eigvec_mem_galerkinSubmodule j.2)
/-- Domain `L²(Ω; ℝ^m)` representation of `galerkinReconstruct eb M y` in `eb.basis`. -/
theorem toL2DomainCLM_galerkinReconstruct (y : EuclideanSpace ℝ (Fin M)) :
    VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M y) =
      ∑ j : Fin M, y j • eb.basis j.1 := by
  rw [galerkinReconstruct_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, eb.toL2_eigvec j.1]
private theorem inner_toL2DomainCLM_galerkinReconstruct_basis (y : EuclideanSpace ℝ (Fin M))
    (k : Fin M) :
    ⟪VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M y), eb.basis k.1⟫_ℝ = y k := by
  rw [toL2DomainCLM_galerkinReconstruct, sum_inner]
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      ⟪y j • eb.basis j.1, eb.basis k.1⟫_ℝ = if j = k then y j else 0 := fun j _ ↦ by
    rw [inner_smul_left, orthonormal_iff_ite.mp eb.basis.orthonormal j.1 k.1, RCLike.conj_to_real]
    simp only [Fin.val_inj]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' Finset.univ k]; simp
/-- Isometric `L²(Ω; ℝ^m)` norm identity `‖toL2DomainCLM (galerkinReconstruct eb M y)‖ = ‖y‖`. -/
theorem norm_toL2DomainCLM_galerkinReconstruct (y : EuclideanSpace ℝ (Fin M)) :
    ‖VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M y)‖ = ‖y‖ := by
  set u := VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M y)
  have hsq : ‖u‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      congrArg (⟪u, ·⟫_ℝ) (toL2DomainCLM_galerkinReconstruct eb M y), inner_sum,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_toL2DomainCLM_galerkinReconstruct_basis]; exact (sq _).symm
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg y)) (le_of_sq_le_sq hsq.ge (norm_nonneg u))
/-- Spectral diagonalization of `fracSeminormSq` on `galerkinReconstruct eb M y`. -/
theorem fracSeminormSq_galerkinReconstruct (y : EuclideanSpace ℝ (Fin M)) :
    (galerkinReconstruct eb M y).1.fracSeminormSq = ∑ j : Fin M, eb.eigval j.1 * (y j) ^ 2 := by
  conv_lhs => rw [← eb.galerkinProj_eq_self_of_mem M (galerkinReconstruct_mem eb M y),
    eb.fracSeminormSq_galerkinProj]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_toL2DomainCLM_galerkinReconstruct_basis]

private def galerkinCoordFun (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun k : Fin M ↦ ⟪g, eb.basis k.1⟫_ℝ
private theorem norm_galerkinCoordFun_le (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖galerkinCoordFun eb M g‖ ≤ 1 * ‖g‖ := by
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg g)
  have hsum : (∑ k : Fin M, (galerkinCoordFun eb M g k) ^ 2) = ‖eb.galerkinL2Proj M g‖ ^ 2 := by
    rw [eb.norm_galerkinL2Proj_sq, ← Fin.sum_univ_eq_sum_range]; rfl
  rw [EuclideanSpace.real_norm_sq_eq, hsum]
  exact pow_le_pow_left₀ (norm_nonneg _) (eb.norm_galerkinL2Proj_le M g) 2
private def galerkinCoordCLM :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.mkContinuous
    { toFun := galerkinCoordFun eb M
      map_add' g₁ g₂ := by ext k; simp [galerkinCoordFun, inner_add_left]
      map_smul' c g := by ext k; simp [galerkinCoordFun, inner_smul_left] }
    1 (norm_galerkinCoordFun_le eb M)
private theorem norm_galerkinCoordCLM_le (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ‖galerkinCoordCLM eb M g‖ ≤ ‖g‖ := by
  change ‖galerkinCoordFun eb M g‖ ≤ ‖g‖; simpa only [one_mul] using norm_galerkinCoordFun_le eb M g

private def galerkinEigFun (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun k : Fin M ↦ eb.eigval k.1 * y k
private theorem norm_galerkinEigFun_le (y : EuclideanSpace ℝ (Fin M)) :
    ‖galerkinEigFun eb M y‖ ≤ eb.eigval M * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (eb.eigval_pos M).le (norm_nonneg y))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  change (eb.eigval k.1 * y k) ^ 2 ≤ eb.eigval M ^ 2 * (y k) ^ 2; rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (eb.eigval_pos k.1).le (eb.eigval_mono k.2.le) 2) (sq_nonneg _)
private def galerkinEigCLM : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.mkContinuous
    { toFun := galerkinEigFun eb M
      map_add' y₁ y₂ := by ext k; simp [galerkinEigFun, mul_add]
      map_smul' c y := by ext k; simp [galerkinEigFun, mul_left_comm] }
    (eb.eigval M) (norm_galerkinEigFun_le eb M)
private theorem norm_galerkinEigCLM_le (y : EuclideanSpace ℝ (Fin M)) :
    ‖galerkinEigCLM eb M y‖ ≤ eb.eigval M * ‖y‖ := norm_galerkinEigFun_le eb M y

/-- Explicit global Lipschitz constant `1 + λ_M + K + |γ|` for `galerkinVectorField`. -/
def galerkinLipschitzConst (K γ : ℝ) : ℝ := 1 + eb.eigval M + K + |γ|
theorem galerkinLipschitzConst_def (K γ : ℝ) :
    galerkinLipschitzConst eb M K γ = 1 + eb.eigval M + K + |γ| := by rfl
/-- Spectral initial coordinate pair `(a^j, b^j)_{j < M}` of `(u₀, v₀)` in `eb.basis`. -/
def galerkinInitialPair
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  (WithLp.toLp 2 fun j : Fin M ↦ ⟪VecFracSobolev.toL2DomainCLM _ m s Ω u₀, eb.basis j.1⟫_ℝ,
   WithLp.toLp 2 fun j : Fin M ↦ ⟪v₀, eb.basis j.1⟫_ℝ)
theorem galerkinInitialPair_def
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    galerkinInitialPair eb M u₀ v₀ =
      (WithLp.toLp 2 fun j : Fin M ↦ ⟪VecFracSobolev.toL2DomainCLM _ m s Ω u₀, eb.basis j.1⟫_ℝ,
       WithLp.toLp 2 fun j : Fin M ↦ ⟪v₀, eb.basis j.1⟫_ℝ) := by rfl

/-- First-order `ℝ^M × ℝ^M` Carathéodory vector field `(y, z) ↦ (z, ℱ(t) - 𝒜(y) - 𝒲(y) - ℛ(t, z))`
governing the `M`-mode damped Galerkin wave ODE on `(a, b)`. -/
def galerkinVectorField (a b : ℝ) {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) (γ : ℝ)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  (p.2, WithLp.toLp 2 fun k : Fin M ↦
    ⟪(Ioo a b).indicator f t, eb.basis k.1⟫_ℝ - eb.eigval k.1 * p.1 k -
      ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
        (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.1)), eb.basis k.1⟫_ℝ -
      γ * ⟪slicePenaltyCLM m S_pen hS_pen Ω t
        (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2)), eb.basis k.1⟫_ℝ)
theorem galerkinVectorField_def (a b : ℝ) {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) (γ : ℝ)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t p =
      (p.2, WithLp.toLp 2 fun k : Fin M ↦
        ⟪(Ioo a b).indicator f t, eb.basis k.1⟫_ℝ - eb.eigval k.1 * p.1 k -
          ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
            (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.1)),
            eb.basis k.1⟫_ℝ -
          γ * ⟪slicePenaltyCLM m S_pen hS_pen Ω t
            (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2)),
            eb.basis k.1⟫_ℝ) := by rfl
private theorem galerkinVectorField_snd_eq_clm (a b : ℝ) {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (hΩ_bdd : IsBounded Ω) (γ : ℝ) {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hS_pen : MeasurableSet S_pen) (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (t : ℝ) (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t p).2 =
      galerkinCoordCLM eb M ((Ioo a b).indicator f t) - galerkinEigCLM eb M p.1 -
        galerkinCoordCLM eb M (nemytskiiGradLp W hK hLip_W hΩ_bdd
          (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.1))) -
        γ • galerkinCoordCLM eb M (slicePenaltyCLM m S_pen hS_pen Ω t
          (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2))) :=
  PiLp.ext fun _ ↦ rfl

/-- `galerkinVectorField` is globally $L^1$-Carathéodory--Lipschitz on `[a, b]` with constant
weight `galerkinLipschitzConst eb M K γ`. -/
theorem isCaratheodoryLipschitzOn_galerkinVectorField {a b : ℝ} (hab : a ≤ b)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) (γ : ℝ)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b))) :
    ODE.IsCaratheodoryLipschitzOn (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f) a b
      (fun _ ↦ galerkinLipschitzConst eb M K γ) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hf_ind : IntegrableOn ((Ioo a b).indicator f) (Icc a b) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr (hf.integrable le_top)).integrableOn
  have hC_nn : 0 ≤ galerkinLipschitzConst eb M K γ := by
    rw [galerkinLipschitzConst_def]; linarith [eb.eigval_pos M, abs_nonneg γ]
  rw [ODE.isCaratheodoryLipschitzOn_def]
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne), .of_forall fun _ ↦ hC_nn,
    fun p ↦ ?_, ?_, .of_forall fun t p q ↦ ?_⟩
  · have hp : (fun t ↦ galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t p) =
        fun t ↦ (p.2, (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t p).2) := rfl
    rw [hp]; refine aestronglyMeasurable_const.prodMk ?_
    simp_rw [galerkinVectorField_snd_eq_clm]
    refine ((((galerkinCoordCLM eb M).continuous.comp_aestronglyMeasurable
      hf_ind.aestronglyMeasurable).sub aestronglyMeasurable_const).sub
      aestronglyMeasurable_const).sub ?_
    exact ((galerkinCoordCLM eb M).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_slicePenaltyCLM_const eb hS_pen _)).const_smul γ
  · have h0 : (fun t ↦ galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t 0) =
        fun t ↦ ((0 : EuclideanSpace ℝ (Fin M)),
          galerkinCoordCLM eb M ((Ioo a b).indicator f t) -
            galerkinCoordCLM eb M (nemytskiiGradLp W hK hLip_W hΩ_bdd 0)) := by
      funext t; refine Prod.ext rfl ?_
      rw [galerkinVectorField_snd_eq_clm]
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, smul_zero, sub_zero]
    rw [IntegrableOn, h0]; exact (integrableOn_zero (s := Icc a b)).prodMk
      (((galerkinCoordCLM eb M).integrable_comp hf_ind).sub
        (integrableOn_const (hs := measure_Icc_lt_top.ne)))
  · rw [Prod.norm_def, max_le_iff]
    have hfst : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
    have hsnd : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
    refine ⟨hsnd.trans (le_mul_of_one_le_left (norm_nonneg _)
      (by rw [galerkinLipschitzConst_def]; linarith [eb.eigval_pos M, abs_nonneg γ])), ?_⟩
    change ‖(galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t p).2 -
      (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t q).2‖ ≤ _
    rw [galerkinVectorField_snd_eq_clm, galerkinVectorField_snd_eq_clm]
    let RL2 (u : EuclideanSpace ℝ (Fin M)) :=
      VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M u)
    have hRL2 : ∀ u, ‖RL2 u‖ = ‖u‖ := norm_toL2DomainCLM_galerkinReconstruct eb M
    have heq_sub : (galerkinCoordCLM eb M ((Ioo a b).indicator f t) - galerkinEigCLM eb M p.1 -
        galerkinCoordCLM eb M (nemytskiiGradLp W hK hLip_W hΩ_bdd (RL2 p.1)) -
        γ • galerkinCoordCLM eb M (slicePenaltyCLM m S_pen hS_pen Ω t (RL2 p.2))) -
      (galerkinCoordCLM eb M ((Ioo a b).indicator f t) - galerkinEigCLM eb M q.1 -
        galerkinCoordCLM eb M (nemytskiiGradLp W hK hLip_W hΩ_bdd (RL2 q.1)) -
        γ • galerkinCoordCLM eb M (slicePenaltyCLM m S_pen hS_pen Ω t (RL2 q.2))) =
      -(galerkinEigCLM eb M (p.1 - q.1)) -
        galerkinCoordCLM eb M (nemytskiiGradLp W hK hLip_W hΩ_bdd (RL2 p.1) -
          nemytskiiGradLp W hK hLip_W hΩ_bdd (RL2 q.1)) -
        γ • galerkinCoordCLM eb M (slicePenaltyCLM m S_pen hS_pen Ω t (RL2 (p.2 - q.2))) := by
      simp only [RL2, map_sub, smul_sub]; abel
    rw [heq_sub]
    have hb1 : ‖galerkinEigCLM eb M (p.1 - q.1)‖ ≤ eb.eigval M * ‖p - q‖ :=
      (norm_galerkinEigCLM_le eb M _).trans (mul_le_mul_of_nonneg_left hfst (eb.eigval_pos M).le)
    have hb2 : ‖galerkinCoordCLM eb M (nemytskiiGradLp W hK hLip_W hΩ_bdd (RL2 p.1) -
        nemytskiiGradLp W hK hLip_W hΩ_bdd (RL2 q.1))‖ ≤ K * ‖p - q‖ :=
      (norm_galerkinCoordCLM_le eb M _).trans <|
        (norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd _ _).trans <| by
          have hrsub : RL2 p.1 - RL2 q.1 = RL2 (p.1 - q.1) := by simp only [RL2, ← map_sub]
          rw [hrsub, hRL2]; exact mul_le_mul_of_nonneg_left hfst hK
    have hb3 : ‖γ • galerkinCoordCLM eb M
        (slicePenaltyCLM m S_pen hS_pen Ω t (RL2 (p.2 - q.2)))‖ ≤ |γ| * ‖p - q‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_galerkinCoordCLM_le eb M _).trans <|
        (norm_slicePenaltyCLM_apply_le hS_pen Ω t _).trans <| (hRL2 _).le.trans hsnd)
        (abs_nonneg γ)
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq (by rw [norm_neg]))
      le_rfl)).trans ?_
    rw [galerkinLipschitzConst_def]; linarith [norm_nonneg (p - q)]
end GalerkinReconstruct

/-! ### Section 3: Trajectory Regularity, Weak Identity, and Exact Energy Balance -/

private theorem memLp_top_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F] {a b : ℝ}
    {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) : MemLp g ⊤ (volume.restrict (Ioo a b)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine memLp_top_of_bound
    ((hg.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hB t (Ioo_subset_Icc_self ht)

private theorem ae_norm_le_toReal_eLpNorm_top {F : Type*} [NormedAddCommGroup F] {μ : Measure ℝ}
    {g : ℝ → F} (hg : MemLp g ⊤ μ) : ∀ᵐ t ∂μ, ‖g t‖ ≤ (eLpNorm g ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with t ht
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (ht.trans eLpNormEssSup_le_eLpNorm_top)

private theorem integrable_inner_of_memLp_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure ℝ} {g w : ℝ → H} (hg : MemLp g ⊤ μ) (hw : Integrable w μ) :
    Integrable (fun t ↦ ⟪g t, w t⟫_ℝ) μ := by
  refine (hw.norm.const_mul (eLpNorm g ⊤ μ).toReal).mono'
    (hg.aestronglyMeasurable.inner hw.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm_top hg] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private theorem integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ :=
  (hf.add hg).congr (.of_forall fun _ ↦ Pi.add_apply _ _ _)

private theorem continuous_nemytskiiGradLp {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) :
    Continuous (nemytskiiGradLp W hK hLip_W hΩ_bdd) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
    exact norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd x y).continuous

private theorem integral_inner_gradient_eq_inner_nemytskii {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
    (u ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    (∫ x in Ω, ⟪gradient W (u.1.toLp x), ψ.1.toLp x⟫_ℝ) =
      ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
        VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
    VecFracSobolev.toL2DomainCLM_ae u, VecFracSobolev.toL2DomainCLM_ae ψ] with x hnem hu hψ
  rw [hnem, hu, hψ]

section GalerkinTrajectory
variable {d m : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ) {a b : ℝ}
  (hab : a ≤ b) {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
  (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) (γ : ℝ)
  {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
  {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
  (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))

/-- Global Carathéodory modal trajectory `(d_M(t), ḋ_M(t))` solving `\eqref{ODEs}` on `[a, b]`. -/
def galerkinCoeffSol : ℝ → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  (isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen hf).forwardSol
    (galerkinInitialPair eb M u₀ v₀)
theorem galerkinCoeffSol_def : galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ =
    (isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen
      hf).forwardSol (galerkinInitialPair eb M u₀ v₀) := by rfl
/-- Spatial `H̃^s(Ω; ℝ^m)` Galerkin displacement approximation `u_M(t)` on `[a, b]`. -/
def galerkinApprox (t : ℝ) : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
  galerkinReconstruct eb M (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1
theorem galerkinApprox_def (t : ℝ) : galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t =
    galerkinReconstruct eb M
      (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1 := by rfl
/-- Spatial `H̃^s(Ω; ℝ^m)` Galerkin velocity approximation `u̇_M(t)` on `[a, b]`. -/
def galerkinApproxDeriv (t : ℝ) :
    VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
  galerkinReconstruct eb M (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).2
theorem galerkinApproxDeriv_def (t : ℝ) :
    galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t =
      galerkinReconstruct eb M
        (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).2 := by rfl
/-- Spatial `L²(Ω; ℝ^m)` Galerkin acceleration `ü_M(t)` on `(a, b)`. -/
def galerkinApproxSecondDeriv (t : ℝ) : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
  VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M
    (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t
      (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)).2)
theorem galerkinApproxSecondDeriv_def (t : ℝ) :
    galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t =
      VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M
        (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t
          (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)).2) := by rfl

/-- `galerkinApprox` takes values in `eb.galerkinSubmodule M` at every time `t`. -/
theorem galerkinApprox_mem_galerkinSubmodule (t : ℝ) :
    galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t ∈ eb.galerkinSubmodule M :=
  galerkinReconstruct_mem eb M _
/-- `galerkinApproxDeriv` takes values in `eb.galerkinSubmodule M` at every time `t`. -/
theorem galerkinApproxDeriv_mem_galerkinSubmodule (t : ℝ) :
    galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t ∈ eb.galerkinSubmodule M :=
  galerkinReconstruct_mem eb M _
@[simp, grind =] theorem galerkinApprox_initial :
    galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ a = eb.galerkinProj M u₀ := by
  rw [galerkinApprox_def, galerkinCoeffSol_def, ODE.IsCaratheodoryLipschitzOn.forwardSol_initial,
    galerkinInitialPair_def, galerkinReconstruct_apply, eb.galerkinProj_def,
    ← Fin.sum_univ_eq_sum_range]
@[simp, grind =] theorem toL2DomainCLM_galerkinApproxDeriv_initial :
    VecFracSobolev.toL2DomainCLM _ m s Ω
      (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ a) =
        eb.galerkinL2Proj M v₀ := by
  rw [galerkinApproxDeriv_def, galerkinCoeffSol_def,
    ODE.IsCaratheodoryLipschitzOn.forwardSol_initial, galerkinInitialPair_def,
    toL2DomainCLM_galerkinReconstruct, eb.galerkinL2Proj_def, ← Fin.sum_univ_eq_sum_range]
/-- Continuity of `galerkinApprox` in `H̃^s(Ω; ℝ^m)` on `[a, b]`. -/
theorem continuousOn_galerkinApprox :
    ContinuousOn (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀) (Icc a b) :=
  ((galerkinReconstruct eb M).continuous.comp continuous_fst).comp_continuousOn <|
    (isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen
      hf).continuousOn_forwardSol _
/-- Continuity of `galerkinApproxDeriv` in `H̃^s(Ω; ℝ^m)` on `[a, b]`. -/
theorem continuousOn_galerkinApproxDeriv :
    ContinuousOn (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀) (Icc a b) :=
  ((galerkinReconstruct eb M).continuous.comp continuous_snd).comp_continuousOn <|
    (isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen
      hf).continuousOn_forwardSol _

/-- `L^∞(a, b; L²(Ω; ℝ^m))` regularity of `galerkinApproxSecondDeriv`. -/
theorem memLp_galerkinApproxSecondDeriv_top :
    MemLp (galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀) ⊤
      (volume.restrict (Ioo a b)) := by
  set hode := isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen hf
  set x₀ := galerkinInitialPair eb M u₀ v₀
  set c := galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  have hc_int := (hode.integrableOn_comp (hode.continuousOn_forwardSol x₀)).mono_set
    Ioo_subset_Icc_self
  let L := (VecFracSobolev.toL2DomainCLM _ m s Ω).comp ((galerkinReconstruct eb M).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M))))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hode.continuousOn_forwardSol x₀)
  set Cf := (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal
  refine memLp_top_of_bound (L.continuous.comp_aestronglyMeasurable hc_int.aestronglyMeasurable)
    (galerkinLipschitzConst eb M K γ * max B 0 + Cf + ‖nemytskiiGradLp W hK hLip_W hΩ_bdd 0‖) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hode.ae_lipschitz,
    ae_restrict_mem measurableSet_Ioo, ae_norm_le_toReal_eLpNorm_top hf] with t hlip ht hft
  rw [galerkinApproxSecondDeriv_def, norm_toL2DomainCLM_galerkinReconstruct]
  have hdiff : ‖(galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t (c t)).2 -
      (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t 0).2‖ ≤
      galerkinLipschitzConst eb M K γ * max B 0 :=
    (norm_snd_le _).trans <| (hlip (c t) 0).trans <| by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left
        ((hB t (Ioo_subset_Icc_self ht)).trans (le_max_left B 0))
        (by rw [galerkinLipschitzConst_def]; linarith [eb.eigval_pos M, abs_nonneg γ])
  have hzero : ‖(galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t 0).2‖ ≤
      Cf + ‖nemytskiiGradLp W hK hLip_W hΩ_bdd 0‖ := by
    rw [galerkinVectorField_snd_eq_clm]; simp only [Prod.fst_zero, Prod.snd_zero, map_zero,
      smul_zero, sub_zero, indicator_of_mem ht]
    exact (norm_sub_le _ _).trans <| add_le_add ((norm_galerkinCoordCLM_le eb M _).trans hft)
      (norm_galerkinCoordCLM_le eb M _)
  exact (norm_le_insert' _ _).trans (by linarith)

private theorem hasWeakLineDerivOn_galerkinCoeffSol :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀)
      (fun t ↦ galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t
        (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)) 1 := by
  set hode := isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen hf
  set x₀ := galerkinInitialPair eb M u₀ v₀
  have hint := (hode.integrableOn_comp (hode.continuousOn_forwardSol x₀)).mono_set
    Ioo_subset_Icc_self
  refine (((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1) x₀).add
    (hasWeakLineDerivOn_intervalIntegral_left hint)).congr_ae ?_).congr_ae_deriv
    (EventuallyEq.of_eq (zero_add _))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (hode.forwardSol_eq_add_intervalIntegral x₀ t (Ioo_subset_Icc_self ht)).symm

/-- First weak time derivative of `toL2DomainCLM ∘ galerkinApprox` on `(a, b)`. -/
theorem hasWeakLineDerivOn_galerkinApprox :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)) 1 :=
  (hasWeakLineDerivOn_galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀).clm_comp
    ((VecFracSobolev.toL2DomainCLM _ m s Ω).comp
      ((galerkinReconstruct eb M).comp (ContinuousLinearMap.fst ℝ _ _)))
/-- Second weak time derivative `galerkinApproxSecondDeriv` of `toL2DomainCLM ∘ galerkinApproxDeriv`
on `(a, b)`. -/
theorem hasWeakLineDerivOn_galerkinApproxDeriv :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t))
      (galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀) 1 :=
  (hasWeakLineDerivOn_galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀).clm_comp
    ((VecFracSobolev.toL2DomainCLM _ m s Ω).comp
      ((galerkinReconstruct eb M).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- Pointwise variational Galerkin ODE (`\eqref{eq:weakeq}`) at `t ∈ (a, b)` for every
`ψ ∈ eb.galerkinSubmodule M`. -/
theorem galerkinApprox_variational_eq {t : ℝ} (ht : t ∈ Ioo a b)
    {ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hψ : ψ ∈ eb.galerkinSubmodule M) :
    ⟪galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t,
        VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ +
      (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1.fracDirichletForm ψ.1 +
      (∫ x in Ω, ⟪gradient W
        ((galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1.toLp x),
        ψ.1.toLp x⟫_ℝ) +
      γ * ⟪slicePenaltyCLM m S_pen hS_pen Ω t (VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)),
        VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ =
      ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
  set u_t := galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t
  set u'_t := VecFracSobolev.toL2DomainCLM _ m s Ω
    (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)
  set u''_t := galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t
  set J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
  rw [integral_inner_gradient_eq_inner_nemytskii hK hLip_W hΩ_bdd u_t ψ,
    eb.galerkinSubmodule_def] at *
  refine Submodule.span_induction (fun w hw ↦ ?_) (by simp) (fun _ _ _ _ h₁ h₂ ↦ ?_)
    (fun r _ _ hw ↦ ?_) hψ
  · rcases hw with ⟨k, hk, rfl⟩
    let kf : Fin M := ⟨k, Finset.mem_range.mp (Finset.mem_coe.mp hk)⟩
    have hacc : ⟪u''_t, J (eb.eigvec kf.1)⟫_ℝ =
        (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f t
          (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)).2 kf := by
      rw [eb.toL2_eigvec kf.1]; exact inner_toL2DomainCLM_galerkinReconstruct_basis eb M _ kf
    have hdir : u_t.1.fracDirichletForm (eb.eigvec kf.1).1 =
        eb.eigval kf.1 * (galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1 kf := by
      rw [VecFracSobolev.fracDirichletForm_symm, eb.dirichlet_eigvec kf.1 u_t, real_inner_comm]
      exact congrArg (eb.eigval kf.1 * ·) (inner_toL2DomainCLM_galerkinReconstruct_basis eb M _ kf)
    change ⟪u''_t, J (eb.eigvec kf.1)⟫_ℝ + u_t.1.fracDirichletForm (eb.eigvec kf.1).1 +
        ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd (J u_t), J (eb.eigvec kf.1)⟫_ℝ +
        γ * ⟪slicePenaltyCLM m S_pen hS_pen Ω t u'_t, J (eb.eigvec kf.1)⟫_ℝ =
      ⟪f t, J (eb.eigvec kf.1)⟫_ℝ
    rw [hacc, hdir, eb.toL2_eigvec kf.1, galerkinVectorField_def, PiLp.toLp_apply,
      indicator_of_mem ht]
    dsimp only [u_t, u'_t, J]; rw [galerkinApprox_def, galerkinApproxDeriv_def]; ring
  · simp only [map_add, inner_add_right, Submodule.coe_add,
      VecFracSobolev.fracDirichletForm_add_right]; linarith
  · simp only [map_smul, inner_smul_right, Submodule.coe_smul_of_tower,
      VecFracSobolev.fracDirichletForm_smul_right]; linear_combination r * hw

/-- Almost-everywhere statement of `\eqref{eq:weakeq}` on `(a, b)`. -/
theorem ae_galerkinApprox_variational_eq :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ψ ∈ eb.galerkinSubmodule M,
      ⟪galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t,
          VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ +
        (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1.fracDirichletForm ψ.1 +
        (∫ x in Ω, ⟪gradient W
          ((galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1.toLp x),
          ψ.1.toLp x⟫_ℝ) +
        γ * ⟪slicePenaltyCLM m S_pen hS_pen Ω t (VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)),
          VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ =
        ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht ψ hψ
  exact galerkinApprox_variational_eq eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ ht hψ

/-- Time-integrated Galerkin weak identity on `(a, b)` with endpoint boundary terms at `a` and `b`
for every `V_M`-valued test function `(φ, φ_cont, φ')`. -/
theorem galerkinApprox_weakIdentity
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hφ_mem : ∀ᵐ t ∂volume.restrict (Ioo a b), φ t ∈ eb.galerkinSubmodule M)
    (hφ_int : Integrable φ (volume.restrict (Ioo a b)))
    (hφ'_int : Integrable φ' (volume.restrict (Ioo a b)))
    (hφ_deriv : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1)
    (hφ_cont : ContinuousOn φ_cont (Icc a b))
    (hφ_ae : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
      =ᵐ[volume.restrict (Ioo a b)] φ_cont) :
    -(∫ t in Ioo a b, ⟪VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t), φ' t⟫_ℝ) +
      (∫ t in Ioo a b,
        (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1.fracDirichletForm
          (φ t).1) +
      (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W
        ((galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t).1.toLp x),
        (φ t).1.toLp x⟫_ℝ) +
      γ * (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t
        (VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)),
        VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) =
    ⟪VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ a), φ_cont a⟫_ℝ -
      ⟪VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ b), φ_cont b⟫_ℝ +
      ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  set J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
  set u_M := galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  set u'_M := fun t ↦ J (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)
  set u''_M := galerkinApproxSecondDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  have hu_cont := continuousOn_galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  have hu'_cont : ContinuousOn u'_M (Icc a b) := J.continuous.comp_continuousOn
    (continuousOn_galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀)
  have hu''_top := memLp_galerkinApproxSecondDeriv_top eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  have hu'_wderiv := hasWeakLineDerivOn_galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf
    u₀ v₀
  have hu'_ac := hu'_wderiv.absolutelyContinuousOnInterval (hu''_top.integrable le_top) hu'_cont
    EventuallyEq.rfl hab
  have hφ_ac := hφ_deriv.absolutelyContinuousOnInterval hφ'_int hφ_cont hφ_ae hab
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪u'_M t, φ_cont t⟫_ℝ) a b :=
    (AbsolutelyContinuousOnInterval.prodMk hu'_ac hφ_ac).comp_of_contDiffAt
      (φ := fun q : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ×
          Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ↦ ⟪q.1, q.2⟫_ℝ)
      fun _ _ ↦ contDiff_inner.contDiffAt
  have hJφ_int : Integrable (fun t ↦ J (φ t)) (volume.restrict (Ioo a b)) :=
    J.integrable_comp hφ_int
  have hu'_top := memLp_top_of_continuousOn_Icc hu'_cont
  have hint_u'' := integrable_inner_of_memLp_top hu''_top hJφ_int
  have hint_u' := integrable_inner_of_memLp_top hu'_top hφ'_int
  have hibp : (∫ t in Ioo a b, ⟪u''_M t, J (φ t)⟫_ℝ) + (∫ t in Ioo a b, ⟪u'_M t, φ' t⟫_ℝ) =
      ⟪u'_M b, φ_cont b⟫_ℝ - ⟪u'_M a, φ_cont a⟫_ℝ := by
    rw [← integral_add hint_u'' hint_u', ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, ← hprod_ac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hu'_wderiv.ae_hasDerivAt (hu'_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl
        hab, hφ_deriv.ae_hasDerivAt (hφ_cont.mono Ioo_subset_Icc_self) hφ_ae hab,
      (ae_restrict_iff' measurableSet_Ioo).mp hφ_ae, volume.ae_ne b]
      with t hdu' hdφ heq_φ htb ht_uIoc
    have ht_Ioc : t ∈ Ioc a b := uIoc_of_le hab ▸ ht_uIoc
    rw [heq_φ ⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne htb⟩]
    exact (add_comm _ _).trans (((hdu' ht_uIoc).inner ℝ (hdφ ht_uIoc)).deriv).symm
  have hint_dir : Integrable (fun t ↦ (u_M t).1.fracDirichletForm (φ t).1)
      (volume.restrict (Ioo a b)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    have hD_meas : AEStronglyMeasurable
        (fun t ↦ VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω (u_M t))
        (volume.restrict (Ioo a b)) :=
      (((VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω).continuous.comp_continuousOn
        hu_cont).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
    refine (hφ_int.norm.const_mul B).mono'
      (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hD_meas.prodMk hφ_int.aestronglyMeasurable)).congr
        (.of_forall fun _ ↦ VecFracSobolev.zeroOutsideDirichletFormCLM_apply _ _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, ← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
    exact (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le (u_M t) (φ t)).trans
      (mul_le_mul_of_nonneg_right (hB t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
  have hint_W : Integrable (fun t ↦ ∫ x in Ω, ⟪gradient W ((u_M t).1.toLp x), (φ t).1.toLp x⟫_ℝ)
      (volume.restrict (Ioo a b)) := by
    simp_rw [integral_inner_gradient_eq_inner_nemytskii hK hLip_W hΩ_bdd]
    exact integrable_inner_of_memLp_top (memLp_top_of_continuousOn_Icc <|
      (continuous_nemytskiiGradLp hK hLip_W hΩ_bdd).comp_continuousOn
        (J.continuous.comp_continuousOn hu_cont)) hJφ_int
  have hint_pen : Integrable (fun t ↦ ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u'_M t), J (φ t)⟫_ℝ)
      (volume.restrict (Ioo a b)) := by
    simp_rw [inner_slicePenaltyCLM_symm]
    exact integrable_inner_of_memLp_top hu'_top (integrable_slicePenaltyCLM_comp eb hS_pen hJφ_int)
  have hvar_int : ∫ t in Ioo a b,
      (⟪u''_M t, J (φ t)⟫_ℝ + (u_M t).1.fracDirichletForm (φ t).1 +
        (∫ x in Ω, ⟪gradient W ((u_M t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
        γ * ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u'_M t), J (φ t)⟫_ℝ) =
      ∫ t in Ioo a b, ⟪f t, J (φ t)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_galerkinApprox_variational_eq eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀,
      hφ_mem] with t ht hφt using ht (φ t) hφt
  rw [integral_add (integrable_fun_add (integrable_fun_add hint_u'' hint_dir) hint_W)
      (hint_pen.const_mul γ),
    integral_add (integrable_fun_add hint_u'' hint_dir) hint_W,
    integral_add hint_u'' hint_dir, integral_const_mul] at hvar_int
  linarith
end GalerkinTrajectory

section GalerkinEnergy
variable {d m : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private theorem lp_coeFn_sum_basis_smul
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ)
    (y : EuclideanSpace ℝ (Fin M)) :
    ((∑ j : Fin M, y j • eb.basis j.1 : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ j : Fin M, y j • (eb.basis j.1 : _ → _) x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin M ↦ y j • eb.basis j.1),
    ae_all_iff.mpr fun j : Fin M ↦ Lp.coeFn_smul (y j) (eb.basis j.1)] with x hx hj
  rw [hx]; exact Finset.sum_congr rfl fun j _ ↦ hj j

private theorem galerkin_potential_ftc
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ) {a t : ℝ}
    (hat : a ≤ t) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
    {d_m v_m : ℝ → EuclideanSpace ℝ (Fin M)} (hd_ac : AbsolutelyContinuousOnInterval d_m a t)
    (hv_cont : ContinuousOn v_m (Icc a t))
    (hd_deriv : ∀ᵐ τ, τ ∈ uIoc a t → HasDerivAt d_m (v_m τ) τ) :
    (∫ x in Ω, W ((galerkinReconstruct eb M (d_m t)).1.toLp x)) -
        (∫ x in Ω, W ((galerkinReconstruct eb M (d_m a)).1.toLp x)) =
      ∫ τ in Ioo a t, ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
        (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M (d_m τ))),
        VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M (v_m τ))⟫_ℝ := by
  let ν := volume.restrict Ω; let μ_t := volume.restrict (uIoc a t)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have : IsFiniteMeasure μ_t :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le hat]; exact measure_Ioc_lt_top⟩
  let evalX (x : EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ∑ j : Fin M, (ContinuousLinearMap.toSpanSingleton ℝ ((eb.basis j.1 : _ → _) x)).comp
      (EuclideanSpace.proj j)
  let U (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) := evalX x (d_m τ)
  let V (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) := evalX x (v_m τ)
  have hevalX : ∀ x (y : EuclideanSpace ℝ (Fin M)),
      evalX x y = ∑ j : Fin M, y j • (eb.basis j.1 : _ → _) x := fun x y ↦ by
    dsimp only [evalX]; rw [sum_apply]; rfl
  have h_ae : ∀ y : EuclideanSpace ℝ (Fin M),
      (galerkinReconstruct eb M y).1.toLp =ᵐ[ν] fun x ↦ evalX x y := fun y ↦
    (VecFracSobolev.toL2DomainCLM_ae _).symm.trans <| by
      rw [toL2DomainCLM_galerkinReconstruct]
      exact (lp_coeFn_sum_basis_smul eb M y).trans (.of_forall fun x ↦ (hevalX x y).symm)
  have hV_ae : ∀ τ, (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M (v_m τ)) :
      _ → _) =ᵐ[ν] V τ := fun τ ↦ by
    rw [toL2DomainCLM_galerkinReconstruct]
    exact (lp_coeFn_sum_basis_smul eb M (v_m τ)).trans (.of_forall fun x ↦ (hevalX x (v_m τ)).symm)
  have hW_x_ftc : ∀ x, (∫ τ in a..t, ⟪gradient W (U τ x), V τ x⟫_ℝ) = W (U t x) - W (U a x) :=
    fun x ↦ by
      have hUx_d : ∀ᵐ τ, τ ∈ uIoc a t → HasDerivAt (fun r ↦ U r x) (V τ x) τ := by
        filter_upwards [hd_deriv] with τ hτ hm using (evalX x).hasFDerivAt.comp_hasDerivAt τ (hτ hm)
      refine Eq.trans (intervalIntegral.integral_congr fun τ _ ↦ ?_)
        (((evalX x).lipschitzWith.comp_absolutelyContinuousOnInterval
          hd_ac).integral_fderiv_apply_eq_sub hUx_d hW)
      dsimp only [Function.comp_apply, U]
      rw [(hW.differentiable one_ne_zero (evalX x (d_m τ))).hasGradientAt.hasFDerivAt.fderiv,
        InnerProductSpace.toDual_apply_apply]
  have hd_cont : ContinuousOn d_m (Icc a t) := uIcc_of_le hat ▸ hd_ac.continuousOn
  have hprod_int : Integrable (uncurry fun τ x ↦ ⟪gradient W (U τ x), V τ x⟫_ℝ) (μ_t.prod ν) := by
    have hsub_uIoc : uIoc a t ⊆ Icc a t := uIoc_of_le hat ▸ Ioc_subset_Icc_self
    have hmeas_lin : ∀ g : ℝ → EuclideanSpace ℝ (Fin M), ContinuousOn g (Icc a t) →
        AEStronglyMeasurable (uncurry fun τ x ↦ evalX x (g τ)) (μ_t.prod ν) := fun g hg ↦ by
      have heq : (uncurry fun τ x ↦ evalX x (g τ)) =
          fun p : ℝ × _ ↦ ∑ j : Fin M, g p.1 j • (eb.basis j.1 : _ → _) p.2 :=
        funext fun ⟨τ, x⟩ ↦ hevalX x (g τ)
      rw [heq]; exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((((EuclideanSpace.proj j).continuous.comp_continuousOn (hg.mono hsub_uIoc)
          ).aestronglyMeasurable measurableSet_uIoc).comp_fst).smul
          (Lp.aestronglyMeasurable (eb.basis j.1)).comp_snd
    have hgrad_cont : Continuous (gradient W) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]; exact hLip_W x y).continuous
    obtain ⟨Bd, hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
    obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
    set B := max (max Bd Bv) 0
    let S_lp : Lp ℝ 2 ν := ∑ j : Fin M,
      ((Lp.memLp (eb.basis j.1)).norm).toLp (fun x ↦ ‖(eb.basis j.1 : _ → _) x‖)
    have hS_ae : (S_lp : _ → ℝ) =ᵐ[ν] fun x ↦ ∑ j : Fin M, ‖(eb.basis j.1 : _ → _) x‖ := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun j : Fin M ↦ ((Lp.memLp (eb.basis j.1)).norm).toLp _),
        ae_all_iff.mpr fun j : Fin M ↦ ((Lp.memLp (eb.basis j.1)).norm).coeFn_toLp] with x hx hj
      rw [hx]; exact Finset.sum_congr rfl fun j _ ↦ hj j
    have hdom : Integrable (fun x ↦ (K * (B * S_lp x) + ‖gradient W 0‖) * (B * S_lp x)) ν :=
      (integrable_fun_add (((by simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp S_lp).integrable_sq : Integrable (fun x ↦ S_lp x ^ 2) ν)).const_mul (K * B ^ 2))
        (((Lp.memLp S_lp).integrable one_le_two).const_mul (‖gradient W 0‖ * B))).congr
        (.of_forall fun _ ↦ by ring)
    refine ((integrable_const (1 : ℝ) (μ := μ_t)).mul_prod hdom).mono'
      ((hgrad_cont.comp_aestronglyMeasurable (hmeas_lin d_m hd_cont)).inner
        (hmeas_lin v_m hv_cont)) ?_
    filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_uIoc),
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hS_ae]
      with ⟨τ, x⟩ hτ hSx
    have hτ_Icc := hsub_uIoc hτ
    have heval_le : ∀ y : EuclideanSpace ℝ (Fin M), ‖y‖ ≤ B → ‖evalX x y‖ ≤ B * S_lp x :=
      fun y hy ↦ by
        rw [hevalX, hSx]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (Finset.mul_sum _ _ _).symm)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le y j).trans hy) (norm_nonneg _)
    have hU_le := heval_le (d_m τ)
      ((hBd τ hτ_Icc).trans ((le_max_left Bd Bv).trans (le_max_left _ 0)))
    have hV_le := heval_le (v_m τ)
      ((hBv τ hτ_Icc).trans ((le_max_right Bd Bv).trans (le_max_left _ 0)))
    have hlip0 : ‖gradient W (U τ x) - gradient W 0‖ ≤ K * (B * S_lp x) := by
      have hU0 : ‖U τ x - 0‖ ≤ B * S_lp x := by rw [sub_zero]; exact hU_le
      exact (hLip_W (U τ x) 0).trans (mul_le_mul_of_nonneg_left hU0 hK)
    have hgrad_le : ‖gradient W (U τ x)‖ ≤ K * (B * S_lp x) + ‖gradient W 0‖ :=
      (sub_add_cancel (gradient W (U τ x)) (gradient W 0) ▸
        norm_add_le (gradient W (U τ x) - gradient W 0) (gradient W 0)).trans
        (add_le_add hlip0 le_rfl)
    have hB0 : 0 ≤ B := le_max_right _ 0
    have hS0 : 0 ≤ S_lp x := by rw [hSx]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, one_mul]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hgrad_le hV_le (norm_nonneg _)
      (add_nonneg (mul_nonneg hK (mul_nonneg hB0 hS0)) (norm_nonneg _)))
  have hLip_ex : ∃ K' > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K' * ‖x - y‖ :=
    ⟨K + 1, by linarith, fun x y ↦ (hLip_W x y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  have hW_int : ∀ y, Integrable (fun x ↦ W (evalX x y)) ν := fun y ↦
    (integrable_comp_potential_restrict hW hLip_ex hΩ_bdd
      (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M y))).1.congr
      (((VecFracSobolev.toL2DomainCLM_ae _).trans (h_ae y)).fun_comp W)
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := a) (b := t) hprod_int
  have hrhs : (∫ x, (∫ τ in a..t, ⟪gradient W (U τ x), V τ x⟫_ℝ) ∂ν) =
      (∫ x in Ω, W ((galerkinReconstruct eb M (d_m t)).1.toLp x)) -
        (∫ x in Ω, W ((galerkinReconstruct eb M (d_m a)).1.toLp x)) := by
    have heq_y : ∀ y, (∫ x, W (evalX x y) ∂ν) =
        ∫ x in Ω, W ((galerkinReconstruct eb M y).1.toLp x) := fun y ↦
      integral_congr_ae ((h_ae y).symm.fun_comp W)
    simp_rw [hW_x_ftc]
    rw [integral_sub (hW_int (d_m t)) (hW_int (d_m a)), heq_y (d_m t), heq_y (d_m a)]
  rw [← hrhs, ← hswap, intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only; rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd _, VecFracSobolev.toL2DomainCLM_ae _,
    h_ae (d_m τ), hV_ae τ] with x hnem hu1 hu2 hv
  rw [hnem, hu1, hu2, hv]

private theorem galerkin_modal_energy_ftc
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ) {a t : ℝ}
    (hat : a ≤ t) {c : ℝ → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)}
    {g_rhs : ℝ → EuclideanSpace ℝ (Fin M)} (hc_ac : AbsolutelyContinuousOnInterval c a t)
    (hc_deriv : ∀ᵐ τ, τ ∈ uIoc a t → HasDerivAt (fun r ↦ (c r).1) ((c τ).2) τ ∧
      HasDerivAt (fun r ↦ (c r).2) (g_rhs τ) τ) :
    ((1 / 2 : ℝ) * ⟪(c t).2, (c t).2⟫_ℝ +
        ∑ k : Fin M, (1 / 2 : ℝ) * eb.eigval k.1 * ((c t).1 k) ^ 2) -
      ((1 / 2 : ℝ) * ⟪(c a).2, (c a).2⟫_ℝ +
        ∑ k : Fin M, (1 / 2 : ℝ) * eb.eigval k.1 * ((c a).1 k) ^ 2) =
      ∫ τ in Ioo a t, (⟪g_rhs τ, (c τ).2⟫_ℝ +
        ∑ k : Fin M, eb.eigval k.1 * (c τ).1 k * (c τ).2 k) := by
  let f_kin : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ⟪(c r).2, (c r).2⟫_ℝ
  let f_dir : ℝ → ℝ := fun r ↦ ∑ k : Fin M, (1 / 2 : ℝ) * eb.eigval k.1 * ((c r).1 k) ^ 2
  have hE_ac : AbsolutelyContinuousOnInterval (fun τ ↦ f_kin τ + f_dir τ) a t :=
    hc_ac.comp_of_contDiffAt (φ := fun q : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) ↦
      (1 / 2 : ℝ) * ⟪q.2, q.2⟫_ℝ + ∑ k : Fin M, (1 / 2 : ℝ) * eb.eigval k.1 * (q.1 k) ^ 2)
      fun _ _ ↦ ((contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)).add
        (ContDiff.sum fun k _ ↦ contDiff_const.mul
          ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst)).pow 2))).contDiffAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
    ← hE_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hc_deriv] with τ hτ hmem
  obtain ⟨hdd, hdv⟩ := hτ hmem
  have hd_kin : HasDerivAt f_kin ⟪g_rhs τ, (c τ).2⟫_ℝ τ :=
    ((hdv.inner ℝ hdv).const_mul (1 / 2 : ℝ)).congr_deriv
      (by rw [real_inner_comm ((c τ).2) (g_rhs τ)]; ring)
  have hd_dir : HasDerivAt f_dir (∑ k : Fin M, eb.eigval k.1 * (c τ).1 k * (c τ).2 k) τ :=
    HasDerivAt.fun_sum fun k _ ↦
      ((((EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt τ hdd).pow 2).const_mul
        ((1 / 2 : ℝ) * eb.eigval k.1)).congr_deriv
        (by simp only [Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply]
            push_cast; ring)
  exact ((hd_kin.add hd_dir).congr_of_eventuallyEq
    (.of_forall fun r ↦ (Pi.add_apply f_kin f_dir r).symm)).deriv

private theorem galerkin_ode_pointwise_power
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ) {a b : ℝ}
    {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) (γ : ℝ)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) {τ : ℝ} (hτ : τ ∈ Ioo a b)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    ⟪(galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f τ p).2, p.2⟫_ℝ +
        ∑ k : Fin M, eb.eigval k.1 * p.1 k * p.2 k =
      ⟪f τ, VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2)⟫_ℝ -
        ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
          (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.1)),
          VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2)⟫_ℝ -
        γ * ‖slicePenaltyCLM m S_pen hS_pen Ω τ
          (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2))‖ ^ 2 := by
  let v := VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.2)
  have hexp : ∀ w : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω),
      ⟪w, v⟫_ℝ = ∑ k : Fin M, ⟪w, eb.basis k.1⟫_ℝ * p.2 k := fun w ↦ by
    dsimp only [v]; rw [toL2DomainCLM_galerkinReconstruct, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
  have hg_ip : ⟪(galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f τ p).2, p.2⟫_ℝ =
      ∑ k : Fin M, (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f τ p).2 k * p.2 k := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  change _ = ⟪f τ, v⟫_ℝ - ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd _, v⟫_ℝ -
    γ * ‖slicePenaltyCLM m S_pen hS_pen Ω τ v‖ ^ 2
  rw [← inner_slicePenaltyCLM_self, hexp (f τ), hexp, hexp, Finset.mul_sum, hg_ip,
    ← Finset.sum_add_distrib]
  have hsum : (∑ k : Fin M, ((galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f τ p).2 k *
        p.2 k + eb.eigval k.1 * p.1 k * p.2 k)) =
      ∑ k : Fin M, (⟪f τ, eb.basis k.1⟫_ℝ * p.2 k -
        ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
          (VecFracSobolev.toL2DomainCLM _ m s Ω (galerkinReconstruct eb M p.1)), eb.basis k.1⟫_ℝ *
          p.2 k -
        γ * (⟪slicePenaltyCLM m S_pen hS_pen Ω τ v, eb.basis k.1⟫_ℝ * p.2 k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [galerkinVectorField_def, PiLp.toLp_apply, indicator_of_mem hτ]; dsimp only [v]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum; exact hsum

section EnergyBalance
variable (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω) (M : ℕ)
  {a b : ℝ} (hab : a ≤ b) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
  (hW_nonneg : ∀ y, 0 ≤ W y) {K : ℝ} (hK : 0 ≤ K)
  (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
include hW hW_nonneg

/-- **Exact Galerkin energy balance** (`\eqref{approidentity}`, `\eqref{energyestimates1}`): for
`C¹` non-negative potential `W`, the wave energy plus cumulative penalty dissipation equals the
projected initial energy plus forcing work at every `t ∈ [a, b]`. -/
theorem cylEnergy_galerkinApprox_eq (γ : ℝ)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) {t : ℝ} (ht : t ∈ Icc a b) :
    cylEnergy Ω W (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)
        (VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)) +
      γ * (∫ τ in Ioo a t, ‖slicePenaltyCLM m S_pen hS_pen Ω τ
        (VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ τ))‖ ^ 2) =
    cylEnergy Ω W (eb.galerkinProj M u₀) (eb.galerkinL2Proj M v₀) +
      ∫ τ in Ioo a t, ⟪f τ, VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ τ)⟫_ℝ := by
  set hode := isCaratheodoryLipschitzOn_galerkinVectorField eb M hab hK hLip_W hΩ_bdd γ hS_pen hf
  set x₀ := galerkinInitialPair eb M u₀ v₀
  set c := galerkinCoeffSol eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  set u_M := galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
  set u'_M := fun τ ↦ VecFracSobolev.toL2DomainCLM _ m s Ω
    (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ τ)
  set g_rhs := fun τ ↦ (galerkinVectorField eb M a b hK hLip_W hΩ_bdd γ hS_pen f τ (c τ)).2
  have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub_Ioo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have hc_ac : AbsolutelyContinuousOnInterval c a t :=
    (hode.absolutelyContinuousOnInterval_forwardSol x₀).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub_Icc)
  let p1 := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M))
  let p2 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M))
  have hd_ac : AbsolutelyContinuousOnInterval (fun r ↦ (c r).1) a t :=
    p1.lipschitzWith.comp_absolutelyContinuousOnInterval hc_ac
  have hv_ac : AbsolutelyContinuousOnInterval (fun r ↦ (c r).2) a t :=
    p2.lipschitzWith.comp_absolutelyContinuousOnInterval hc_ac
  have hc_ae := (ae_restrict_iff' measurableSet_Icc).mp (hode.ae_hasDerivAt_forwardSol x₀)
  rw [← galerkinCoeffSol_def] at hc_ae
  have hc_deriv : ∀ᵐ τ, τ ∈ uIoc a t → HasDerivAt (fun r ↦ (c r).1) ((c τ).2) τ ∧
      HasDerivAt (fun r ↦ (c r).2) (g_rhs τ) τ := by
    filter_upwards [hc_ae] with τ hτ hmem
    have hτ_Icc := hsub_Icc (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hmem))
    exact ⟨(p1.hasFDerivAt.comp_hasDerivAt τ (hτ hτ_Icc)).congr_deriv
        (by dsimp only [p1]; rw [galerkinVectorField_def]; rfl),
      p2.hasFDerivAt.comp_hasDerivAt τ (hτ hτ_Icc)⟩
  have hE_mod_eq := galerkin_modal_energy_ftc eb M ht.1 hc_ac hc_deriv
  have hpot_eq := galerkin_potential_ftc eb M ht.1 hW hK hLip_W hΩ_bdd hd_ac
    (uIcc_of_le ht.1 ▸ hv_ac.continuousOn) (hc_deriv.mono fun _ hτ hm ↦ (hτ hm).1)
  have hE_rewrite : ∀ τ, cylEnergy Ω W (u_M τ) (u'_M τ) =
      ((1 / 2 : ℝ) * ⟪(c τ).2, (c τ).2⟫_ℝ +
        ∑ k : Fin M, (1 / 2 : ℝ) * eb.eigval k.1 * ((c τ).1 k) ^ 2) +
        ∫ x in Ω, W ((u_M τ).1.toLp x) := fun τ ↦ by
    rw [cylEnergy_of_nonneg Ω hW_nonneg]; dsimp only [u_M, u'_M]
    have h1 : ‖VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ τ)‖ ^ 2 =
        ⟪(c τ).2, (c τ).2⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, galerkinApproxDeriv_def]
      exact congrArg (· ^ 2) (norm_toL2DomainCLM_galerkinReconstruct eb M _)
    rw [h1, galerkinApprox_def, fracSeminormSq_galerkinReconstruct eb M _, Finset.mul_sum]
    have hsum : (∑ j : Fin M, (1 / 2 : ℝ) * (eb.eigval j.1 * ((c τ).1 j) ^ 2)) =
        ∑ j : Fin M, (1 / 2 : ℝ) * eb.eigval j.1 * ((c τ).1 j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [c] at hsum ⊢; rw [hsum]
  have hu'_cont_t : ContinuousOn u'_M (Icc a t) :=
    (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous.comp_continuousOn
      ((continuousOn_galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀).mono
        hsub_Icc)
  have hu'_int_t : Integrable u'_M (volume.restrict (Ioo a t)) :=
    hu'_cont_t.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_pot : Integrable (fun τ ↦ ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
      (VecFracSobolev.toL2DomainCLM _ m s Ω (u_M τ)), u'_M τ⟫_ℝ) (volume.restrict (Ioo a t)) :=
    (((continuous_nemytskiiGradLp hK hLip_W hΩ_bdd).comp_continuousOn
      ((VecFracSobolev.toL2DomainCLM _ m s Ω).continuous.comp_continuousOn
        ((continuousOn_galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀).mono hsub_Icc))
      ).inner hu'_cont_t).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_pen_sq : Integrable
      (fun τ ↦ ‖slicePenaltyCLM m S_pen hS_pen Ω τ (u'_M τ)‖ ^ 2) (volume.restrict (Ioo a t)) := by
    simpa only [inner_slicePenaltyCLM_self] using
      (integrable_inner_of_memLp_top (memLp_top_of_continuousOn_Icc hu'_cont_t)
        (integrable_slicePenaltyCLM_comp eb hS_pen hu'_int_t)).congr
        (.of_forall fun _ ↦ real_inner_comm _ _)
  have hint_f : Integrable (fun τ ↦ ⟪f τ, u'_M τ⟫_ℝ) (volume.restrict (Ioo a t)) :=
    integrable_inner_of_memLp_top (hf.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl))
      hu'_int_t
  have hpoint : ∀ τ ∈ Ioo a t,
      ⟪g_rhs τ, (c τ).2⟫_ℝ + ∑ k : Fin M, eb.eigval k.1 * (c τ).1 k * (c τ).2 k =
        ⟪f τ, u'_M τ⟫_ℝ - ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
          (VecFracSobolev.toL2DomainCLM _ m s Ω (u_M τ)), u'_M τ⟫_ℝ -
          γ * ‖slicePenaltyCLM m S_pen hS_pen Ω τ (u'_M τ)‖ ^ 2 := fun τ hτ ↦ by
    simpa only [g_rhs, u_M, u'_M, galerkinApprox_def, galerkinApproxDeriv_def] using
      galerkin_ode_pointwise_power eb M hK hLip_W hΩ_bdd γ hS_pen f (hsub_Ioo hτ) (c τ)
  have hint_f_pot : Integrable (fun τ ↦ ⟪f τ, u'_M τ⟫_ℝ -
      ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
        (VecFracSobolev.toL2DomainCLM _ m s Ω (u_M τ)), u'_M τ⟫_ℝ)
      (volume.restrict (Ioo a t)) :=
    (hint_f.sub hint_pot).congr (.of_forall fun _ ↦ Pi.sub_apply _ _ _)
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint,
    integral_sub hint_f_pot (hint_pen_sq.const_mul γ), integral_sub hint_f hint_pot,
    integral_const_mul] at hE_mod_eq
  have hpot_eq' : (∫ x in Ω, W ((u_M t).1.toLp x)) - (∫ x in Ω, W ((u_M a).1.toLp x)) =
      ∫ τ in Ioo a t, ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd
        (VecFracSobolev.toL2DomainCLM _ m s Ω (u_M τ)), u'_M τ⟫_ℝ := by
    dsimp only [u_M, u'_M, c] at hpot_eq ⊢
    simpa only [galerkinApprox_def, galerkinApproxDeriv_def] using hpot_eq
  have hinit_E : cylEnergy Ω W (u_M a) (u'_M a) =
      cylEnergy Ω W (eb.galerkinProj M u₀) (eb.galerkinL2Proj M v₀) := by
    dsimp only [u_M, u'_M]
    rw [galerkinApprox_initial eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀,
      toL2DomainCLM_galerkinApproxDeriv_initial eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀]
  linarith [hE_rewrite t, hE_rewrite a, hE_mod_eq, hpot_eq', hinit_E]

/-- Damped Galerkin energy inequality (`\eqref{energyestimates1}`) when `0 ≤ γ`. -/
theorem cylEnergy_galerkinApprox_le {γ : ℝ} (hγ : 0 ≤ γ)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) {t : ℝ} (ht : t ∈ Icc a b) :
    cylEnergy Ω W (galerkinApprox eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)
        (VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ t)) ≤
      cylEnergy Ω W (eb.galerkinProj M u₀) (eb.galerkinL2Proj M v₀) +
        ∫ τ in Ioo a t, ⟪f τ, VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ τ)⟫_ℝ := by
  have heq := cylEnergy_galerkinApprox_eq eb M hab hW hW_nonneg hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀
    ht
  have hnn : 0 ≤ γ * ∫ τ in Ioo a t, ‖slicePenaltyCLM m S_pen hS_pen Ω τ
      (VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab hK hLip_W hΩ_bdd γ hS_pen hf u₀ v₀ τ))‖ ^ 2 :=
    mul_nonneg hγ (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith
end EnergyBalance

section InitialEnergyLimit
variable (hd : 1 ≤ d) (hs : 0 < s) (hΩ_bdd : IsBounded Ω) {W : EuclideanSpace ℝ (Fin m) → ℝ}
  (hW : ContDiff ℝ 1 W) (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
  (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
include hd hs hΩ_bdd hW hLip_W

/-- **Convergence of projected initial wave energies** as `M → ∞` (Section 5, Step 4). -/
theorem tendsto_cylEnergy_galerkinProj :
    Tendsto (fun M : ℕ ↦ cylEnergy Ω W (eb.galerkinProj M u₀) (eb.galerkinL2Proj M v₀)) atTop
      (𝓝 (cylEnergy Ω W u₀ v₀)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h.symm⟩
  have hkin : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * ‖eb.galerkinL2Proj M v₀‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖v₀‖ ^ 2)) := ((eb.tendsto_galerkinL2Proj v₀).norm.pow 2).const_mul _
  have hsem : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * (eb.galerkinProj M u₀).1.fracSeminormSq) atTop
      (𝓝 ((1 / 2 : ℝ) * u₀.1.fracSeminormSq)) :=
    ((eb.hasSum_eigval_mul_sq_inner hs hΩ_bdd u₀).tendsto_sum_nat.const_mul (1 / 2 : ℝ)).congr
      fun M ↦ by rw [eb.fracSeminormSq_galerkinProj]
  have hpot : Tendsto (fun M : ℕ ↦ ∫ x in Ω, |W ((eb.galerkinProj M u₀).1.toLp x)|) atTop
      (𝓝 (∫ x in Ω, |W (u₀.1.toLp x)|)) := by
    obtain ⟨C₁, hC₁, C₂, hC₂, hsub⟩ := exists_abs_potential_sub_le hW hLip_W
    set J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
    have hJU : Tendsto (fun M : ℕ ↦ J (eb.galerkinProj M u₀)) atTop (𝓝 (J u₀)) :=
      (J.continuous.tendsto u₀).comp (eb.tendsto_galerkinProj hs hΩ_bdd u₀)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbnd : Tendsto (fun M : ℕ ↦ (C₁ * (‖J (eb.galerkinProj M u₀)‖ + ‖J u₀‖) +
        C₂ * Real.sqrt (volume Ω).toReal) * ‖J (eb.galerkinProj M u₀) - J u₀‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((((hJU.norm.add tendsto_const_nhds).const_mul C₁).add tendsto_const_nhds).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp hJU))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hbnd
    set uM := J (eb.galerkinProj M u₀); set u0 := J u₀
    have hWM := (integrable_comp_potential_restrict hW hLip_W hΩ_bdd uM).1
    have hW0 := (integrable_comp_potential_restrict hW hLip_W hΩ_bdd u0).1
    have heq_M : (∫ x in Ω, |W ((eb.galerkinProj M u₀).1.toLp x)|) =
        ∫ x, |W (uM x)| ∂volume.restrict Ω :=
      integral_congr_ae ((VecFracSobolev.toL2DomainCLM_ae _).symm.fun_comp (fun y ↦ |W y|))
    have heq_0 : (∫ x in Ω, |W (u₀.1.toLp x)|) = ∫ x, |W (u0 x)| ∂volume.restrict Ω :=
      integral_congr_ae ((VecFracSobolev.toL2DomainCLM_ae _).symm.fun_comp (fun y ↦ |W y|))
    rw [heq_M, heq_0, ← integral_sub hWM.abs hW0.abs]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (hWM.abs.sub hW0.abs).norm (hWM.sub hW0).abs (.of_forall fun _ ↦ ?_)).trans
        (integral_abs_potential_sub_le hC₁.le hC₂.le hsub hΩ_bdd _ _)
    dsimp only; rw [Real.norm_eq_abs]; exact abs_abs_sub_abs_le_abs_sub _ _
  simpa only [cylEnergy_def] using (hkin.add hsem).add hpot

/-- **Uniform initial energy bound** (`\eqref{energyestimates2}`): there exists `M* : ℕ`
(independent of `γ`, `S_pen`, `f`, `a`, `b`) such that for all `M ≥ M*`, the projected initial
energy is at most `2 * cylEnergy Ω W u₀ v₀`. -/
theorem exists_cylEnergy_galerkinProj_le_two_mul :
    ∃ M_star : ℕ, ∀ M ≥ M_star,
      cylEnergy Ω W (eb.galerkinProj M u₀) (eb.galerkinL2Proj M v₀) ≤ 2 * cylEnergy Ω W u₀ v₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h.symm⟩
  set E₀ := cylEnergy Ω W u₀ v₀
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖v₀‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * u₀.1.fracSeminormSq :=
    mul_nonneg (by positivity) (VecFracSobolev.fracSeminormSq_nonneg u₀.1)
  have h3 : 0 ≤ ∫ x in Ω, |W (u₀.1.toLp x)| := integral_nonneg fun _ ↦ abs_nonneg _
  have hE₀ : 0 ≤ E₀ := by rw [show E₀ = _ from cylEnergy_def Ω W u₀ v₀]; linarith
  rcases hE₀.eq_or_lt with hzero | hpos
  · have hdef : (1 / 2 : ℝ) * ‖v₀‖ ^ 2 + (1 / 2 : ℝ) * u₀.1.fracSeminormSq +
        (∫ x in Ω, |W (u₀.1.toLp x)|) = 0 := by
      rw [← cylEnergy_def Ω W u₀ v₀]; exact hzero.symm
    have hv₀ : v₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hu₀ : u₀ = 0 := Subtype.ext
      ((VecFracSobolev.fracSeminormSq_eq_zero_iff hs.le u₀.1).mp (by linarith))
    exact ⟨0, fun M _ ↦ by rw [hu₀, hv₀, map_zero, map_zero, ← hu₀, ← hv₀]; linarith⟩
  · obtain ⟨M_star, hM⟩ := eventually_atTop.mp <|
      (tendsto_cylEnergy_galerkinProj hd hs hΩ_bdd hW hLip_W eb u₀ v₀).eventually
        (gt_mem_nhds (by linarith : E₀ < 2 * E₀))
    exact ⟨M_star, fun M hle ↦ (hM M hle).le⟩
end InitialEnergyLimit

end GalerkinEnergy

end Papers.arxiv_2601_18355

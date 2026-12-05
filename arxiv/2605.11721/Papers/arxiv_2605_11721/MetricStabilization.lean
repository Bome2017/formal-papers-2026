module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11721.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Metric and Stabilization Bilinear Forms and Closed-Circle Analytical Identities

Concrete continuous realizations of the metric and spatial stabilization bilinear forms for planar
closed curves (`arXiv:2605.11721v1`, Section 2.3), together with closed-form curvature, normal,
length, and Helfrich bending identities on reference circles (Sections 7.2 and 7.5):

* The $L^2(\bm{\gamma})$ metric bilinear form `curveL2BilinForm` and its strict positive
  definiteness on `1`-periodic continuous scalar fields (`periodicContinuousSubmodule`).
* The nonlocal $H^{-1}$ metric pairing `curveHMinusOnePairing` defined via mean-zero Laplace--
  Beltrami potentials $-\partial_s^2 \psi_U = U$, its integration-by-parts identity
  $\mathcal{G}_{H^{-1},\bm{\gamma}}(U, V) = (U, \psi_V)_{L^2(\bm{\gamma})}$, and strict positivity
  and zero-mean potential uniqueness (`curveHMinusOnePairing_eq_zero_iff`).
* Continuous Laplacian (`laplacianStabPairing`), biharmonic (`biharmonicStabPairing`), and hybrid
  (`hybridStabPairing`) spatial stabilization pairings and their symmetry and nonnegativity.
* Exact geometric and Helfrich quantities for `closedCircleCurve R` ($R > 0$).

## Main declarations

* `Papers.arxiv_2605_11721.periodicContinuousSubmodule`,
  `Papers.arxiv_2605_11721.curveL2BilinForm`,
  `Papers.arxiv_2605_11721.isPosDefOn_curveL2BilinForm`.
* `Papers.arxiv_2605_11721.curveHMinusOnePairing`,
  `Papers.arxiv_2605_11721.curveHMinusOnePairing_eq_l2`,
  `Papers.arxiv_2605_11721.curveHMinusOnePairing_eq_zero_iff`.
* `Papers.arxiv_2605_11721.laplacianStabPairing`,
  `Papers.arxiv_2605_11721.biharmonicStabPairing`,
  `Papers.arxiv_2605_11721.hybridStabPairing`.
* `Papers.arxiv_2605_11721.closedCircleCurve`,
  `Papers.arxiv_2605_11721.isClosedRegularCurve_closedCircleCurve`,
  `Papers.arxiv_2605_11721.curveLength_closedCircleCurve`,
  `Papers.arxiv_2605_11721.planarSignedCurvature_closedCircleCurve`,
  `Papers.arxiv_2605_11721.planarUnitNormal_closedCircleCurve`,
  `Papers.arxiv_2605_11721.helfrichEnergy_closedCircleCurve`,
  `Papers.arxiv_2605_11721.helfrichNormalForce_closedCircleCurve`.

## Source correspondence

* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Section 2.3 (`\label{subsec:examples_metric_stabilization}`, lines 589--721):
    `curveL2BilinForm`, `isPosDefOn_curveL2BilinForm`, `curveHMinusOnePairing`,
    `curveHMinusOnePairing_eq_l2`, `curveHMinusOnePairing_eq_zero_iff`,
    `laplacianStabPairing`, `biharmonicStabPairing`, `hybridStabPairing`.
  - Sections 7.2 and 7.5 (`\label{subsec:csf_accuracy}`,
    lines 2965--2984, 3403--3422): `closedCircleCurve`, `curveLength_closedCircleCurve`,
    `planarSignedCurvature_closedCircleCurve`, `planarUnitNormal_closedCircleCurve`,
    `helfrichEnergy_closedCircleCurve`, `helfrichNormalForce_closedCircleCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11721

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

/-! ### 1. Concrete Continuous Metric and Stabilization Forms -/

section ConcreteForms

/-- Submodule of `1`-periodic continuous scalar functions on `ℝ`, representing continuous scalar
fields on $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$. -/
def periodicContinuousSubmodule : Submodule ℝ C(ℝ, ℝ) where
  carrier := {u : C(ℝ, ℝ) | Function.Periodic u 1}
  zero_mem' _ := rfl
  add_mem' {u v} hu hv ρ := by simp [hu ρ, hv ρ]
  smul_mem' _ {u} hu ρ := by simp [hu ρ]

@[simp]
theorem mem_periodicContinuousSubmodule_iff (u : C(ℝ, ℝ)) :
    u ∈ periodicContinuousSubmodule ↔ Function.Periodic u 1 := by rfl

/-- Continuous $L^2(\bm{\gamma})$ metric bilinear form
$\mathcal{G}_{L^2,\bm{\gamma}}(U, V) = \int_{\bm{\gamma}} UV\,\mathrm{d}s$ on `C(ℝ, ℝ)` for a
closed regular planar curve $\bm{\gamma}$. -/
noncomputable def curveL2BilinForm {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) : LinearMap.BilinForm ℝ C(ℝ, ℝ) where
  toFun u :=
    { toFun := fun v ↦ curveL2Inner γ u v
      map_add' := fun v₁ v₂ ↦ by
        simp only [curveL2Inner_def, ContinuousMap.coe_add, Pi.add_apply]
        have h1 : IntervalIntegrable (fun ρ ↦ u ρ * v₁ ρ * curveSpeed γ ρ) volume 0 1 :=
          ((u.continuous.mul v₁.continuous).mul hγ.continuous_curveSpeed).intervalIntegrable 0 1
        have h2 : IntervalIntegrable (fun ρ ↦ u ρ * v₂ ρ * curveSpeed γ ρ) volume 0 1 :=
          ((u.continuous.mul v₂.continuous).mul hγ.continuous_curveSpeed).intervalIntegrable 0 1
        have heq : (fun ρ ↦ u ρ * (v₁ ρ + v₂ ρ) * curveSpeed γ ρ) =
            fun ρ ↦ u ρ * v₁ ρ * curveSpeed γ ρ + u ρ * v₂ ρ * curveSpeed γ ρ := by
          ext ρ; ring
        rw [heq, intervalIntegral.integral_add h1 h2]
      map_smul' := fun c v ↦ by
        simp only [curveL2Inner_def, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have heq : (fun ρ ↦ u ρ * (c * v ρ) * curveSpeed γ ρ) =
            fun ρ ↦ c * (u ρ * v ρ * curveSpeed γ ρ) := by
          ext ρ; ring
        rw [heq, intervalIntegral.integral_const_mul] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, curveL2Inner_def,
      ContinuousMap.coe_add, Pi.add_apply]
    have h1 : IntervalIntegrable (fun ρ ↦ u₁ ρ * v ρ * curveSpeed γ ρ) volume 0 1 :=
      ((u₁.continuous.mul v.continuous).mul hγ.continuous_curveSpeed).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun ρ ↦ u₂ ρ * v ρ * curveSpeed γ ρ) volume 0 1 :=
      ((u₂.continuous.mul v.continuous).mul hγ.continuous_curveSpeed).intervalIntegrable 0 1
    have heq : (fun ρ ↦ (u₁ ρ + u₂ ρ) * v ρ * curveSpeed γ ρ) =
        fun ρ ↦ u₁ ρ * v ρ * curveSpeed γ ρ + u₂ ρ * v ρ * curveSpeed γ ρ := by
      ext ρ; ring
    rw [heq, intervalIntegral.integral_add h1 h2]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, curveL2Inner_def,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have heq : (fun ρ ↦ c * u ρ * v ρ * curveSpeed γ ρ) =
        fun ρ ↦ c * (u ρ * v ρ * curveSpeed γ ρ) := by
      ext ρ; ring
    rw [heq, intervalIntegral.integral_const_mul]

@[simp]
theorem curveL2BilinForm_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) (u v : C(ℝ, ℝ)) :
    curveL2BilinForm hγ u v = curveL2Inner γ u v := by rfl

private lemma periodic_eq_zero_of_eq_zero_on_Icc {u : ℝ → ℝ} (hper : Function.Periodic u 1)
    (hIcc : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, u ρ = 0) :
    ∀ ρ : ℝ, u ρ = 0 := by
  intro ρ
  have hfract : Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg ρ, (Int.fract_lt_one ρ).le⟩
  have hshift : u (Int.fract ρ + (⌊ρ⌋ : ℝ) * 1) = u (Int.fract ρ) := by
    simpa using hper.int_mul (⌊ρ⌋) (Int.fract ρ)
  rw [mul_one, Int.fract_add_floor] at hshift
  rw [hshift, hIcc (Int.fract ρ) hfract]

/-- The $L^2(\bm{\gamma})$ metric form is symmetric and strictly positive definite on continuous
`1`-periodic functions along any closed regular planar curve. -/
theorem isPosDefOn_curveL2BilinForm {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) :
    IsPosDefOn (curveL2BilinForm hγ) periodicContinuousSubmodule := by
  rw [isPosDefOn_iff]
  refine ⟨isSymmOn_iff.mpr fun u _ v _ ↦ curveL2Inner_comm γ u v, fun u hu hne ↦ ?_⟩
  rw [curveL2BilinForm_apply, curveL2Inner_def]
  have hnotall : ∃ ρ₀ ∈ Set.Icc (0 : ℝ) 1, u ρ₀ ≠ 0 := by
    by_contra! hall
    apply hne
    ext ρ
    exact periodic_eq_zero_of_eq_zero_on_Icc hu hall ρ
  rcases hnotall with ⟨ρ₀, hρ₀, huρ₀⟩
  exact intervalIntegral.integral_pos (by norm_num)
    (((u.continuous.mul u.continuous).mul hγ.continuous_curveSpeed).continuousOn)
    (fun ρ _ ↦ mul_nonneg (mul_self_nonneg (u ρ)) (curveSpeed_nonneg γ ρ))
    ⟨ρ₀, hρ₀, mul_pos (mul_self_pos.mpr huρ₀) (hγ.curveSpeed_pos ρ₀)⟩

/-- Continuous $H^{-1}$ metric pairing
$\mathcal{G}_{H^{-1},\bm{\gamma}}(U, V) = \int_{\bm{\gamma}} \partial_s \psi_U\,\partial_s \psi_V
\,\mathrm{d}s$ expressed via the mean-zero potentials $\psi_U, \psi_V$ solving
$-\partial_s^2 \psi_U = U$, $-\partial_s^2 \psi_V = V$. -/
noncomputable def curveHMinusOnePairing (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ψU ψV : ℝ → ℝ) : ℝ :=
  curveL2Inner γ (arcLengthDeriv γ ψU) (arcLengthDeriv γ ψV)

theorem curveHMinusOnePairing_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ψU ψV : ℝ → ℝ) :
    curveHMinusOnePairing γ ψU ψV =
      curveL2Inner γ (arcLengthDeriv γ ψU) (arcLengthDeriv γ ψV) := by rfl

theorem curveHMinusOnePairing_comm (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ψU ψV : ℝ → ℝ) :
    curveHMinusOnePairing γ ψU ψV = curveHMinusOnePairing γ ψV ψU :=
  curveL2Inner_comm γ _ _

theorem curveHMinusOnePairing_self_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ψU : ℝ → ℝ) :
    0 ≤ curveHMinusOnePairing γ ψU ψU :=
  curveL2Inner_self_nonneg γ _

private lemma hasDerivAt_curveSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hγ2 : ContDiffAt ℝ 2 γ ρ) (hreg : deriv γ ρ ≠ 0) :
    HasDerivAt (curveSpeed γ)
      (⟪deriv γ ρ, deriv (deriv γ) ρ⟫_ℝ / curveSpeed γ ρ) ρ := by
  have hs : 0 < ‖deriv γ ρ‖ := norm_pos_iff.mpr hreg
  have hd2 : HasDerivAt (deriv γ) (deriv (deriv γ) ρ) ρ :=
    ((hγ2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hinner : HasDerivAt (fun s ↦ ⟪deriv γ s, deriv γ s⟫_ℝ)
      (2 * ⟪deriv γ ρ, deriv (deriv γ) ρ⟫_ℝ) ρ := by
    convert hd2.inner ℝ hd2 using 1
    rw [real_inner_comm (deriv (deriv γ) ρ) (deriv γ ρ)]
    ring
  have hsqrt :=
    (Real.hasDerivAt_sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)).comp ρ hinner
  rw [show ((fun x ↦ Real.sqrt x) ∘ fun s ↦ ⟪deriv γ s, deriv γ s⟫_ℝ) = curveSpeed γ from
      funext fun s ↦ by simp [curveSpeed_def, Real.sqrt_sq (norm_nonneg _)]] at hsqrt
  convert hsqrt using 1
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hs.le, curveSpeed_def]
  field_simp [hs.ne']

/-- Integration-by-parts identity on a closed regular curve: when `ψU` is a `1`-periodic $C^2$
potential solving $-\partial_s^2 \psi_U = U$ along a $C^2$ closed regular curve $\bm{\gamma}$ and
`ψV` is `1`-periodic $C^1$,
$\mathcal{G}_{H^{-1},\bm{\gamma}}(U, V) = (U, \psi_V)_{L^2(\bm{\gamma})}$. -/
theorem curveHMinusOnePairing_eq_l2 {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) (hγ2 : ContDiff ℝ 2 γ)
    {U ψU ψV : ℝ → ℝ} (hperU : Function.Periodic ψU 1) (hperV : Function.Periodic ψV 1)
    (hψU : ContDiff ℝ 2 ψU) (hψV : ContDiff ℝ 1 ψV)
    (hpde : ∀ ρ : ℝ, -arcLengthDeriv γ (arcLengthDeriv γ ψU) ρ = U ρ) :
    curveHMinusOnePairing γ ψU ψV = curveL2Inner γ U ψV := by
  let q : ℝ → ℝ := arcLengthDeriv γ ψU
  have hq_mul : q = (fun s ↦ (curveSpeed γ s)⁻¹) * deriv ψU := by
    ext s; change arcLengthDeriv γ ψU s = _; rw [arcLengthDeriv_def, smul_eq_mul]; rfl
  have hq_per : Function.Periodic q 1 := periodic_arcLengthDeriv hγ.periodic hperU
  have hq_diff : ∀ ρ : ℝ, HasDerivAt q (-U ρ * curveSpeed γ ρ) ρ := by
    intro ρ
    have hs_ne : curveSpeed γ ρ ≠ 0 := hγ.curveSpeed_ne_zero ρ
    have hsp_d : DifferentiableAt ℝ (curveSpeed γ) ρ :=
      (hasDerivAt_curveSpeed hγ2.contDiffAt (hγ.deriv_ne_zero ρ)).differentiableAt
    have hdU : DifferentiableAt ℝ (deriv ψU) ρ :=
      (hψU.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hq_d : DifferentiableAt ℝ q ρ := by
      rw [hq_mul]
      exact (hsp_d.inv hs_ne).mul hdU
    have hq_val : deriv q ρ = -U ρ * curveSpeed γ ρ := by
      have hp := hpde ρ
      rw [arcLengthDeriv_real_eq] at hp
      have hdiv : -(deriv q ρ / curveSpeed γ ρ) = U ρ := hp
      field_simp [hs_ne] at hdiv ⊢
      linarith
    rw [← hq_val]
    exact hq_d.hasDerivAt
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun ρ ↦ (hq_diff ρ).continuousAt
  have hU_cont : Continuous U := by
    have hfun : U = fun ρ ↦ -(deriv q ρ / curveSpeed γ ρ) := by
      ext ρ; rw [← hpde ρ, arcLengthDeriv_real_eq]
    have hdq_eq : deriv q = fun ρ ↦ (curveSpeed γ ρ)⁻¹ * deriv (deriv ψU) ρ +
        (-(⟪deriv γ ρ, deriv (deriv γ) ρ⟫_ℝ / curveSpeed γ ρ ^ 3)) * deriv ψU ρ := by
      ext ρ
      have hs_ne : curveSpeed γ ρ ≠ 0 := hγ.curveSpeed_ne_zero ρ
      have h1 : HasDerivAt (fun s ↦ (curveSpeed γ s)⁻¹)
          (-(⟪deriv γ ρ, deriv (deriv γ) ρ⟫_ℝ / curveSpeed γ ρ) / curveSpeed γ ρ ^ 2) ρ :=
        (hasDerivAt_curveSpeed hγ2.contDiffAt (hγ.deriv_ne_zero ρ)).inv hs_ne
      have h2 : HasDerivAt (deriv ψU) (deriv (deriv ψU) ρ) ρ :=
        ((hψU.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasDerivAt
      have hmul := h1.mul h2
      rw [hq_mul, hmul.deriv]
      field_simp [hs_ne]
      ring
    have hdq_cont : Continuous (deriv q) := by
      rw [hdq_eq]
      have hc_dγ1 : ContDiff ℝ 1 (deriv γ) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hγ2).2.2
      have hc_dγ : Continuous (deriv γ) := hc_dγ1.continuous
      have hc_ddγ : Continuous (deriv (deriv γ)) := hc_dγ1.continuous_deriv le_rfl
      have hc_dψ1 : ContDiff ℝ 1 (deriv ψU) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hψU).2.2
      have hc_dψU : Continuous (deriv ψU) := hc_dψ1.continuous
      have hc_ddψU : Continuous (deriv (deriv ψU)) := hc_dψ1.continuous_deriv le_rfl
      refine Continuous.add ?_ ?_
      · exact (hγ.continuous_curveSpeed.inv₀ hγ.curveSpeed_ne_zero).mul hc_ddψU
      · exact (((hc_dγ.inner hc_ddγ).div (hγ.continuous_curveSpeed.pow 3)
          fun ρ ↦ pow_ne_zero 3 (hγ.curveSpeed_ne_zero ρ)).neg).mul hc_dψU
    rw [hfun]
    exact (hdq_cont.div hγ.continuous_curveSpeed hγ.curveSpeed_ne_zero).neg
  have hprod_deriv : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ q s * ψV s)
        (-U ρ * ψV ρ * curveSpeed γ ρ + q ρ * deriv ψV ρ) ρ := by
    intro ρ _
    have hdV : HasDerivAt ψV (deriv ψV ρ) ρ :=
      (hψV.differentiable one_ne_zero ρ).hasDerivAt
    convert (hq_diff ρ).mul hdV using 1
    ring
  have hint1 : IntervalIntegrable (fun ρ ↦ -U ρ * ψV ρ * curveSpeed γ ρ) volume 0 1 :=
    (((hU_cont.neg.mul hψV.continuous).mul hγ.continuous_curveSpeed)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun ρ ↦ q ρ * deriv ψV ρ) volume 0 1 :=
    (hq_cont.mul (hψV.continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  have hper_end : q 1 * ψV 1 - q 0 * ψV 0 = 0 := by
    have hq1 : q 1 = q 0 := by simpa using hq_per 0
    have hV1 : ψV 1 = ψV 0 := by simpa using hperV 0
    rw [hq1, hV1, sub_self]
  rw [hper_end, intervalIntegral.integral_add hint1 hint2] at hftc
  have hpair : curveHMinusOnePairing γ ψU ψV = ∫ ρ in (0 : ℝ)..1, q ρ * deriv ψV ρ := by
    rw [curveHMinusOnePairing_def, curveL2Inner_def]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    have hs_ne : curveSpeed γ ρ ≠ 0 := hγ.curveSpeed_ne_zero ρ
    have hq_def : arcLengthDeriv γ ψV ρ = (curveSpeed γ ρ)⁻¹ * deriv ψV ρ := by
      rw [arcLengthDeriv_def, smul_eq_mul]
    change q ρ * arcLengthDeriv γ ψV ρ * curveSpeed γ ρ = q ρ * deriv ψV ρ
    rw [hq_def]
    field_simp [hs_ne]
  have hl2 : ∫ ρ in (0 : ℝ)..1, -U ρ * ψV ρ * curveSpeed γ ρ = -curveL2Inner γ U ψV := by
    rw [curveL2Inner_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ρ _ ↦ by ring
  rw [hpair]
  linarith

/-- Strict positivity and zero-mean potential uniqueness for the continuous $H^{-1}$ metric:
if $\psi_U$ is a `1`-periodic zero-mean $C^2$ potential solving $-\partial_s^2 \psi_U = U$, then
$\mathcal{G}_{H^{-1},\bm{\gamma}}(U, U) = 0$ if and only if $U = 0$ and $\psi_U = 0$ everywhere. -/
theorem curveHMinusOnePairing_eq_zero_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) {U ψU : ℝ → ℝ}
    (hperU : Function.Periodic ψU 1) (hψU : ContDiff ℝ 2 ψU)
    (hmean : IsCurveZeroMean γ ψU)
    (hpde : ∀ ρ : ℝ, -arcLengthDeriv γ (arcLengthDeriv γ ψU) ρ = U ρ) :
    curveHMinusOnePairing γ ψU ψU = 0 ↔ (∀ ρ : ℝ, U ρ = 0) ∧ (∀ ρ : ℝ, ψU ρ = 0) := by
  constructor
  · intro hzero
    let q : ℝ → ℝ := arcLengthDeriv γ ψU
    have hq_per : Function.Periodic q 1 := periodic_arcLengthDeriv hγ.periodic hperU
    have hq_eq_mul : q = fun ρ ↦ (curveSpeed γ ρ)⁻¹ * deriv ψU ρ := by
      ext ρ; change arcLengthDeriv γ ψU ρ = _; rw [arcLengthDeriv_def, smul_eq_mul]
    have hq_cont : Continuous q := by
      rw [hq_eq_mul]
      exact (hγ.continuous_curveSpeed.inv₀ hγ.curveSpeed_ne_zero).mul
        (hψU.continuous_deriv (by norm_num))
    have hq_zero_Icc : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, q ρ = 0 := by
      by_contra! hne
      rcases hne with ⟨ρ₀, hρ₀, hqρ₀⟩
      have hpos : 0 < curveHMinusOnePairing γ ψU ψU := by
        rw [curveHMinusOnePairing_def, curveL2Inner_def]
        exact intervalIntegral.integral_pos (by norm_num)
          (((hq_cont.mul hq_cont).mul hγ.continuous_curveSpeed).continuousOn)
          (fun ρ _ ↦ mul_nonneg (mul_self_nonneg (q ρ)) (curveSpeed_nonneg γ ρ))
          ⟨ρ₀, hρ₀, mul_pos (mul_self_pos.mpr hqρ₀) (hγ.curveSpeed_pos ρ₀)⟩
      exact hpos.ne' hzero
    have hq_zero : ∀ ρ : ℝ, q ρ = 0 :=
      periodic_eq_zero_of_eq_zero_on_Icc hq_per hq_zero_Icc
    have hq_eq : q = fun _ ↦ 0 := funext hq_zero
    have hU_zero : ∀ ρ : ℝ, U ρ = 0 := by
      intro ρ
      rw [← hpde ρ]
      change -arcLengthDeriv γ q ρ = 0
      rw [hq_eq, arcLengthDeriv_def, deriv_const, smul_zero, neg_zero]
    have hdψU_zero : ∀ ρ : ℝ, deriv ψU ρ = 0 := by
      intro ρ
      have h0 : (curveSpeed γ ρ)⁻¹ * deriv ψU ρ = 0 := by
        simpa [hq_eq_mul] using hq_zero ρ
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hγ.curveSpeed_ne_zero ρ))
    have hconst : ∀ ρ : ℝ, ψU ρ = ψU 0 := fun ρ ↦
      is_const_of_deriv_eq_zero (hψU.differentiable (by norm_num)) hdψU_zero ρ 0
    have hψU0 : ψU 0 = 0 := by
      have hm := hmean
      rw [isCurveZeroMean_iff, curveIntegralDs_def] at hm
      have hrew : (fun ρ ↦ ψU ρ * curveSpeed γ ρ) = fun ρ ↦ ψU 0 * curveSpeed γ ρ := by
        ext ρ; rw [hconst ρ]
      rw [hrew, intervalIntegral.integral_const_mul, ← curveLength_def, mul_eq_zero] at hm
      exact hm.resolve_right hγ.curveLength_pos.ne'
    exact ⟨hU_zero, fun ρ ↦ (hconst ρ).trans hψU0⟩
  · rintro ⟨_, hψ0⟩
    have hψ_eq : ψU = fun _ ↦ 0 := funext hψ0
    have hq0 : arcLengthDeriv γ (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext ρ; rw [arcLengthDeriv_def, deriv_const, smul_zero]
    rw [curveHMinusOnePairing_def, hψ_eq, hq0, curveL2Inner_zero_left]

/-- Continuous Laplacian stabilization pairing
$\mathcal{D}_{\mathrm{Lap},\bm{\gamma}}(U, V) = \beta_2 \int_{\bm{\gamma}}
\partial_s U\,\partial_s V\,\mathrm{d}s$. -/
noncomputable def laplacianStabPairing (β₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (U V : ℝ → ℝ) : ℝ :=
  β₂ * curveL2Inner γ (arcLengthDeriv γ U) (arcLengthDeriv γ V)

theorem laplacianStabPairing_def (β₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U V : ℝ → ℝ) :
    laplacianStabPairing β₂ γ U V =
      β₂ * curveL2Inner γ (arcLengthDeriv γ U) (arcLengthDeriv γ V) := by rfl

theorem laplacianStabPairing_comm (β₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U V : ℝ → ℝ) :
    laplacianStabPairing β₂ γ U V = laplacianStabPairing β₂ γ V U := by
  rw [laplacianStabPairing_def, laplacianStabPairing_def, curveL2Inner_comm]

theorem laplacianStabPairing_self_nonneg {β₂ : ℝ} (hβ₂ : 0 ≤ β₂)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U : ℝ → ℝ) :
    0 ≤ laplacianStabPairing β₂ γ U U :=
  mul_nonneg hβ₂ (curveL2Inner_self_nonneg γ _)

/-- Continuous biharmonic-type stabilization pairing
$\mathcal{D}_{\mathrm{bi},\bm{\gamma}}(U, V) = \beta_4 \int_{\bm{\gamma}}
\partial_s^2 U\,\partial_s^2 V\,\mathrm{d}s$. -/
noncomputable def biharmonicStabPairing (β₄ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (U V : ℝ → ℝ) : ℝ :=
  β₄ * curveL2Inner γ (arcLengthDeriv γ (arcLengthDeriv γ U))
    (arcLengthDeriv γ (arcLengthDeriv γ V))

theorem biharmonicStabPairing_def (β₄ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U V : ℝ → ℝ) :
    biharmonicStabPairing β₄ γ U V =
      β₄ * curveL2Inner γ (arcLengthDeriv γ (arcLengthDeriv γ U))
        (arcLengthDeriv γ (arcLengthDeriv γ V)) := by rfl

theorem biharmonicStabPairing_comm (β₄ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U V : ℝ → ℝ) :
    biharmonicStabPairing β₄ γ U V = biharmonicStabPairing β₄ γ V U := by
  rw [biharmonicStabPairing_def, biharmonicStabPairing_def, curveL2Inner_comm]

theorem biharmonicStabPairing_self_nonneg {β₄ : ℝ} (hβ₄ : 0 ≤ β₄)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U : ℝ → ℝ) :
    0 ≤ biharmonicStabPairing β₄ γ U U :=
  mul_nonneg hβ₄ (curveL2Inner_self_nonneg γ _)

/-- Continuous hybrid stabilization pairing
$\mathcal{D}_{\mathrm{hyb},\bm{\gamma}}(U, V) = \beta_4 \int_{\bm{\gamma}}
\partial_s^2 U\,\partial_s^2 V\,\mathrm{d}s + \beta_2 \int_{\bm{\gamma}}
\partial_s U\,\partial_s V\,\mathrm{d}s$. -/
noncomputable def hybridStabPairing (β₄ β₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (U V : ℝ → ℝ) : ℝ :=
  biharmonicStabPairing β₄ γ U V + laplacianStabPairing β₂ γ U V

theorem hybridStabPairing_def (β₄ β₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U V : ℝ → ℝ) :
    hybridStabPairing β₄ β₂ γ U V =
      biharmonicStabPairing β₄ γ U V + laplacianStabPairing β₂ γ U V := by rfl

theorem hybridStabPairing_comm (β₄ β₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U V : ℝ → ℝ) :
    hybridStabPairing β₄ β₂ γ U V = hybridStabPairing β₄ β₂ γ V U := by
  rw [hybridStabPairing_def, hybridStabPairing_def, biharmonicStabPairing_comm,
    laplacianStabPairing_comm]

theorem hybridStabPairing_self_nonneg {β₄ β₂ : ℝ} (hβ₄ : 0 ≤ β₄) (hβ₂ : 0 ≤ β₂)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (U : ℝ → ℝ) :
    0 ≤ hybridStabPairing β₄ β₂ γ U U :=
  add_nonneg (biharmonicStabPairing_self_nonneg hβ₄ γ U)
    (laplacianStabPairing_self_nonneg hβ₂ γ U)

end ConcreteForms

/-! ### 2. Closed-Circle Analytical Reference Curve -/

section ClosedCircle

/-- Counterclockwise `1`-periodic closed circle $\bm{\gamma}_R(\rho) =
(R\cos(2\pi\rho), R\sin(2\pi\rho))$ of radius $R$ on $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$. -/
noncomputable def closedCircleCurve (R ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (2 * Real.pi * ρ), R * Real.sin (2 * Real.pi * ρ)]

theorem closedCircleCurve_def (R ρ : ℝ) :
    closedCircleCurve R ρ =
      WithLp.toLp 2 ![R * Real.cos (2 * Real.pi * ρ), R * Real.sin (2 * Real.pi * ρ)] := by rfl

private lemma closedCircleCurve_eq_basis (R : ℝ) :
    closedCircleCurve R = fun ρ ↦
      (R * Real.cos (2 * Real.pi * ρ)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (R * Real.sin (2 * Real.pi * ρ)) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext ρ i
  fin_cases i <;> simp [closedCircleCurve_def, EuclideanSpace.basisFun_apply]

/-- `closedCircleCurve R` is `1`-periodic on `ℝ`. -/
theorem periodic_closedCircleCurve (R : ℝ) :
    Function.Periodic (closedCircleCurve R) 1 := by
  intro ρ
  have hangle : 2 * Real.pi * (ρ + 1) = 2 * Real.pi * ρ + 2 * Real.pi := by ring
  ext i
  fin_cases i
  · simp [closedCircleCurve_def, hangle, Real.cos_add_two_pi]
  · simp [closedCircleCurve_def, hangle, Real.sin_add_two_pi]

/-- Derivative of `closedCircleCurve R` with respect to the periodic parameter `ρ`. -/
theorem hasDerivAt_closedCircleCurve (R ρ : ℝ) :
    HasDerivAt (closedCircleCurve R)
      (WithLp.toLp 2
        ![-(2 * Real.pi * R * Real.sin (2 * Real.pi * ρ)),
          2 * Real.pi * R * Real.cos (2 * Real.pi * ρ)]) ρ := by
  rw [closedCircleCurve_eq_basis R]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 * Real.pi)
  have hc : HasDerivAt (fun s : ℝ ↦ R * Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi * R * Real.sin (2 * Real.pi * ρ))) ρ := by
    convert (hlin.cos.const_mul R) using 1; ring
  have hs : HasDerivAt (fun s : ℝ ↦ R * Real.sin (2 * Real.pi * s))
      (2 * Real.pi * R * Real.cos (2 * Real.pi * ρ)) ρ := by
    convert (hlin.sin.const_mul R) using 1; ring
  convert (hc.smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
    (hs.smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1)) using 1
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- Parametric speed $|\partial_\rho \bm{\gamma}_R(\rho)| = 2\pi R$ for a circle of positive
radius $R > 0$. -/
theorem curveSpeed_closedCircleCurve {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    curveSpeed (closedCircleCurve R) ρ = 2 * Real.pi * R := by
  let v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2
      ![-(2 * Real.pi * R * Real.sin (2 * Real.pi * ρ)),
        2 * Real.pi * R * Real.cos (2 * Real.pi * ρ)]
  rw [curveSpeed_def, (hasDerivAt_closedCircleCurve R ρ).deriv]
  change ‖v‖ = 2 * Real.pi * R
  have hpos : 0 < 2 * Real.pi * R := by positivity
  have hnsq : ‖v‖ ^ 2 = (2 * Real.pi * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linear_combination (2 * Real.pi * R) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * ρ)
  nlinarith [norm_nonneg v]

/-- Smoothness (`C^∞`) of `closedCircleCurve R`. -/
theorem contDiff_closedCircleCurve (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (closedCircleCurve R) := by
  rw [closedCircleCurve_eq_basis R]
  have hangle : ContDiff ℝ n (fun ρ : ℝ ↦ 2 * Real.pi * ρ) := contDiff_const.mul contDiff_id
  exact ((contDiff_const.mul (Real.contDiff_cos.comp hangle)).smul contDiff_const).add
    ((contDiff_const.mul (Real.contDiff_sin.comp hangle)).smul contDiff_const)

/-- Smoothness and regularity of `closedCircleCurve R` for $R > 0$. -/
theorem isClosedRegularCurve_closedCircleCurve {R : ℝ} (hR : 0 < R) :
    IsClosedRegularCurve (closedCircleCurve R) := by
  rw [isClosedRegularCurve_iff]
  refine ⟨periodic_closedCircleCurve R, contDiff_closedCircleCurve R, fun ρ ↦ ?_⟩
  rw [← norm_pos_iff, ← curveSpeed_def, curveSpeed_closedCircleCurve hR]
  positivity

/-- Perimeter $L(\bm{\gamma}_R) = 2\pi R$ of a circle of positive radius $R > 0$. -/
theorem curveLength_closedCircleCurve {R : ℝ} (hR : 0 < R) :
    curveLength (closedCircleCurve R) = 2 * Real.pi * R := by
  rw [curveLength_def]
  simp [curveSpeed_closedCircleCurve hR]

/-- Signed curvature $\kappa = R^{-1}$ of `closedCircleCurve R` for $R > 0$. -/
theorem planarSignedCurvature_closedCircleCurve {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    EuclideanGeometry.planarSignedCurvature (closedCircleCurve R) ρ = R⁻¹ := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]
  let φ : ℝ → ℝ := fun s ↦ 2 * Real.pi * s
  have hcomp : closedCircleCurve R = c ∘ φ := by rfl
  have hφ' : HasDerivAt φ (2 * Real.pi) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 * Real.pi)
  have hφ2 : ContDiffAt ℝ 2 φ ρ := (contDiff_const.mul contDiff_id).contDiffAt
  have hc2 : ContDiffAt ℝ 2 c (φ ρ) := by
    have hc_eq : c = fun s ↦ (R * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (R * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext s i; fin_cases i <;> simp [c, EuclideanSpace.basisFun_apply]
    rw [hc_eq]
    exact (((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
      ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).smul contDiffAt_const))
  rw [hcomp,
    EuclideanGeometry.planarSignedCurvature_comp_of_pos hφ' Real.two_pi_pos hφ2 hc2]
  exact EuclideanGeometry.planarSignedCurvature_circle hR (φ ρ)

/-- Unit normal $\bm{\nu}(\rho) = (-\cos(2\pi\rho), -\sin(2\pi\rho))$ (inward normal) of
`closedCircleCurve R` for $R > 0$. -/
theorem planarUnitNormal_closedCircleCurve {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    EuclideanGeometry.planarUnitNormal (closedCircleCurve R) ρ =
      WithLp.toLp 2 ![-Real.cos (2 * Real.pi * ρ), -Real.sin (2 * Real.pi * ρ)] := by
  have hsp : curveSpeed (closedCircleCurve R) ρ = 2 * Real.pi * R :=
    curveSpeed_closedCircleCurve hR ρ
  rw [EuclideanGeometry.planarUnitNormal_def, EuclideanGeometry.planarUnitTangent_def,
    ← curveSpeed_def, hsp, (hasDerivAt_closedCircleCurve R ρ).deriv]
  have hne : 2 * Real.pi * R ≠ 0 := by positivity
  ext i
  fin_cases i
  · change (EuclideanGeometry.rot90 _) 0 = -Real.cos (2 * Real.pi * ρ)
    rw [EuclideanGeometry.rot90_apply_zero]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hne]
  · change (EuclideanGeometry.rot90 _) 1 = -Real.sin (2 * Real.pi * ρ)
    rw [EuclideanGeometry.rot90_apply_one]
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hne]

/-- Helfrich bending energy $E_{\mathrm{geom}}(\bm{\gamma}_R) = \pi R (R^{-1} - c_0)^2$ on a
circle of radius $R > 0$. -/
theorem helfrichEnergy_closedCircleCurve {R : ℝ} (hR : 0 < R) (c₀ : ℝ) :
    helfrichEnergy c₀ (closedCircleCurve R) = Real.pi * R * (R⁻¹ - c₀) ^ 2 := by
  rw [helfrichEnergy_def]
  have hcongr : (fun ρ ↦
      (EuclideanGeometry.planarSignedCurvature (closedCircleCurve R) ρ - c₀) ^ 2 *
        curveSpeed (closedCircleCurve R) ρ) =
      fun _ ↦ (R⁻¹ - c₀) ^ 2 * (2 * Real.pi * R) := by
    ext ρ
    rw [planarSignedCurvature_closedCircleCurve hR ρ, curveSpeed_closedCircleCurve hR ρ]
  rw [hcongr]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  ring

/-- Helfrich normal driving force $w_{\mathrm{g}} = \frac{1}{2} R^{-1}(R^{-2} - c_0^2)$ on a
circle of radius $R > 0$. -/
theorem helfrichNormalForce_closedCircleCurve {R : ℝ} (hR : 0 < R) (c₀ ρ : ℝ) :
    helfrichNormalForce c₀ (closedCircleCurve R) ρ =
      (1 / 2 : ℝ) * R⁻¹ * (R⁻¹ ^ 2 - c₀ ^ 2) := by
  have hκ : EuclideanGeometry.planarSignedCurvature (closedCircleCurve R) = fun _ ↦ R⁻¹ :=
    funext fun s ↦ planarSignedCurvature_closedCircleCurve hR s
  have hdκ : arcLengthDeriv (closedCircleCurve R)
      (EuclideanGeometry.planarSignedCurvature (closedCircleCurve R)) = fun _ ↦ 0 := by
    ext s
    rw [hκ, arcLengthDeriv_def, deriv_const, smul_zero]
  rw [helfrichNormalForce_def, hdκ, arcLengthDeriv_def, deriv_const, smul_zero, zero_add,
    planarSignedCurvature_closedCircleCurve hR ρ]

end ClosedCircle

end Papers.arxiv_2605_11721

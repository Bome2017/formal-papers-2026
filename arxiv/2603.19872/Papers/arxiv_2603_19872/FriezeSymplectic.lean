module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2603_19872.ContinuousFrieze
public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.FriezeReduction
public import Papers.arxiv_2603_19872.FriezeSymplecticGauge
public import Papers.arxiv_2603_19872.SymplecticCore
public import TauCeti.Geometry.Diffeomorphism.Group

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kirillov–Virasoro Symplectic Form and Continuous Limit of the Frieze Cluster 2-Form

This module formalizes Theorem `\label{thm:cfrsymp}` (`Draft5.tex`, Section 2, lines 176–180):
the space $\mathrm{Diff}_+(S^1) / \mathrm{SL}_2(\mathbb{R})$, equipped with Kirillov's symplectic
form on Hill operators $d^2 + k(x)$, is a continuous limit of the space of closed continuous
frieze patterns equipped with the cluster pre-symplectic 2-form. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* **Virasoro–Kirillov symplectic form and gauge-fixed projective log-wedge equivalence**:
  `div_double_zero_simple_zero_smooth`, `contDiff_periodic_friezeLogVar`, `hillVar`,
  `deriv_deform_hillPotential`, `hillVar_sl2Lie_eq_zero`, `kirillovVirasoroForm`,
  `kirillovCurveSymplecticForm`, `friezeLogSymplecticIntegral`,
  `friezeLogSymplecticIntegral_of_flag_gaugeFixed`, `kirillovVirasoroForm_skew`,
  `kirillovCurveSymplecticForm_skew`, `kirillovCurveSymplecticForm_self`,
  `kirillovCurveSymplecticForm_sl2_invariant`, `kirillovCurveSymplecticForm_gauge_left`,
  `kirillovCurveSymplecticForm_gauge_right`, `kirillovCurveSymplecticForm_eq_logSymplecticIntegral`,
  `kirillovCurveSymplecticForm_add_left`, `kirillovCurveSymplecticForm_smul_left`,
  `kirillovCurveSymplecticForm_add_right`, `kirillovCurveSymplecticForm_smul_right`.
* **Cluster 2-form continuous limit, moduli descent, and `Diff_+(S^1)` orbit bridge**:
  `friezeClusterDensity`, `friezeClusterSummand`, `hasDerivAt_friezeClusterSummand_zero`,
  `tendsto_friezeCluster_compact_interval`, `tendsto_friezeCluster_exhaustion_kirillov`,
  `friezeCluster_continuous_limit_eq_kirillov`, `FriezeModuliTangentPair`,
  `FriezeModuliTangentPairSetoid`, `friezeModuliTangentPairBase`, `kirillovModuliSymplecticForm`,
  `hillPotential_trigLift`, `hillPotential_reparam_trigLift`,
  `circleDiff_friezeCluster_continuous_limit_eq_kirillov`, `trigLift_kirillov_eq`,
  `trigLift_kirillov_ne_zero`.

## Source correspondence

* `Draft5.tex`, Section 2 (`\label{sect:mot}`, lines 176–180):
  Theorem `\label{thm:cfrsymp}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory intervalIntegral Matrix Set
open scoped ContDiff Manifold Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-! ### 1. Periodic Hadamard Division, Virasoro Variation & Kirillov Symplectic Form -/

/-- First-order periodic Hadamard division: if `den` is $T$-antiperiodic and strictly positive on
$(0, T)$ with simple zeros at $T \mathbb{Z}$, while `num` vanishes to order $\ge 2$ on
$T \mathbb{Z}$, then `num / den` is $C^\infty$ on all of $\mathbb{R}$ and vanishes at $0$. -/
theorem div_double_zero_simple_zero_smooth {num den : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hnum : ContDiff ℝ ∞ num) (hden : ContDiff ℝ ∞ den)
    (hpden : ∀ x, den (x + T) = -den x)
    (hden_pos : ∀ x, 0 < x → x < T → 0 < den x)
    (hden0 : den 0 = 0) (hdden0 : deriv den 0 ≠ 0)
    (hnum0 : ∀ k : ℤ, num (k * T) = 0) (hdnum0 : ∀ k : ℤ, deriv num (k * T) = 0) :
    ContDiff ℝ ∞ (fun x ↦ num x / den x) ∧ (fun x ↦ num x / den x) 0 = 0 := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x₀ ↦ ?_, by simp [hden0]⟩
  by_cases hne : den x₀ ≠ 0
  · exact hnum.contDiffAt.div hden.contDiffAt hne
  · push Not at hne
    let k : ℤ := ⌊x₀ / T⌋; let r : ℝ := x₀ - k * T
    have hr_nonneg : 0 ≤ r := by
      have hm := mul_le_mul_of_nonneg_right (Int.floor_le (x₀ / T)) hT.le
      rw [div_mul_cancel₀ _ hT.ne'] at hm; dsimp [r, k]; linarith
    have hr_lt : r < T := by
      have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x₀ / T)) hT
      rw [div_mul_cancel₀ _ hT.ne', add_one_mul] at hm; dsimp [r, k]; linarith
    have hden_r : den r = 0 := by
      have h := antiperiodic_add_int_mul hpden r k
      rw [show r + (k : ℝ) * T = x₀ by dsimp [r]; ring, hne] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (zpow_ne_zero k (by norm_num))
    have hx₀ : x₀ = k * T := by
      rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
      · dsimp [r] at hr0; linarith
      · exact False.elim ((hden_pos r hr_pos hr_lt).ne' hden_r)
    have hdden_x₀ : deriv den x₀ ≠ 0 := by
      rw [hx₀, ← zero_add ((k : ℝ) * T),
        antiperiodic_add_int_mul (deriv_antiperiodic hpden) 0 k]
      exact mul_ne_zero (zpow_ne_zero k (by norm_num)) hdden0
    let g : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv den (x₀ + t * (x - x₀))
    obtain ⟨hg_sm, hg_eq, hgx₀, _⟩ := hadamard_first_order hden hne
    let h : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv num (x₀ + t * (x - x₀))
    obtain ⟨hh_sm, hh_eq, hhx₀, _⟩ := hadamard_first_order hnum (hx₀ ▸ hnum0 k)
    have hgx₀_ne : g x₀ ≠ 0 := by
      have hgx₀' : g x₀ = deriv den x₀ := hgx₀
      rw [hgx₀']; exact hdden_x₀
    have hhx₀_eq : h x₀ = 0 := hhx₀.trans (hx₀ ▸ hdnum0 k)
    have hq_ext : ContDiffAt ℝ ∞ (fun x ↦ h x / g x) x₀ :=
      hh_sm.contDiffAt.div hg_sm.contDiffAt hgx₀_ne
    refine hq_ext.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage hg_sm.continuous).mem_nhds hgx₀_ne] with x _
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simp [hhx₀_eq, hne]
    · rw [hh_eq x, hg_eq x, mul_div_mul_left _ _ (sub_ne_zero.mpr hxx₀)]

/-- Global $C^\infty$ smoothness, $T$-periodicity, and frieze quotient identity for
$A_u(x) = u_1(x) / y_1(x)$ under planar flag normalization and gauge-fixing. -/
theorem contDiff_periodic_friezeLogVar {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hflag : IsFriezeFlagLift2 Γ)
    (hu : IsFriezeTangentVec T Γ u) (huf : IsFriezeGaugeFixed u) :
    let y₁ := fun z ↦ Γ z 1
    let Au := dirDerivLogY1 y₁ (fun z ↦ u z 1)
    (Au = fun x ↦ friezeVar Γ u (0, x) / friezeOfLift Γ (0, x)) ∧
      ContDiff ℝ ∞ Au ∧ Function.Periodic Au T ∧ Au 0 = 0 := by
  intro y₁ Au
  obtain ⟨hy₁_sm, hy₁_anti, hy₁0, hdy₁0, hy₁_pos, -⟩ := y1_props_of_isFriezeCurveLift_flag hΓ hflag
  have hu₁_sm : ContDiff ℝ ∞ (fun z ↦ u z 1) := (contDiff_pi.mp hu.contDiff) 1
  have hu₁_anti : ∀ x, u (x + T) 1 = -u x 1 := fun x ↦ congrFun (hu.antiperiodic x) 1
  have hu₁0 : u 0 1 = 0 := by simp [huf.eval_zero]
  have hdu₁0 : deriv (fun z ↦ u z 1) 0 = 0 := by
    rw [← deriv_coord2 hu.contDiff 1 0, huf.deriv_zero]; simp
  obtain ⟨hAu_sm, hAu0⟩ := div_double_zero_simple_zero_smooth hΓ.period_pos hu₁_sm hy₁_sm
    hy₁_anti hy₁_pos hy₁0 (by rw [hdy₁0]; norm_num)
    (fun k ↦ by
      rw [← zero_add ((k : ℝ) * T), antiperiodic_add_int_mul (f := fun z ↦ u z 1) hu₁_anti 0 k,
        hu₁0, mul_zero])
    (fun k ↦ by
      rw [← zero_add ((k : ℝ) * T),
        antiperiodic_add_int_mul (f := deriv fun z ↦ u z 1) (deriv_antiperiodic hu₁_anti) 0 k,
        hdu₁0, mul_zero])
  have hAu_div : Au = fun x ↦ u x 1 / y₁ x := funext (dirDerivLogY1_apply y₁ (fun z ↦ u z 1))
  have hAu_eq : Au = fun x ↦ friezeVar Γ u (0, x) / friezeOfLift Γ (0, x) := funext fun x ↦ by
    rw [hAu_div, friezeVar_slice_zero_eq_u1 hflag huf x, friezeOfLift_slice_zero_eq_y1 hflag x]
  have hAu_per : Function.Periodic Au T := fun x ↦ by
    rw [hAu_div]; dsimp only [y₁]; simp [hu₁_anti x, hy₁_anti x]
  rw [show (fun x ↦ u x 1 / Γ x 1) = Au from hAu_div.symm] at hAu_sm hAu0
  exact ⟨hAu_eq, hAu_sm, hAu_per, hAu0⟩

/-- Virasoro coadjoint variation of a Hill potential:
$\delta_\eta k(x) = \frac{1}{2}\eta'''(x) + 2 k(x) \eta'(x) + k'(x) \eta(x)$. -/
def hillVar (k η : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (deriv (deriv η)) x + 2 * k x * deriv η x + deriv k x * η x
/-- Evaluation of `hillVar`. -/
@[simp, grind =] theorem hillVar_apply (k η : ℝ → ℝ) (x : ℝ) :
    hillVar k η x =
      (1 / 2 : ℝ) * deriv (deriv (deriv η)) x + 2 * k x * deriv η x + deriv k x * η x := by rfl

private lemma virasoro_hillVar_det2 {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (x : ℝ) :
    let u := virasoroCurveVec Γ η
    det2 (deriv u x) (deriv (deriv Γ) x) + det2 (deriv Γ x) (deriv (deriv u) x) =
      hillVar (hillPotential Γ) η x := by
  intro u
  obtain ⟨hd1, hd2⟩ := virasoroCurveVec_derivs hΓ hη x
  have hΓ2 : deriv (deriv Γ) x = -(hillPotential Γ x) • Γ x := hΓ.hillEquation x
  dsimp only [u]; rw [hd1, hd2, hΓ2]
  simp only [det2_add_left, det2_sub_right, det2_smul_left, det2_smul_right, det2_self]
  rw [det2_swap (Γ x) (deriv Γ x), hΓ.det2_deriv x, hillVar_apply]; ring

/-- Genuine directional derivative of `hillPotential (γ_fam s)` at $s = 0$ along any smooth
unit-Wronskian 1-parameter family recovers the Virasoro coadjoint action `hillVar`. -/
theorem deriv_deform_hillPotential {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ)
    {γ_fam : ℝ → ℝ → Fin 2 → ℝ} (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam))
    (h0 : γ_fam 0 = Γ) (hdet : ∀ s x, det2 (γ_fam s x) (deriv (γ_fam s) x) = 1) (x : ℝ) :
    let u := fun z ↦ deriv (fun s ↦ γ_fam s z) 0
    deriv (fun s ↦ hillPotential (γ_fam s) x) 0 =
      hillVar (hillPotential Γ) (virasoroGenerator Γ u) x := by
  intro u
  obtain ⟨hu_sm, hd0, hd1, hd2⟩ := family_jet_hasDerivAt2 hγ
  have hlin : ∀ z, det2 (u z) (deriv Γ z) + det2 (Γ z) (deriv u z) = 0 := fun z ↦ by
    have hconst : HasDerivAt (fun s ↦ det2 (γ_fam s z) (deriv (γ_fam s) z)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ hdet s z)
    have hz := hconst.unique (hasDerivAt_det2 (hd0 z) (hd1 z))
    simpa [u, h0] using hz.symm
  have hu_eq : u = virasoroCurveVec Γ (virasoroGenerator Γ u) :=
    eq_virasoroCurveVec_of_linearized_det2 hΓ.contDiff hu_sm hΓ.det2_deriv hlin
  have hdet_hill : deriv (fun s ↦ hillPotential (γ_fam s) x) 0 =
      det2 (deriv u x) (deriv (deriv Γ) x) + det2 (deriv Γ x) (deriv (deriv u) x) := by
    have hd := (hasDerivAt_det2 (hd1 x) (hd2 x)).deriv
    simpa [hillPotential_apply, h0] using hd
  have hgen_sm : ContDiff ℝ ∞ (virasoroGenerator Γ u) :=
    (funext (virasoroGenerator_apply Γ u)) ▸ contDiff_det2 hΓ.contDiff hu_sm
  rw [hdet_hill]; conv_lhs => rw [hu_eq]
  exact virasoro_hillVar_det2 hΓ hgen_sm x

/-- Infinitesimal $\mathfrak{sl}_2(\mathbb{R})$ variations annihilate `hillVar`. -/
theorem hillVar_sl2Lie_eq_zero {T : ℝ} {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ)
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0) (x : ℝ) :
    hillVar (hillPotential Γ) (virasoroGenerator Γ (fun z ↦ X *ᵥ Γ z)) x = 0 := by
  let w : ℝ → Fin 2 → ℝ := fun z ↦ X *ᵥ Γ z
  have hw_sm : ContDiff ℝ ∞ w := contDiff_mulVec_const2 X hΓ.contDiff
  have hw1 : ∀ z, deriv w z = X *ᵥ deriv Γ z := fun z ↦
    deriv_mulVec_const2 X (hΓ.contDiff.differentiable (by simp) z)
  have hw2 : deriv (deriv w) x = -(hillPotential Γ x) • w x := by
    have hdΓ1 : ContDiff ℝ ∞ (deriv Γ) := by
      simpa only [Function.iterate_one] using hΓ.contDiff.iterate_deriv 1
    rw [funext hw1, deriv_mulVec_const2 X (hdΓ1.differentiable (by simp) x), hΓ.hillEquation x,
      Matrix.mulVec_smul]
  have hw_tan := isFriezeTangentVec_sl2Lie hΓ.contDiff hΓ.antiperiodic hX
  have hw_eq : w = virasoroCurveVec Γ (virasoroGenerator Γ w) :=
    (eq_virasoroCurveVec_of_isFriezeTangentVec hΓ hw_tan).2.2
  have hgen_sm : ContDiff ℝ ∞ (virasoroGenerator Γ w) :=
    (funext (virasoroGenerator_apply Γ w)) ▸ contDiff_det2 hΓ.contDiff hw_sm
  change hillVar (hillPotential Γ) (virasoroGenerator Γ w) x = 0
  rw [← virasoro_hillVar_det2 hΓ hgen_sm x, ← hw_eq, hw2, hw1 x, hΓ.hillEquation x]
  dsimp only [w]
  rw [det2_smul_right, det2_smul_right, det2_swap (X *ᵥ Γ x) (deriv Γ x),
    det2_swap (Γ x) (X *ᵥ deriv Γ x)]
  have htr := det2_mulVec_add X (Γ x) (deriv Γ x)
  rw [hX, zero_mul] at htr
  linear_combination hillPotential Γ x * htr

/-- Kirillov–Virasoro symplectic form on $T$-periodic Hill potentials and Virasoro vector fields:
$\omega_{\mathrm{Kir}}(k; \xi, \eta) = \int_0^T \xi(x) (\frac{1}{2}\eta'''(x) + 2 k(x)\eta'(x) +
k'(x)\eta(x)) \, dx$. -/
def kirillovVirasoroForm (T : ℝ) (k ξ η : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, ξ x * hillVar k η x
/-- Definitional unfolding of `kirillovVirasoroForm`. -/
theorem kirillovVirasoroForm_def (T : ℝ) (k ξ η : ℝ → ℝ) :
    kirillovVirasoroForm T k ξ η = ∫ x in (0 : ℝ)..T, ξ x * hillVar k η x := by rfl

/-- Kirillov–Virasoro symplectic form evaluated on unimodular tangent vectors along a planar lift
$\Gamma$. -/
def kirillovCurveSymplecticForm (T : ℝ) (Γ u v : ℝ → Fin 2 → ℝ) : ℝ :=
  kirillovVirasoroForm T (hillPotential Γ) (virasoroGenerator Γ u) (virasoroGenerator Γ v)
/-- Definitional unfolding of `kirillovCurveSymplecticForm`. -/
theorem kirillovCurveSymplecticForm_def (T : ℝ) (Γ u v : ℝ → Fin 2 → ℝ) :
    kirillovCurveSymplecticForm T Γ u v =
      kirillovVirasoroForm T (hillPotential Γ) (virasoroGenerator Γ u)
        (virasoroGenerator Γ v) := by rfl

/-- Gauge-fixed projective log-wedge symplectic integral along $x = 0$:
$-\int_0^T (A_{u_n}(x) A_{v_n}'(x) - A_{v_n}(x) A_{u_n}'(x)) \, dx$. -/
def friezeLogSymplecticIntegral (T : ℝ) (Γ u v : ℝ → Fin 2 → ℝ) : ℝ :=
  let g₀ := friezeFlagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x;
  let un := friezeGaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ u x);
  let vn := friezeGaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ v x);
  let y₁ := fun x ↦ Γn x 1;
  let Au := dirDerivLogY1 y₁ (fun x ↦ un x 1);
  let Av := dirDerivLogY1 y₁ (fun x ↦ vn x 1);
  -(∫ x in (0 : ℝ)..T, (Au x * deriv Av x - Av x * deriv Au x))

/-- Definitional unfolding of `friezeLogSymplecticIntegral`. -/
theorem friezeLogSymplecticIntegral_def (T : ℝ) (Γ u v : ℝ → Fin 2 → ℝ) :
    friezeLogSymplecticIntegral T Γ u v =
      let g₀ := friezeFlagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x;
      let un := friezeGaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ u x);
      let vn := friezeGaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ v x);
      let y₁ := fun x ↦ Γn x 1;
      let Au := dirDerivLogY1 y₁ (fun x ↦ un x 1);
      let Av := dirDerivLogY1 y₁ (fun x ↦ vn x 1);
      -(∫ x in (0 : ℝ)..T, (Au x * deriv Av x - Av x * deriv Au x)) := by rfl

/-- Under planar flag normalization and gauge-fixing, `friezeLogSymplecticIntegral` reduces
directly to $-\int_0^T (A_u A_v' - A_v A_u') \, dx$. -/
theorem friezeLogSymplecticIntegral_of_flag_gaugeFixed (T : ℝ) {Γ u v : ℝ → Fin 2 → ℝ}
    (hflag : IsFriezeFlagLift2 Γ) (huf : IsFriezeGaugeFixed u) (hvf : IsFriezeGaugeFixed v) :
    let y₁ := fun x ↦ Γ x 1
    let Au := dirDerivLogY1 y₁ (fun x ↦ u x 1)
    let Av := dirDerivLogY1 y₁ (fun x ↦ v x 1)
    friezeLogSymplecticIntegral T Γ u v =
      -∫ x in (0 : ℝ)..T, (Au x * deriv Av x - Av x * deriv Au x) := by
  intro y₁ Au Av; rw [friezeLogSymplecticIntegral_def]; dsimp only
  rw [friezeFlagNormMatrix_of_isFriezeFlagLift2 hflag]; simp only [one_mulVec]
  rw [friezeGaugeFixTangentVec_eq_self huf, friezeGaugeFixTangentVec_eq_self hvf]

/-- Skew-symmetry of `kirillovVirasoroForm` on $C^\infty$ $T$-periodic functions. -/
theorem kirillovVirasoroForm_skew {T : ℝ} {k ξ η : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η)
    (hpk : Function.Periodic k T) (hpξ : Function.Periodic ξ T)
    (hpη : Function.Periodic η T) :
    kirillovVirasoroForm T k η ξ = -kirillovVirasoroForm T k ξ η := by
  have p0 : ∀ {f : ℝ → ℝ}, Function.Periodic f T → f T = f 0 := fun hf ↦ by simpa using hf 0
  have h1 := integral_mul_deriv_eq_neg_of_periodic_endpoints (hξ.of_le (by simp))
    ((hη.iterate_deriv 2).of_le (by simp)) (p0 hpξ)
    (p0 (periodic_deriv_scalar (periodic_deriv_scalar hpη)))
  have h2 := integral_mul_deriv_eq_neg_of_periodic_endpoints
    ((hξ.iterate_deriv 1).of_le (by simp)) ((hη.iterate_deriv 1).of_le (by simp))
    (p0 (periodic_deriv_scalar hpξ)) (p0 (periodic_deriv_scalar hpη))
  have h3 := integral_mul_deriv_eq_neg_of_periodic_endpoints
    ((hξ.iterate_deriv 2).of_le (by simp)) (hη.of_le (by simp))
    (p0 (periodic_deriv_scalar (periodic_deriv_scalar hpξ))) (p0 hpη)
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h1 h2 h3
  have hk_int : (∫ x in (0 : ℝ)..T, k x * (ξ x * deriv η x)) =
      -(∫ x in (0 : ℝ)..T, (deriv k x * ξ x + k x * deriv ξ x) * η x) := by
    have hkξ : ContDiff ℝ 1 (fun x ↦ k x * ξ x) := (hk.mul hξ).of_le (by simp)
    have hhkξT : k T * ξ T = k 0 * ξ 0 := by rw [p0 hpk, p0 hpξ]
    have hd_prod : deriv (fun x ↦ k x * ξ x) = fun x ↦ deriv k x * ξ x + k x * deriv ξ x :=
      funext fun x ↦ ((hk.differentiable (by simp) x).hasDerivAt.fun_mul
        (hξ.differentiable (by simp) x).hasDerivAt).deriv
    have h := integral_mul_deriv_eq_neg_of_periodic_endpoints hkξ (hη.of_le (by simp)) hhkξT
      (p0 hpη)
    rw [hd_prod] at h; simpa only [mul_assoc] using h
  have hd_cont : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Continuous (deriv f) := fun {f} hf ↦
    (by simpa only [Function.iterate_one] using hf.iterate_deriv 1 :
      ContDiff ℝ ∞ (deriv f)).continuous
  have hd3_cont : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Continuous (deriv (deriv (deriv f))) :=
    fun {f} hf ↦ (by simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      hf.iterate_deriv 3 : ContDiff ℝ ∞ (deriv (deriv (deriv f)))).continuous
  have ci1 : IntervalIntegrable (fun x ↦ ξ x * deriv (deriv (deriv η)) x) volume 0 T :=
    (hξ.continuous.mul (hd3_cont hη)).intervalIntegrable 0 T
  have ci2 : IntervalIntegrable (fun x ↦ k x * ξ x * deriv η x) volume 0 T :=
    ((hk.continuous.mul hξ.continuous).mul (hd_cont hη)).intervalIntegrable 0 T
  have ci3 : IntervalIntegrable (fun x ↦ deriv k x * ξ x * η x) volume 0 T :=
    (((hd_cont hk).mul hξ.continuous).mul hη.continuous).intervalIntegrable 0 T
  have ci4 : IntervalIntegrable (fun x ↦ η x * deriv (deriv (deriv ξ)) x) volume 0 T :=
    (hη.continuous.mul (hd3_cont hξ)).intervalIntegrable 0 T
  have ci5 : IntervalIntegrable (fun x ↦ k x * η x * deriv ξ x) volume 0 T :=
    ((hk.continuous.mul hη.continuous).mul (hd_cont hξ)).intervalIntegrable 0 T
  have ci6 : IntervalIntegrable (fun x ↦ deriv k x * η x * ξ x) volume 0 T :=
    (((hd_cont hk).mul hη.continuous).mul hξ.continuous).intervalIntegrable 0 T
  have hlhs : kirillovVirasoroForm T k ξ η =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..T, ξ x * deriv (deriv (deriv η)) x) +
        2 * (∫ x in (0 : ℝ)..T, k x * ξ x * deriv η x) +
        (∫ x in (0 : ℝ)..T, deriv k x * ξ x * η x) := by
    rw [kirillovVirasoroForm_def, show (fun x ↦ ξ x * hillVar k η x) = fun x ↦
        (1 / 2 : ℝ) * (ξ x * deriv (deriv (deriv η)) x) +
          2 * (k x * ξ x * deriv η x) + deriv k x * ξ x * η x from funext fun x ↦ by
        rw [hillVar_apply]; ring,
      intervalIntegral.integral_add ((ci1.const_mul _).add (ci2.const_mul _)) ci3,
      intervalIntegral.integral_add (ci1.const_mul _) (ci2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hrhs : kirillovVirasoroForm T k η ξ =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..T, η x * deriv (deriv (deriv ξ)) x) +
        2 * (∫ x in (0 : ℝ)..T, k x * η x * deriv ξ x) +
        (∫ x in (0 : ℝ)..T, deriv k x * η x * ξ x) := by
    rw [kirillovVirasoroForm_def, show (fun x ↦ η x * hillVar k ξ x) = fun x ↦
        (1 / 2 : ℝ) * (η x * deriv (deriv (deriv ξ)) x) +
          2 * (k x * η x * deriv ξ x) + deriv k x * η x * ξ x from funext fun x ↦ by
        rw [hillVar_apply]; ring,
      intervalIntegral.integral_add ((ci4.const_mul _).add (ci5.const_mul _)) ci6,
      intervalIntegral.integral_add (ci4.const_mul _) (ci5.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hmid : (∫ x in (0 : ℝ)..T, (deriv k x * ξ x + k x * deriv ξ x) * η x) =
      (∫ x in (0 : ℝ)..T, deriv k x * η x * ξ x) + (∫ x in (0 : ℝ)..T, k x * η x * deriv ξ x) := by
    rw [show (fun x ↦ (deriv k x * ξ x + k x * deriv ξ x) * η x) =
        fun x ↦ deriv k x * η x * ξ x + k x * η x * deriv ξ x from funext fun x ↦ by ring,
      intervalIntegral.integral_add ci6 ci5]
  have hflip : (∫ x in (0 : ℝ)..T, deriv (deriv (deriv ξ)) x * η x) =
      ∫ x in (0 : ℝ)..T, η x * deriv (deriv (deriv ξ)) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hflip2 : (∫ x in (0 : ℝ)..T, k x * (ξ x * deriv η x)) =
      ∫ x in (0 : ℝ)..T, k x * ξ x * deriv η x :=
    intervalIntegral.integral_congr fun x _ ↦ (mul_assoc _ _ _).symm
  have hflip3 : (∫ x in (0 : ℝ)..T, deriv k x * ξ x * η x) =
      ∫ x in (0 : ℝ)..T, deriv k x * η x * ξ x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hlhs, hrhs]; linarith [h1, h2, h3, hk_int, hmid, hflip, hflip2, hflip3]

/-- Skew-symmetry of `kirillovCurveSymplecticForm` on planar unimodular tangent vectors. -/
theorem kirillovCurveSymplecticForm_skew {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u)
    (hv : IsFriezeTangentVec T Γ v) :
    kirillovCurveSymplecticForm T Γ v u = -kirillovCurveSymplecticForm T Γ u v := by
  obtain ⟨hξ_sm, hξ_per, -⟩ := eq_virasoroCurveVec_of_isFriezeTangentVec hΓ hu
  obtain ⟨hη_sm, hη_per, -⟩ := eq_virasoroCurveVec_of_isFriezeTangentVec hΓ hv
  exact kirillovVirasoroForm_skew (contDiff_hillPotential hΓ.contDiff) hξ_sm hη_sm
    (periodic_hillPotential hΓ) hξ_per hη_per

/-- Alternating property of `kirillovCurveSymplecticForm`: $\omega_{\mathrm{Kir}}(u, u) = 0$. -/
theorem kirillovCurveSymplecticForm_self {T : ℝ} {Γ u : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u) :
    kirillovCurveSymplecticForm T Γ u u = 0 := by
  linarith [kirillovCurveSymplecticForm_skew hΓ hu hu]

/-- $\mathrm{SL}_2(\mathbb{R})$ invariance of `kirillovCurveSymplecticForm`. -/
theorem kirillovCurveSymplecticForm_sl2_invariant (g : SL(2, ℝ)) (T : ℝ)
    {Γ : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ) (u v : ℝ → Fin 2 → ℝ) :
    kirillovCurveSymplecticForm T (fun x ↦ g • Γ x) (fun x ↦ g • u x) (fun x ↦ g • v x) =
      kirillovCurveSymplecticForm T Γ u v := by
  rw [kirillovCurveSymplecticForm_def, kirillovCurveSymplecticForm_def,
    virasoroGenerator_sl2_invariant, virasoroGenerator_sl2_invariant]
  congr 1; funext x; exact hillPotential_sl2_smul g hΓ.contDiff x

/-- Right $\mathfrak{sl}_2(\mathbb{R})$ gauge invariance of `kirillovCurveSymplecticForm`. -/
theorem kirillovCurveSymplecticForm_gauge_right {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hv : IsFriezeTangentVec T Γ v)
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0) :
    kirillovCurveSymplecticForm T Γ u (fun x ↦ v x + X *ᵥ Γ x) =
      kirillovCurveSymplecticForm T Γ u v := by
  rw [kirillovCurveSymplecticForm_def, kirillovCurveSymplecticForm_def]
  have hgen : virasoroGenerator Γ (fun x ↦ v x + X *ᵥ Γ x) =
      virasoroGenerator Γ v + virasoroGenerator Γ (fun x ↦ X *ᵥ Γ x) := funext fun x ↦ by
    rw [virasoroGenerator_apply, Pi.add_apply, virasoroGenerator_apply, virasoroGenerator_apply,
      det2_add_right]
  have hv_eq : virasoroGenerator Γ v = fun t ↦ det2 (Γ t) (v t) :=
    funext (virasoroGenerator_apply Γ v)
  have hw_eq : virasoroGenerator Γ (fun z ↦ X *ᵥ Γ z) = fun t ↦ det2 (Γ t) (X *ᵥ Γ t) :=
    funext (virasoroGenerator_apply Γ (fun z ↦ X *ᵥ Γ z))
  have hlin : hillVar (hillPotential Γ) (virasoroGenerator Γ v +
        virasoroGenerator Γ (fun x ↦ X *ᵥ Γ x)) =
      hillVar (hillPotential Γ) (virasoroGenerator Γ v) := funext fun x ↦ by
    have hv_sm : ContDiff ℝ ∞ (virasoroGenerator Γ v) :=
      hv_eq ▸ contDiff_det2 hΓ.contDiff hv.contDiff
    have hw_sm : ContDiff ℝ ∞ (virasoroGenerator Γ (fun z ↦ X *ᵥ Γ z)) :=
      hw_eq ▸ contDiff_det2 hΓ.contDiff (contDiff_mulVec_const2 X hΓ.contDiff)
    have h1 : ∀ f₁ f₂ : ℝ → ℝ, ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
        deriv (f₁ + f₂) = deriv f₁ + deriv f₂ := fun f₁ f₂ hf₁ hf₂ ↦ funext fun t ↦
      deriv_add (hf₁.differentiable (by simp) t) (hf₂.differentiable (by simp) t)
    have d1 := h1 _ _ hv_sm hw_sm
    have d2 := h1 _ _ (hv_sm.iterate_deriv 1) (hw_sm.iterate_deriv 1)
    have d3 := h1 _ _ (hv_sm.iterate_deriv 2) (hw_sm.iterate_deriv 2)
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at d2 d3
    have hz := hillVar_sl2Lie_eq_zero hΓ hX x
    simp only [hillVar_apply] at hz ⊢
    rw [d1, d2, d3]; simp only [Pi.add_apply]; linarith
  rw [kirillovVirasoroForm_def, kirillovVirasoroForm_def, hgen, hlin]

/-- Left $\mathfrak{sl}_2(\mathbb{R})$ gauge invariance of `kirillovCurveSymplecticForm`. -/
theorem kirillovCurveSymplecticForm_gauge_left {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u)
    (hv : IsFriezeTangentVec T Γ v) {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.trace = 0) :
    kirillovCurveSymplecticForm T Γ (fun x ↦ u x + X *ᵥ Γ x) v =
      kirillovCurveSymplecticForm T Γ u v := by
  have huX : IsFriezeTangentVec T Γ (fun x ↦ u x + X *ᵥ Γ x) :=
    hu.add (isFriezeTangentVec_sl2Lie hΓ.contDiff hΓ.antiperiodic hX)
  rw [← neg_neg (kirillovCurveSymplecticForm T Γ (fun x ↦ u x + X *ᵥ Γ x) v),
    ← kirillovCurveSymplecticForm_skew hΓ huX hv,
    kirillovCurveSymplecticForm_gauge_right hΓ hu hX,
    kirillovCurveSymplecticForm_skew hΓ hu hv, neg_neg]

private lemma kirillovCurveSymplecticForm_eq_logSymplecticIntegral_of_flag_gaugeFixed
    {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ} (hΓ : IsFriezeCurveLift T Γ)
    (hflag : IsFriezeFlagLift2 Γ) (hu : IsFriezeTangentVec T Γ u)
    (hv : IsFriezeTangentVec T Γ v) (huf : IsFriezeGaugeFixed u)
    (hvf : IsFriezeGaugeFixed v) :
    kirillovCurveSymplecticForm T Γ u v = friezeLogSymplecticIntegral T Γ u v := by
  obtain ⟨hξ_sm, hξ_per, hu_eq⟩ := eq_virasoroCurveVec_of_isFriezeTangentVec hΓ hu
  obtain ⟨hη_sm, hη_per, hv_eq⟩ := eq_virasoroCurveVec_of_isFriezeTangentVec hΓ hv
  let ξ := virasoroGenerator Γ u; let η := virasoroGenerator Γ v
  have ⟨hξ0, hdξ0, hddξ0⟩ := (isFriezeGaugeFixed_virasoroCurveVec_iff hΓ hξ_sm).mp (hu_eq ▸ huf)
  have ⟨hη0, hdη0, hddη0⟩ := (isFriezeGaugeFixed_virasoroCurveVec_iff hΓ hη_sm).mp (hv_eq ▸ hvf)
  obtain ⟨hy₁_sm, hy₁_anti, hy₁0, hdy₁0, hy₁_pos, hy₁_ode⟩ :=
    y1_props_of_isFriezeCurveLift_flag hΓ hflag
  let y₁ : ℝ → ℝ := fun x ↦ Γ x 1; let k : ℝ → ℝ := hillPotential Γ
  have hk_sm : ContDiff ℝ ∞ k := contDiff_hillPotential hΓ.contDiff
  let Au : ℝ → ℝ := dirDerivLogY1 y₁ (fun x ↦ u x 1)
  let Av : ℝ → ℝ := dirDerivLogY1 y₁ (fun x ↦ v x 1)
  obtain ⟨-, hAu_sm, hAu_per, -⟩ := contDiff_periodic_friezeLogVar hΓ hflag hu huf
  obtain ⟨-, hAv_sm, hAv_per, -⟩ := contDiff_periodic_friezeLogVar hΓ hflag hv hvf
  let num : ℝ → ℝ := fun x ↦ ξ x * deriv η x - η x * deriv ξ x
  have hnum_sm : ContDiff ℝ ∞ num :=
    (hξ_sm.mul (hη_sm.iterate_deriv 1)).sub (hη_sm.mul (hξ_sm.iterate_deriv 1))
  have hnum_per : Function.Periodic num T := fun x ↦ by
    dsimp [num, ξ, η]
    rw [hξ_per x, hη_per x, periodic_deriv_scalar hξ_per x, periodic_deriv_scalar hη_per x]
  have hdnum : deriv num = fun x ↦ ξ x * deriv (deriv η) x - η x * deriv (deriv ξ) x :=
    funext fun x ↦ by
      have hd := ((hξ_sm.differentiable (by simp) x).hasDerivAt.fun_mul
        ((hη_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt).fun_sub
        ((hη_sm.differentiable (by simp) x).hasDerivAt.fun_mul
        ((hξ_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt)
      simp only [Function.iterate_one] at hd
      change deriv (fun t ↦ ξ t * deriv η t - η t * deriv ξ t) x = _
      rw [hd.deriv]; dsimp only [ξ, η]; ring
  obtain ⟨hq_sm, -⟩ := div_double_zero_simple_zero_smooth hΓ.period_pos hnum_sm hy₁_sm
    hy₁_anti hy₁_pos hy₁0 (by rw [hdy₁0]; norm_num)
    (fun m ↦ by
      rw [hnum_per.int_mul_eq m]; dsimp only [num, ξ, η]; rw [hξ0, hη0]; ring)
    (fun m ↦ by
      rw [hdnum]; dsimp only [ξ, η]
      rw [hξ_per.int_mul_eq m, hη_per.int_mul_eq m,
        (periodic_deriv_scalar (periodic_deriv_scalar hξ_per)).int_mul_eq m,
        (periodic_deriv_scalar (periodic_deriv_scalar hη_per)).int_mul_eq m, hξ0, hη0]; ring)
  let q : ℝ → ℝ := fun x ↦ num x / y₁ x
  let Φ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * q x * deriv y₁ x - k x * ξ x * η x -
    (1 / 2 : ℝ) * ξ x * deriv (deriv η) x + (1 / 4 : ℝ) * deriv ξ x * deriv η x
  have hdy₁_sm : ContDiff ℝ ∞ (deriv y₁) := by
    simpa only [Function.iterate_one] using hy₁_sm.iterate_deriv 1
  have hdξ_sm : ContDiff ℝ ∞ (deriv ξ) := by
    simpa only [Function.iterate_one] using hξ_sm.iterate_deriv 1
  have hdη_sm : ContDiff ℝ ∞ (deriv η) := by
    simpa only [Function.iterate_one] using hη_sm.iterate_deriv 1
  have hddη_sm : ContDiff ℝ ∞ (deriv (deriv η)) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      hη_sm.iterate_deriv 2
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    ((((((contDiff_const (c := (1 / 2 : ℝ))).mul hq_sm).mul hdy₁_sm).sub
        ((hk_sm.mul hξ_sm).mul hη_sm)).sub
      (((contDiff_const (c := (1 / 2 : ℝ))).mul hξ_sm).mul hddη_sm)).add
      (((contDiff_const (c := (1 / 4 : ℝ))).mul hdξ_sm).mul hdη_sm))
  have hΦ_per : Function.Periodic Φ T := fun x ↦ by
    dsimp only [Φ, q, y₁, k, ξ, η]
    have hy1_sh : Γ (x + T) 1 = -Γ x 1 := hy₁_anti x
    rw [show num (x + T) / Γ (x + T) 1 = -(num x / Γ x 1) by
        rw [hnum_per x, hy1_sh, div_neg],
      deriv_antiperiodic hy₁_anti x, periodic_hillPotential hΓ x, hξ_per x, hη_per x,
      periodic_deriv_scalar hξ_per x, periodic_deriv_scalar hη_per x,
      periodic_deriv_scalar (periodic_deriv_scalar hη_per) x]
    ring
  let R : ℝ → ℝ := fun x ↦
    -(Au x * deriv Av x - Av x * deriv Au x) - ξ x * hillVar k η x
  have hpt : ∀ x, 0 < x → x < T → deriv Φ x = R x := fun x hx0 hxT ↦ by
    have hyx : y₁ x ≠ 0 := (hy₁_pos x hx0 hxT).ne'
    let μ : ℝ := deriv y₁ x / y₁ x
    have hμ_d : HasDerivAt (fun t ↦ deriv y₁ t / y₁ t) (-k x - μ ^ 2) x := by
      have d_num : HasDerivAt (deriv y₁) (-k x * y₁ x) x := by
        rw [← hy₁_ode x]; exact ((hy₁_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt
      have d_den : HasDerivAt y₁ (deriv y₁ x) x := (hy₁_sm.differentiable (by simp) x).hasDerivAt
      convert d_num.fun_div d_den hyx using 1; dsimp [μ]; field_simp [hyx]
    have hqy_ev : (fun t ↦ q t * deriv y₁ t) =ᶠ[𝓝 x]
        fun t ↦ num t * (deriv y₁ t / y₁ t) := by
      filter_upwards [(isOpen_ne.preimage hy₁_sm.continuous).mem_nhds hyx] with t ht
      dsimp [q]; field_simp [ht]
    have hqy_d : HasDerivAt (fun t ↦ q t * deriv y₁ t)
        (deriv num x * μ + num x * (-k x - μ ^ 2)) x :=
      ((hnum_sm.differentiable (by simp) x).hasDerivAt.fun_mul hμ_d).congr_of_eventuallyEq hqy_ev
    have hΦ_eq : Φ = fun t ↦ (1 / 2 : ℝ) * (q t * deriv y₁ t) - k t * ξ t * η t -
        ((1 / 2 : ℝ) * ξ t) * deriv (deriv η) t + ((1 / 4 : ℝ) * deriv ξ t) * deriv η t :=
      funext fun t ↦ by dsimp only [Φ]; ring
    have hΦ_d : deriv Φ x = (1 / 2 : ℝ) * (deriv num x * μ + num x * (-k x - μ ^ 2)) -
        ((deriv k x * ξ x + k x * deriv ξ x) * η x + k x * ξ x * deriv η x) -
        ((1 / 2 : ℝ) * deriv ξ x * deriv (deriv η) x +
          (1 / 2 : ℝ) * ξ x * deriv (deriv (deriv η)) x) +
        ((1 / 4 : ℝ) * deriv (deriv ξ) x * deriv η x +
          (1 / 4 : ℝ) * deriv ξ x * deriv (deriv η) x) := by
      rw [hΦ_eq]
      have hd := ((((hqy_d.const_mul (1 / 2 : ℝ)).fun_sub
        (((hk_sm.differentiable (by simp) x).hasDerivAt.fun_mul
          (hξ_sm.differentiable (by simp) x).hasDerivAt).fun_mul
          (hη_sm.differentiable (by simp) x).hasDerivAt)).fun_sub
        (((hξ_sm.differentiable (by simp) x).hasDerivAt.const_mul (1 / 2 : ℝ)).fun_mul
          (hddη_sm.differentiable (by simp) x).hasDerivAt)).fun_add
        (((hdξ_sm.differentiable (by simp) x).hasDerivAt.const_mul (1 / 4 : ℝ)).fun_mul
          (hdη_sm.differentiable (by simp) x).hasDerivAt)).deriv
      exact hd.trans (by ring)
    have hAu_ev : Au =ᶠ[𝓝 x] fun t ↦ ξ t * (deriv y₁ t / y₁ t) - (1 / 2 : ℝ) * deriv ξ t := by
      filter_upwards [(isOpen_ne.preimage hy₁_sm.continuous).mem_nhds hyx] with t ht
      have hyt : y₁ t ≠ 0 := ht
      have hut : u t 1 = ξ t * deriv y₁ t - (1 / 2 : ℝ) * deriv ξ t * y₁ t := by
        have hx' := congrFun (congrFun hu_eq t) 1
        rw [virasoroCurveVec_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, deriv_coord2 hΓ.contDiff 1 t] at hx'
        simpa only [ξ, y₁] using hx'
      dsimp [Au]; rw [dirDerivLogY1_apply, hut]; field_simp [hyt]
    have hAv_ev : Av =ᶠ[𝓝 x] fun t ↦ η t * (deriv y₁ t / y₁ t) - (1 / 2 : ℝ) * deriv η t := by
      filter_upwards [(isOpen_ne.preimage hy₁_sm.continuous).mem_nhds hyx] with t ht
      have hyt : y₁ t ≠ 0 := ht
      have hvt : v t 1 = η t * deriv y₁ t - (1 / 2 : ℝ) * deriv η t * y₁ t := by
        have hx' := congrFun (congrFun hv_eq t) 1
        rw [virasoroCurveVec_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, deriv_coord2 hΓ.contDiff 1 t] at hx'
        simpa only [η, y₁] using hx'
      dsimp [Av]; rw [dirDerivLogY1_apply, hvt]; field_simp [hyt]
    have hAu_x : Au x = ξ x * μ - (1 / 2 : ℝ) * deriv ξ x := hAu_ev.eq_of_nhds
    have hAv_x : Av x = η x * μ - (1 / 2 : ℝ) * deriv η x := hAv_ev.eq_of_nhds
    have hdAu_x : deriv Au x =
        deriv ξ x * μ + ξ x * (-k x - μ ^ 2) - (1 / 2 : ℝ) * deriv (deriv ξ) x := by
      rw [hAu_ev.deriv_eq]
      exact (((((hξ_sm.differentiable (by simp) x).hasDerivAt).fun_mul hμ_d).fun_sub
        (((hξ_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt.const_mul
          (1 / 2 : ℝ))).deriv)
    have hdAv_x : deriv Av x =
        deriv η x * μ + η x * (-k x - μ ^ 2) - (1 / 2 : ℝ) * deriv (deriv η) x := by
      rw [hAv_ev.deriv_eq]
      exact (((((hη_sm.differentiable (by simp) x).hasDerivAt).fun_mul hμ_d).fun_sub
        (((hη_sm.iterate_deriv 1).differentiable (by simp) x).hasDerivAt.const_mul
          (1 / 2 : ℝ))).deriv)
    rw [hΦ_d]; dsimp only [R]; rw [hAu_x, hAv_x, hdAu_x, hdAv_x, hillVar_apply, hdnum]
    dsimp [num]; ring
  have hftc : (∫ x in (0 : ℝ)..T, deriv Φ x) = 0 := by
    have hΦT : Φ T = Φ 0 := by simpa using hΦ_per 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hΦ_sm.differentiable (by simp) x).hasDerivAt)
      ((hΦ_sm.iterate_deriv 1).continuous.intervalIntegrable 0 T), hΦT, sub_self]
  have hint_eq : (∫ x in (0 : ℝ)..T, deriv Φ x) = ∫ x in (0 : ℝ)..T, R x :=
    intervalIntegral.integral_congr_uIoo fun x hx ↦ by
      rw [Set.uIoo_of_le hΓ.period_pos.le] at hx; exact hpt x hx.1 hx.2
  rw [hint_eq] at hftc
  have ci_A : IntervalIntegrable (fun x ↦ -(Au x * deriv Av x - Av x * deriv Au x)) volume 0 T :=
    (((hAu_sm.continuous.mul (hAv_sm.iterate_deriv 1).continuous).sub
      (hAv_sm.continuous.mul (hAu_sm.iterate_deriv 1).continuous)).neg).intervalIntegrable 0 T
  have hdddη_sm : ContDiff ℝ ∞ (deriv (deriv (deriv η))) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
      hη_sm.iterate_deriv 3
  have hdk_sm : ContDiff ℝ ∞ (deriv k) := by
    simpa only [Function.iterate_one] using hk_sm.iterate_deriv 1
  have ci_K : IntervalIntegrable (fun x ↦ ξ x * hillVar k η x) volume 0 T := by
    have hhvar : ContDiff ℝ ∞ (hillVar k η) :=
      ((contDiff_const.mul hdddη_sm).add ((contDiff_const.mul hk_sm).mul hdη_sm)).add
        (hdk_sm.mul hη_sm)
    exact (hξ_sm.continuous.mul hhvar.continuous).intervalIntegrable 0 T
  rw [show R = fun x ↦ -(Au x * deriv Av x - Av x * deriv Au x) - ξ x * hillVar k η x from rfl,
    intervalIntegral.integral_sub ci_A ci_K] at hftc
  rw [kirillovCurveSymplecticForm_def, kirillovVirasoroForm_def,
    friezeLogSymplecticIntegral_of_flag_gaugeFixed T hflag huf hvf,
    ← intervalIntegral.integral_neg]
  change (∫ x in (0 : ℝ)..T, ξ x * hillVar k η x) =
    ∫ x in (0 : ℝ)..T, -(Au x * deriv Av x - Av x * deriv Au x)
  linarith

/-- **Master Equivalence**: For ANY `IsFriezeCurveLift T Γ` and any planar unimodular tangent
vectors `u, v`, the Virasoro–Kirillov symplectic form equals the gauge-fixed projective
log-wedge integral `friezeLogSymplecticIntegral T Γ u v`. -/
theorem kirillovCurveSymplecticForm_eq_logSymplecticIntegral {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u)
    (hv : IsFriezeTangentVec T Γ v) :
    kirillovCurveSymplecticForm T Γ u v = friezeLogSymplecticIntegral T Γ u v := by
  let g := friezeFlagNormSL2 hΓ
  let Γn := fun x ↦ g • Γ x; let gu := fun x ↦ g • u x; let gv := fun x ↦ g • v x
  let un := friezeGaugeFixTangentVec Γn gu; let vn := friezeGaugeFixTangentVec Γn gv
  have hΓn : IsFriezeCurveLift T Γn := hΓ.sl2_smul g
  have hflagn : IsFriezeFlagLift2 Γn := isFriezeFlagLift2_friezeFlagNormSL2 hΓ
  have hgu : IsFriezeTangentVec T Γn gu := hu.sl2_smul g
  have hgv : IsFriezeTangentVec T Γn gv := hv.sl2_smul g
  have hun : IsFriezeTangentVec T Γn un := isFriezeTangentVec_friezeGaugeFixTangentVec hΓn hgu
  have hvn : IsFriezeTangentVec T Γn vn := isFriezeTangentVec_friezeGaugeFixTangentVec hΓn hgv
  have hun_f : IsFriezeGaugeFixed un := isFriezeGaugeFixed_friezeGaugeFixTangentVec hΓn hgu.contDiff
  have hvn_f : IsFriezeGaugeFixed vn := isFriezeGaugeFixed_friezeGaugeFixTangentVec hΓn hgv.contDiff
  have hK1 : kirillovCurveSymplecticForm T Γ u v = kirillovCurveSymplecticForm T Γn gu gv :=
    (kirillovCurveSymplecticForm_sl2_invariant g T hΓ u v).symm
  have hK2 : kirillovCurveSymplecticForm T Γn gu gv = kirillovCurveSymplecticForm T Γn un vn := by
    let X := friezeGaugeFixMatrix Γn gu; let Y := friezeGaugeFixMatrix Γn gv
    have hX : (-X).trace = 0 := by rw [Matrix.trace_neg, friezeGaugeFixMatrix_trace_eq_zero hΓn hgu,
      neg_zero]
    have hY : (-Y).trace = 0 := by rw [Matrix.trace_neg, friezeGaugeFixMatrix_trace_eq_zero hΓn hgv,
      neg_zero]
    have hun_eq : un = fun x ↦ gu x + (-X) *ᵥ Γn x := funext fun x ↦ by
      simp [un, X, friezeGaugeFixTangentVec_apply, neg_mulVec, sub_eq_add_neg]
    have hvn_eq : vn = fun x ↦ gv x + (-Y) *ᵥ Γn x := funext fun x ↦ by
      simp [vn, Y, friezeGaugeFixTangentVec_apply, neg_mulVec, sub_eq_add_neg]
    rw [hun_eq, hvn_eq, kirillovCurveSymplecticForm_gauge_right hΓn hgv hY,
      kirillovCurveSymplecticForm_gauge_left hΓn hgu hgv hX]
  have hΓn_eq : Γn = fun x ↦ friezeFlagNormMatrix Γ *ᵥ Γ x := funext fun x ↦ by
    dsimp [Γn]
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_friezeFlagNormSL2]
  have hgu_eq : gu = fun x ↦ friezeFlagNormMatrix Γ *ᵥ u x := funext fun x ↦ by
    dsimp [gu]
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_friezeFlagNormSL2]
  have hgv_eq : gv = fun x ↦ friezeFlagNormMatrix Γ *ᵥ v x := funext fun x ↦ by
    dsimp [gv]
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_friezeFlagNormSL2]
  have hL : friezeLogSymplecticIntegral T Γ u v = friezeLogSymplecticIntegral T Γn un vn := by
    rw [friezeLogSymplecticIntegral_of_flag_gaugeFixed T hflagn hun_f hvn_f,
      friezeLogSymplecticIntegral_def]
    dsimp only
    have hy1_eq : (fun x ↦ (friezeFlagNormMatrix Γ *ᵥ Γ x) 1) = fun x ↦ Γn x 1 :=
      funext fun x ↦ by rw [hΓn_eq]
    rw [← hΓn_eq, ← hgu_eq, ← hgv_eq, hy1_eq]
  rw [hK1, hK2, hL]
  exact kirillovCurveSymplecticForm_eq_logSymplecticIntegral_of_flag_gaugeFixed hΓn hflagn hun hvn
    hun_f hvn_f

/-- Left additivity of `kirillovCurveSymplecticForm` in the first tangent argument. -/
theorem kirillovCurveSymplecticForm_add_left {T : ℝ} {Γ u₁ u₂ v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu₁ : IsFriezeTangentVec T Γ u₁)
    (hu₂ : IsFriezeTangentVec T Γ u₂) (hv : IsFriezeTangentVec T Γ v) :
    kirillovCurveSymplecticForm T Γ (u₁ + u₂) v =
      kirillovCurveSymplecticForm T Γ u₁ v + kirillovCurveSymplecticForm T Γ u₂ v := by
  have hgv : ∀ w, virasoroGenerator Γ w = fun t ↦ det2 (Γ t) (w t) :=
    fun w ↦ funext (virasoroGenerator_apply Γ w)
  have hk_sm : ContDiff ℝ ∞ (hillPotential Γ) := contDiff_hillPotential hΓ.contDiff
  have hξ₁_sm : ContDiff ℝ ∞ (virasoroGenerator Γ u₁) :=
    hgv u₁ ▸ contDiff_det2 hΓ.contDiff hu₁.contDiff
  have hξ₂_sm : ContDiff ℝ ∞ (virasoroGenerator Γ u₂) :=
    hgv u₂ ▸ contDiff_det2 hΓ.contDiff hu₂.contDiff
  have hη_sm : ContDiff ℝ ∞ (virasoroGenerator Γ v) :=
    hgv v ▸ contDiff_det2 hΓ.contDiff hv.contDiff
  have hh_cont : Continuous (hillVar (hillPotential Γ) (virasoroGenerator Γ v)) := by
    have hvar : hillVar (hillPotential Γ) (virasoroGenerator Γ v) = fun x ↦
        (1 / 2 : ℝ) * deriv (deriv (deriv (virasoroGenerator Γ v))) x +
          2 * hillPotential Γ x * deriv (virasoroGenerator Γ v) x +
          deriv (hillPotential Γ) x * virasoroGenerator Γ v x :=
      funext (hillVar_apply _ _)
    rw [hvar]
    have hd1 : Continuous (deriv (virasoroGenerator Γ v)) := by
      simpa only [Function.iterate_one] using (hη_sm.iterate_deriv 1).continuous
    have hd3 : Continuous (deriv (deriv (deriv (virasoroGenerator Γ v)))) := by
      simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] using
        (hη_sm.iterate_deriv 3).continuous
    have hdk : Continuous (deriv (hillPotential Γ)) := by
      simpa only [Function.iterate_one] using (hk_sm.iterate_deriv 1).continuous
    exact ((continuous_const.mul hd3).add ((continuous_const.mul hk_sm.continuous).mul hd1)).add
      (hdk.mul hη_sm.continuous)
  have ci₁ : IntervalIntegrable (fun x ↦ virasoroGenerator Γ u₁ x *
      hillVar (hillPotential Γ) (virasoroGenerator Γ v) x) volume 0 T :=
    (hξ₁_sm.continuous.mul hh_cont).intervalIntegrable 0 T
  have ci₂ : IntervalIntegrable (fun x ↦ virasoroGenerator Γ u₂ x *
      hillVar (hillPotential Γ) (virasoroGenerator Γ v) x) volume 0 T :=
    (hξ₂_sm.continuous.mul hh_cont).intervalIntegrable 0 T
  rw [kirillovCurveSymplecticForm_def, kirillovCurveSymplecticForm_def,
    kirillovCurveSymplecticForm_def, kirillovVirasoroForm_def, kirillovVirasoroForm_def,
    kirillovVirasoroForm_def, ← intervalIntegral.integral_add ci₁ ci₂]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [virasoroGenerator_apply, virasoroGenerator_apply, virasoroGenerator_apply, Pi.add_apply,
    det2_add_right]; ring

/-- Left scalar homogeneity of `kirillovCurveSymplecticForm`. -/
theorem kirillovCurveSymplecticForm_smul_left (c T : ℝ) (Γ u v : ℝ → Fin 2 → ℝ) :
    kirillovCurveSymplecticForm T Γ (c • u) v = c * kirillovCurveSymplecticForm T Γ u v := by
  rw [kirillovCurveSymplecticForm_def, kirillovCurveSymplecticForm_def,
    kirillovVirasoroForm_def, kirillovVirasoroForm_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [virasoroGenerator_apply, virasoroGenerator_apply, Pi.smul_apply, det2_smul_right]; ring

/-- Right additivity of `kirillovCurveSymplecticForm` in the second tangent argument. -/
theorem kirillovCurveSymplecticForm_add_right {T : ℝ} {Γ u v₁ v₂ : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u)
    (hv₁ : IsFriezeTangentVec T Γ v₁) (hv₂ : IsFriezeTangentVec T Γ v₂) :
    kirillovCurveSymplecticForm T Γ u (v₁ + v₂) =
      kirillovCurveSymplecticForm T Γ u v₁ + kirillovCurveSymplecticForm T Γ u v₂ := by
  rw [← neg_neg (kirillovCurveSymplecticForm T Γ u (v₁ + v₂)),
    ← kirillovCurveSymplecticForm_skew hΓ hu (hv₁.add hv₂),
    kirillovCurveSymplecticForm_add_left hΓ hv₁ hv₂ hu,
    kirillovCurveSymplecticForm_skew hΓ hu hv₁,
    kirillovCurveSymplecticForm_skew hΓ hu hv₂]; ring

/-- Right scalar homogeneity of `kirillovCurveSymplecticForm`. -/
theorem kirillovCurveSymplecticForm_smul_right (c : ℝ) {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hu : IsFriezeTangentVec T Γ u)
    (hv : IsFriezeTangentVec T Γ v) :
    kirillovCurveSymplecticForm T Γ u (c • v) = c * kirillovCurveSymplecticForm T Γ u v := by
  rw [← neg_neg (kirillovCurveSymplecticForm T Γ u (c • v)),
    ← kirillovCurveSymplecticForm_skew hΓ hu (hv.smul c),
    kirillovCurveSymplecticForm_smul_left c T Γ v u,
    kirillovCurveSymplecticForm_skew hΓ hu hv]; ring

/-! ### 2. Discrete Frieze Cluster 2-Form, Continuous Limit (`thm:cfrsymp`) & `Diff_+(S^1)` -/

/-- One-variable density of the frieze cluster 2-form along a slice:
$\frac{dH_u \, dH_v' - dH_v \, dH_u'}{H^2}$. -/
def friezeClusterDensity (H dHu dHv : ℝ → ℝ) (x : ℝ) : ℝ :=
  (dHu x * deriv dHv x - dHv x * deriv dHu x) / (H x) ^ 2
/-- Evaluation of `friezeClusterDensity`. -/
@[simp, grind =] theorem friezeClusterDensity_apply (H dHu dHv : ℝ → ℝ) (x : ℝ) :
    friezeClusterDensity H dHu dHv x =
      (dHu x * deriv dHv x - dHv x * deriv dHu x) / (H x) ^ 2 := by rfl

/-- Discrete frieze cluster 2-form summand $\frac{dx_{i+1} \wedge dx_i}{x_i x_{i+1}}$ evaluated
on tangent variations $(dH_u, dH_v)$ with lattice substitution $x_i = H(x)$,
$x_{i+1} = H(x + \varepsilon)$. -/
def friezeClusterSummand (H dHu dHv : ℝ → ℝ) (x ε : ℝ) : ℝ :=
  (dHu (x + ε) * dHv x - dHv (x + ε) * dHu x) / (H x * H (x + ε))
/-- Evaluation of `friezeClusterSummand`. -/
@[simp, grind =] theorem friezeClusterSummand_apply (H dHu dHv : ℝ → ℝ) (x ε : ℝ) :
    friezeClusterSummand H dHu dHv x ε =
      (dHu (x + ε) * dHv x - dHv (x + ε) * dHu x) / (H x * H (x + ε)) := by rfl

/-- At $\varepsilon = 0$, the constant term of `friezeClusterSummand` vanishes identically. -/
theorem friezeClusterSummand_zero (H dHu dHv : ℝ → ℝ) (x : ℝ) :
    friezeClusterSummand H dHu dHv x 0 = 0 := by
  rw [friezeClusterSummand_apply, add_zero, mul_comm (dHv x), sub_self, zero_div]

/-- Exact $\varepsilon \to 0$ derivative of `friezeClusterSummand` equals
`-friezeClusterDensity`. -/
theorem hasDerivAt_friezeClusterSummand_zero {H dHu dHv : ℝ → ℝ} {x : ℝ}
    (hH : DifferentiableAt ℝ H x) (hdHu : DifferentiableAt ℝ dHu x)
    (hdHv : DifferentiableAt ℝ dHv x) (hHx : H x ≠ 0) :
    HasDerivAt (friezeClusterSummand H dHu dHv x) (-friezeClusterDensity H dHu dHv x) 0 := by
  have sh : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f x →
      HasDerivAt (fun ε ↦ f (x + ε)) (deriv f x) 0 := fun {f} hf ↦ by
    have ha : HasDerivAt (fun ε ↦ x + ε) 1 0 :=
      ((hasDerivAt_const 0 x).fun_add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
    have hf0 : HasDerivAt f (deriv f (x + 0)) (x + 0) := by rw [add_zero]; exact hf.hasDerivAt
    have hcomp := hf0.comp 0 ha
    rw [add_zero, mul_one] at hcomp; exact hcomp
  have ht := ((((sh hdHu).mul_const (dHv x)).fun_sub
    ((sh hdHv).mul_const (dHu x))).fun_div
    ((hasDerivAt_const 0 (H x)).fun_mul (sh hH)) (by simp [mul_ne_zero hHx hHx]))
  rw [show friezeClusterSummand H dHu dHv x =
      fun y ↦ (dHu (x + y) * dHv x - dHv (x + y) * dHu x) / (H x * H (x + y)) from
    funext (friezeClusterSummand_apply H dHu dHv x)]
  refine ht.congr_deriv ?_
  rw [friezeClusterDensity_apply, add_zero]; field_simp [hHx]; ring

private lemma friezeLogWedgeIntegrand_div_eq_density {H dHu dHv : ℝ → ℝ} {x : ℝ}
    (hH : DifferentiableAt ℝ H x) (hdHu : DifferentiableAt ℝ dHu x)
    (hdHv : DifferentiableAt ℝ dHv x) (hHx : H x ≠ 0) :
    let Au := fun z ↦ dHu z / H z; let Av := fun z ↦ dHv z / H z
    Au x * deriv Av x - Av x * deriv Au x = friezeClusterDensity H dHu dHv x := by
  intro Au Av
  have hdAu : deriv Au x = (deriv dHu x * H x - dHu x * deriv H x) / H x ^ 2 :=
    (hdHu.hasDerivAt.fun_div hH.hasDerivAt hHx).deriv
  have hdAv : deriv Av x = (deriv dHv x * H x - dHv x * deriv H x) / H x ^ 2 :=
    (hdHv.hasDerivAt.fun_div hH.hasDerivAt hHx).deriv
  dsimp [Au, Av]; rw [hdAu, hdAv, friezeClusterDensity_apply]; field_simp [hHx]; ring

private lemma uniform_quadratic_frieze_bound {H dHu dHv : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hdHu : ContDiff ℝ ∞ dHu) (hdHv : ContDiff ℝ ∞ dHv)
    {a b : ℝ} (hab : a ≤ b) (hH_pos : ∀ x ∈ Icc a b, 0 < H x) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x ∈ Icc a b, ∀ ε ∈ Icc 0 r,
      |friezeClusterSummand H dHu dHv x ε - ε * (-friezeClusterDensity H dHu dHv x)| ≤
        C * ε ^ 2 := by
  let D : ℝ × ℝ → ℝ := fun q ↦ H q.1 * H (q.1 + q.2)
  have hD : ContDiff ℝ ∞ D := (hH.comp contDiff_fst).mul (hH.comp (contDiff_fst.add contDiff_snd))
  have hD0_pos : ∀ x ∈ Icc a b, 0 < D (x, 0) := fun x hx ↦ by
    have := hH_pos x hx; dsimp [D]; rw [add_zero]; positivity
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hD.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hucD⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
      hD.continuous.continuousOn) (D (x_min, 0) / 2) (half_pos (hD0_pos x_min hx_min_mem))
  let r : ℝ := min (1 / 2) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ₁_pos)
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-r) r
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | D q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage hD.continuous
  have hKU : K ⊆ U := by
    rintro ⟨x, ε⟩ ⟨hx, hε⟩
    have hr1 : r ≤ 1 / 2 := min_le_left _ _; have hrδ : r ≤ δ₁ / 2 := min_le_right _ _
    have hdist : dist (x, ε) (x, (0 : ℝ)) < δ₁ := by
      rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg ε)]
      linarith [abs_le.mpr hε]
    have hclose := hucD (x, ε) ⟨hx, by linarith [hε.1], by linarith [hε.2]⟩
      (x, 0) ⟨hx, by norm_num, by norm_num⟩ hdist
    rw [Real.dist_eq] at hclose
    have hmin_x : D (x_min, 0) ≤ D (x, 0) := hx_min hx
    exact (by linarith [hmin_x, hD0_pos x_min hx_min_mem, (abs_lt.mp hclose).1] :
      0 < D (x, ε)).ne'
  let Ψ : ℝ × ℝ → ℝ := fun q ↦ friezeClusterSummand H dHu dHv q.1 q.2
  have hΨ_U : ContDiffOn ℝ ∞ Ψ U := by
    have hH1 : ∀ q ∈ U, H q.1 ≠ 0 := fun q hq h0 ↦ hq (by simp [D, h0])
    have hH2 : ∀ q ∈ U, H (q.1 + q.2) ≠ 0 := fun q hq h0 ↦ hq (by simp [D, h0])
    have hnum : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
        dHu (q.1 + q.2) * dHv q.1 - dHv (q.1 + q.2) * dHu q.1) :=
      ((hdHu.comp (contDiff_fst.add contDiff_snd)).mul (hdHv.comp contDiff_fst)).sub
        ((hdHv.comp (contDiff_fst.add contDiff_snd)).mul (hdHu.comp contDiff_fst))
    exact hnum.contDiffOn.div hD.contDiffOn fun q hq ↦ mul_ne_zero (hH1 q hq) (hH2 q hq)
  let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let Ψ₁ : ℝ × ℝ → ℝ := fun q ↦ ev (fderiv ℝ Ψ q)
  let Ψ₂ : ℝ × ℝ → ℝ := fun q ↦ ev (fderiv ℝ Ψ₁ q)
  have hΨ₁_U : ContDiffOn ℝ ∞ Ψ₁ U :=
    ev.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hΨ_U).2
  have hΨ₂_U : ContDiffOn ℝ ∞ Ψ₂ U :=
    ev.contDiff.comp_contDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hΨ₁_U).2
  obtain ⟨q_max, -, hq_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(a, 0), left_mem_Icc.mpr hab, by linarith, by linarith⟩ (hΨ₂_U.continuousOn.norm.mono hKU)
  let C : ℝ := ‖Ψ₂ q_max‖
  refine ⟨r, hr_pos, C, norm_nonneg _, fun x hx ε hε ↦ ?_⟩
  have hsub_K : ∀ t ∈ Icc 0 ε, (x, t) ∈ K := fun t ht ↦ ⟨hx, by linarith [ht.1], ht.2.trans hε.2⟩
  have hd_Ψ : ∀ t ∈ Icc 0 ε, HasDerivAt (fun s ↦ Ψ (x, s)) (Ψ₁ (x, t)) t := fun t ht ↦
    (((hΨ_U.contDiffAt (hU_open.mem_nhds (hKU (hsub_K t ht)))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hd_Ψ₁ : ∀ t ∈ Icc 0 ε, HasDerivAt (fun s ↦ Ψ₁ (x, s)) (Ψ₂ (x, t)) t := fun t ht ↦
    (((hΨ₁_U.contDiffAt (hU_open.mem_nhds (hKU (hsub_K t ht)))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hΨ₁_zero : Ψ₁ (x, 0) = -friezeClusterDensity H dHu dHv x :=
    (hd_Ψ 0 ⟨le_rfl, hε.1⟩).unique (hasDerivAt_friezeClusterSummand_zero
      (hH.differentiable (by simp)).differentiableAt
      (hdHu.differentiable (by simp)).differentiableAt
      (hdHv.differentiable (by simp)).differentiableAt (hH_pos x hx).ne')
  have hbnd₁ : ∀ t ∈ Icc 0 ε, ‖Ψ₁ (x, t) - Ψ₁ (x, 0)‖ ≤ C * ε := fun t ht ↦
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hd_Ψ₁ s hs).hasDerivWithinAt) (fun s hs ↦ hq_max (hsub_K s hs))
      (convex_Icc 0 ε) ⟨le_rfl, hε.1⟩ ht).trans
      (mul_le_mul_of_nonneg_left
        (by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2) (norm_nonneg _))
  let φ : ℝ → ℝ := fun t ↦ Ψ (x, t) - t * Ψ₁ (x, 0)
  have hd_φ : ∀ t ∈ Icc 0 ε, HasDerivWithinAt φ (Ψ₁ (x, t) - Ψ₁ (x, 0)) (Icc 0 ε) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s ↦ s * Ψ₁ (x, 0)) (1 * Ψ₁ (x, 0)) t :=
      (hasDerivAt_id t).mul_const (Ψ₁ (x, 0))
    rw [one_mul] at hlin; exact ((hd_Ψ t ht).fun_sub hlin).hasDerivWithinAt
  have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd_φ hbnd₁ (convex_Icc 0 ε) ⟨le_rfl, hε.1⟩ ⟨hε.1, le_rfl⟩
  have hφ0 : φ 0 = 0 := by simp only [φ, Ψ, zero_mul, sub_zero, friezeClusterSummand_zero]
  rw [hφ0, sub_zero, show ‖ε - (0 : ℝ)‖ = ε by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hε.1],
    Real.norm_eq_abs] at hmvt₂
  dsimp [φ, Ψ] at hmvt₂; rw [hΨ₁_zero] at hmvt₂
  linarith [hmvt₂, show C * ε * ε = C * ε ^ 2 by ring]

/-- Compact-interval Riemann-sum convergence of the discrete frieze cluster 2-form to
$-\int_a^b \mathrm{friezeClusterDensity}(H(0,\cdot), dH_u(0,\cdot), dH_v(0,\cdot))(x)\,dx$. -/
theorem tendsto_friezeCluster_compact_interval {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hflag : IsFriezeFlagLift2 Γ)
    (hu : IsFriezeTangentVec T Γ u) (hv : IsFriezeTangentVec T Γ v)
    (huf : IsFriezeGaugeFixed u) (hvf : IsFriezeGaugeFixed v)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    let H := fun x ↦ friezeOfLift Γ (0, x)
    let dHu := fun x ↦ friezeVar Γ u (0, x)
    let dHv := fun x ↦ friezeVar Γ v (0, x)
    Tendsto (fun M : ℕ ↦ let εM := (b - a) / (M : ℝ)
      ∑ k : Fin M, friezeClusterSummand H dHu dHv (a + (k : ℝ) * εM) εM)
      atTop (𝓝 (-∫ x in a..b, friezeClusterDensity H dHu dHv x)) := by
  intro H dHu dHv
  have hH_sm : ContDiff ℝ ∞ H := by
    have : H = fun x ↦ Γ x 1 := funext (friezeOfLift_slice_zero_eq_y1 hflag)
    rw [this]; exact (contDiff_pi.mp hΓ.contDiff) 1
  have hdHu_sm : ContDiff ℝ ∞ dHu := by
    have : dHu = fun x ↦ u x 1 := funext (friezeVar_slice_zero_eq_u1 hflag huf)
    rw [this]; exact (contDiff_pi.mp hu.contDiff) 1
  have hdHv_sm : ContDiff ℝ ∞ dHv := by
    have : dHv = fun x ↦ v x 1 := funext (friezeVar_slice_zero_eq_u1 hflag hvf)
    rw [this]; exact (contDiff_pi.mp hv.contDiff) 1
  have hH_pos : ∀ x ∈ Icc a b, 0 < H x := fun x hx ↦ by
    dsimp [H]; rw [friezeOfLift_slice_zero_eq_y1 hflag x]
    exact (y1_props_of_isFriezeCurveLift_flag hΓ hflag).2.2.2.2.1 x
      (lt_of_lt_of_le ha0 hx.1) (lt_of_le_of_lt hx.2 hbT)
  have hdens_cont : ContinuousOn (friezeClusterDensity H dHu dHv) (Icc a b) := by
    unfold friezeClusterDensity
    exact ((hdHu_sm.continuous.mul (hdHv_sm.iterate_deriv 1).continuous).sub
      (hdHv_sm.continuous.mul (hdHu_sm.iterate_deriv 1).continuous)).continuousOn.div
      (hH_sm.continuous.pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (hH_pos x hx).ne'
  have hriem := (tendsto_riemannSum_intervalIntegral hab hdens_cont).neg
  obtain ⟨r, hr_pos, C, _, hquad⟩ :=
    uniform_quadratic_frieze_bound hH_sm hdHu_sm hdHv_sm hab hH_pos
  let S : ℕ → ℝ := fun M ↦ let εM := (b - a) / (M : ℝ)
    ∑ k : Fin M, friezeClusterSummand H dHu dHv (a + (k : ℝ) * εM) εM
  let R : ℕ → ℝ := fun M ↦
    -(∑ k : Fin M, ((b - a) / (M : ℝ)) *
      friezeClusterDensity H dHu dHv (a + (k : ℝ) * ((b - a) / (M : ℝ))))
  have hrem_zero : Tendsto (fun M ↦ S M - R M) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    let B : ℝ := C * (b - a) ^ 2
    refine ⟨max (⌈(b - a) / r⌉₊ + 1) (⌈B / η⌉₊ + 1), fun M hM ↦ ?_⟩
    have hMR_pos : (0 : ℝ) < (M : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) ((le_max_left _ _).trans hM))
    let εM : ℝ := (b - a) / (M : ℝ)
    have hεM_nonneg : 0 ≤ εM := div_nonneg (sub_nonneg.mpr hab) hMR_pos.le
    have hεM_le : εM ≤ r := by
      have hlt : (b - a) / r < (M : ℝ) := (Nat.le_ceil _).trans_lt
        ((lt_add_one _).trans_le (by exact_mod_cast (le_max_left _ _).trans hM))
      exact (div_le_iff₀ hMR_pos).mpr ((mul_comm r (M : ℝ)) ▸ (div_lt_iff₀ hr_pos).mp hlt).le
    have hgrid : ∀ k : Fin M, a + (k : ℝ) * εM ∈ Icc a b := fun k ↦ by
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hεM_nonneg), ?_⟩
      have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) hεM_nonneg
      rw [show (M : ℝ) * εM = b - a from mul_div_cancel₀ _ hMR_pos.ne'] at hm; linarith
    have hdiff_eq : S M - R M = ∑ k : Fin M,
        (friezeClusterSummand H dHu dHv (a + (k : ℝ) * εM) εM -
          εM * (-friezeClusterDensity H dHu dHv (a + (k : ℝ) * εM))) := by
      dsimp [S, R, εM]; rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hBM : B / (M : ℝ) < η := by
      have hlt : B / η < (M : ℝ) := (Nat.le_ceil _).trans_lt
        ((lt_add_one _).trans_le (by exact_mod_cast (le_max_right _ _).trans hM))
      exact (div_lt_iff₀ hMR_pos).mpr ((mul_comm η (M : ℝ)) ▸ (div_lt_iff₀ hη).mp hlt)
    rw [Real.dist_eq, sub_zero, hdiff_eq]
    calc |∑ k : Fin M, (friezeClusterSummand H dHu dHv (a + (k : ℝ) * εM) εM -
            εM * (-friezeClusterDensity H dHu dHv (a + (k : ℝ) * εM)))|
        ≤ ∑ _k : Fin M, C * εM ^ 2 := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ hquad _ (hgrid k) εM ⟨hεM_nonneg, hεM_le⟩)
      _ = B / (M : ℝ) := by simp [B, εM]; field_simp [hMR_pos.ne']
      _ < η := hBM
  have hsum_tendsto := hrem_zero.add hriem
  rw [zero_add] at hsum_tendsto
  exact hsum_tendsto.congr fun M ↦ by dsimp [S, R]; ring

/-- Exhaustion convergence as $\delta \to 0^+$ of the compact-interval frieze cluster 2-form limit
to `kirillovCurveSymplecticForm T Γ u v` (`\label{thm:cfrsymp}`). -/
theorem tendsto_friezeCluster_exhaustion_kirillov {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hflag : IsFriezeFlagLift2 Γ)
    (hu : IsFriezeTangentVec T Γ u) (hv : IsFriezeTangentVec T Γ v)
    (huf : IsFriezeGaugeFixed u) (hvf : IsFriezeGaugeFixed v) :
    let H := fun x ↦ friezeOfLift Γ (0, x)
    let dHu := fun x ↦ friezeVar Γ u (0, x)
    let dHv := fun x ↦ friezeVar Γ v (0, x)
    Tendsto (fun δ ↦ -∫ x in δ..(T - δ), friezeClusterDensity H dHu dHv x)
      (𝓝[>] 0) (𝓝 (kirillovCurveSymplecticForm T Γ u v)) := by
  intro H dHu dHv
  let y₁ : ℝ → ℝ := fun x ↦ Γ x 1
  let Au : ℝ → ℝ := dirDerivLogY1 y₁ (fun x ↦ u x 1)
  let Av : ℝ → ℝ := dirDerivLogY1 y₁ (fun x ↦ v x 1)
  obtain ⟨_, hAu_sm, _, _⟩ := contDiff_periodic_friezeLogVar hΓ hflag hu huf
  obtain ⟨_, hAv_sm, _, _⟩ := contDiff_periodic_friezeLogVar hΓ hflag hv hvf
  have hK : kirillovCurveSymplecticForm T Γ u v =
      -∫ x in (0 : ℝ)..T, (Au x * deriv Av x - Av x * deriv Au x) := by
    rw [kirillovCurveSymplecticForm_eq_logSymplecticIntegral hΓ hu hv,
      friezeLogSymplecticIntegral_of_flag_gaugeFixed T hflag huf hvf]
  have hcont : ContinuousOn (fun x ↦ Au x * deriv Av x - Av x * deriv Au x) (Icc 0 T) :=
    ((hAu_sm.continuous.mul (hAv_sm.iterate_deriv 1).continuous).sub
      (hAv_sm.continuous.mul (hAu_sm.iterate_deriv 1).continuous)).continuousOn
  have hexh := (tendsto_intervalIntegral_exhaustion_of_continuousOn hΓ.period_pos hcont).neg
  rw [← hK] at hexh
  refine hexh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hΓ.period_pos)] with δ hδ
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by linarith [hδ.1, hδ.2])] at hx
  have hx0 : 0 < x := lt_of_lt_of_le hδ.1 hx.1
  have hxT : x < T := lt_of_le_of_lt hx.2 (by linarith [hδ.1])
  have hy₁_sm := (y1_props_of_isFriezeCurveLift_flag hΓ hflag).1
  have hy₁_pos := (y1_props_of_isFriezeCurveLift_flag hΓ hflag).2.2.2.2.1 x hx0 hxT
  have hH_eq : H = y₁ := funext (friezeOfLift_slice_zero_eq_y1 hflag)
  have hdHu_eq : dHu = fun z ↦ u z 1 := funext (friezeVar_slice_zero_eq_u1 hflag huf)
  have hdHv_eq : dHv = fun z ↦ v z 1 := funext (friezeVar_slice_zero_eq_u1 hflag hvf)
  have hAu_fun : Au = fun z ↦ u z 1 / y₁ z := funext (dirDerivLogY1_apply y₁ (fun z ↦ u z 1))
  have hAv_fun : Av = fun z ↦ v z 1 / y₁ z := funext (dirDerivLogY1_apply y₁ (fun z ↦ v z 1))
  rw [hH_eq, hdHu_eq, hdHv_eq, hAu_fun, hAv_fun]
  exact friezeLogWedgeIntegrand_div_eq_density
    (hy₁_sm.differentiable (by simp) x)
    (((contDiff_pi.mp hu.contDiff) 1).differentiable (by simp) x)
    (((contDiff_pi.mp hv.contDiff) 1).differentiable (by simp) x)
    hy₁_pos.ne'

/-- **Theorem `\label{thm:cfrsymp}` (`Draft5.tex`, lines 178–180)**: the continuous limit of the
frieze cluster pre-symplectic 2-form along compact intervals $[a, b] \subset (0, T)$ and the
exhaustion limit $\delta \to 0^+$ yields Kirillov's symplectic form on planar convex projective
curves modulo $\mathrm{SL}_2(\mathbb{R})$. -/
theorem friezeCluster_continuous_limit_eq_kirillov {T : ℝ} {Γ u v : ℝ → Fin 2 → ℝ}
    (hΓ : IsFriezeCurveLift T Γ) (hflag : IsFriezeFlagLift2 Γ)
    (hu : IsFriezeTangentVec T Γ u) (hv : IsFriezeTangentVec T Γ v)
    (huf : IsFriezeGaugeFixed u) (hvf : IsFriezeGaugeFixed v) :
    let H := fun x ↦ friezeOfLift Γ (0, x)
    let dHu := fun x ↦ friezeVar Γ u (0, x)
    let dHv := fun x ↦ friezeVar Γ v (0, x)
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T → Tendsto (fun M : ℕ ↦ let εM := (b - a) / (M : ℝ)
      ∑ k : Fin M, friezeClusterSummand H dHu dHv (a + (k : ℝ) * εM) εM)
      atTop (𝓝 (-∫ x in a..b, friezeClusterDensity H dHu dHv x))) ∧
      Tendsto (fun δ ↦ -∫ x in δ..(T - δ), friezeClusterDensity H dHu dHv x)
        (𝓝[>] 0) (𝓝 (kirillovCurveSymplecticForm T Γ u v)) :=
  ⟨fun _ _ ha0 hab hbT ↦ tendsto_friezeCluster_compact_interval hΓ hflag hu hv huf hvf ha0 hab hbT,
   tendsto_friezeCluster_exhaustion_kirillov hΓ hflag hu hv huf hvf⟩

/-- Pointed tangent-vector pairs $(\Gamma, u, v)$ over `IsFriezeCurveLift T`. -/
abbrev FriezeModuliTangentPair (T : ℝ) : Type :=
  {q : (ℝ → Fin 2 → ℝ) × (ℝ → Fin 2 → ℝ) × (ℝ → Fin 2 → ℝ) //
    IsFriezeCurveLift T q.1 ∧
      IsFriezeTangentVec T q.1 q.2.1 ∧ IsFriezeTangentVec T q.1 q.2.2}

private lemma trace_conj_sl2 (g : SL(2, ℝ)) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ) * X * (g⁻¹ : SL(2, ℝ))).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Joint $\mathrm{SL}_2(\mathbb{R}) \ltimes \mathfrak{sl}_2(\mathbb{R})$ equivalence relation on
`FriezeModuliTangentPair T`. -/
def FriezeModuliTangentPairSetoid (T : ℝ) : Setoid (FriezeModuliTangentPair T) where
  r q₁ q₂ := ∃ (g : SL(2, ℝ)) (X Y : Matrix (Fin 2) (Fin 2) ℝ),
    X.trace = 0 ∧ Y.trace = 0 ∧ (∀ x, q₂.1.1 x = g • q₁.1.1 x) ∧
      (∀ x, q₂.1.2.1 x = g • q₁.1.2.1 x + X *ᵥ q₂.1.1 x) ∧
      (∀ x, q₂.1.2.2 x = g • q₁.1.2.2 x + Y *ᵥ q₂.1.1 x)
  iseqv :=
    { refl := fun _ ↦ ⟨1, 0, 0, Matrix.trace_zero _ _, Matrix.trace_zero _ _,
        fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
      symm := by
        rintro q₁ q₂ ⟨g, X, Y, hX, hY, hΓ, hu, hv⟩
        let G : Matrix (Fin 2) (Fin 2) ℝ := g
        let Gi : Matrix (Fin 2) (Fin 2) ℝ := (g⁻¹ : SL(2, ℝ))
        have htr : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ}, M.trace = 0 → (-(Gi * M * G)).trace = 0 :=
          fun {M} hM ↦ by
            rw [Matrix.trace_neg, show (Gi * M * G).trace = M.trace from by
              simpa [Gi, G] using trace_conj_sl2 g⁻¹ M, hM, neg_zero]
        refine ⟨g⁻¹, -(Gi * X * G), -(Gi * Y * G), htr hX, htr hY,
          fun x ↦ by rw [hΓ x, inv_smul_smul], fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        · first | rw [hu x, hΓ x] | rw [hv x, hΓ x]
          rw [smul_add, inv_smul_smul]
          simp only [G, Gi, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
            neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]; abel
      trans := by
        rintro q₁ q₂ q₃ ⟨g₁, X₁, Y₁, hX₁, hY₁, hΓ₁, hu₁, hv₁⟩
          ⟨g₂, X₂, Y₂, hX₂, hY₂, hΓ₂, hu₂, hv₂⟩
        let G₂ : Matrix (Fin 2) (Fin 2) ℝ := g₂
        let G₂i : Matrix (Fin 2) (Fin 2) ℝ := (g₂⁻¹ : SL(2, ℝ))
        have hG₂_mul : G₂i * G₂ = 1 := by
          change ((g₂⁻¹ * g₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1
          rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
        refine ⟨g₂ * g₁, G₂ * X₁ * G₂i + X₂, G₂ * Y₁ * G₂i + Y₂,
          by rw [Matrix.trace_add, trace_conj_sl2 g₂ X₁, hX₁, hX₂, add_zero],
          by rw [Matrix.trace_add, trace_conj_sl2 g₂ Y₁, hY₁, hY₂, add_zero],
          fun x ↦ by rw [hΓ₂ x, hΓ₁ x, mul_smul], fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        · first | rw [hu₂ x, hu₁ x] | rw [hv₂ x, hv₁ x]
          rw [smul_add, mul_smul, add_mulVec, add_assoc]; congr 2; rw [hΓ₂ x]
          simp only [G₂, G₂i, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
            mulVec_mulVec, Matrix.mul_assoc, hG₂_mul, Matrix.mul_one] }

/-- Basepoint projection from `Quotient (FriezeModuliTangentPairSetoid T)` to
`Quotient (sl2LiftSetoid T)`. -/
def friezeModuliTangentPairBase (T : ℝ) :
    Quotient (FriezeModuliTangentPairSetoid T) → Quotient (sl2LiftSetoid T) :=
  Quotient.lift (fun q ↦ ⟦⟨q.1.1, q.2.1⟩⟧) fun q₁ q₂ ⟨g, _, _, _, _, hΓ, _, _⟩ ↦
    (friezeCurveEquiv T).injective (Subtype.ext (by
      rw [friezeCurveEquiv_mk, friezeCurveEquiv_mk]
      ext p; dsimp only
      rw [friezeOfLift_apply, friezeOfLift_apply, hΓ p.1, hΓ p.2, det2_sl2_smul]))

/-- Well-defined Kirillov symplectic form descended to
`Quotient (FriezeModuliTangentPairSetoid T)` over `Quotient (sl2LiftSetoid T)`. -/
def kirillovModuliSymplecticForm (T : ℝ) : Quotient (FriezeModuliTangentPairSetoid T) → ℝ :=
  Quotient.lift (fun q ↦ kirillovCurveSymplecticForm T q.1.1 q.1.2.1 q.1.2.2)
    fun ⟨⟨Γ₁, u₁, v₁⟩, hΓ₁, hu₁, hv₁⟩ ⟨⟨Γ₂, u₂, v₂⟩, hΓ₂, _, _⟩
        ⟨g, X, Y, hX, hY, hΓ, hu, hv⟩ ↦ by
      have hΓ_eq : Γ₂ = fun x ↦ g • Γ₁ x := funext hΓ
      have hu_eq : u₂ = fun x ↦ g • u₁ x + X *ᵥ Γ₂ x := funext hu
      have hv_eq : v₂ = fun x ↦ g • v₁ x + Y *ᵥ Γ₂ x := funext hv
      have hgu : IsFriezeTangentVec T Γ₂ (fun x ↦ g • u₁ x) := hΓ_eq ▸ hu₁.sl2_smul g
      have hgv : IsFriezeTangentVec T Γ₂ (fun x ↦ g • v₁ x) := hΓ_eq ▸ hv₁.sl2_smul g
      have hgvY : IsFriezeTangentVec T Γ₂ (fun x ↦ g • v₁ x + Y *ᵥ Γ₂ x) :=
        hgv.add (isFriezeTangentVec_sl2Lie hΓ₂.contDiff hΓ₂.antiperiodic hY)
      change kirillovCurveSymplecticForm T Γ₁ u₁ v₁ = kirillovCurveSymplecticForm T Γ₂ u₂ v₂
      rw [hu_eq, hv_eq, kirillovCurveSymplecticForm_gauge_left hΓ₂ hgu hgvY hX,
        kirillovCurveSymplecticForm_gauge_right hΓ₂ hgv hY, hΓ_eq,
        kirillovCurveSymplecticForm_sl2_invariant g T hΓ₁]

/-- Hill potential of the standard trigonometric lift `trigLift T` is constant $(\pi / T)^2$. -/
theorem hillPotential_trigLift {T : ℝ} (hT : 0 < T) (x : ℝ) :
    hillPotential (trigLift T) x = (Real.pi / T) ^ 2 := by
  have hΓ := isFriezeCurveLift_trigLift hT
  have hd1 : deriv (trigLift T) = fun t ↦ (T / Real.pi) ^ (1 / 2 : ℝ) •
      ![-Real.sin (Real.pi / T * t) * (Real.pi / T),
        Real.cos (Real.pi / T * t) * (Real.pi / T)] := funext fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ Real.pi / T * s) (Real.pi / T) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / T)
    have hv : HasDerivAt (fun s ↦ ![Real.cos (Real.pi / T * s), Real.sin (Real.pi / T * s)])
        ![-Real.sin (Real.pi / T * t) * (Real.pi / T),
          Real.cos (Real.pi / T * t) * (Real.pi / T)] t :=
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact (Real.hasDerivAt_cos _).comp t hlin
        · exact (Real.hasDerivAt_sin _).comp t hlin
    rw [trigLift_def]
    exact (hv.const_smul ((T / Real.pi) ^ (1 / 2 : ℝ))).deriv
  have hd2 : deriv (deriv (trigLift T)) x = -((Real.pi / T) ^ 2) • trigLift T x := by
    rw [hd1]
    have hlin : HasDerivAt (fun s ↦ Real.pi / T * s) (Real.pi / T) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.pi / T)
    have hv : HasDerivAt (fun s ↦
        ![-Real.sin (Real.pi / T * s) * (Real.pi / T),
          Real.cos (Real.pi / T * s) * (Real.pi / T)])
        ![-(Real.cos (Real.pi / T * x) * (Real.pi / T)) * (Real.pi / T),
          (-Real.sin (Real.pi / T * x) * (Real.pi / T)) * (Real.pi / T)] x :=
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact ((Real.hasDerivAt_sin _).comp x hlin).fun_neg.mul_const (Real.pi / T)
        · exact ((Real.hasDerivAt_cos _).comp x hlin).mul_const (Real.pi / T)
    have hd2_val : deriv (fun t ↦ (T / Real.pi) ^ (1 / 2 : ℝ) •
        ![-Real.sin (Real.pi / T * t) * (Real.pi / T),
          Real.cos (Real.pi / T * t) * (Real.pi / T)]) x =
        (T / Real.pi) ^ (1 / 2 : ℝ) •
          ![-(Real.cos (Real.pi / T * x) * (Real.pi / T)) * (Real.pi / T),
            (-Real.sin (Real.pi / T * x) * (Real.pi / T)) * (Real.pi / T)] :=
      (hv.const_smul ((T / Real.pi) ^ (1 / 2 : ℝ))).deriv
    rw [hd2_val]
    ext i; fin_cases i <;> simp [trigLift_apply] <;> ring
  have hdet := hΓ.det2_deriv x
  rw [hillPotential_apply, hd2, det2_smul_right,
    det2_swap (trigLift T x) (deriv (trigLift T) x), hdet]; ring

/-- For any orientation-preserving circle diffeomorphism $\varphi \in \mathrm{Diff}_+(S^1)$ with
lift $\Phi$, the Hill potential of the pulled-back curve `reparamFriezeLift (trigLift T) Φ` is
$(\pi / T)^2 (\Phi')^2 + \frac{1}{2} S(\Phi)$. -/
theorem hillPotential_reparam_trigLift {T : ℝ} (hT : 0 < T) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦ_pos : ∀ x, 0 < deriv Φ x) (x : ℝ) :
    hillPotential (reparamFriezeLift (trigLift T) Φ) x =
      deriv Φ x ^ 2 * (Real.pi / T) ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian Φ x := by
  have hΓ := isFriezeCurveLift_trigLift hT
  rw [hillPotential_reparamFriezeLift hΓ.contDiff hΓ.det2_deriv hΦ hΦ_pos x,
    hillPotential_trigLift hT (Φ x)]

/-- Explicit `Diff_+(S^1) / SL_2(ℝ)` bridge for `\label{thm:cfrsymp}`: for any
$\varphi \in \mathrm{Diff}_+(S^1)$ (`TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞`) and $T$-periodic
vector fields $\xi, \eta$ on $S^1$, the Virasoro–Kirillov symplectic form on the coadjoint orbit
at $k_\Phi = (\pi / T)^2 (\Phi')^2 + \frac{1}{2} S(\Phi)$ matches the continuous limit of the
discrete frieze cluster 2-form on the flag-normalized pullback curve lift. -/
theorem circleDiff_friezeCluster_continuous_limit_eq_kirillov {T : ℝ} [Fact (0 < T)]
    {φ : TauCeti.Diff 𝓘(ℝ) (AddCircle T) ∞} (hφ : IsOrientationPreservingCircleDiff φ)
    {ξ η : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hpξ : Function.Periodic ξ T)
    (hη : ContDiff ℝ ∞ η) (hpη : Function.Periodic η T) :
    ∃ (Φ : ℝ → ℝ) (hΓ : IsFriezeCurveLift T (reparamFriezeLift (trigLift T) Φ)),
      let Γ := reparamFriezeLift (trigLift T) Φ
      let g := friezeFlagNormSL2 hΓ
      let Γn := fun x ↦ g • Γ x
      let un := friezeGaugeFixTangentVec Γn (fun x ↦ g • virasoroCurveVec Γ ξ x)
      let vn := friezeGaugeFixTangentVec Γn (fun x ↦ g • virasoroCurveVec Γ η x)
      let kΦ := fun x ↦ deriv Φ x ^ 2 * (Real.pi / T) ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian Φ x
      kirillovVirasoroForm T kΦ ξ η = kirillovCurveSymplecticForm T Γn un vn ∧
        Tendsto (fun δ ↦ -∫ x in δ..(T - δ), friezeClusterDensity
            (fun z ↦ friezeOfLift Γn (0, z)) (fun z ↦ friezeVar Γn un (0, z))
            (fun z ↦ friezeVar Γn vn (0, z)) x)
          (𝓝[>] 0) (𝓝 (kirillovVirasoroForm T kΦ ξ η)) := by
  obtain ⟨Φ, hΦ, -, hper, hpos⟩ := (isOrientationPreservingCircleDiff_iff φ).mp hφ
  have hΓ := (isFriezeCurveLift_trigLift (Fact.out : 0 < T)).reparam hΦ hper hpos
  let Γ := reparamFriezeLift (trigLift T) Φ; let g := friezeFlagNormSL2 hΓ
  let Γn := fun x ↦ g • Γ x; have hΓn := hΓ.sl2_smul g
  have hflagn := isFriezeFlagLift2_friezeFlagNormSL2 hΓ
  let gu := fun x ↦ g • virasoroCurveVec Γ ξ x; let gv := fun x ↦ g • virasoroCurveVec Γ η x
  let un := friezeGaugeFixTangentVec Γn gu; let vn := friezeGaugeFixTangentVec Γn gv
  have hu := isFriezeTangentVec_virasoroCurveVec hΓ hξ hpξ
  have hv := isFriezeTangentVec_virasoroCurveVec hΓ hη hpη
  have hgu := hu.sl2_smul g; have hgv := hv.sl2_smul g
  have hun := isFriezeTangentVec_friezeGaugeFixTangentVec hΓn hgu
  have hvn := isFriezeTangentVec_friezeGaugeFixTangentVec hΓn hgv
  have hun_f := isFriezeGaugeFixed_friezeGaugeFixTangentVec hΓn hgu.contDiff
  have hvn_f := isFriezeGaugeFixed_friezeGaugeFixTangentVec hΓn hgv.contDiff
  have hK_eq : kirillovVirasoroForm T (fun x ↦ deriv Φ x ^ 2 * (Real.pi / T) ^ 2 +
      (1 / 2 : ℝ) * Dynamics.schwarzian Φ x) ξ η = kirillovCurveSymplecticForm T Γn un vn := by
    have hk_eq : (fun x ↦ deriv Φ x ^ 2 * (Real.pi / T) ^ 2 +
        (1 / 2 : ℝ) * Dynamics.schwarzian Φ x) = hillPotential Γ :=
      funext fun x ↦ (hillPotential_reparam_trigLift Fact.out hΦ hpos x).symm
    have hK_orig : kirillovVirasoroForm T (hillPotential Γ) ξ η =
        kirillovCurveSymplecticForm T Γ (virasoroCurveVec Γ ξ) (virasoroCurveVec Γ η) := by
      rw [kirillovCurveSymplecticForm_def, virasoroGenerator_virasoroCurveVec hΓ.det2_deriv ξ,
        virasoroGenerator_virasoroCurveVec hΓ.det2_deriv η]
    have hK_sl : kirillovCurveSymplecticForm T Γ (virasoroCurveVec Γ ξ) (virasoroCurveVec Γ η) =
        kirillovCurveSymplecticForm T Γn gu gv :=
      (kirillovCurveSymplecticForm_sl2_invariant g T hΓ _ _).symm
    have hK_gf :
        kirillovCurveSymplecticForm T Γn gu gv = kirillovCurveSymplecticForm T Γn un vn := by
      let X := friezeGaugeFixMatrix Γn gu; let Y := friezeGaugeFixMatrix Γn gv
      have hX : (-X).trace = 0 := by rw [Matrix.trace_neg,
        friezeGaugeFixMatrix_trace_eq_zero hΓn hgu, neg_zero]
      have hY : (-Y).trace = 0 := by rw [Matrix.trace_neg,
        friezeGaugeFixMatrix_trace_eq_zero hΓn hgv, neg_zero]
      rw [show un = fun x ↦ gu x + (-X) *ᵥ Γn x from funext fun x ↦ by
          simp [un, X, friezeGaugeFixTangentVec_apply, neg_mulVec, sub_eq_add_neg],
        show vn = fun x ↦ gv x + (-Y) *ᵥ Γn x from funext fun x ↦ by
          simp [vn, Y, friezeGaugeFixTangentVec_apply, neg_mulVec, sub_eq_add_neg],
        kirillovCurveSymplecticForm_gauge_right hΓn hgv hY,
        kirillovCurveSymplecticForm_gauge_left hΓn hgu hgv hX]
    rw [hk_eq, hK_orig, hK_sl, hK_gf]
  refine ⟨Φ, hΓ, hK_eq, ?_⟩
  have hlim := tendsto_friezeCluster_exhaustion_kirillov hΓn hflagn hun hvn hun_f hvn_f
  rwa [← hK_eq] at hlim

/-- Explicit non-zero Kirillov symplectic pairing witness on `trigLift (2 * Real.pi)` with
second Fourier modes $\xi(x) = \cos(2x)$, $\eta(x) = \sin(2x)$: $\omega_{\mathrm{Kir}} = -3\pi$. -/
theorem trigLift_kirillov_eq :
    let Γ := trigLift (2 * Real.pi)
    let ξ : ℝ → ℝ := fun x ↦ Real.cos (2 * x)
    let η : ℝ → ℝ := fun x ↦ Real.sin (2 * x)
    kirillovCurveSymplecticForm (2 * Real.pi) Γ (virasoroCurveVec Γ ξ) (virasoroCurveVec Γ η) =
      -3 * Real.pi := by
  intro Γ ξ η
  have hΓ := isFriezeCurveLift_trigLift (by positivity : 0 < 2 * Real.pi)
  have hk : hillPotential Γ = fun _ ↦ (1 / 4 : ℝ) := funext fun x ↦ by
    rw [hillPotential_trigLift (by positivity : 0 < 2 * Real.pi) x]
    have hpi : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hpi]; norm_num
  have hdk : ∀ x, deriv (hillPotential Γ) x = 0 := fun x ↦ by rw [hk, deriv_const]
  have hd1 : deriv η = fun x ↦ 2 * Real.cos (2 * x) := funext fun x ↦ by
    have h := ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).deriv
    exact h.trans (by ring)
  have hd2 : deriv (deriv η) = fun x ↦ -4 * Real.sin (2 * x) := funext fun x ↦ by
    rw [hd1]
    have h := (((Real.hasDerivAt_cos (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).const_mul (2 : ℝ)).deriv
    exact h.trans (by ring)
  have hd3 : ∀ x, deriv (deriv (deriv η)) x = -8 * Real.cos (2 * x) := fun x ↦ by
    rw [hd2]
    have h := (((Real.hasDerivAt_sin (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).const_mul (-4 : ℝ)).deriv
    exact h.trans (by ring)
  rw [kirillovCurveSymplecticForm_def, kirillovVirasoroForm_def,
    virasoroGenerator_virasoroCurveVec hΓ.det2_deriv,
    virasoroGenerator_virasoroCurveVec hΓ.det2_deriv]
  have hint_eq : (fun x ↦ ξ x * hillVar (hillPotential Γ) η x) =
      fun x ↦ -3 * Real.cos (2 * x) ^ 2 := funext fun x ↦ by
    rw [hillVar_apply, hd3 x, congrFun hd1 x, hdk x, hk]; dsimp [ξ, η]; ring
  rw [hint_eq]
  let Ψ : ℝ → ℝ := fun x ↦ -(3 / 2 : ℝ) * x - (3 / 8 : ℝ) * Real.sin (4 * x)
  have hΨ : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt Ψ (-3 * Real.cos (2 * x) ^ 2) x := fun x _ ↦ by
    have t1 := (hasDerivAt_id' x).const_mul (-(3 / 2 : ℝ))
    have t2 := (((Real.hasDerivAt_sin (4 * x)).comp x
      ((hasDerivAt_id x).const_mul 4)).const_mul (3 / 8 : ℝ))
    refine (t1.fun_sub t2).congr_deriv ?_
    have hcos4 : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
      have h := Real.cos_two_mul (2 * x)
      rwa [show 2 * (2 * x) = 4 * x by ring] at h
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ
    ((by continuity : Continuous _).intervalIntegrable 0 (2 * Real.pi))]
  have hsin8 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [show 4 * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
  simp [Ψ, hsin8]; ring

/-- Non-degeneracy witness: `kirillovCurveSymplecticForm` is strictly non-zero on
`trigLift (2 * Real.pi)`. -/
theorem trigLift_kirillov_ne_zero :
    let Γ := trigLift (2 * Real.pi)
    kirillovCurveSymplecticForm (2 * Real.pi) Γ
        (virasoroCurveVec Γ (fun x ↦ Real.cos (2 * x)))
        (virasoroCurveVec Γ (fun x ↦ Real.sin (2 * x))) ≠ 0 := by
  dsimp only; rw [trigLift_kirillov_eq]; linarith [Real.pi_pos]

end Papers.arxiv_2603_19872

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Xiaoqian Gong, Alexander Keimer,
   "Analysis of the long-term behavior of the "Bando--follow-the-leader'' car-following model",
   arXiv:2603.00300, https://arxiv.org/abs/2603.00300. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00300.Model
public import Papers.arxiv_2603_00300.WellPosedness
public import Papers.arxiv_2603_00300.Equilibrium
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Linearization, Phase-Plane Decomposition, and Regions $B$ and $E$ Decay

This module formalizes Section 4.1 (Part 1) of `arXiv:2603.00300v1` for the two-vehicle
Bando--FtL system with constant leader velocity $v^*$: the equilibrium Jacobian and eigenvalues
(Eqs. 4.3–4.4, Remark 4.1), the follow-the-leader dominance condition on $\beta$
(Assumption 5, Remark 4.2), the six phase-plane regions $A, B, C, D, E, F$ and boundary dichotomy
(Eqs. 4.5–4.10), and exponential convergence in regions $B$ and $E$ (Lemma 4.3). Forward
invariance of $\overline{A} \cup \overline{D}$ (Lemma 4.4) is in `PhasePlaneInvariance.lean`.

## Main declarations

* `twoVehicleJacobian` / `twoVehicleEigPlus` / `twoVehicleEigMinus` /
  `twoVehicleJacobian_charpoly_roots`: local linearization at $(h^*, 0)$ (Eqs. 4.3–4.4).
* `SatisfiesBetaAssump` / `exampleOVBetaWeight_le_at_critical`: Assumption 5 and explicit
  critical-point bound for the hyperbolic-tangent optimal velocity function (Remark 4.2).
* `InRegionA`..`InRegionF` / `InClosureA` / `InClosureD` / `phaseRegion_dichotomy_BE`: phase
  regions and exit-boundary dichotomy (Eqs. 4.5–4.10).
* `twoVehicle_regionB_exp_decay` / `twoVehicle_regionE_exp_decay`: exponential decay in regions
  $B$ and $E$ at rate $\lambda = \min\{\alpha + \beta / h_0^2, \beta / (h^*)^2\}$ (Lemma 4.3).

## Source correspondence

* `ex_article.tex`, Eqs. (4.1)–(4.4), `assump_1` (Assumption 5), Remark 4.2.
* `ex_article.tex`, Eqs. (4.5)–(4.10), `lem:BE` (Lemma 4.3).

## Formalization notes

None (Lemma 4.3 holds as stated in both regions $B$ and $E$; Lemma 4.4's boundary-invariance
note is in `PhasePlaneInvariance.lean`).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2603_00300

/-! ### Scalar Grönwall helper -/

private lemma scalar_gronwall_exp {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Icc a b, f' s ≤ K * f s) :
    f b ≤ f a * Real.exp (K * (b - a)) := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-K * (s - a))
  have hg_deriv : ∀ s ∈ Icc a b,
      HasDerivAt g ((f' s - K * f s) * Real.exp (-K * (s - a))) s := by
    intro s hs
    have h1 : HasDerivAt (fun u ↦ -K * (u - a)) (-K) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-K)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-K * (u - a)))
        (Real.exp (-K * (s - a)) * -K) s := by
      convert (Real.hasDerivAt_exp (-K * (s - a))).comp s h1 using 1
      ext u; rfl
    convert (hf s hs).mul h2 using 1
    ring
  have hg_anti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    rw [(hg_deriv s hs_mem).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs_mem)) (Real.exp_nonneg _)
  have hgb : g b ≤ g a := hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp [g] at hgb
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hgb
  have hmul := mul_le_mul_of_nonneg_right hgb (Real.exp_nonneg (K * (b - a)))
  calc f b = f b * (Real.exp (-K * (b - a)) * Real.exp (K * (b - a))) := by
        rw [← Real.exp_add]
        have : -K * (b - a) + K * (b - a) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
    _ = f b * Real.exp (-K * (b - a)) * Real.exp (K * (b - a)) := by ring
    _ ≤ f a * Real.exp (K * (b - a)) := hmul

/-! ### Local linearization at equilibrium $(h^*, 0)$ (Eqs. 4.3–4.4, Remark 4.1) -/

/-- Jacobian matrix $J|_{(h^*, 0)} = \begin{bmatrix} 0 & 1 \\ -\alpha V'(h^*) &
-\alpha - \beta / (h^*)^2 \end{bmatrix}$ of the two-vehicle relative system at $(h^*, 0)$
from Eq. (4.3). -/
noncomputable def twoVehicleJacobian (α β hStar dVStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -α * dVStar, -(α + β / hStar ^ 2)]

lemma twoVehicleJacobian_trace (α β hStar dVStar : ℝ) :
    Matrix.trace (twoVehicleJacobian α β hStar dVStar) = -(α + β / hStar ^ 2) := by
  simp [twoVehicleJacobian, Matrix.trace]

lemma twoVehicleJacobian_det (α β hStar dVStar : ℝ) :
    Matrix.det (twoVehicleJacobian α β hStar dVStar) = α * dVStar := by
  simp [twoVehicleJacobian, Matrix.det_fin_two]

/-- Larger root $\lambda_1$ of the characteristic polynomial of $J|_{(h^*, 0)}$ from Eq. (4.4). -/
noncomputable def twoVehicleEigPlus (α β hStar dVStar : ℝ) : ℝ :=
  (-(α + β / hStar ^ 2) + Real.sqrt ((α + β / hStar ^ 2) ^ 2 - 4 * α * dVStar)) / 2

/-- Smaller root $\lambda_2$ of the characteristic polynomial of $J|_{(h^*, 0)}$ from Eq. (4.4). -/
noncomputable def twoVehicleEigMinus (α β hStar dVStar : ℝ) : ℝ :=
  (-(α + β / hStar ^ 2) - Real.sqrt ((α + β / hStar ^ 2) ^ 2 - 4 * α * dVStar)) / 2

/-- Characteristic equation and strict negativity of real eigenvalues when $\alpha, \beta,
V'(h^*) > 0$ (Eq. 4.4, Remark 4.1). -/
theorem twoVehicleJacobian_charpoly_roots {α β hStar dVStar : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hhStar : hStar ≠ 0) (hdV : 0 < dVStar)
    (hdisc : 0 ≤ (α + β / hStar ^ 2) ^ 2 - 4 * α * dVStar) :
    let tr := Matrix.trace (twoVehicleJacobian α β hStar dVStar)
    let det := Matrix.det (twoVehicleJacobian α β hStar dVStar)
    let l1 := twoVehicleEigPlus α β hStar dVStar
    let l2 := twoVehicleEigMinus α β hStar dVStar
    l1 ^ 2 - tr * l1 + det = 0 ∧ l2 ^ 2 - tr * l2 + det = 0 ∧ l2 ≤ l1 ∧ l1 < 0 := by
  intro tr det l1 l2
  have htr : tr = -(α + β / hStar ^ 2) := twoVehicleJacobian_trace α β hStar dVStar
  have hdet : det = α * dVStar := twoVehicleJacobian_det α β hStar dVStar
  set B := α + β / hStar ^ 2
  set D := Real.sqrt (B ^ 2 - 4 * α * dVStar)
  have hD_sq : D ^ 2 = B ^ 2 - 4 * α * dVStar := Real.sq_sqrt hdisc
  have hB_pos : 0 < B := add_pos hα (div_pos hβ (sq_pos_of_ne_zero hhStar))
  have hD_lt_B : D < B := by
    have hlt : B ^ 2 - 4 * α * dVStar < B ^ 2 := by nlinarith
    calc D = Real.sqrt (B ^ 2 - 4 * α * dVStar) := rfl
      _ < Real.sqrt (B ^ 2) := Real.sqrt_lt_sqrt hdisc hlt
      _ = B := Real.sqrt_sq hB_pos.le
  have hl1 : l1 = (-B + D) / 2 := rfl
  have hl2 : l2 = (-B - D) / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr, hdet, hl1]
    calc ((-B + D) / 2) ^ 2 - -B * ((-B + D) / 2) + α * dVStar
        = (D ^ 2 - (B ^ 2 - 4 * α * dVStar)) / 4 := by ring
      _ = 0 := by rw [hD_sq]; ring
  · rw [htr, hdet, hl2]
    calc ((-B - D) / 2) ^ 2 - -B * ((-B - D) / 2) + α * dVStar
        = (D ^ 2 - (B ^ 2 - 4 * α * dVStar)) / 4 := by ring
      _ = 0 := by rw [hD_sq]; ring
  · rw [hl1, hl2]
    have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
    linarith
  · rw [hl1]
    linarith

/-! ### Assumption 4.2 and explicit critical-point bound (Remark 4.3) -/

/-- Assumption 4.2 (`assump_1`, Eq. 4.5):
$\beta \ge \max_{h \in [h_{\min}, h_{\max}]} V'(h) h^2$. -/
@[expose] def SatisfiesBetaAssump (V : OptimalVelocityFn) (β hMinVal hMaxVal : ℝ) : Prop :=
  ∀ h ∈ Icc hMinVal hMaxVal, V.derivFun h * h ^ 2 ≤ β

/-- Explicit weight function $F(h) = V'(h) h^2$ for the hyperbolic-tangent optimal velocity
function of Remark 2.3 and Remark 4.3. -/
noncomputable def exampleOVBetaWeight (vMax l c ds h : ℝ) : ℝ :=
  c * vMax / (1 + Real.tanh (l + ds)) * (1 - Real.tanh (c * h - ds) ^ 2) * h ^ 2

private lemma tanhOVDerivRaw_eq (vMax l c ds h : ℝ) :
    tanhOVDerivRaw vMax l c ds h =
      c * vMax / (1 + Real.tanh (l + ds)) * (1 / Real.cosh (c * h - ds) ^ 2) := rfl

lemma exampleOVBetaWeight_eq_deriv_mul_sq (vMax l c ds h : ℝ) :
    tanhOVDerivRaw vMax l c ds h * h ^ 2 = exampleOVBetaWeight vMax l c ds h := by
  rw [tanhOVDerivRaw_eq]
  unfold exampleOVBetaWeight
  have hcosh_ne : Real.cosh (c * h - ds) ≠ 0 := (Real.cosh_pos _).ne'
  have hsech : 1 - Real.tanh (c * h - ds) ^ 2 = 1 / Real.cosh (c * h - ds) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid := Real.cosh_sq_sub_sinh_sq (c * h - ds)
    field_simp
    exact hid
  rw [hsech]

private lemma hasDerivAt_log_cosh_sub_log {c ds x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (Real.cosh (c * t - ds)) - Real.log t)
      (c * Real.tanh (c * x - ds) - 1 / x) x := by
  have h1 : HasDerivAt (fun t ↦ c * t - ds) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).sub_const ds
  have h2 : HasDerivAt (fun t ↦ Real.cosh (c * t - ds)) (Real.sinh (c * x - ds) * c) x := by
    convert (Real.hasDerivAt_cosh (c * x - ds)).comp x h1 using 1
    ext u; rfl
  have h3 : HasDerivAt (fun t ↦ Real.log (Real.cosh (c * t - ds)))
      (Real.sinh (c * x - ds) * c / Real.cosh (c * x - ds)) x :=
    h2.log (Real.cosh_pos _).ne'
  have h4 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  convert h3.sub h4 using 1
  rw [Real.tanh_eq_sinh_div_cosh, one_div]
  ring

private lemma hasDerivAt_tanh_sub_inv {c ds x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ c * Real.tanh (c * t - ds) - 1 / t)
      (c ^ 2 / Real.cosh (c * x - ds) ^ 2 + 1 / x ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ c * t - ds) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).sub_const ds
  have h2 : HasDerivAt (fun t ↦ c * Real.tanh (c * t - ds))
      (c * (1 / Real.cosh (c * x - ds) ^ 2 * c)) x := by
    convert ((Real.hasDerivAt_tanh (c * x - ds)).comp x h1).const_mul c using 1
    ext u; rfl
  have h3 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  convert h2.sub h3 using 1
  · ext t; simp only [one_div]; rfl
  · simp only [one_div]; ring

/-- Global optimality of the critical point $\hat{h} > 0$ solving $c\hat{h}\tanh(c\hat{h}-d_s) = 1$
for $F(h) = V'(h) h^2$ (Remark 4.3). -/
theorem exampleOVBetaWeight_le_at_critical {vMax l c ds hHat h : ℝ}
    (hvMax : 0 < vMax) (hc : 0 < c)
    (hhHat : 0 < hHat) (hcrit : c * hHat * Real.tanh (c * hHat - ds) = 1) (hh : 0 < h) :
    exampleOVBetaWeight vMax l c ds hHat =
      c * vMax / (1 + Real.tanh (l + ds)) * (hHat ^ 2 - 1 / c ^ 2) ∧
    exampleOVBetaWeight vMax l c ds h ≤ exampleOVBetaWeight vMax l c ds hHat := by
  refine ⟨?_, ?_⟩
  · unfold exampleOVBetaWeight
    have htanh_eq : Real.tanh (c * hHat - ds) * hHat = 1 / c := by
      have hc_ne : c ≠ 0 := hc.ne'
      calc Real.tanh (c * hHat - ds) * hHat
          = (c * hHat * Real.tanh (c * hHat - ds)) / c := by field_simp
        _ = 1 / c := by rw [hcrit]
    have hsq : (1 - Real.tanh (c * hHat - ds) ^ 2) * hHat ^ 2 = hHat ^ 2 - 1 / c ^ 2 := by
      calc (1 - Real.tanh (c * hHat - ds) ^ 2) * hHat ^ 2
          = hHat ^ 2 - (Real.tanh (c * hHat - ds) * hHat) ^ 2 := by ring
        _ = hHat ^ 2 - (1 / c) ^ 2 := by rw [htanh_eq]
        _ = hHat ^ 2 - 1 / c ^ 2 := by ring
    rw [mul_assoc, hsq]
  · let φ : ℝ → ℝ := fun t ↦ Real.log (Real.cosh (c * t - ds)) - Real.log t
    let dφ : ℝ → ℝ := fun t ↦ c * Real.tanh (c * t - ds) - 1 / t
    have hdφ_mono : MonotoneOn dφ (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx ↦ (hasDerivAt_tanh_sub_inv hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hasDerivAt_tanh_sub_inv (interior_subset hx)).differentiableAt
          |>.differentiableWithinAt)
        fun x hx ↦ ?_
      have hx' : 0 < x := interior_subset hx
      rw [(hasDerivAt_tanh_sub_inv hx').deriv]
      positivity
    have hdφ_zero : dφ hHat = 0 := by
      dsimp [dφ]
      have hhHat_ne : hHat ≠ 0 := hhHat.ne'
      calc c * Real.tanh (c * hHat - ds) - 1 / hHat
          = (c * hHat * Real.tanh (c * hHat - ds) - 1) / hHat := by field_simp
        _ = 0 := by rw [hcrit]; ring
    have hφ_ge : φ hHat ≤ φ h := by
      rcases le_or_gt hHat h with hle | hgt
      · have hmono : MonotoneOn φ (Ici hHat) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici hHat)
            (fun x hx ↦ (hasDerivAt_log_cosh_sub_log (lt_of_lt_of_le hhHat hx)).continuousAt
              |>.continuousWithinAt)
            (fun x hx ↦ (hasDerivAt_log_cosh_sub_log (lt_of_lt_of_le hhHat (interior_subset hx)))
              |>.differentiableAt.differentiableWithinAt)
            fun x hx ↦ ?_
          have hx' : 0 < x := lt_of_lt_of_le hhHat (interior_subset hx)
          rw [(hasDerivAt_log_cosh_sub_log hx').deriv]
          have := hdφ_mono hhHat hx' (interior_subset hx)
          dsimp [dφ] at this
          linarith
        exact hmono le_rfl hle hle
      · have hanti : AntitoneOn φ (Ioc 0 hHat) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 hHat)
            (fun x hx ↦ (hasDerivAt_log_cosh_sub_log hx.1).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hasDerivAt_log_cosh_sub_log (interior_subset hx).1).differentiableAt
              |>.differentiableWithinAt)
            fun x hx ↦ ?_
          have hx_mem := interior_subset hx
          rw [(hasDerivAt_log_cosh_sub_log hx_mem.1).deriv]
          have := hdφ_mono hx_mem.1 hhHat hx_mem.2
          dsimp [dφ] at this
          linarith
        exact hanti ⟨hh, hgt.le⟩ ⟨hhHat, le_rfl⟩ hgt.le
    have hlog_le : Real.log (Real.cosh (c * hHat - ds) / hHat) ≤
        Real.log (Real.cosh (c * h - ds) / h) := by
      rw [Real.log_div (Real.cosh_pos _).ne' hhHat.ne',
        Real.log_div (Real.cosh_pos _).ne' hh.ne']
      exact hφ_ge
    have hratio : Real.cosh (c * hHat - ds) / hHat ≤ Real.cosh (c * h - ds) / h :=
      (Real.log_le_log_iff (div_pos (Real.cosh_pos _) hhHat) (div_pos (Real.cosh_pos _) hh)).mp
        hlog_le
    have hinv_ratio : h / Real.cosh (c * h - ds) ≤ hHat / Real.cosh (c * hHat - ds) := by
      rw [div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
      rw [div_le_div_iff₀ hhHat hh] at hratio
      linarith
    have hsq_ratio : (h / Real.cosh (c * h - ds)) ^ 2 ≤
        (hHat / Real.cosh (c * hHat - ds)) ^ 2 := by
      have hnonneg : 0 ≤ h / Real.cosh (c * h - ds) := div_nonneg hh.le (Real.cosh_pos _).le
      nlinarith
    rw [← exampleOVBetaWeight_eq_deriv_mul_sq, ← exampleOVBetaWeight_eq_deriv_mul_sq,
      tanhOVDerivRaw_eq, tanhOVDerivRaw_eq]
    have htanh_l : 0 < 1 + Real.tanh (l + ds) := by
      have h1 : Real.tanh (-(l + ds)) < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq,
          neg_neg]
        linarith [Real.exp_pos (l + ds)]
      rw [Real.tanh_neg] at h1
      linarith
    have hpref_nn : 0 ≤ c * vMax / (1 + Real.tanh (l + ds)) := by positivity
    have h_eq1 : c * vMax / (1 + Real.tanh (l + ds)) * (1 / Real.cosh (c * h - ds) ^ 2) * h ^ 2 =
        (c * vMax / (1 + Real.tanh (l + ds))) * (h / Real.cosh (c * h - ds)) ^ 2 := by ring
    have h_eq2 :
        c * vMax / (1 + Real.tanh (l + ds)) * (1 / Real.cosh (c * hHat - ds) ^ 2) * hHat ^ 2 =
        (c * vMax / (1 + Real.tanh (l + ds))) * (hHat / Real.cosh (c * hHat - ds)) ^ 2 := by
      ring
    rw [h_eq1, h_eq2]
    exact mul_le_mul_of_nonneg_left hsq_ratio hpref_nn

/-! ### Phase-plane regions $A, B, C, D, E, F$ and boundary dichotomy (Eqs. 4.5–4.10) -/

/-- Region $A = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid v^* > v > V\}$ from Eq. (4.5). -/
@[expose] def InRegionA (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ Vh < v ∧ v < vStar

/-- Region $B = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid v^* > V > v\}$ from Eq. (4.5). -/
@[expose] def InRegionB (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ v < Vh ∧ Vh < vStar

/-- Region $C = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid V > v^* > v\}$ from Eq. (4.6). -/
@[expose] def InRegionC (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ v < vStar ∧ vStar < Vh

/-- Region $D = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid V > v > v^*\}$ from Eq. (4.6). -/
@[expose] def InRegionD (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ vStar < v ∧ v < Vh

/-- Region $E = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid v > V > v^*\}$ from Eq. (4.7). -/
@[expose] def InRegionE (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ vStar < Vh ∧ Vh < v

/-- Region $F = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid v > v^* > V\}$ from Eq. (4.7). -/
@[expose] def InRegionF (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ Vh < vStar ∧ vStar < v

/-- Closure $\overline{A} = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid V \le v \le v^*\}$. -/
@[expose] def InClosureA (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ Vh ≤ v ∧ v ≤ vStar

/-- Closure $\overline{D} = \{(v, V) \in \mathbb{R}_{\ge 0}^2 \mid v^* \le v \le V\}$. -/
@[expose] def InClosureD (vStar v Vh : ℝ) : Prop := 0 ≤ v ∧ 0 ≤ Vh ∧ vStar ≤ v ∧ v ≤ Vh

/-- Exit boundary $\partial B$ from Eq. (4.9). -/
@[expose] def InBoundaryB (vStar v Vh : ℝ) : Prop :=
  0 ≤ v ∧ 0 ≤ Vh ∧ ((Vh = vStar ∧ v ≤ vStar) ∨ (v = Vh ∧ Vh < vStar))

/-- Exit boundary $\partial E$ from Eq. (4.10). -/
@[expose] def InBoundaryE (vStar v Vh : ℝ) : Prop :=
  0 ≤ v ∧ 0 ≤ Vh ∧ ((Vh = vStar ∧ vStar ≤ v) ∨ (v = Vh ∧ vStar < Vh))

lemma inClosureA_bounds {vStar v Vh : ℝ} (h : InClosureA vStar v Vh) : Vh ≤ v ∧ v ≤ vStar :=
  ⟨h.2.2.1, h.2.2.2⟩

lemma inClosureD_bounds {vStar v Vh : ℝ} (h : InClosureD vStar v Vh) : vStar ≤ v ∧ v ≤ Vh :=
  ⟨h.2.2.1, h.2.2.2⟩

/-- Every point $(v, V) \in \mathbb{R}_{\ge 0}^2$ lies in $B$, $E$, $\partial B$, $\partial E$, or
$\overline{A} \cup \overline{D} \cup C \cup F$. -/
lemma phasePlane_partition (vStar v Vh : ℝ) (hv : 0 ≤ v) (hV : 0 ≤ Vh) :
    InRegionB vStar v Vh ∨ InRegionE vStar v Vh ∨
    InBoundaryB vStar v Vh ∨ InBoundaryE vStar v Vh ∨
    InClosureA vStar v Vh ∨ InClosureD vStar v Vh ∨
    InRegionC vStar v Vh ∨ InRegionF vStar v Vh := by
  rcases lt_trichotomy v vStar with hv_lt | rfl | hv_gt
  · rcases lt_trichotomy Vh v with hV_lt | rfl | hV_gt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, hV_lt.le, hv_lt.le⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, le_rfl, hv_lt.le⟩))))
    · rcases lt_trichotomy Vh vStar with hVs_lt | rfl | hVs_gt
      · exact Or.inl ⟨hv, hV, hV_gt, hVs_lt⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hV, Or.inl ⟨rfl, hv_lt.le⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, hv_lt, hVs_gt⟩))))))
  · rcases le_or_gt Vh v with hV_le | hV_gt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, hV_le, le_rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, le_rfl, hV_gt.le⟩)))))
  · rcases lt_trichotomy Vh vStar with hVs_lt | rfl | hVs_gt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hV, hVs_lt, hv_gt⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, Or.inl ⟨rfl, hv_gt.le⟩⟩)))
    · rcases lt_trichotomy Vh v with hV_lt | rfl | hV_gt
      · exact Or.inr (Or.inl ⟨hv, hV, hVs_gt, hV_lt⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, hv_gt.le, le_rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hV, hv_gt.le, hV_gt.le⟩)))))

private lemma first_exit_strict_interval {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (h0 : f 0 < g 0) (hnot_all : ¬ ∀ t : ℝ, 0 ≤ t → f t < g t) :
    ∃ tHat : ℝ, 0 < tHat ∧ (∀ s ∈ Ico (0 : ℝ) tHat, f s < g s) ∧ f tHat = g tHat := by
  push Not at hnot_all
  obtain ⟨τ, hτ, hgeτ⟩ := hnot_all
  let S := {s ∈ Icc (0 : ℝ) τ | g s ≤ f s}
  have hS_ne : S.Nonempty := ⟨τ, ⟨hτ, le_rfl⟩, hgeτ⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = Icc 0 τ ∩ (fun s ↦ g s - f s) ⁻¹' Iic 0 := by
      ext s
      simp only [S, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
      rfl
    rw [hS_eq]
    exact ((hg_cont.mono Icc_subset_Ici_self).sub (hf_cont.mono Icc_subset_Ici_self))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tHat := sInf S
  have htHat_mem : tHat ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htHat_pos : 0 < tHat := lt_of_le_of_ne htHat_mem.1.1 fun hzero ↦ by
    rw [← hzero] at htHat_mem
    linarith [htHat_mem.2]
  have hlt_on : ∀ s ∈ Ico (0 : ℝ) tHat, f s < g s := by
    intro s hs
    by_contra hge
    push Not at hge
    have : tHat ≤ s := csInf_le hS_bdd ⟨⟨hs.1, le_trans hs.2.le htHat_mem.1.2⟩, hge⟩
    linarith [hs.2]
  have hle_at : f tHat ≤ g tHat := by
    have hlim : Tendsto (fun s ↦ g s - f s) (𝓝[Ioo 0 tHat] tHat) (𝓝 (g tHat - f tHat)) :=
      ((hg_cont.mono Icc_subset_Ici_self).sub (hf_cont.mono Icc_subset_Ici_self) tHat
        htHat_mem.1).tendsto.mono_left (nhdsWithin_mono tHat fun _ hs ↦ ⟨hs.1.le,
          le_trans hs.2.le htHat_mem.1.2⟩)
    have hne : NeBot (𝓝[Ioo 0 tHat] tHat) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo htHat_pos.ne]; exact ⟨htHat_pos.le, le_rfl⟩)
    have g1 := ge_of_tendsto (b := 0) hlim (eventually_nhdsWithin_of_forall fun u hu ↦ by
      linarith [hlt_on u ⟨hu.1.le, hu.2⟩])
    linarith
  exact ⟨tHat, htHat_pos, hlt_on, le_antisymm hle_at htHat_mem.2⟩

/-- Finite-time boundary dichotomy for trajectories starting in $B$ or $E$ (Section 4.1,
Cases 1–2 before Lemma 4.4). -/
theorem phaseRegion_dichotomy_BE {vStar : ℝ} {v Vh : ℝ → ℝ}
    (hv_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ v t) (hV_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Vh t)
    (hv_cont : ContinuousOn v (Ici 0)) (hV_cont : ContinuousOn Vh (Ici 0)) :
    (InRegionB vStar (v 0) (Vh 0) →
      (∀ t : ℝ, 0 ≤ t → InRegionB vStar (v t) (Vh t)) ∨
      (∃ tHat : ℝ, 0 < tHat ∧ InBoundaryB vStar (v tHat) (Vh tHat))) ∧
    (InRegionE vStar (v 0) (Vh 0) →
      (∀ t : ℝ, 0 ≤ t → InRegionE vStar (v t) (Vh t)) ∨
      (∃ tHat : ℝ, 0 < tHat ∧ InBoundaryE vStar (v tHat) (Vh tHat))) := by
  refine ⟨fun hB0 ↦ ?_, fun hE0 ↦ ?_⟩
  · by_cases hall : ∀ t : ℝ, 0 ≤ t → InRegionB vStar (v t) (Vh t)
    · exact Or.inl hall
    · have hnot_min : ¬ ∀ t : ℝ, 0 ≤ t → max (v t - Vh t) (Vh t - vStar) < 0 := by
        intro hlt
        exact hall fun t ht ↦
          ⟨hv_nn t ht, hV_nn t ht, by linarith [(max_lt_iff.mp (hlt t ht)).1],
            by linarith [(max_lt_iff.mp (hlt t ht)).2]⟩
      have h0_min : max (v 0 - Vh 0) (Vh 0 - vStar) < 0 :=
        max_lt (sub_neg.mpr hB0.2.2.1) (sub_neg.mpr hB0.2.2.2)
      obtain ⟨tHat, htHat_pos, _, heq⟩ :=
        first_exit_strict_interval ((hv_cont.sub hV_cont).sup
          (hV_cont.sub continuousOn_const)) continuousOn_const h0_min hnot_min
      refine Or.inr ⟨tHat, htHat_pos, hv_nn tHat htHat_pos.le, hV_nn tHat htHat_pos.le, ?_⟩
      rcases max_cases (v tHat - Vh tHat) (Vh tHat - vStar) with ⟨hmax, hge⟩ | ⟨hmax, hlt⟩
      · have hvv : v tHat = Vh tHat := sub_eq_zero.mp (hmax.symm.trans heq)
        have hVs : Vh tHat ≤ vStar := by linarith [hmax.symm.trans heq]
        rcases eq_or_lt_of_le hVs with hV_eq | hV_lt
        · exact Or.inl ⟨hV_eq, hV_eq ▸ hvv.le⟩
        · exact Or.inr ⟨hvv, hV_lt⟩
      · have hVs : Vh tHat = vStar := sub_eq_zero.mp (hmax.symm.trans heq)
        have hvv : v tHat ≤ vStar := by linarith [hmax.symm.trans heq]
        exact Or.inl ⟨hVs, hvv⟩
  · by_cases hall : ∀ t : ℝ, 0 ≤ t → InRegionE vStar (v t) (Vh t)
    · exact Or.inl hall
    · have hnot_min : ¬ ∀ t : ℝ, 0 ≤ t → max (vStar - Vh t) (Vh t - v t) < 0 := by
        intro hlt
        exact hall fun t ht ↦
          ⟨hv_nn t ht, hV_nn t ht, by linarith [(max_lt_iff.mp (hlt t ht)).1],
            by linarith [(max_lt_iff.mp (hlt t ht)).2]⟩
      have h0_min : max (vStar - Vh 0) (Vh 0 - v 0) < 0 :=
        max_lt (sub_neg.mpr hE0.2.2.1) (sub_neg.mpr hE0.2.2.2)
      obtain ⟨tHat, htHat_pos, _, heq⟩ :=
        first_exit_strict_interval ((continuousOn_const.sub hV_cont).sup
          (hV_cont.sub hv_cont)) continuousOn_const h0_min hnot_min
      refine Or.inr ⟨tHat, htHat_pos, hv_nn tHat htHat_pos.le, hV_nn tHat htHat_pos.le, ?_⟩
      rcases max_cases (vStar - Vh tHat) (Vh tHat - v tHat) with ⟨hmax, hge⟩ | ⟨hmax, hlt⟩
      · have hVs : Vh tHat = vStar := eq_comm.mp (sub_eq_zero.mp (hmax.symm.trans heq))
        have hvv : vStar ≤ v tHat := by linarith [hmax.symm.trans heq]
        exact Or.inl ⟨hVs, hvv⟩
      · have hvv : v tHat = Vh tHat := eq_comm.mp (sub_eq_zero.mp (hmax.symm.trans heq))
        have hVs : vStar ≤ Vh tHat := by linarith [hmax.symm.trans heq]
        rcases eq_or_lt_of_le hVs with hV_eq | hV_gt
        · exact Or.inl ⟨hV_eq.symm, hV_eq ▸ hvv.ge⟩
        · exact Or.inr ⟨hvv, hV_gt⟩

/-! ### Exponential decay in regions $B$ and $E$ (Lemma 4.3, `lem:BE`) -/

/-- Convergence $h(t) \to V^{-1}(v^*)$ whenever $V(h(t)) \to v^* \in (V(0), v_{\max})$ and
$h(t) \ge d_{\min} > 0$. -/
theorem tendsto_headway_of_tendsto_OV {V : OptimalVelocityFn} {vStar dMin : ℝ}
    (hdMin : 0 < dMin) (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    {h : ℝ → ℝ} (hh_ge : ∀ t : ℝ, 0 ≤ t → dMin ≤ h t)
    (hlim : Tendsto (fun t ↦ V (h t)) atTop (𝓝 vStar)) :
    Tendsto h atTop (𝓝 (V.invVel vStar)) := by
  set hStar := V.invVel vStar
  have hhStar_pos : 0 < hStar := V.invVel_pos hvStar
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  set δ := min (ε / 2) (hStar / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hhStar_pos)
  have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ hStar / 2 := min_le_right _ _
  have hh_lo : 0 < hStar - δ := by linarith
  have hh_hi : hStar < hStar + δ := by linarith [hδ_pos]
  have hV_lo : V (hStar - δ) < vStar := by
    calc V (hStar - δ) < V hStar := V.strictMonoOn hh_lo.le hhStar_pos.le (by linarith [hδ_pos])
      _ = vStar := V.apply_invVel ⟨hvStar.1.le, hvStar.2⟩
  have hV_hi : vStar < V (hStar + δ) := by
    calc vStar = V hStar := (V.apply_invVel ⟨hvStar.1.le, hvStar.2⟩).symm
      _ < V (hStar + δ) := V.strictMonoOn hhStar_pos.le (lt_trans hhStar_pos hh_hi).le hh_hi
  set η := min (vStar - V (hStar - δ)) (V (hStar + δ) - vStar)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hV_lo) (sub_pos.mpr hV_hi)
  have hη_le1 : η ≤ vStar - V (hStar - δ) := min_le_left _ _
  have hη_le2 : η ≤ V (hStar + δ) - vStar := min_le_right _ _
  obtain ⟨N, hN⟩ := hlim η hη_pos
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hdist := hN t htN
  rw [Real.dist_eq, abs_lt] at hdist
  have hh_pos : 0 < h t := lt_of_lt_of_le hdMin (hh_ge t ht0)
  have h1 : hStar - δ < h t := by
    by_contra hle
    push Not at hle
    have hVm := V.monotoneOn hh_pos.le hh_lo.le hle
    linarith [hdist.1]
  have h2 : h t < hStar + δ := by
    by_contra hge
    push Not at hge
    have hVm := V.monotoneOn (lt_trans hhStar_pos hh_hi).le hh_pos.le hge
    linarith [hdist.2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_abs_le_exp {f : ℝ → ℝ} {C r : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hbnd : ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * Real.exp (-r * t)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim0 : Tendsto (fun t ↦ C * Real.exp (-r * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hr)).const_mul C
  rw [Metric.tendsto_atTop] at hlim0
  obtain ⟨N, hN⟩ := hlim0 ε hε
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have hN' := hN t (le_trans (le_max_left _ _) ht)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN'
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hbnd t ht0) hN'

/-- Exponential convergence to equilibrium $(h^*, v^*)$ when $(v(t), V(h(t))) \in B$ for all
$t \ge 0$ (Lemma 4.3, `lem:BE`, Case 1, Eqs. 4.11–4.14). -/
theorem twoVehicle_regionB_exp_decay
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    (hB_all : ∀ t : ℝ, 0 ≤ t → InRegionB vStar (v t) (V (headway l xLead x t))) :
    let h₀ := xLead₀ - x₀ - l
    let hStar := V.invVel vStar
    let lam := min (α + β / h₀ ^ 2) (β / hStar ^ 2)
    0 < h₀ ∧ 0 < hStar ∧ 0 < lam ∧
    (∀ t : ℝ, 0 ≤ t →
      (vStar - v₀) * Real.exp (-(α + β / h₀ ^ 2) * t) ≤ vStar - v t ∧
      vStar - v t ≤ (vStar - v₀) * Real.exp (-(β / hStar ^ 2) * t) ∧
      |v t - vStar| + |V (headway l xLead x t) - vStar| ≤
        2 * (vStar - v₀) * Real.exp (-lam * t) ∧
      |headway l xLead x t - hStar| ≤
        ((vStar - v₀) / lam) * Real.exp (-lam * t)) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Tendsto (fun t ↦ V (headway l xLead x t)) atTop (𝓝 vStar) ∧
    Tendsto (headway l xLead x) atTop (𝓝 hStar) := by
  intro h₀ hStar lam
  have hh₀_pos : 0 < h₀ := by
    simpa [h₀, headway_apply, hsol.xLead_zero, hsol.x_zero] using hsol.headway_pos le_rfl
  have hhStar_pos : 0 < hStar := V.invVel_pos hvStar
  have hlam_pos : 0 < lam :=
    lt_min (add_pos hα (div_pos hβ (sq_pos_of_pos hh₀_pos))) (div_pos hβ (sq_pos_of_pos hhStar_pos))
  have hh_mono : MonotoneOn (headway l xLead x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hsol.hasDerivAt_headway ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hsol.hasDerivAt_headway (interior_subset ht)).differentiableAt
        |>.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hsol.hasDerivAt_headway ht0).deriv]
    have hBt := hB_all t ht0
    linarith [hBt.2.2.1, hBt.2.2.2]
  have hh_ge_h0 : ∀ t : ℝ, 0 ≤ t → h₀ ≤ headway l xLead x t := by
    intro t ht
    have h0 : headway l xLead x 0 = h₀ := by
      simp [headway_apply, hsol.xLead_zero, hsol.x_zero, h₀]
    rw [← h0]
    exact hh_mono le_rfl ht ht
  have hh_lt_star : ∀ t : ℝ, 0 ≤ t → headway l xLead x t < hStar := by
    intro t ht
    have hBt := hB_all t ht
    have hV_lt : V (headway l xLead x t) < V hStar := by
      rw [V.apply_invVel ⟨hvStar.1.le, hvStar.2⟩]
      exact hBt.2.2.2
    have hpos : 0 < headway l xLead x t := lt_of_lt_of_le hh₀_pos (hh_ge_h0 t ht)
    by_contra hge
    push Not at hge
    have := V.monotoneOn hhStar_pos.le hpos.le hge
    linarith
  have hderiv_bounds : ∀ t : ℝ, 0 ≤ t →
      -(α + β / h₀ ^ 2) * (vStar - v t) ≤ -bandoAcc α β V (xLead t - x t - l) (v t) vStar ∧
      -bandoAcc α β V (xLead t - x t - l) (v t) vStar ≤ -(β / hStar ^ 2) * (vStar - v t) := by
    intro t ht
    simp only [bandoAcc_apply]
    have hBt := hB_all t ht
    dsimp [InRegionB] at hBt
    have hv_lt : v t < vStar := lt_trans hBt.2.2.1 hBt.2.2.2
    have hht_ge : h₀ ≤ xLead t - x t - l := by simpa [headway_apply] using hh_ge_h0 t ht
    have hht_lt : xLead t - x t - l < hStar := by simpa [headway_apply] using hh_lt_star t ht
    have hht_pos : 0 < xLead t - x t - l := lt_of_lt_of_le hh₀_pos hht_ge
    have hsq_lo : h₀ ^ 2 ≤ (xLead t - x t - l) ^ 2 := by nlinarith
    have hsq_hi : (xLead t - x t - l) ^ 2 ≤ hStar ^ 2 := by nlinarith
    have hdiv_lo : (vStar - v t) / hStar ^ 2 ≤ (vStar - v t) / (xLead t - x t - l) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hht_pos) hsq_hi
    have hdiv_hi : (vStar - v t) / (xLead t - x t - l) ^ 2 ≤ (vStar - v t) / h₀ ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hh₀_pos) hsq_lo
    have hmul_lo : β * ((vStar - v t) / hStar ^ 2) = (β / hStar ^ 2) * (vStar - v t) := by ring
    have hmul_hi : β * ((vStar - v t) / h₀ ^ 2) = (β / h₀ ^ 2) * (vStar - v t) := by ring
    refine ⟨?_, ?_⟩
    · have : V (xLead t - x t - l) - v t ≤ vStar - v t := by linarith [hBt.2.2.2]
      nlinarith [hα, hβ]
    · have : 0 ≤ α * (V (xLead t - x t - l) - v t) := by nlinarith [hα, hBt.2.2.1]
      nlinarith [hβ]
  have h_gronwall_lo : ∀ t : ℝ, 0 ≤ t →
      (vStar - v₀) * Real.exp (-(α + β / h₀ ^ 2) * t) ≤ vStar - v t := by
    intro t ht
    have hgr := scalar_gronwall_exp (f := fun s ↦ -(vStar - v s))
      (f' := fun s ↦ bandoAcc α β V (xLead s - x s - l) (v s) vStar)
      (K := -(α + β / h₀ ^ 2)) ht
      (fun s hs ↦ by
        convert ((hsol.hasDerivAt_v hs.1).const_sub vStar).neg using 1
        ring)
      fun s hs ↦ by
        have := (hderiv_bounds s hs.1).1
        linarith
    simp only [sub_zero, hsol.v_zero] at hgr
    linarith
  have h_gronwall_hi : ∀ t : ℝ, 0 ≤ t →
      vStar - v t ≤ (vStar - v₀) * Real.exp (-(β / hStar ^ 2) * t) := by
    intro t ht
    have hgr := scalar_gronwall_exp (f := fun s ↦ vStar - v s)
      (f' := fun s ↦ -bandoAcc α β V (xLead s - x s - l) (v s) vStar)
      (K := -(β / hStar ^ 2)) ht
      (fun s hs ↦ (hsol.hasDerivAt_v hs.1).const_sub vStar)
      fun s hs ↦ (hderiv_bounds s hs.1).2
    simp only [sub_zero, hsol.v_zero] at hgr
    exact hgr
  have hB0 := hB_all 0 le_rfl
  rw [hsol.v_zero] at hB0
  have hv0_lt : v₀ < vStar := lt_trans hB0.2.2.1 hB0.2.2.2
  have hexp_bound : ∀ t : ℝ, 0 ≤ t →
      |v t - vStar| + |V (headway l xLead x t) - vStar| ≤
        2 * (vStar - v₀) * Real.exp (-lam * t) := by
    intro t ht
    have hBt := hB_all t ht
    dsimp [InRegionB] at hBt
    have hv_lt : v t < vStar := lt_trans hBt.2.2.1 hBt.2.2.2
    have hexp_le : Real.exp (-(β / hStar ^ 2) * t) ≤ Real.exp (-lam * t) := by
      refine Real.exp_le_exp.mpr ?_
      have : lam ≤ β / hStar ^ 2 := min_le_right _ _
      nlinarith
    have h1 : |v t - vStar| ≤ (vStar - v₀) * Real.exp (-lam * t) := by
      rw [abs_of_neg (sub_neg.mpr hv_lt), neg_sub]
      exact le_trans (h_gronwall_hi t ht) (mul_le_mul_of_nonneg_left hexp_le (by linarith))
    have h2 : |V (headway l xLead x t) - vStar| ≤ (vStar - v₀) * Real.exp (-lam * t) := by
      dsimp only [headway_apply]
      rw [abs_of_neg (sub_neg.mpr hBt.2.2.2), neg_sub]
      have hle_v : vStar - V (xLead t - x t - l) ≤ vStar - v t := by linarith [hBt.2.2.1]
      have hv_abs : vStar - v t ≤ (vStar - v₀) * Real.exp (-lam * t) := by
        rw [abs_of_neg (sub_neg.mpr hv_lt), neg_sub] at h1
        exact h1
      linarith
    linarith
  have hv_lim : Tendsto v atTop (𝓝 vStar) := by
    have h0 := tendsto_of_abs_le_exp (by positivity) hlam_pos fun t ht ↦
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hexp_bound t ht)
    simpa using h0.add_const vStar
  have hV_lim : Tendsto (fun t ↦ V (headway l xLead x t)) atTop (𝓝 vStar) := by
    have h0 := tendsto_of_abs_le_exp (by positivity) hlam_pos fun t ht ↦
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hexp_bound t ht)
    simpa using h0.add_const vStar
  have hh_lim : Tendsto (headway l xLead x) atTop (𝓝 hStar) :=
    tendsto_headway_of_tendsto_OV hh₀_pos hvStar hh_ge_h0 hV_lim
  let KB : ℝ := (vStar - v₀) / lam
  have hB_antideriv :
      AntitoneOn (fun s ↦ headway l xLead x s + KB * Real.exp (-lam * s)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ ((hsol.hasDerivAt_headway hs).add
        (((Real.hasDerivAt_exp (-lam * s)).comp s
          ((hasDerivAt_id s).const_mul (-lam))).const_mul KB)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hsol.hasDerivAt_headway (interior_subset hs)).add
        (((Real.hasDerivAt_exp (-lam * s)).comp s
          ((hasDerivAt_id s).const_mul (-lam))).const_mul KB)).differentiableAt
        |>.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    have hd1 : HasDerivAt (fun u ↦ headway l xLead x u + KB * Real.exp (-lam * u))
        ((vStar - v s) - KB * lam * Real.exp (-lam * s)) s := by
      have h_lin : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      have hdE : HasDerivAt (fun u ↦ KB * Real.exp (-lam * u))
          (KB * (Real.exp (-lam * s) * (-lam))) s :=
        ((Real.hasDerivAt_exp (-lam * s)).comp s h_lin).const_mul KB
      convert (hsol.hasDerivAt_headway hs0).add hdE using 1
      ring
    rw [hd1.deriv]
    have hKBlam : KB * lam = vStar - v₀ := div_mul_cancel₀ _ hlam_pos.ne'
    rw [hKBlam]
    have hexp_le : Real.exp (-(β / hStar ^ 2) * s) ≤ Real.exp (-lam * s) := by
      refine Real.exp_le_exp.mpr ?_
      have : lam ≤ β / hStar ^ 2 := min_le_right _ _
      nlinarith
    have h_v_le : vStar - v s ≤ (vStar - v₀) * Real.exp (-lam * s) :=
      le_trans (h_gronwall_hi s hs0) (mul_le_mul_of_nonneg_left hexp_le (by linarith))
    linarith
  have hh_exp_bound : ∀ t : ℝ, 0 ≤ t →
      |headway l xLead x t - hStar| ≤ ((vStar - v₀) / lam) * Real.exp (-lam * t) := by
    intro t ht
    have h_lim_aux :
        Tendsto (fun T ↦ headway l xLead x T + KB * Real.exp (-lam * T)) atTop (𝓝 hStar) := by
      have h0 : Tendsto (fun T ↦ KB * Real.exp (-lam * T)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hlam_pos)).const_mul KB
      simpa using hh_lim.add h0
    have h_ge : hStar ≤ headway l xLead x t + KB * Real.exp (-lam * t) :=
      le_of_tendsto h_lim_aux (Filter.eventually_atTop.mpr ⟨t, fun T hT ↦
        hB_antideriv ht (le_trans ht hT) hT⟩)
    rw [abs_of_neg (sub_neg.mpr (hh_lt_star t ht)), neg_sub]
    dsimp only [KB] at h_ge
    linarith
  exact ⟨hh₀_pos, hhStar_pos, hlam_pos,
    fun t ht ↦ ⟨h_gronwall_lo t ht, h_gronwall_hi t ht, hexp_bound t ht, hh_exp_bound t ht⟩,
    hv_lim, hV_lim, hh_lim⟩

/-- Exponential convergence to equilibrium $(h^*, v^*)$ when $(v(t), V(h(t))) \in E$ for all
$t \ge 0$ (Lemma 4.3, `lem:BE`, Case 2, Eq. 4.12 with rate $\lambda = \min\{\alpha + \beta/h_0^2,
\beta/(h^*)^2\}$ as well as the initial bound with $\lambda_E = \beta/h_0^2$). -/
theorem twoVehicle_regionE_exp_decay
    {α β l vStar xLead₀ x₀ v₀ : ℝ} {V : OptimalVelocityFn} {xLead x v : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hvStar : vStar ∈ Ioo (V 0) V.vMax)
    (hsol : IsTwoVehicleSol α β l V (fun _ ↦ vStar) xLead₀ x₀ v₀ xLead x v)
    (hE_all : ∀ t : ℝ, 0 ≤ t → InRegionE vStar (v t) (V (headway l xLead x t))) :
    let h₀ := xLead₀ - x₀ - l
    let hStar := V.invVel vStar
    let lamE := β / h₀ ^ 2
    let lam := min (α + β / h₀ ^ 2) (β / hStar ^ 2)
    0 < h₀ ∧ 0 < hStar ∧ 0 < lamE ∧ 0 < lam ∧
    (∀ t : ℝ, 0 ≤ t →
      (v₀ - vStar) * Real.exp (-(α + β / hStar ^ 2) * t) ≤ v t - vStar ∧
      v t - vStar ≤ (v₀ - vStar) * Real.exp (-lamE * t) ∧
      |v t - vStar| + |V (headway l xLead x t) - vStar| ≤
        2 * (v₀ - vStar) * Real.exp (-lamE * t) ∧
      |headway l xLead x t - hStar| ≤
        ((v₀ - vStar) / lamE) * Real.exp (-lamE * t)) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Tendsto (fun t ↦ V (headway l xLead x t)) atTop (𝓝 vStar) ∧
    Tendsto (headway l xLead x) atTop (𝓝 hStar) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |v t - vStar| + |V (headway l xLead x t) - vStar| ≤ C * Real.exp (-lam * t) ∧
      |headway l xLead x t - hStar| ≤ C * Real.exp (-lam * t)) := by
  intro h₀ hStar lamE lam
  have hh₀_pos : 0 < h₀ := by
    simpa [h₀, headway_apply, hsol.xLead_zero, hsol.x_zero] using hsol.headway_pos le_rfl
  have hhStar_pos : 0 < hStar := V.invVel_pos hvStar
  have hlamE_pos : 0 < lamE := div_pos hβ (sq_pos_of_pos hh₀_pos)
  have hlam_pos : 0 < lam :=
    lt_min (add_pos hα (div_pos hβ (sq_pos_of_pos hh₀_pos))) (div_pos hβ (sq_pos_of_pos hhStar_pos))
  have hh_anti : AntitoneOn (headway l xLead x) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hsol.hasDerivAt_headway ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hsol.hasDerivAt_headway (interior_subset ht)).differentiableAt
        |>.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hsol.hasDerivAt_headway ht0).deriv]
    have hEt := hE_all t ht0
    linarith [hEt.2.2.1, hEt.2.2.2]
  have hh_le_h0 : ∀ t : ℝ, 0 ≤ t → headway l xLead x t ≤ h₀ := by
    intro t ht
    have h0 : headway l xLead x 0 = h₀ := by
      simp [headway_apply, hsol.xLead_zero, hsol.x_zero, h₀]
    rw [← h0]
    exact hh_anti le_rfl ht ht
  have hh_gt_star : ∀ t : ℝ, 0 ≤ t → hStar < headway l xLead x t := by
    intro t ht
    have hEt := hE_all t ht
    have hV_gt : V hStar < V (headway l xLead x t) := by
      rw [V.apply_invVel ⟨hvStar.1.le, hvStar.2⟩]
      exact hEt.2.2.1
    have hpos : 0 < headway l xLead x t := by
      simpa [headway_apply] using hsol.headway_pos ht
    by_contra hle
    push Not at hle
    have := V.monotoneOn hpos.le hhStar_pos.le hle
    linarith
  have hderiv_bounds : ∀ t : ℝ, 0 ≤ t →
      -(α + β / hStar ^ 2) * (v t - vStar) ≤ bandoAcc α β V (xLead t - x t - l) (v t) vStar ∧
      bandoAcc α β V (xLead t - x t - l) (v t) vStar ≤ -lamE * (v t - vStar) := by
    intro t ht
    simp only [bandoAcc_apply]
    have hEt := hE_all t ht
    dsimp [InRegionE] at hEt
    have hv_gt : vStar < v t := lt_trans hEt.2.2.1 hEt.2.2.2
    have hht_gt : hStar < xLead t - x t - l := by simpa [headway_apply] using hh_gt_star t ht
    have hht_le : xLead t - x t - l ≤ h₀ := by simpa [headway_apply] using hh_le_h0 t ht
    have hsq_lo : hStar ^ 2 ≤ (xLead t - x t - l) ^ 2 := by nlinarith
    have hsq_hi : (xLead t - x t - l) ^ 2 ≤ h₀ ^ 2 := by nlinarith
    have hdiv_lo : (v t - vStar) / h₀ ^ 2 ≤ (v t - vStar) / (xLead t - x t - l) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos (lt_trans hhStar_pos hht_gt)) hsq_hi
    have hdiv_hi : (v t - vStar) / (xLead t - x t - l) ^ 2 ≤ (v t - vStar) / hStar ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hhStar_pos) hsq_lo
    have hmul_lo : β * ((v t - vStar) / hStar ^ 2) = (β / hStar ^ 2) * (v t - vStar) := by ring
    have hmul_hi : β * ((v t - vStar) / h₀ ^ 2) = (β / h₀ ^ 2) * (v t - vStar) := by ring
    have hneg_div : β * ((vStar - v t) / (xLead t - x t - l) ^ 2) =
        -(β * ((v t - vStar) / (xLead t - x t - l) ^ 2)) := by ring
    have hb1 : β * ((v t - vStar) / (xLead t - x t - l) ^ 2) ≤ (β / hStar ^ 2) * (v t - vStar) := by
      rw [← hmul_lo]
      exact mul_le_mul_of_nonneg_left hdiv_hi hβ.le
    have hb2 : (β / h₀ ^ 2) * (v t - vStar) ≤ β * ((v t - vStar) / (xLead t - x t - l) ^ 2) := by
      rw [← hmul_hi]
      exact mul_le_mul_of_nonneg_left hdiv_lo hβ.le
    have hlin_lo : -(α + β / hStar ^ 2) * (v t - vStar) =
        α * (vStar - v t) - (β / hStar ^ 2) * (v t - vStar) := by ring
    dsimp [lamE]
    refine ⟨?_, ?_⟩
    · have : vStar - v t ≤ V (xLead t - x t - l) - v t := by linarith [hEt.2.2.1]
      nlinarith [hα]
    · have : α * (V (xLead t - x t - l) - v t) ≤ 0 := by nlinarith [hα, hEt.2.2.2]
      linarith
  have h_gronwall_lo : ∀ t : ℝ, 0 ≤ t →
      (v₀ - vStar) * Real.exp (-(α + β / hStar ^ 2) * t) ≤ v t - vStar := by
    intro t ht
    have hgr := scalar_gronwall_exp (f := fun s ↦ -(v s - vStar))
      (f' := fun s ↦ -bandoAcc α β V (xLead s - x s - l) (v s) vStar)
      (K := -(α + β / hStar ^ 2)) ht
      (fun s hs ↦ ((hsol.hasDerivAt_v hs.1).sub_const vStar).neg)
      fun s hs ↦ by
        have := (hderiv_bounds s hs.1).1
        linarith
    simp only [sub_zero, hsol.v_zero] at hgr
    linarith
  have h_gronwall_hi : ∀ t : ℝ, 0 ≤ t →
      v t - vStar ≤ (v₀ - vStar) * Real.exp (-lamE * t) := by
    intro t ht
    have hgr := scalar_gronwall_exp (f := fun s ↦ v s - vStar)
      (f' := fun s ↦ bandoAcc α β V (xLead s - x s - l) (v s) vStar)
      (K := -lamE) ht
      (fun s hs ↦ (hsol.hasDerivAt_v hs.1).sub_const vStar)
      fun s hs ↦ (hderiv_bounds s hs.1).2
    simp only [sub_zero, hsol.v_zero] at hgr
    exact hgr
  have hE0 := hE_all 0 le_rfl
  rw [hsol.v_zero] at hE0
  have hv0_gt : vStar < v₀ := lt_trans hE0.2.2.1 hE0.2.2.2
  have hexp_bound : ∀ t : ℝ, 0 ≤ t →
      |v t - vStar| + |V (headway l xLead x t) - vStar| ≤
        2 * (v₀ - vStar) * Real.exp (-lamE * t) := by
    intro t ht
    have hEt := hE_all t ht
    dsimp [InRegionE] at hEt
    have hv_gt : vStar < v t := lt_trans hEt.2.2.1 hEt.2.2.2
    have h1 : |v t - vStar| ≤ (v₀ - vStar) * Real.exp (-lamE * t) := by
      rw [abs_of_pos (sub_pos.mpr hv_gt)]
      exact h_gronwall_hi t ht
    have h2 : |V (headway l xLead x t) - vStar| ≤ (v₀ - vStar) * Real.exp (-lamE * t) := by
      dsimp only [headway_apply]
      rw [abs_of_pos (sub_pos.mpr hEt.2.2.1)]
      have hle_v : V (xLead t - x t - l) - vStar ≤ v t - vStar := by linarith [hEt.2.2.2]
      have hv_abs : v t - vStar ≤ (v₀ - vStar) * Real.exp (-lamE * t) := by
        rw [abs_of_pos (sub_pos.mpr hv_gt)] at h1
        exact h1
      linarith
    linarith
  have hv_lim : Tendsto v atTop (𝓝 vStar) := by
    have h0 := tendsto_of_abs_le_exp (by positivity) hlamE_pos fun t ht ↦
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hexp_bound t ht)
    simpa using h0.add_const vStar
  have hV_lim : Tendsto (fun t ↦ V (headway l xLead x t)) atTop (𝓝 vStar) := by
    have h0 := tendsto_of_abs_le_exp (by positivity) hlamE_pos fun t ht ↦
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hexp_bound t ht)
    simpa using h0.add_const vStar
  have hh_lim : Tendsto (headway l xLead x) atTop (𝓝 hStar) :=
    tendsto_headway_of_tendsto_OV hhStar_pos hvStar (fun t ht ↦ (hh_gt_star t ht).le) hV_lim
  let K : ℝ := (v₀ - vStar) / lamE
  have hK_pos : 0 < K := div_pos (sub_pos.mpr hv0_gt) hlamE_pos
  have h_antideriv :
      MonotoneOn (fun s ↦ headway l xLead x s - K * Real.exp (-lamE * s)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ ((hsol.hasDerivAt_headway hs).sub
        (((Real.hasDerivAt_exp (-lamE * s)).comp s
          ((hasDerivAt_id s).const_mul (-lamE))).const_mul K)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hsol.hasDerivAt_headway (interior_subset hs)).sub
        (((Real.hasDerivAt_exp (-lamE * s)).comp s
          ((hasDerivAt_id s).const_mul (-lamE))).const_mul K)).differentiableAt
        |>.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    have hd1 : HasDerivAt (fun u ↦ headway l xLead x u - K * Real.exp (-lamE * u))
        ((vStar - v s) + K * lamE * Real.exp (-lamE * s)) s := by
      have h_lin : HasDerivAt (fun u : ℝ ↦ -lamE * u) (-lamE) s := by
        simpa using (hasDerivAt_id s).const_mul (-lamE)
      have hdE : HasDerivAt (fun u ↦ K * Real.exp (-lamE * u))
          (K * (Real.exp (-lamE * s) * (-lamE))) s :=
        ((Real.hasDerivAt_exp (-lamE * s)).comp s h_lin).const_mul K
      convert (hsol.hasDerivAt_headway hs0).sub hdE using 1
      ring
    rw [hd1.deriv]
    have hKlam : K * lamE = v₀ - vStar := div_mul_cancel₀ _ hlamE_pos.ne'
    rw [hKlam]
    linarith [h_gronwall_hi s hs0]
  have hh_exp_le : ∀ t : ℝ, 0 ≤ t → headway l xLead x t - hStar ≤ K * Real.exp (-lamE * t) := by
    intro t ht
    have h_lim_aux :
        Tendsto (fun T ↦ headway l xLead x T - K * Real.exp (-lamE * T)) atTop (𝓝 hStar) := by
      have h0 : Tendsto (fun T ↦ K * Real.exp (-lamE * T)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hlamE_pos)).const_mul K
      simpa using hh_lim.sub h0
    have h_le : headway l xLead x t - K * Real.exp (-lamE * t) ≤ hStar :=
      ge_of_tendsto h_lim_aux (Filter.eventually_atTop.mpr ⟨t, fun T hT ↦
        h_antideriv ht (le_trans ht hT) hT⟩)
    linarith
  let B₁ : ℝ := β * K * (h₀ + hStar) / hStar ^ 4
  have hB₁_pos : 0 < B₁ := by positivity
  let ψ : ℝ → ℝ := fun s ↦
    (v s - vStar) * Real.exp ((β / hStar ^ 2) * s + (B₁ / lamE) * Real.exp (-lamE * s))
  have hψ_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt ψ
        ((bandoAcc α β V (xLead s - x s - l) (v s) vStar +
          (β / hStar ^ 2 - B₁ * Real.exp (-lamE * s)) * (v s - vStar)) *
          Real.exp ((β / hStar ^ 2) * s + (B₁ / lamE) * Real.exp (-lamE * s))) s := by
    intro s hs
    have hd_exp_arg : HasDerivAt
        (fun u ↦ (β / hStar ^ 2) * u + (B₁ / lamE) * Real.exp (-lamE * u))
        (β / hStar ^ 2 - B₁ * Real.exp (-lamE * s)) s := by
      have h1 : HasDerivAt (fun u ↦ (β / hStar ^ 2) * u) (β / hStar ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (β / hStar ^ 2)
      have h_lin : HasDerivAt (fun u : ℝ ↦ -lamE * u) (-lamE) s := by
        simpa using (hasDerivAt_id s).const_mul (-lamE)
      have h2 : HasDerivAt (fun u ↦ (B₁ / lamE) * Real.exp (-lamE * u))
          (-B₁ * Real.exp (-lamE * s)) s := by
        have h2raw := ((Real.hasDerivAt_exp (-lamE * s)).comp s h_lin).const_mul (B₁ / lamE)
        have hBlam : (B₁ / lamE) * (Real.exp (-lamE * s) * (-lamE)) =
            -B₁ * Real.exp (-lamE * s) := by
          calc (B₁ / lamE) * (Real.exp (-lamE * s) * (-lamE))
              = -((B₁ / lamE) * lamE) * Real.exp (-lamE * s) := by ring
            _ = -B₁ * Real.exp (-lamE * s) := by rw [div_mul_cancel₀ _ hlamE_pos.ne']
        rwa [hBlam] at h2raw
      convert h1.add h2 using 1
      ring
    have hd_exp : HasDerivAt
        (fun u ↦ Real.exp ((β / hStar ^ 2) * u + (B₁ / lamE) * Real.exp (-lamE * u)))
        (Real.exp ((β / hStar ^ 2) * s + (B₁ / lamE) * Real.exp (-lamE * s)) *
          (β / hStar ^ 2 - B₁ * Real.exp (-lamE * s))) s :=
      (Real.hasDerivAt_exp _).comp s hd_exp_arg
    have hmul := ((hsol.hasDerivAt_v hs).sub_const vStar).mul hd_exp
    dsimp only [ψ]
    convert hmul using 1
    ring
  have hψ_anti : AntitoneOn ψ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hψ_deriv s hs0).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_nonneg _)
    have hEt := hE_all s hs0
    dsimp [InRegionE] at hEt
    have hv_gt : vStar < v s := lt_trans hEt.2.2.1 hEt.2.2.2
    have hht_gt : hStar < headway l xLead x s := hh_gt_star s hs0
    have hht_le : headway l xLead x s ≤ h₀ := hh_le_h0 s hs0
    have hacc_le : bandoAcc α β V (xLead s - x s - l) (v s) vStar ≤
        -(β / headway l xLead x s ^ 2) * (v s - vStar) := by
      simp only [bandoAcc_apply, headway_apply]
      have hα_nonpos : α * (V (xLead s - x s - l) - v s) ≤ 0 := by nlinarith [hα, hEt.2.2.2]
      have hrew : β * ((vStar - v s) / (xLead s - x s - l) ^ 2) =
          -(β / (xLead s - x s - l) ^ 2) * (v s - vStar) := by ring
      linarith
    have hdiff_beta : β / hStar ^ 2 - β / headway l xLead x s ^ 2 ≤ B₁ * Real.exp (-lamE * s) := by
      set hs_val := headway l xLead x s
      have hhs_pos : 0 < hs_val := lt_trans hhStar_pos hht_gt
      have hden_ge : hStar ^ 4 ≤ hStar ^ 2 * hs_val ^ 2 := by
        calc hStar ^ 4 = hStar ^ 2 * hStar ^ 2 := by ring
          _ ≤ hStar ^ 2 * hs_val ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      have h_eq : β / hStar ^ 2 - β / hs_val ^ 2 =
          β * (hs_val - hStar) * (hs_val + hStar) / (hStar ^ 2 * hs_val ^ 2) := by
        field_simp
        ring
      rw [h_eq, div_le_iff₀ (by positivity)]
      have h_num : β * (hs_val - hStar) * (hs_val + hStar) ≤
          β * (K * Real.exp (-lamE * s)) * (h₀ + hStar) := by
        have hh1 := hh_exp_le s hs0
        have hh2 : hs_val + hStar ≤ h₀ + hStar := by linarith
        gcongr
      have h_rhs : B₁ * Real.exp (-lamE * s) * (hStar ^ 2 * hs_val ^ 2) =
          (β * (K * Real.exp (-lamE * s)) * (h₀ + hStar)) *
            ((hStar ^ 2 * hs_val ^ 2) / hStar ^ 4) := by
        dsimp [B₁]
        field_simp
      have h_ratio : 1 ≤ (hStar ^ 2 * hs_val ^ 2) / hStar ^ 4 :=
        (one_le_div (pow_pos hhStar_pos 4)).mpr hden_ge
      calc β * (hs_val - hStar) * (hs_val + hStar)
          ≤ β * (K * Real.exp (-lamE * s)) * (h₀ + hStar) := h_num
        _ ≤ (β * (K * Real.exp (-lamE * s)) * (h₀ + hStar)) *
              ((hStar ^ 2 * hs_val ^ 2) / hStar ^ 4) :=
            le_mul_of_one_le_right (by positivity) h_ratio
        _ = B₁ * Real.exp (-lamE * s) * (hStar ^ 2 * hs_val ^ 2) := h_rhs.symm
    have hcoeff : -(β / headway l xLead x s ^ 2) +
        (β / hStar ^ 2 - B₁ * Real.exp (-lamE * s)) ≤ 0 := by linarith
    nlinarith
  have hh_abs_lamE : ∀ t : ℝ, 0 ≤ t →
      |headway l xLead x t - hStar| ≤ ((v₀ - vStar) / lamE) * Real.exp (-lamE * t) := by
    intro t ht
    rw [abs_of_pos (sub_pos.mpr (hh_gt_star t ht))]
    exact hh_exp_le t ht
  let Cv : ℝ := (v₀ - vStar) * Real.exp (B₁ / lamE)
  have hCv_pos : 0 < Cv := mul_pos (sub_pos.mpr hv0_gt) (Real.exp_pos _)
  have hv_le_lam : ∀ t : ℝ, 0 ≤ t → v t - vStar ≤ Cv * Real.exp (-lam * t) := by
    intro t ht
    have hψ_le : ψ t ≤ ψ 0 := hψ_anti le_rfl ht ht
    have hψ0 : ψ 0 = Cv := by
      simp [ψ, Cv, hsol.v_zero]
    rw [hψ0] at hψ_le
    have harg_le : (β / hStar ^ 2) * t ≤
        (β / hStar ^ 2) * t + (B₁ / lamE) * Real.exp (-lamE * t) := by
      have : 0 ≤ (B₁ / lamE) * Real.exp (-lamE * t) := by positivity
      linarith
    have hEt := hE_all t ht
    dsimp [InRegionE] at hEt
    have hv_gt : vStar < v t := lt_trans hEt.2.2.1 hEt.2.2.2
    have hv_prod : (v t - vStar) * Real.exp ((β / hStar ^ 2) * t) ≤ Cv :=
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) (by linarith)) hψ_le
    have hv_le_star : v t - vStar ≤ Cv * Real.exp (-(β / hStar ^ 2) * t) := by
      have hexp_inv : Real.exp (-(β / hStar ^ 2) * t) = (Real.exp ((β / hStar ^ 2) * t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_inv, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact hv_prod
    have hexp_lam : Real.exp (-(β / hStar ^ 2) * t) ≤ Real.exp (-lam * t) := by
      refine Real.exp_le_exp.mpr ?_
      have : lam ≤ β / hStar ^ 2 := min_le_right _ _
      nlinarith
    exact le_trans hv_le_star (mul_le_mul_of_nonneg_left hexp_lam hCv_pos.le)
  let Klam : ℝ := Cv / lam
  have hE_antideriv_lam :
      MonotoneOn (fun s ↦ headway l xLead x s - Klam * Real.exp (-lam * s)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ ((hsol.hasDerivAt_headway hs).sub
        (((Real.hasDerivAt_exp (-lam * s)).comp s
          ((hasDerivAt_id s).const_mul (-lam))).const_mul Klam)).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hsol.hasDerivAt_headway (interior_subset hs)).sub
        (((Real.hasDerivAt_exp (-lam * s)).comp s
          ((hasDerivAt_id s).const_mul (-lam))).const_mul Klam)).differentiableAt
        |>.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    have hd1 : HasDerivAt (fun u ↦ headway l xLead x u - Klam * Real.exp (-lam * u))
        ((vStar - v s) + Klam * lam * Real.exp (-lam * s)) s := by
      have h_lin : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      have hdE : HasDerivAt (fun u ↦ Klam * Real.exp (-lam * u))
          (Klam * (Real.exp (-lam * s) * (-lam))) s :=
        ((Real.hasDerivAt_exp (-lam * s)).comp s h_lin).const_mul Klam
      convert (hsol.hasDerivAt_headway hs0).sub hdE using 1
      ring
    rw [hd1.deriv]
    have hKlam_mul : Klam * lam = Cv := div_mul_cancel₀ _ hlam_pos.ne'
    rw [hKlam_mul]
    linarith [hv_le_lam s hs0]
  have hh_abs_lam : ∀ t : ℝ, 0 ≤ t →
      |headway l xLead x t - hStar| ≤ Klam * Real.exp (-lam * t) := by
    intro t ht
    have h_lim_aux :
        Tendsto (fun T ↦ headway l xLead x T - Klam * Real.exp (-lam * T)) atTop (𝓝 hStar) := by
      have h0 : Tendsto (fun T ↦ Klam * Real.exp (-lam * T)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hlam_pos)).const_mul Klam
      simpa using hh_lim.sub h0
    have h_le : headway l xLead x t - Klam * Real.exp (-lam * t) ≤ hStar :=
      ge_of_tendsto h_lim_aux (Filter.eventually_atTop.mpr ⟨t, fun T hT ↦
        hE_antideriv_lam ht (le_trans ht hT) hT⟩)
    rw [abs_of_pos (sub_pos.mpr (hh_gt_star t ht))]
    linarith
  have hlam_sharp : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |v t - vStar| + |V (headway l xLead x t) - vStar| ≤ C * Real.exp (-lam * t) ∧
      |headway l xLead x t - hStar| ≤ C * Real.exp (-lam * t) := by
    refine ⟨max (2 * Cv) Klam, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
    have hEt := hE_all t ht
    dsimp [InRegionE] at hEt
    have hv_gt : vStar < v t := lt_trans hEt.2.2.1 hEt.2.2.2
    have h_abs : |v t - vStar| + |V (headway l xLead x t) - vStar| ≤ 2 * (v t - vStar) := by
      rw [abs_of_pos (sub_pos.mpr hv_gt),
        abs_of_pos (sub_pos.mpr (by simpa [headway_apply] using hEt.2.2.1))]
      dsimp only [headway_apply]
      linarith [hEt.2.2.2]
    refine ⟨?_, ?_⟩
    · calc |v t - vStar| + |V (headway l xLead x t) - vStar|
          ≤ 2 * (v t - vStar) := h_abs
        _ ≤ 2 * (Cv * Real.exp (-lam * t)) := by linarith [hv_le_lam t ht]
        _ = (2 * Cv) * Real.exp (-lam * t) := by ring
        _ ≤ max (2 * Cv) Klam * Real.exp (-lam * t) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    · exact le_trans (hh_abs_lam t ht)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  exact ⟨hh₀_pos, hhStar_pos, hlamE_pos, hlam_pos,
    fun t ht ↦ ⟨h_gronwall_lo t ht, h_gronwall_hi t ht, hexp_bound t ht, hh_abs_lamE t ht⟩,
    hv_lim, hV_lim, hh_lim, hlam_sharp⟩

end Papers.arxiv_2603_00300

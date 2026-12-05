module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Defs
public import Papers.arxiv_2604_11448.Reduced1DProps
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2604_11448.LinearDefect
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Radial Model and Exactness of Phase Reduction

Formalization of Sections 6.2 and 6.4 (radial exactness) of the phase-induced capacity
reduction paper, covering:

- The radial ball domain $\Omega = B(0, R) \subset \mathbb{R}^n$, the radial phase
  $\theta(x) = |x|$, the interior condenser plates $E = \overline{B(0, r_E)}$ and
  $F = \{x \in \mathbb{R}^n : r_F \le |x| \le R_F\}$, the fiber size and energy weight
  $S_\theta(t) = A_{p,\theta}(t) = \omega_{n-1} t^{n-1}$, the reduced energy functional
  $\mathcal{E}_{p,\theta}(v; r_E, r_F)$, and the explicit resistance and closed-form formulas for
  $\mathrm{cap}_{p,\theta}(r_E, r_F)$ in both the $p \neq n$ and $p = n$ regimes.
- Exactness in the radial model (`relativeCapacity_radialPlates_eq`):
  $\mathrm{Cap}_{p,\Omega}(E, F) = \omega_{n-1} (\int_{r_E}^{r_F} t^{-(n-1)/(p-1)}\,dt)^{1-p} =
  \mathrm{cap}_{p,\theta}(r_E, r_F)$,
  proved via `[0, 1]`-truncation, spherical averaging, a radial divergence test vector field,
  polar integration, 1D weak-derivative absolute continuity, and Jensen's inequality.
- Explicit 3D linear ($p = 2$) joint witness (`radial_3d_linearDefect_witness`) showing joint
  satisfiability of `IsInteriorCondenser`, `DirichletKernelClass`, energy minimization, capacity
  attainment, `FiberedKernelClass`, and vanishing fibered gap.

## Source correspondence

- `50_ejemplos.tex` (Sections 6.2 and 6.4; Proposition 6.4, Remark 6.9).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology InnerProductSpace Distributions intervalIntegral
open MeasureTheory Set Filter TopologicalSpace TauCeti

section RadialModel

/-! ### Radial ball, phase, interior condenser plates, and reduced capacity (`subsec:modelo-radial`)
-/

/-- The open ball domain $\Omega = B(0, R) \subset \mathbb{R}^n$ of the radial model. -/
@[expose] noncomputable def radialDomain {n : ℕ} (R : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

theorem radialDomain_def {n : ℕ} (R : ℝ) :
    radialDomain (n := n) R = ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ := rfl

@[simp]
theorem coe_radialDomain {n : ℕ} (R : ℝ) :
    (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 R := rfl

@[simp]
theorem mem_radialDomain_iff {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialDomain R ↔ ‖x‖ < R :=
  mem_ball_zero_iff

theorem isBounded_radialDomain {n : ℕ} (R : ℝ) :
    Bornology.IsBounded (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n))) :=
  Metric.isBounded_ball

/-- The radial phase $\theta(x) = |x|$ on $\mathbb{R}^n$. -/
@[expose] noncomputable def radialPhase {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖x‖

theorem radialPhase_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : radialPhase x = ‖x‖ := rfl

@[simp]
theorem radialPhase_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : radialPhase x = ‖x‖ := rfl

/-- The radial inner plate $E = \overline{B(0, r_E)} \subset \mathbb{R}^n$. -/
@[expose] noncomputable def radialInnerPlate {n : ℕ} (rE : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 rE

theorem radialInnerPlate_def {n : ℕ} (rE : ℝ) :
    radialInnerPlate (n := n) rE = Metric.closedBall 0 rE := rfl

@[simp]
theorem mem_radialInnerPlate_iff {n : ℕ} {rE : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialInnerPlate rE ↔ ‖x‖ ≤ rE :=
  mem_closedBall_zero_iff

/-- The radial outer annular plate $F = \{x \in \mathbb{R}^n : r_F \le |x| \le R_F\}$. -/
@[expose] noncomputable def radialOuterPlate {n : ℕ} (rF RF : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | rF ≤ ‖x‖ ∧ ‖x‖ ≤ RF}

theorem radialOuterPlate_def {n : ℕ} (rF RF : ℝ) :
    radialOuterPlate (n := n) rF RF = {x | rF ≤ ‖x‖ ∧ ‖x‖ ≤ RF} := rfl

@[simp]
theorem mem_radialOuterPlate_iff {n : ℕ} {rF RF : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ radialOuterPlate rF RF ↔ rF ≤ ‖x‖ ∧ ‖x‖ ≤ RF := Iff.rfl

/-- When $r_E < R$, the sublevel plate $E_{r_E}$ in $B(0, R)$ equals $\overline{B(0, r_E)}$. -/
theorem sublevelPlate_radialDomain_eq_radialInnerPlate {n : ℕ} {rE R : ℝ} (hrE : rE < R) :
    sublevelPlate (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n))) radialPhase rE =
      radialInnerPlate rE := by
  ext x
  simp only [mem_sublevelPlate_iff, coe_radialDomain, mem_ball_zero_iff, radialPhase_apply,
    mem_radialInnerPlate_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.trans_lt hrE, h⟩⟩

/-- The radial phase $\theta(x) = |x|$ is $1$-Lipschitz on $\mathbb{R}^n$. -/
theorem lipschitzWith_radialPhase {n : ℕ} : LipschitzWith 1 (radialPhase (n := n)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le x y

/-- Fréchet differentiability of the radial phase away from the origin. -/
theorem hasFDerivAt_radialPhase_of_ne {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt radialPhase (‖x‖⁻¹ • innerSL ℝ x) x :=
  TauCeti.hasFDerivAt_norm_of_ne hx

/-- Gradient of the radial phase away from the origin: $\nabla\theta(x) = x / |x|$. -/
theorem gradient_radialPhase_of_ne {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    _root_.gradient radialPhase x = ‖x‖⁻¹ • x := by
  apply ext_inner_right ℝ
  intro w
  rw [_root_.gradient, InnerProductSpace.toDual_symm_apply,
    (hasFDerivAt_radialPhase_of_ne hx).fderiv]
  simp [innerSL_apply_apply, real_inner_smul_left]

/-- Unit gradient norm of the radial phase away from the origin:
$|\nabla\theta(x)| = 1$ for $x \neq 0$ (`50_ejemplos.tex:108-109`). -/
theorem norm_gradient_radialPhase_of_ne {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖_root_.gradient radialPhase x‖ = 1 := by
  rw [gradient_radialPhase_of_ne hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- **Interior condenser property in the radial model** (`50_ejemplos.tex:424-434`): for
$0 < r_E < r_F < R_F < R$, the pair $(E, F)$ with $E = \overline{B(0, r_E)}$ and
$F = \{x : r_F \le |x| \le R_F\}$ is an interior condenser in $\Omega = B(0, R)$. -/
theorem isInteriorCondenser_radialPlates {n : ℕ} {rE rF RF R : ℝ}
    (hrEF : rE < rF) (hrFRF : rF ≤ RF) (hRF : RF < R) :
    IsInteriorCondenser (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
      (radialInnerPlate rE) (radialOuterPlate rF RF) := by
  have hE_closed : IsClosed (radialInnerPlate (n := n) rE) := Metric.isClosed_closedBall
  have hF_closed : IsClosed (radialOuterPlate (n := n) rF RF) := by
    rw [show radialOuterPlate (n := n) rF RF = (norm ⁻¹' Icc rF RF) from rfl]
    exact isClosed_Icc.preimage continuous_norm
  have hE_sub : radialInnerPlate (n := n) rE ⊆ (radialDomain (n := n) R : Set _) := fun x hx => by
    rw [coe_radialDomain, mem_ball_zero_iff]
    rw [mem_radialInnerPlate_iff] at hx
    linarith
  have hF_sub : radialOuterPlate (n := n) rF RF ⊆ (radialDomain (n := n) R : Set _) :=
    fun x hx => by
      rw [coe_radialDomain, mem_ball_zero_iff]
      rw [mem_radialOuterPlate_iff] at hx
      linarith
  refine ⟨hE_sub, hF_sub, ?_, ?_, ?_⟩
  · rwa [hE_closed.closure_eq]
  · rwa [hF_closed.closure_eq]
  · rw [hE_closed.closure_eq, hF_closed.closure_eq, disjoint_left]
    intro x hxE hxF
    rw [mem_radialInnerPlate_iff] at hxE
    rw [mem_radialOuterPlate_iff] at hxF
    linarith [hxF.1]

/-- Level fibers of the radial phase in $B(0, R)$ are concentric spheres $\partial B(0, t)$ for
$t < R$. -/
theorem levelFiber_radialDomain {n : ℕ} {R t : ℝ} (htR : t < R) :
    levelFiber (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n))) radialPhase t =
      Metric.sphere 0 t := by
  ext x
  simp only [mem_levelFiber_iff, coe_radialDomain, mem_ball_zero_iff, radialPhase_apply,
    Metric.mem_sphere, dist_zero_right]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ htR, h⟩⟩

/-- **Fiber size in the radial model** (`50_ejemplos.tex:111-118`): for $n \ge 1$ and
$t \in (0, R)$, $S_\theta(t) = \omega_{n-1} t^{n-1}$. -/
theorem fiberSize_radialDomain {n : ℕ} (hn : 0 < n) {R t : ℝ} (ht0 : 0 < t) (htR : t < R) :
    fiberSize (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n))) radialPhase t =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) * t ^ (n - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = (n - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdim_sub : Module.finrank ℝ E - 1 = n - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hsph := TauCeti.euclideanHausdorffMeasure_sphere (0 : E) ht0
  have h01 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := E)
  have hvol := TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim
  rw [hdim_sub] at hsph h01
  rw [fiberSize_def, levelFiber_radialDomain htR, hsph, ← h01, hvol,
    ← ENNReal.ofReal_pow ht0.le, ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos _).le]

/-- **Energy weight in the radial model** (`\eqref{eq:peso-radial-ejemplo}`): for $n \ge 1$ and
$t \in (0, R)$, $A_{p,\theta}(t) = \omega_{n-1} t^{n-1}$. -/
theorem energyWeight_radialDomain {n : ℕ} (hn : 0 < n) (p : ℝ) {R t : ℝ}
    (ht0 : 0 < t) (htR : t < R) :
    energyWeight p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n))) radialPhase t =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) * t ^ (n - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hfib : levelFiber (radialDomain (n := n) R : Set E) radialPhase t = Metric.sphere 0 t :=
    levelFiber_radialDomain htR
  rw [energyWeight_def, hfib, setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet
    fun x hx => by
      have hx_ne : x ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hx
        exact norm_ne_zero_iff.mp (hx.symm ▸ ht0.ne')
      rw [norm_gradient_radialPhase_of_ne hx_ne, Real.one_rpow, ENNReal.ofReal_one],
    setLIntegral_one, ← hfib, ← fiberSize_def]
  exact fiberSize_radialDomain hn ht0 htR

/-- **Reduced energy functional in the radial model** (`\eqref{eq:funcional-radial}`): for
$n \ge 1$ and $0 \le r_E$, $r_F \le R$, $\mathcal{E}_{p,\theta}(v; r_E, r_F) =
\omega_{n-1} \int_{r_E}^{r_F} |v'(t)|^p t^{n-1}\,\mathrm{d}t$. -/
theorem reducedEnergy_radialDomain {n : ℕ} (hn : 0 < n) (p : ℝ) {R rE rF : ℝ}
    (hrE : 0 ≤ rE) (hrFR : rF ≤ R) (v : ℝ → ℝ) :
    reducedEnergy p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase v rE rF =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) *
        ∫⁻ t in Ioo rE rF, ENNReal.ofReal (|deriv v t| ^ p * t ^ (n - 1)) := by
  have hω_nn : 0 ≤ TauCeti.roundSphereVolume (n - 1) :=
    (TauCeti.roundSphereVolume_pos _).le
  rw [reducedEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := lt_of_le_of_lt hrE ht.1
  have htR : t < R := lt_of_lt_of_le ht.2 hrFR
  rw [energyWeight_radialDomain hn p ht0 htR,
    ENNReal.ofReal_mul hω_nn, ← mul_assoc, mul_comm (ENNReal.ofReal (|deriv v t| ^ p)),
    mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]

private lemma pow_sub_one_mul_rpow_neg {n : ℕ} (hn : 0 < n) {p t : ℝ} (ht : 0 < t) :
    (t ^ (n - 1)) ^ (-(1 / (p - 1))) = t ^ (-(((n : ℝ) - 1) / (p - 1))) := by
  rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_mul ht.le, Nat.cast_sub hn, Nat.cast_one]
  congr 1
  ring

private lemma continuousOn_radialResistanceIntegrand {n : ℕ} {p rE rF : ℝ} (hrE : 0 < rE) :
    ContinuousOn (fun t : ℝ => t ^ (-(((n : ℝ) - 1) / (p - 1)))) (Icc rE rF) :=
  continuousOn_id.rpow_const fun _ ht => Or.inl (lt_of_lt_of_le hrE ht.1).ne'

/-- **Reduced resistance in the radial model** (`50_ejemplos.tex:139-148`): for $n \ge 1$,
$p \in \mathbb{R}$, and $0 < r_E < r_F \le R$,
$R_{p,\theta}(r_E, r_F) = \omega_{n-1}^{-1/(p-1)} \int_{r_E}^{r_F} t^{-(n-1)/(p-1)}\,\mathrm{d}t$.
-/
theorem reducedResistance_radialDomain {n : ℕ} (hn : 0 < n) (p : ℝ)
    {R rE rF : ℝ} (hrE : 0 < rE) (hrEF : rE < rF) (hrFR : rF ≤ R) :
    reducedResistance p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF =
      ENNReal.ofReal ((TauCeti.roundSphereVolume (n - 1)) ^ (-(1 / (p - 1))) *
        ∫ t in rE..rF, t ^ (-(((n : ℝ) - 1) / (p - 1)))) := by
  let ω : ℝ := TauCeti.roundSphereVolume (n - 1)
  have hω_pos : 0 < ω := TauCeti.roundSphereVolume_pos (n - 1)
  let e : ℝ := -(((n : ℝ) - 1) / (p - 1))
  have hint_icc : IntegrableOn (fun t : ℝ => t ^ e) (Icc rE rF) :=
    (continuousOn_radialResistanceIntegrand (n := n) (p := p) hrE).integrableOn_Icc
  have hint_ioo : IntegrableOn (fun t : ℝ => t ^ e) (Ioo rE rF) :=
    hint_icc.mono_set Ioo_subset_Icc_self
  have hpow_nn : ∀ t ∈ Ioo rE rF, 0 ≤ t ^ e := fun t ht =>
    Real.rpow_nonneg (hrE.trans ht.1).le _
  rw [reducedResistance_def, ENNReal.ofReal_mul (Real.rpow_nonneg hω_pos.le _),
    intervalIntegral.integral_of_le hrEF.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint_ioo ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall hpow_nn)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := hrE.trans ht.1
  have htR : t < R := lt_of_lt_of_le ht.2 hrFR
  have hprod_pos : 0 < ω * t ^ (n - 1) := mul_pos hω_pos (pow_pos ht0 _)
  rw [energyWeight_radialDomain hn p ht0 htR, ENNReal.ofReal_rpow_of_pos hprod_pos,
    Real.mul_rpow hω_pos.le (pow_nonneg ht0.le _), pow_sub_one_mul_rpow_neg hn ht0,
    ENNReal.ofReal_mul (Real.rpow_nonneg hω_pos.le _)]

/-- **Reduced capacity in the radial model** (`\eqref{eq:capacidad-reducida-radial}`): for
$n \ge 1$, $p > 1$, and $0 < r_E < r_F \le R$,
$\mathrm{cap}_{p,\theta}(r_E, r_F) = \omega_{n-1}
\left(\int_{r_E}^{r_F} t^{-\frac{n-1}{p-1}}\,\mathrm{d}t\right)^{1-p}$. -/
theorem reducedCapacity_radialDomain {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {R rE rF : ℝ} (hrE : 0 < rE) (hrEF : rE < rF) (hrFR : rF ≤ R) :
    reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        (∫ t in rE..rF, t ^ (-(((n : ℝ) - 1) / (p - 1)))) ^ (1 - p)) := by
  let ω : ℝ := TauCeti.roundSphereVolume (n - 1)
  have hω_pos : 0 < ω := TauCeti.roundSphereVolume_pos (n - 1)
  let e : ℝ := -(((n : ℝ) - 1) / (p - 1))
  let I : ℝ := ∫ t in rE..rF, t ^ e
  have hcont : ContinuousOn (fun t : ℝ => t ^ e) (Icc rE rF) :=
    continuousOn_radialResistanceIntegrand hrE
  have hint_pos : 0 < I := by
    dsimp only [I]
    rw [intervalIntegral.integral_of_le hrEF.le]
    exact setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht => Real.rpow_nonneg (hrE.trans ht.1).le _))
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) |>.mpr <| by
        have hsub : Ioc rE rF ⊆ Function.support (fun t : ℝ => t ^ e) ∩ Ioc rE rF := fun t ht =>
          ⟨(Real.rpow_pos_of_pos (hrE.trans ht.1) _).ne', ht⟩
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hrEF)
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hprod_pos : 0 < ω ^ (-(1 / (p - 1))) * I :=
    mul_pos (Real.rpow_pos_of_pos hω_pos _) hint_pos
  rw [reducedCapacity_eq_rpow_reducedResistance hp (radialDomain R).isOpen.measurableSet
      radialPhase hrEF,
    reducedResistance_radialDomain hn p hrE hrEF hrFR,
    ENNReal.ofReal_rpow_of_pos hprod_pos,
    Real.mul_rpow (Real.rpow_nonneg hω_pos.le _) hint_pos.le,
    ← Real.rpow_mul hω_pos.le,
    show -(1 / (p - 1)) * (1 - p) = 1 by field_simp; ring,
    Real.rpow_one]

/-- **Closed form of reduced capacity in the noncritical regime $p \neq n$**
(`\eqref{eq:capacidad-reducida-radial-pneqn}`). -/
theorem reducedCapacity_radialDomain_ne {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    (hpn : p ≠ (n : ℝ)) {R rE rF : ℝ} (hrE : 0 < rE) (hrEF : rE < rF) (hrFR : rF ≤ R) :
    reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        (((p - 1) / (p - n)) *
          (rF ^ ((p - n) / (p - 1)) - rE ^ ((p - n) / (p - 1)))) ^ (1 - p)) := by
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hpn_ne : p - (n : ℝ) ≠ 0 := sub_ne_zero.mpr hpn
  let e : ℝ := -(((n : ℝ) - 1) / (p - 1))
  have he_ne : e ≠ -1 := by
    intro h
    apply hpn_ne
    dsimp only [e] at h
    field_simp at h
    linarith
  have he_add : e + 1 = (p - n) / (p - 1) := by
    dsimp only [e]
    field_simp
    ring
  have h0_notin : (0 : ℝ) ∉ uIcc rE rF := Set.notMem_uIcc_of_lt hrE (hrE.trans hrEF)
  have hint_eq : (∫ t in rE..rF, t ^ e) =
      ((p - 1) / (p - n)) * (rF ^ ((p - n) / (p - 1)) - rE ^ ((p - n) / (p - 1))) := by
    rw [integral_rpow (Or.inr ⟨he_ne, h0_notin⟩), he_add]
    field_simp
  rw [reducedCapacity_radialDomain hn hp hrE hrEF hrFR, hint_eq]

/-- **Closed form of reduced capacity in the critical regime $p = n$**
(`\eqref{eq:capacidad-reducida-radial-peqn}`). -/
theorem reducedCapacity_radialDomain_eq {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    (hpn : p = (n : ℝ)) {R rE rF : ℝ} (hrE : 0 < rE) (hrEF : rE < rF) (hrFR : rF ≤ R) :
    reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) * (Real.log (rF / rE)) ^ (1 - p)) := by
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have he_eq : -(((n : ℝ) - 1) / (p - 1)) = -1 := by
    rw [← hpn]
    field_simp
  have hint_eq : (∫ t in rE..rF, t ^ (-(((n : ℝ) - 1) / (p - 1)))) = Real.log (rF / rE) := by
    simp_rw [he_eq, Real.rpow_neg_one]
    exact integral_inv_of_pos hrE (hrE.trans hrEF)
  rw [reducedCapacity_radialDomain hn hp hrE hrEF hrFR, hint_eq]

end RadialModel

section RadialExactness

/-! ### Exactness in the radial model (`prop:exactitud-modelo-radial`, `50_ejemplos.tex:447-617`) -/

private lemma toSphere_apply_univ_eq_roundSphereVolume {n : ℕ} (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = (n - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  rw [Measure.toSphere_apply_univ, ← TauCeti.euclideanHausdorffMeasure_sphere_zero_one,
    finrank_euclideanSpace_fin]
  exact TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim

private lemma toSphere_real_univ_eq_roundSphereVolume {n : ℕ} (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ =
      TauCeti.roundSphereVolume (n - 1) := by
  rw [Measure.real_def, toSphere_apply_univ_eq_roundSphereVolume hn,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]

private lemma isFiniteMeasure_toSphere {n : ℕ} (hn : 0 < n) :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  ⟨by rw [toSphere_apply_univ_eq_roundSphereVolume hn]; exact ENNReal.ofReal_lt_top⟩

private noncomputable def radialDivTestField {n : ℕ} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < R)
    (η : 𝓓((⟨Ioo r₁ r₂, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    𝓓(radialDomain (n := n) R, EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Φ : E → E := fun x => (if x = 0 then 0 else (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (-(n : ℤ))) • x
  have hη_zero_lt : ∀ r : ℝ, r < r₁ → (η : ℝ → ℝ) r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hmem => hr.not_ge (η.tsupport_subset hmem).1.le
  have hη_zero_gt : ∀ r : ℝ, r₂ < r → (η : ℝ → ℝ) r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hmem => hr.not_ge (η.tsupport_subset hmem).2.le
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx0 : x = 0
    · rw [hx0]
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁) fun y hy => ?_)
      by_cases hy0 : y = 0
      · simp [Φ, hy0]
      · simp [Φ, hy0, hη_zero_lt _ (mem_ball_zero_iff.mp hy)]
    · have hn : ContDiffAt ℝ (⊤ : ℕ∞) norm x := contDiffAt_norm (𝕜 := ℝ) hx0
      have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hloc : Φ =ᶠ[𝓝 x] fun y => ((η : ℝ → ℝ) ‖y‖ * (‖y‖ ^ n)⁻¹) • y :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y (hy : y ≠ 0) => by
          simp [Φ, hy, zpow_neg, zpow_natCast]
      exact ((((η.contDiff.contDiffAt.comp x hn).mul
        ((hn.pow n).inv (pow_ne_zero n hne))).smul contDiffAt_id).congr_of_eventuallyEq hloc)
  have hsupp_sub : Function.support Φ ⊆ Metric.closedBall (0 : E) r₂ := fun x hx => by
    by_contra hx_not
    rw [mem_closedBall_zero_iff, not_le] at hx_not
    by_cases hx0 : x = 0
    · exact hx (by simp [Φ, hx0])
    · exact hx (by simp [Φ, hx0, hη_zero_gt _ hx_not])
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r₂) hsupp_sub
  have hΦ_tsupp : tsupport Φ ⊆ (radialDomain (n := n) R : Set E) := by
    refine (closure_minimal hsupp_sub Metric.isClosed_closedBall).trans fun x hx => ?_
    rw [coe_radialDomain, mem_ball_zero_iff]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) hr₂
  exact ⟨Φ, hΦ_cd, hΦ_supp, hΦ_tsupp⟩

private lemma radialDivTestField_apply {n : ℕ} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < R)
    (η : 𝓓((⟨Ioo r₁ r₂, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    (radialDivTestField hr₁ hr₂ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      (if x = 0 then 0 else (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (-(n : ℤ))) • x :=
  rfl

private lemma divergenceCLM_radialDivTestField {n : ℕ} {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < R)
    (η : 𝓓((⟨Ioo r₁ r₂, isOpen_Ioo⟩ : Opens ℝ), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    TestFunction.divergenceCLM (radialDivTestField hr₁ hr₂ η) x =
      if x = 0 then 0 else deriv (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (1 - (n : ℤ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [TestFunction.divergenceCLM_apply]
  have hη_zero_lt : ∀ r : ℝ, r < r₁ → (η : ℝ → ℝ) r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hmem => hr.not_ge (η.tsupport_subset hmem).1.le
  by_cases hx0 : x = 0
  · simp only [hx0, ↓reduceIte]
    have hloc : (radialDivTestField hr₁ hr₂ η : E → E) =ᶠ[𝓝 0] fun _ => 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁) fun y hy => by
        by_cases hy0 : y = 0 <;>
          simp [radialDivTestField_apply, hy0, hη_zero_lt _ (mem_ball_zero_iff.mp hy)]
    rw [hloc.fderiv_eq]
    simp
  · simp only [hx0, ↓reduceIte]
    let χ : E → ℝ := fun y => (η : ℝ → ℝ) ‖y‖ * ‖y‖ ^ (-(n : ℤ))
    have hloc : (radialDivTestField hr₁ hr₂ η : E → E) =ᶠ[𝓝 x] fun y => χ y • y :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y (hy : y ≠ 0) => by
        simp [radialDivTestField_apply, χ, hy]
    have hnorm : HasFDerivAt (norm : E → ℝ) (innerSL ℝ (‖x‖⁻¹ • x)) x :=
      (TauCeti.hasFDerivAt_norm_of_ne hx0).congr_fderiv
        (by ext v; simp [innerSL_apply_apply, smul_eq_mul])
    have hη_d : HasDerivAt (η : ℝ → ℝ) (deriv (η : ℝ → ℝ) ‖x‖) ‖x‖ :=
      (η.contDiff.differentiable (by simp) ‖x‖).hasDerivAt
    have hzp : HasDerivAt (fun r : ℝ => r ^ (-(n : ℤ)))
        ((-(n : ℤ) : ℝ) * ‖x‖ ^ (-(n : ℤ) - 1)) ‖x‖ :=
      (hasDerivAt_zpow (-(n : ℤ)) ‖x‖ (Or.inl (norm_ne_zero_iff.mpr hx0))).congr_deriv
        (by push_cast; ring)
    have hχ_d : HasFDerivAt χ ((deriv (η : ℝ → ℝ) ‖x‖ * ‖x‖ ^ (-(n : ℤ)) +
        (η : ℝ → ℝ) ‖x‖ * ((-(n : ℤ) : ℝ) * ‖x‖ ^ (-(n : ℤ) - 1))) •
        innerSL ℝ (‖x‖⁻¹ • x)) x :=
      (hη_d.mul hzp).comp_hasFDerivAt x hnorm
    have htrace := trace_fderiv_smul hχ_d.differentiableAt
      (differentiableAt_id : DifferentiableAt ℝ id x)
    change LinearMap.trace ℝ E (fderiv ℝ (radialDivTestField hr₁ hr₂ η : E → E) x) = _
    rw [hloc.fderiv_eq]
    change LinearMap.trace ℝ E (fderiv ℝ (fun y : E => χ y • id y) x) = _
    rw [htrace, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id,
      finrank_euclideanSpace_fin, hχ_d.fderiv]
    have hinner : innerSL ℝ (‖x‖⁻¹ • x) x = ‖x‖ := by
      rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx0)]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hpow1 : ‖x‖ ^ (-(n : ℤ) - 1) * ‖x‖ = ‖x‖ ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ hnx, sub_add_cancel]
    have hpow2 : ‖x‖ ^ (-(n : ℤ)) * ‖x‖ = ‖x‖ ^ (1 - (n : ℤ)) := by
      rw [mul_comm, ← zpow_one_add₀ hnx, sub_eq_add_neg]
    simp only [smul_apply, hinner, smul_eq_mul, χ, id_eq]
    linear_combination deriv (η : ℝ → ℝ) ‖x‖ * hpow2 + ((η : ℝ → ℝ) ‖x‖ * (-(n : ℝ))) * hpow1

private lemma radialSphereAvg_integrableOn {n : ℕ} (hn : 0 < n) {R a b : ℝ}
    (ha : 0 < a) (hb : b ≤ R) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IntegrableOn g (Metric.ball 0 R) volume) :
    IntegrableOn (fun s : ℝ => s ^ (n - 1) *
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (s • (θ : EuclideanSpace ℝ (Fin n))) ∂(volume : Measure _).toSphere)
      (Ioo 0 R) volume ∧
    IntegrableOn (fun s : ℝ =>
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g (s • (θ : EuclideanSpace ℝ (Fin n))) ∂(volume : Measure _).toSphere)
      (Ioo a b) volume ∧
    ∀ᵐ s ∂volume.restrict (Ioo a b),
      Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        g (s • (θ : EuclideanSpace ℝ (Fin n)))) (volume : Measure _).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsp_fin := isFiniteMeasure_toSphere hn
  let f : E → ℝ := (Metric.ball (0 : E) R).indicator g
  have hf_int : Integrable f volume := hg.integrable_indicator measurableSet_ball
  obtain ⟨hprod, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere f hf_int
  rw [finrank_euclideanSpace_fin] at hprod
  have hprod_swap := hprod.swap
  have hint_ioi_pow := hprod_swap.integral_prod_left
  have hint_rad : IntegrableOn (fun s : ℝ => s ^ (n - 1) *
      ∫ θ : Metric.sphere (0 : E) 1, f (s • (θ : E)) ∂(volume : Measure E).toSphere)
      (Ioi 0) volume := by
    refine (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr ?_
    simp only [Measure.volumeIoiPow, ENNReal.ofReal] at hint_ioi_pow
    refine ((integrable_withDensity_iff_integrable_smul₀
      ((measurable_subtype_coe.pow_const _).real_toNNReal.aemeasurable)).mp
        hint_ioi_pow).congr (Eventually.of_forall fun r => ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.le _), smul_eq_mul]
  have hpow_Ioo : IntegrableOn (fun s : ℝ => s ^ (n - 1) *
      ∫ θ : Metric.sphere (0 : E) 1, g (s • (θ : E)) ∂(volume : Measure E).toSphere)
      (Ioo 0 R) volume := by
    refine (hint_rad.mono_set Ioo_subset_Ioi_self).congr_fun (fun s hs => ?_) measurableSet_Ioo
    have hfg : ∀ θ : Metric.sphere (0 : E) 1, f (s • (θ : E)) = g (s • (θ : E)) := fun θ => by
      dsimp only [f]
      refine indicator_of_mem ?_ g
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le,
        norm_eq_of_mem_sphere θ, mul_one]
      exact hs.2
    simp_rw [hfg]
  have havg_Ioo : IntegrableOn (fun s : ℝ =>
      ∫ θ : Metric.sphere (0 : E) 1, g (s • (θ : E)) ∂(volume : Measure E).toSphere)
      (Ioo a b) volume := by
    have hsub : Ioo a b ⊆ Ioo 0 R := Ioo_subset_Ioo ha.le hb
    have hpow_ab := hpow_Ioo.mono_set hsub
    have hmeas : AEStronglyMeasurable (fun s : ℝ =>
        ∫ θ : Metric.sphere (0 : E) 1, g (s • (θ : E)) ∂(volume : Measure E).toSphere)
        (volume.restrict (Ioo a b)) := by
      have hm1 : AEStronglyMeasurable (fun s : ℝ => (s ^ (n - 1))⁻¹) (volume.restrict (Ioo a b)) :=
        ((measurable_id.pow_const _).inv).aestronglyMeasurable
      refine (hm1.mul hpow_ab.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 < s := ha.trans hs.1
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0.ne'), one_mul]
    refine (hpow_ab.norm.const_mul (a ^ (n - 1))⁻¹).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hmul_pos : 0 < a ^ (n - 1) := pow_pos ha _
    have hs_pos : 0 < s := ha.trans hs.1
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hs_pos.le _), inv_mul_eq_div,
      le_div_iff₀ hmul_pos, mul_comm _ (a ^ (n - 1))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hs.1.le _) (norm_nonneg _)
  have hae_int : ∀ᵐ s ∂volume.restrict (Ioo a b),
      Integrable (fun θ : Metric.sphere (0 : E) 1 => g (s • (θ : E)))
        (volume : Measure E).toSphere := by
    have h1 : ∀ᵐ s : Ioi (0 : ℝ) ∂Measure.volumeIoiPow (n - 1),
        Integrable (fun θ : Metric.sphere (0 : E) 1 => f ((s : ℝ) • (θ : E)))
          (volume : Measure E).toSphere :=
      hprod_swap.prod_right_ae
    rw [TauCeti.ae_volumeIoiPow_iff (n - 1) (fun r : ℝ =>
      Integrable (fun θ : Metric.sphere (0 : E) 1 => f (r • (θ : E)))
        (volume : Measure E).toSphere)] at h1
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1] with s hs hs_mem
    have hs0 : 0 < s := ha.trans hs_mem.1
    have hsR : s < R := lt_of_lt_of_le hs_mem.2 hb
    refine (hs hs0).congr (Eventually.of_forall fun θ => ?_)
    dsimp only [f]
    refine indicator_of_mem ?_ g
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le,
      norm_eq_of_mem_sphere θ, mul_one]
    exact hsR
  exact ⟨hpow_Ioo, havg_Ioo, hae_int⟩

private lemma hasWeakLineDerivOn_sphericalAverage {n : ℕ} (hn : 0 < n) {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {r₁ r₂ R : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < R)
    (u₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) (radialDomain R) (ENNReal.ofReal p)) :
    let ω : ℝ := TauCeti.roundSphereVolume (n - 1)
    let ū : ℝ → ℝ := fun r => ω⁻¹ *
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        W1p.value u₁ (r • (θ : EuclideanSpace ℝ (Fin n))) ∂(volume : Measure _).toSphere
    let ū' : ℝ → ℝ := fun r => ω⁻¹ *
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪W1p.gradient u₁ (r • (θ : EuclideanSpace ℝ (Fin n))),
          (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ ∂(volume : Measure _).toSphere
    IntegrableOn ū' (Ioo r₁ r₂) volume ∧
      HasWeakLineDerivOn volume ⟨Ioo r₁ r₂, isOpen_Ioo⟩ ū ū' 1 := by
  intro ω ū ū'
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hω_pos : 0 < ω := TauCeti.roundSphereVolume_pos (n - 1)
  have hsp_univ : (volume : Measure E).toSphere.real univ = ω :=
    toSphere_real_univ_eq_roundSphereVolume hn
  have hsp_fin := isFiniteMeasure_toSphere hn
  have : IsFiniteMeasure (volume.restrict (radialDomain (n := n) R : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ, coe_radialDomain]
        exact Metric.isBounded_ball.measure_lt_top⟩
  have hval_int_Ω : IntegrableOn (W1p.value u₁ : E → ℝ) (Metric.ball (0 : E) R) volume := by
    rw [← coe_radialDomain]
    exact (Lp.memLp (W1p.value u₁)).integrable Fact.out
  have hgrad_int_Ω : IntegrableOn (W1p.gradient u₁ : E → E) (Metric.ball (0 : E) R) volume := by
    rw [← coe_radialDomain]
    exact (Lp.memLp (W1p.gradient u₁)).integrable Fact.out
  let G₀ : E → ℝ := fun x => if x = 0 then 0 else ⟪W1p.gradient u₁ x, ‖x‖⁻¹ • x⟫_ℝ
  have hG₀_meas : StronglyMeasurable G₀ := by
    have hm_grad : Measurable (W1p.gradient u₁ : E → E) := (Lp.stronglyMeasurable _).measurable
    have hm_unit : Measurable (fun x : E => ‖x‖⁻¹ • x) :=
      (continuous_norm.measurable.inv).smul measurable_id
    have hm_inn : Measurable (fun x : E => ⟪W1p.gradient u₁ x, ‖x‖⁻¹ • x⟫_ℝ) :=
      continuous_inner.measurable.comp (hm_grad.prodMk hm_unit)
    exact (Measurable.ite (measurableSet_singleton (0 : E))
      measurable_const hm_inn).stronglyMeasurable
  have hG₀_int_Ω : IntegrableOn G₀ (Metric.ball (0 : E) R) volume := by
    refine hgrad_int_Ω.norm.mono' hG₀_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx0 : x = 0
    · simp [G₀, hx0]
    · simp only [G₀, hx0, ↓reduceIte, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
  obtain ⟨_, hū_avg_int, _⟩ := radialSphereAvg_integrableOn hn hr₁ hr₂.le hval_int_Ω
  obtain ⟨_, hG₀_avg_int, _⟩ := radialSphereAvg_integrableOn hn hr₁ hr₂.le hG₀_int_Ω
  have hū_int : IntegrableOn ū (Ioo r₁ r₂) volume := hū_avg_int.const_mul ω⁻¹
  have hū'_int : IntegrableOn ū' (Ioo r₁ r₂) volume := by
    refine IntegrableOn.congr_fun (hG₀_avg_int.const_mul ω⁻¹) (fun s hs => ?_) measurableSet_Ioo
    have hs0 : 0 < s := hr₁.trans hs.1
    dsimp only [ū']
    refine congrArg (ω⁻¹ * ·) (integral_congr_ae (Eventually.of_forall fun θ => ?_))
    have hsθ_ne : s • (θ : E) ≠ 0 := by
      refine norm_ne_zero_iff.mp ?_
      rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_of_mem_sphere θ, mul_one]
      exact hs0.ne'
    have hnrm : ‖s • (θ : E)‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_of_mem_sphere θ, mul_one]
    simp only [G₀, hsθ_ne, ↓reduceIte, hnrm, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  refine ⟨hū'_int, hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, hū_int.locallyIntegrableOn, hū'_int.locallyIntegrableOn, fun η => ?_⟩⟩
  let Φ := radialDivTestField (n := n) hr₁ hr₂ η
  have hweak_u := (W1p.hasWeakFDerivOn u₁).integral_divergenceCLM_smul_eq_neg_integral Φ
  simp only [smul_eq_mul, innerSL_apply_apply] at hweak_u
  have hL_ball_int : IntegrableOn (fun x : E => TestFunction.divergenceCLM Φ x * W1p.value u₁ x)
      (Metric.ball (0 : E) R) volume := by
    obtain ⟨C, hC⟩ :=
      (TestFunction.divergenceCLM Φ).hasCompactSupport.isCompact.exists_bound_of_continuousOn
        (TestFunction.divergenceCLM Φ).continuous.continuousOn
    have hm_L : AEStronglyMeasurable
        (fun x : E => TestFunction.divergenceCLM Φ x * W1p.value u₁ x)
        (volume.restrict (Metric.ball (0 : E) R)) := by
      rw [← coe_radialDomain]
      exact (TestFunction.divergenceCLM Φ).continuous.aestronglyMeasurable.restrict.mul
        (Lp.aestronglyMeasurable (W1p.value u₁))
    refine (hval_int_Ω.norm.const_mul (max C 0)).mono' hm_L (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hx : x ∈ tsupport (TestFunction.divergenceCLM Φ : E → ℝ)
    · exact (by simpa [Real.norm_eq_abs] using hC x hx :
        |TestFunction.divergenceCLM Φ x| ≤ C).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right C 0
  have hR_ball_int : IntegrableOn (fun x : E => ⟪W1p.gradient u₁ x, (Φ : E → E) x⟫_ℝ)
      (Metric.ball (0 : E) R) volume := by
    obtain ⟨C, hC⟩ := Φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      Φ.continuous.continuousOn
    refine (hgrad_int_Ω.norm.const_mul (max C 0)).mono'
      ((continuous_inner.measurable.comp ((Lp.stronglyMeasurable _).measurable.prodMk
        Φ.continuous.measurable)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, mul_comm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases hx : x ∈ tsupport (Φ : E → E)
    · exact (hC x hx).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right C 0
  have hL_set : ∫ x : E, TestFunction.divergenceCLM Φ x * W1p.value u₁ x =
      ∫ x in Metric.ball (0 : E) R, TestFunction.divergenceCLM Φ x * W1p.value u₁ x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h0 : TestFunction.divergenceCLM Φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem =>
        hx ((TestFunction.divergenceCLM Φ).tsupport_subset hmem)
    rw [h0, zero_mul]
  have hR_set : ∫ x : E, ⟪W1p.gradient u₁ x, (Φ : E → E) x⟫_ℝ =
      ∫ x in Metric.ball (0 : E) R, ⟪W1p.gradient u₁ x, (Φ : E → E) x⟫_ℝ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h0 : (Φ : E → E) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx (Φ.tsupport_subset hmem)
    rw [h0, inner_zero_right]
  have hLHS : ∫ x : E, TestFunction.divergenceCLM Φ x * W1p.value u₁ x =
      ω * ∫ s : ℝ, lineDeriv ℝ (η : ℝ → ℝ) s 1 • ū s := by
    rw [hL_set, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hL_ball_int,
      finrank_euclideanSpace_fin]
    have hcon : EqOn (fun s : ℝ => s ^ (n - 1) • ∫ θ : Metric.sphere (0 : E) 1,
          TestFunction.divergenceCLM Φ (s • (θ : E)) * W1p.value u₁ (s • (θ : E))
            ∂(volume : Measure E).toSphere)
        (fun s : ℝ => ω * (deriv (η : ℝ → ℝ) s * ū s)) (Ioo 0 R) := fun s hs => by
      have hs0 : s ≠ 0 := hs.1.ne'
      have hsub : ∀ θ : Metric.sphere (0 : E) 1,
          TestFunction.divergenceCLM Φ (s • (θ : E)) * W1p.value u₁ (s • (θ : E)) =
            (deriv (η : ℝ → ℝ) s * s ^ (1 - (n : ℤ))) * W1p.value u₁ (s • (θ : E)) := fun θ => by
        have hnrm : ‖s • (θ : E)‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere θ, mul_one]
        have hne : s • (θ : E) ≠ 0 := norm_ne_zero_iff.mp (by rwa [hnrm])
        rw [divergenceCLM_radialDivTestField hr₁ hr₂ η,
          ite_eq_right_iff.mpr (fun h => absurd h hne), hnrm]
      simp_rw [hsub, integral_const_mul, smul_eq_mul]
      have hpow : s ^ (n - 1) * s ^ (1 - (n : ℤ)) = 1 := by
        rw [← zpow_natCast s (n - 1), ← zpow_add₀ hs0, Nat.cast_sub hn, Nat.cast_one]
        simp
      dsimp only [ū]
      calc s ^ (n - 1) * (deriv (η : ℝ → ℝ) s * s ^ (1 - (n : ℤ)) *
            ∫ θ : Metric.sphere (0 : E) 1,
              W1p.value u₁ (s • (θ : E)) ∂(volume : Measure E).toSphere)
          = ω * (deriv (η : ℝ → ℝ) s * (ω⁻¹ *
              ∫ θ : Metric.sphere (0 : E) 1,
                W1p.value u₁ (s • (θ : E)) ∂(volume : Measure E).toSphere)) *
              (s ^ (n - 1) * s ^ (1 - (n : ℤ))) := by
            field_simp [hω_pos.ne']
        _ = ω * (deriv (η : ℝ → ℝ) s * ū s) := by rw [hpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioo hcon, integral_const_mul]
    congr 1
    have hline : ∀ s : ℝ, lineDeriv ℝ (η : ℝ → ℝ) s 1 • ū s = deriv (η : ℝ → ℝ) s * ū s :=
      fun s => by
        rw [(η.contDiff.differentiable (by simp) s).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
          smul_eq_mul]
    simp_rw [hline]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      have h0 : deriv (η : ℝ → ℝ) s = 0 := Function.notMem_support.mp fun h =>
        hs (Ioo_subset_Ioo hr₁.le hr₂.le (η.tsupport_subset (support_deriv_subset h)))
      rw [h0, zero_mul]
  have hRHS : -∫ x : E, ⟪W1p.gradient u₁ x, (Φ : E → E) x⟫_ℝ =
      -(ω * ∫ s : ℝ, (η : ℝ → ℝ) s • ū' s) := by
    congr 1
    rw [hR_set, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hR_ball_int,
      finrank_euclideanSpace_fin]
    have hcon : EqOn (fun s : ℝ => s ^ (n - 1) • ∫ θ : Metric.sphere (0 : E) 1,
          ⟪W1p.gradient u₁ (s • (θ : E)), (Φ : E → E) (s • (θ : E))⟫_ℝ
            ∂(volume : Measure E).toSphere)
        (fun s : ℝ => ω * ((η : ℝ → ℝ) s * ū' s)) (Ioo 0 R) := fun s hs => by
      have hs0 : s ≠ 0 := hs.1.ne'
      have hsub : ∀ θ : Metric.sphere (0 : E) 1,
          ⟪W1p.gradient u₁ (s • (θ : E)), (Φ : E → E) (s • (θ : E))⟫_ℝ =
            ((η : ℝ → ℝ) s * s ^ (1 - (n : ℤ))) *
              ⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ := fun θ => by
        have hnrm : ‖s • (θ : E)‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere θ, mul_one]
        have hne : s • (θ : E) ≠ 0 := norm_ne_zero_iff.mp (by rwa [hnrm])
        have hΦx : (Φ : E → E) (s • (θ : E)) = ((η : ℝ → ℝ) s * s ^ (1 - (n : ℤ))) • (θ : E) := by
          dsimp only [Φ]
          rw [radialDivTestField_apply, ite_eq_right_iff.mpr (fun h => absurd h hne), hnrm,
            smul_smul]
          congr 1
          rw [mul_assoc, mul_comm (s ^ (-(n : ℤ))) s, ← zpow_one_add₀ hs0, sub_eq_add_neg]
        rw [hΦx, real_inner_smul_right]
      simp_rw [hsub, integral_const_mul, smul_eq_mul]
      have hpow : s ^ (n - 1) * s ^ (1 - (n : ℤ)) = 1 := by
        rw [← zpow_natCast s (n - 1), ← zpow_add₀ hs0, Nat.cast_sub hn, Nat.cast_one]
        simp
      dsimp only [ū']
      calc s ^ (n - 1) * ((η : ℝ → ℝ) s * s ^ (1 - (n : ℤ)) *
            ∫ θ : Metric.sphere (0 : E) 1,
              ⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ ∂(volume : Measure E).toSphere)
          = ω * ((η : ℝ → ℝ) s * (ω⁻¹ *
              ∫ θ : Metric.sphere (0 : E) 1,
                ⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ ∂(volume : Measure E).toSphere)) *
              (s ^ (n - 1) * s ^ (1 - (n : ℤ))) := by
            field_simp [hω_pos.ne']
        _ = ω * ((η : ℝ → ℝ) s * ū' s) := by rw [hpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioo hcon, integral_const_mul]
    congr 1
    simp only [smul_eq_mul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      rw [image_eq_zero_of_notMem_tsupport fun h =>
        hs (Ioo_subset_Ioo hr₁.le hr₂.le (η.tsupport_subset h)), zero_mul]
  rw [hLHS, hRHS] at hweak_u
  exact mul_left_cancel₀ hω_pos.ne' (by linarith)

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun r : ℝ => |r| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans <| by
    simpa [smul_eq_mul] using
      (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) ha hb hab

/-- **Upper bound in the radial model** (`prop:exactitud-modelo-radial`, `50_ejemplos.tex:467-476`):
$\mathrm{Cap}_{p,\Omega}(E, F) \le \mathrm{cap}_{p,\theta}(r_E, r_F)$. -/
theorem relativeCapacity_radialPlates_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {rE rF RF R : ℝ} (hrEF : rE < rF) :
    relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
        (radialOuterPlate rF RF) ≤
      reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF := by
  have hΩ_bnd := isBounded_radialDomain (n := n) R
  have hθ_lip : LipschitzOnWith 1 (radialPhase (n := n))
      (closure (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))) :=
    lipschitzWith_radialPhase.lipschitzOnWith
  rw [reducedCapacity_eq_sInf_lipschitz hp (radialDomain R).isOpen.measurableSet radialPhase hrEF]
  refine le_sInf ?_
  rintro c ⟨K, w, hw_lip, hwa, hwb, _, rfl⟩
  obtain ⟨u, hu_val, _⟩ :=
    mem_w1p_comp_phase_and_gradient_ae (p := p) hΩ_bnd hθ_lip hrEF hw_lip hwa hwb
  let ut : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => truncatedProfile rE rF w (radialPhase x)
  have hut_qc : IsQuasiContinuousRep p u ut :=
    isQuasiContinuousRep_of_continuousOn hp.le u
      ((lipschitzWith_truncatedProfile hrEF hw_lip hwa hwb).continuous.comp
        lipschitzWith_radialPhase.continuous).continuousOn hu_val
  have hE_qe : QuasiEverywhereOn p (radialInnerPlate rE) (fun x => ut x ≤ 0) :=
    ⟨∅, sobolevCapacity_empty hp.le, fun _ hx =>
      (truncatedProfile_of_le _ (by
        simpa [radialPhase_apply, mem_radialInnerPlate_iff] using hx.1)).le⟩
  have hF_qe : QuasiEverywhereOn p (radialOuterPlate rF RF) (fun x => 1 ≤ ut x) :=
    ⟨∅, sobolevCapacity_empty hp.le, fun _ hx =>
      (truncatedProfile_of_ge hrEF _ (by
        simpa [radialPhase_apply, mem_radialOuterPlate_iff] using hx.1.1)).ge⟩
  have hu_adm : u ∈ AdmissibleCondenserClass p (radialDomain (n := n) R)
      (radialInnerPlate rE) (radialOuterPlate rF RF) :=
    ⟨ut, hut_qc, hE_qe, hF_qe⟩
  have hdir_eq :=
    dirichletEnergy_comp_phase_eq_reducedEnergy hp hθ_lip hrEF hw_lip hwa hwb u hu_val
  have hle : relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
      (radialOuterPlate rF RF) ≤ dirichletEnergy p u := by
    rw [relativeCapacity_def]
    exact sInf_le ⟨u, hu_adm, rfl⟩
  exact hle.trans_eq hdir_eq

/-- **Lower bound in the radial model** (`prop:exactitud-modelo-radial`, `50_ejemplos.tex:478-605`):
$\mathrm{cap}_{p,\theta}(r_E, r_F) \le \mathrm{Cap}_{p,\Omega}(E, F)$. -/
theorem relativeCapacity_radialPlates_ge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {rE rF RF R : ℝ}
    (hrE : 0 < rE) (hrEF : rE < rF) (hrFRF : rF < RF) (hRF : RF < R) :
    reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF ≤
      relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
        (radialOuterPlate rF RF) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp_pos : 0 < p := by linarith
  let ω : ℝ := TauCeti.roundSphereVolume (n - 1)
  have hω_pos : 0 < ω := TauCeti.roundSphereVolume_pos (n - 1)
  have hsp_univ : (volume : Measure E).toSphere.real univ = ω :=
    toSphere_real_univ_eq_roundSphereVolume hn
  have hsp_fin := isFiniteMeasure_toSphere hn
  have : IsFiniteMeasure (volume.restrict (radialDomain (n := n) R : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ, coe_radialDomain]
        exact Metric.isBounded_ball.measure_lt_top⟩
  let r₁ : ℝ := rE / 2
  let r₂ : ℝ := (rF + RF) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁E : r₁ < rE := by dsimp [r₁]; linarith
  have hrFr₂ : rF < r₂ := by dsimp [r₂]; linarith
  have hr₂RF : r₂ < RF := by dsimp [r₂]; linarith
  have hr₂R : r₂ < R := hr₂RF.trans hRF
  have hr₁₂ : r₁ < r₂ := hr₁E.trans (hrEF.trans hrFr₂)
  have hE_meas : MeasurableSet (radialInnerPlate (n := n) rE) :=
    Metric.isClosed_closedBall.measurableSet
  have hF_meas : MeasurableSet (radialOuterPlate (n := n) rF RF) := by
    rw [show radialOuterPlate (n := n) rF RF = (norm ⁻¹' Icc rF RF) from rfl]
    exact (isClosed_Icc.preimage continuous_norm).measurableSet
  have hE_sub : radialInnerPlate (n := n) rE ⊆ Metric.ball (0 : E) R := fun x hx => by
    rw [mem_ball_zero_iff]
    rw [mem_radialInnerPlate_iff] at hx
    linarith
  have hF_sub : radialOuterPlate (n := n) rF RF ⊆ Metric.ball (0 : E) R := fun x hx => by
    rw [mem_ball_zero_iff]
    rw [mem_radialOuterPlate_iff] at hx
    linarith
  rw [relativeCapacity_def]
  refine le_sInf ?_
  rintro cap ⟨u, hu, rfl⟩
  let u₁ := truncateUnit p u
  have hu₁_en : dirichletEnergy p u₁ ≤ dirichletEnergy p u := dirichletEnergy_truncateUnit_le p u
  rcases hu with ⟨ut, hut_qc, ⟨NE, hNE_cap, hNE⟩, ⟨NF, hNF_cap, hNF⟩⟩
  have hNE_vol : volume NE = 0 := volume_eq_zero_of_sobolevCapacity_eq_zero hNE_cap
  have hNF_vol : volume NF = 0 := volume_eq_zero_of_sobolevCapacity_eq_zero hNF_cap
  have hnull_ae : ∀ {S N : Set E}, volume N = 0 → ∀ᵐ x ∂volume.restrict S, x ∉ N :=
    fun {S N} hN => by
      rw [ae_iff]
      simpa using nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le S N).trans_eq hN)
  have hu₁_E : ∀ᵐ x ∂volume.restrict (radialInnerPlate (n := n) rE), W1p.value u₁ x = 0 := by
    filter_upwards [ae_restrict_mem hE_meas,
      ae_restrict_of_ae_restrict_of_subset hE_sub (value_truncateUnit_ae p u),
      ae_restrict_of_ae_restrict_of_subset hE_sub hut_qc.1, hnull_ae hNE_vol]
      with x hx_mem hx1 hx2 hxN
    rw [hx1, hx2, max_eq_left (hNE x ⟨hx_mem, hxN⟩), min_eq_right zero_le_one]
  have hu₁_F : ∀ᵐ x ∂volume.restrict (radialOuterPlate (n := n) rF RF), W1p.value u₁ x = 1 := by
    filter_upwards [ae_restrict_mem hF_meas,
      ae_restrict_of_ae_restrict_of_subset hF_sub (value_truncateUnit_ae p u),
      ae_restrict_of_ae_restrict_of_subset hF_sub hut_qc.1, hnull_ae hNF_vol]
      with x hx_mem hx1 hx2 hxN
    have hut_ge : 1 ≤ ut x := hNF x ⟨hx_mem, hxN⟩
    rw [hx1, hx2, max_eq_right (zero_le_one.trans hut_ge), min_eq_left hut_ge]
  let ū : ℝ → ℝ := fun r => ω⁻¹ * ∫ θ : Metric.sphere (0 : E) 1,
    W1p.value u₁ (r • (θ : E)) ∂(volume : Measure E).toSphere
  let ū' : ℝ → ℝ := fun r => ω⁻¹ * ∫ θ : Metric.sphere (0 : E) 1,
    ⟪W1p.gradient u₁ (r • (θ : E)), (θ : E)⟫_ℝ ∂(volume : Measure E).toSphere
  obtain ⟨hū'_int, hū_weak⟩ :=
    hasWeakLineDerivOn_sphericalAverage hn hr₁_pos hr₂R u₁
  have hū_zero : ū =ᵐ[volume.restrict (Ioo r₁ rE)] 0 := by
    have hvol : ∀ᵐ x : E ∂volume, x ∈ radialInnerPlate (n := n) rE → W1p.value u₁ x = 0 :=
      (ae_restrict_iff' hE_meas).mp hu₁_E
    have hpol := Measure.ae_toSphere_prod_volumeIoiPow_of_ae (volume : Measure E) hvol
    rw [finrank_euclideanSpace_fin] at hpol
    have hswap := (Measure.measurePreserving_swap
      (μ := Measure.volumeIoiPow (n - 1))
      (ν := (volume : Measure E).toSphere)).quasiMeasurePreserving.ae hpol
    have hprod_ae := Measure.ae_ae_of_ae_prod hswap
    dsimp only [Prod.swap] at hprod_ae
    rw [TauCeti.ae_volumeIoiPow_iff (n - 1) (fun r : ℝ =>
      ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
        r • (θ : E) ∈ radialInnerPlate (n := n) rE → W1p.value u₁ (r • (θ : E)) = 0)] at hprod_ae
    change ∀ᵐ r ∂volume.restrict (Ioo r₁ rE), ū r = 0
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hprod_ae] with r hr hr_mem
    have hr0 : 0 < r := hr₁_pos.trans hr_mem.1
    have hae_θ : ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
        W1p.value u₁ (r • (θ : E)) = 0 := by
      filter_upwards [hr hr0] with θ hθ
      refine hθ ?_
      rw [mem_radialInnerPlate_iff, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere θ, mul_one]
      exact hr_mem.2.le
    dsimp only [ū, Pi.zero_apply]
    rw [integral_eq_zero_of_ae hae_θ, mul_zero]
  have hū_one : ū =ᵐ[volume.restrict (Ioo rF r₂)] 1 := by
    have hvol : ∀ᵐ x : E ∂volume, x ∈ radialOuterPlate (n := n) rF RF → W1p.value u₁ x = 1 :=
      (ae_restrict_iff' hF_meas).mp hu₁_F
    have hpol := Measure.ae_toSphere_prod_volumeIoiPow_of_ae (volume : Measure E) hvol
    rw [finrank_euclideanSpace_fin] at hpol
    have hswap := (Measure.measurePreserving_swap
      (μ := Measure.volumeIoiPow (n - 1))
      (ν := (volume : Measure E).toSphere)).quasiMeasurePreserving.ae hpol
    have hprod_ae := Measure.ae_ae_of_ae_prod hswap
    dsimp only [Prod.swap] at hprod_ae
    rw [TauCeti.ae_volumeIoiPow_iff (n - 1) (fun r : ℝ =>
      ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
        r • (θ : E) ∈ radialOuterPlate (n := n) rF RF → W1p.value u₁ (r • (θ : E)) = 1)]
      at hprod_ae
    change ∀ᵐ r ∂volume.restrict (Ioo rF r₂), ū r = 1
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hprod_ae] with r hr hr_mem
    have hr0 : 0 < r := (hr₁_pos.trans (hr₁E.trans hrEF)).trans hr_mem.1
    have hae_θ : ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
        W1p.value u₁ (r • (θ : E)) = 1 := by
      filter_upwards [hr hr0] with θ hθ
      refine hθ ?_
      rw [mem_radialOuterPlate_iff, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere θ, mul_one]
      exact ⟨hr_mem.1.le, (hr_mem.2.trans hr₂RF).le⟩
    dsimp only [ū, Pi.one_apply]
    rw [integral_congr_ae hae_θ, integral_const, smul_eq_mul, mul_one,
      hsp_univ, inv_mul_cancel₀ hω_pos.ne']
  obtain ⟨v, hv_cont, huv⟩ := hū_weak.exists_continuousOn_ae_eq hū'_int
  have hv_zero : EqOn v 0 (Ioo r₁ rE) :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (hrEF.trans hrFr₂).le) huv))
      hū_zero) isOpen_Ioo
      (hv_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hrEF.trans hrFr₂).le)))
      continuousOn_const
  have hv_one : EqOn v 1 (Ioo rF r₂) :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (hr₁E.trans hrEF).le le_rfl) huv))
      hū_one) isOpen_Ioo
      (hv_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (hr₁E.trans hrEF).le)))
      continuousOn_const
  have hvrE : v rE = 0 :=
    hv_zero.of_subset_closure (hv_cont.mono (Icc_subset_Icc_right (hrEF.trans hrFr₂).le))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo hr₁E.ne).ge (right_mem_Icc.mpr hr₁E.le)
  have hvrF : v rF = 1 :=
    hv_one.of_subset_closure (hv_cont.mono (Icc_subset_Icc_left (hr₁E.trans hrEF).le))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo hrFr₂.ne).ge (left_mem_Icc.mpr hrFr₂.le)
  have hIoo_ef_sub : Ioo rE rF ⊆ Ioo r₁ r₂ := Ioo_subset_Ioo hr₁E.le hrFr₂.le
  have hv_cont_ef : ContinuousOn v (Icc rE rF) := hv_cont.mono (Icc_subset_Icc hr₁E.le hrFr₂.le)
  have hv_weak_ef : HasWeakLineDerivOn volume ⟨Ioo rE rF, isOpen_Ioo⟩ v ū' 1 :=
    (hū_weak.congr_ae huv).mono hIoo_ef_sub
  have hv_w11 : IsW11On rE rF v := by
    rw [isW11On_def]
    exact ⟨hv_cont_ef, ū', hū'_int.mono_set hIoo_ef_sub, hv_weak_ef⟩
  have hv_deriv_ae : deriv v =ᵐ[volume.restrict (Ioo rE rF)] ū' := by
    have hae :=
      hv_weak_ef.ae_hasDerivAt (hv_cont_ef.mono Ioo_subset_Icc_self) EventuallyEq.rfl hrEF.le
    change ∀ᵐ t ∂volume.restrict (Ioo rE rF), deriv v t = ū' t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht ht_mem
    exact (ht (uIoc_of_le hrEF.le ▸ Ioo_subset_Ioc_self ht_mem)).deriv
  have hgrad_rpow_int_Ω : IntegrableOn (fun x : E => ‖W1p.gradient u₁ x‖ ^ p)
      (Metric.ball (0 : E) R) volume := by
    have hmem := (Lp.memLp (W1p.gradient u₁)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hmem
    rw [IntegrableOn, ← coe_radialDomain]
    exact hmem
  let G₀ : E → ℝ := fun x => if x = 0 then 0 else ⟪W1p.gradient u₁ x, ‖x‖⁻¹ • x⟫_ℝ
  have hG₀_meas : StronglyMeasurable G₀ := by
    have hm_grad : Measurable (W1p.gradient u₁ : E → E) := (Lp.stronglyMeasurable _).measurable
    have hm_unit : Measurable (fun x : E => ‖x‖⁻¹ • x) :=
      (continuous_norm.measurable.inv).smul measurable_id
    have hm_inn : Measurable (fun x : E => ⟪W1p.gradient u₁ x, ‖x‖⁻¹ • x⟫_ℝ) :=
      continuous_inner.measurable.comp (hm_grad.prodMk hm_unit)
    exact (Measurable.ite (measurableSet_singleton (0 : E))
      measurable_const hm_inn).stronglyMeasurable
  have hgrad_int_Ω : IntegrableOn (W1p.gradient u₁ : E → E) (Metric.ball (0 : E) R) volume := by
    rw [IntegrableOn, ← coe_radialDomain]
    exact (Lp.memLp (W1p.gradient u₁)).integrable Fact.out
  have hG₀_int_Ω : IntegrableOn G₀ (Metric.ball (0 : E) R) volume := by
    refine hgrad_int_Ω.norm.mono' hG₀_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx0 : x = 0
    · simp [G₀, hx0]
    · simp only [G₀, hx0, ↓reduceIte, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
  obtain ⟨_, _, hG₀_sp_ae⟩ :=
    radialSphereAvg_integrableOn hn hrE (hrFRF.trans hRF).le hG₀_int_Ω
  obtain ⟨hpow_Ioo_R, _, hpow_sp_ae⟩ :=
    radialSphereAvg_integrableOn hn hrE (hrFRF.trans hRF).le hgrad_rpow_int_Ω
  let μS : Measure (Metric.sphere (0 : E) 1) :=
    ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere
  have hμS_prob : IsProbabilityMeasure μS := ⟨by
    dsimp only [μS]
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
      (by
        rw [toSphere_apply_univ_eq_roundSphereVolume hn]
        exact (ENNReal.ofReal_pos.mpr hω_pos).ne')
      (by rw [toSphere_apply_univ_eq_roundSphereVolume hn]; exact ENNReal.ofReal_ne_top)]⟩
  have hsp_inv_top : ((volume : Measure E).toSphere univ)⁻¹ ≠ ⊤ := by
    rw [toSphere_apply_univ_eq_roundSphereVolume hn, ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr hω_pos).ne'
  have hsp_inv_toReal : (((volume : Measure E).toSphere univ)⁻¹).toReal = ω⁻¹ := by
    rw [ENNReal.toReal_inv, ← Measure.real_def, hsp_univ]
  have hjensen : ∀ᵐ s ∂volume.restrict (Ioo rE rF),
      ω * (|ū' s| ^ p * s ^ (n - 1)) ≤ s ^ (n - 1) *
        ∫ θ : Metric.sphere (0 : E) 1,
          ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hG₀_sp_ae, hpow_sp_ae]
      with s hs hsG₀ hsPow
    have hs0 : 0 < s := hrE.trans hs.1
    have hs_inner_int : Integrable (fun θ : Metric.sphere (0 : E) 1 =>
        ⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ) (volume : Measure E).toSphere := by
      refine hsG₀.congr (Eventually.of_forall fun θ => ?_)
      have hsθ_ne : s • (θ : E) ≠ 0 := by
        refine norm_ne_zero_iff.mp ?_
        rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_of_mem_sphere θ, mul_one]
        exact hs0.ne'
      have hnrm : ‖s • (θ : E)‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_of_mem_sphere θ, mul_one]
      simp only [G₀, hsθ_ne, ↓reduceIte, hnrm, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    have hs_inner_μS : Integrable (fun θ : Metric.sphere (0 : E) 1 =>
        ⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ) μS :=
      hs_inner_int.smul_measure hsp_inv_top
    have hs_pow_μS : Integrable (fun θ : Metric.sphere (0 : E) 1 =>
        ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p) μS :=
      hsPow.smul_measure hsp_inv_top
    have hle_pt : ∀ θ : Metric.sphere (0 : E) 1,
        |⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ| ^ p ≤
          ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p := fun θ =>
      Real.rpow_le_rpow (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eq_of_mem_sphere θ, mul_one]))
        hp_pos.le
    have hs_abs_pow_μS : Integrable (fun θ : Metric.sphere (0 : E) 1 =>
        |⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ| ^ p) μS := by
      refine hs_pow_μS.mono'
        (hs_inner_μS.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
        (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hle_pt θ
    have hmap_le := (convexOn_abs_rpow hp.le).map_integral_le
      (continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hs_inner_μS hs_abs_pow_μS
    have hū'_eq : (∫ θ : Metric.sphere (0 : E) 1,
        ⟪W1p.gradient u₁ (s • (θ : E)), (θ : E)⟫_ℝ ∂μS) = ū' s := by
      dsimp only [μS, ū']
      rw [integral_smul_measure, smul_eq_mul, hsp_inv_toReal]
    rw [hū'_eq] at hmap_le
    have h_avg_le : |ū' s| ^ p ≤ ω⁻¹ * ∫ θ : Metric.sphere (0 : E) 1,
        ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere := by
      refine hmap_le.trans ((integral_mono hs_abs_pow_μS hs_pow_μS hle_pt).trans_eq ?_)
      dsimp only [μS]
      rw [integral_smul_measure, smul_eq_mul, hsp_inv_toReal]
    calc ω * (|ū' s| ^ p * s ^ (n - 1))
        = s ^ (n - 1) * (ω * |ū' s| ^ p) := by ring
      _ ≤ s ^ (n - 1) * (ω * (ω⁻¹ * ∫ θ : Metric.sphere (0 : E) 1,
            ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere)) := by
          gcongr
      _ = s ^ (n - 1) * ∫ θ : Metric.sphere (0 : E) 1,
            ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere := by
          rw [← mul_assoc ω, mul_inv_cancel₀ hω_pos.ne', one_mul]
  have hrhs_ef : IntegrableOn (fun s : ℝ => s ^ (n - 1) * ∫ θ : Metric.sphere (0 : E) 1,
        ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere) (Ioo rE rF) volume :=
    hpow_Ioo_R.mono_set (Ioo_subset_Ioo hrE.le (hrFRF.trans hRF).le)
  have hū'_pow_int : IntegrableOn (fun s : ℝ => ω * (|ū' s| ^ p * s ^ (n - 1)))
      (Ioo rE rF) volume := by
    have hm : AEStronglyMeasurable (fun s : ℝ => ω * (|ū' s| ^ p * s ^ (n - 1)))
        (volume.restrict (Ioo rE rF)) :=
      ((continuous_const.aestronglyMeasurable).mul
        ((((hū'_int.mono_set hIoo_ef_sub).aestronglyMeasurable.norm.aemeasurable.pow_const
          p).aestronglyMeasurable).mul
          (continuous_id.pow (n - 1)).aestronglyMeasurable))
    refine hrhs_ef.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hjensen] with s hs hle
    rw [Real.norm_of_nonneg (mul_nonneg hω_pos.le
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (hrE.trans hs.1).le _)))]
    exact hle
  have hv_pow_int : IntegrableOn (fun s : ℝ => |deriv v s| ^ p * s ^ (n - 1))
      (Ioo rE rF) volume := by
    have h1 : IntegrableOn (fun s : ℝ => |ū' s| ^ p * s ^ (n - 1)) (Ioo rE rF) volume :=
      IntegrableOn.congr_fun (hū'_pow_int.const_mul ω⁻¹) (fun s _ => by
        rw [← mul_assoc, inv_mul_cancel₀ hω_pos.ne', one_mul]) measurableSet_Ioo
    refine h1.congr_fun_ae ?_
    filter_upwards [hv_deriv_ae] with s hs
    rw [hs]
  have hint_le_ball : ω * ∫ s in Ioo rE rF, |deriv v s| ^ p * s ^ (n - 1) ≤
      ∫ x in Metric.ball (0 : E) R, ‖W1p.gradient u₁ x‖ ^ p := by
    calc ω * ∫ s in Ioo rE rF, |deriv v s| ^ p * s ^ (n - 1)
        = ∫ s in Ioo rE rF, ω * (|deriv v s| ^ p * s ^ (n - 1)) := (integral_const_mul _ _).symm
      _ = ∫ s in Ioo rE rF, ω * (|ū' s| ^ p * s ^ (n - 1)) := by
          refine integral_congr_ae ?_
          filter_upwards [hv_deriv_ae] with s hs
          rw [hs]
      _ ≤ ∫ s in Ioo rE rF, s ^ (n - 1) * ∫ θ : Metric.sphere (0 : E) 1,
            ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere :=
          integral_mono_ae hū'_pow_int hrhs_ef hjensen
      _ ≤ ∫ s in Ioo 0 R, s ^ (n - 1) * ∫ θ : Metric.sphere (0 : E) 1,
            ‖W1p.gradient u₁ (s • (θ : E))‖ ^ p ∂(volume : Measure E).toSphere := by
          refine setIntegral_mono_set hpow_Ioo_R ((ae_restrict_iff' measurableSet_Ioo).mpr
            (Eventually.of_forall fun s hs => mul_nonneg (pow_nonneg hs.1.le _)
              (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)))
            (ae_subset.mpr (measure_mono_null
              (fun _ hx => False.elim (hx.2 (Ioo_subset_Ioo hrE.le (hrFRF.trans hRF).le hx.1)))
              (measure_empty (μ := volume))))
      _ = ∫ x in Metric.ball (0 : E) R, ‖W1p.gradient u₁ x‖ ^ p := by
          rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hgrad_rpow_int_Ω,
            finrank_euclideanSpace_fin]
          rfl
  have hred_v_eq : reducedEnergy p (radialDomain (n := n) R : Set E) radialPhase v rE rF =
      ENNReal.ofReal (ω * ∫ s in Ioo rE rF, |deriv v s| ^ p * s ^ (n - 1)) := by
    rw [reducedEnergy_radialDomain hn p hrE.le (hrFRF.trans hRF).le v,
      ENNReal.ofReal_mul hω_pos.le,
      ← ofReal_integral_eq_lintegral_ofReal hv_pow_int ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun s hs =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (hrE.trans hs.1).le _)))]
  have hcap_le_en :
      reducedCapacity p (radialDomain (n := n) R : Set E) radialPhase rE rF ≤
        reducedEnergy p (radialDomain (n := n) R : Set E) radialPhase v rE rF := by
    rw [reducedCapacity_def]
    exact sInf_le ⟨v, hv_w11, hvrE, hvrF, hred_v_eq ▸ ENNReal.ofReal_lt_top, rfl⟩
  have hen_le_dir :
      reducedEnergy p (radialDomain (n := n) R : Set E) radialPhase v rE rF ≤
        dirichletEnergy p u₁ := by
    have hset : (volume.restrict (radialDomain (n := n) R : Set E)) =
        volume.restrict (Metric.ball (0 : E) R) := by
      rw [coe_radialDomain]
    have hdir_ball : dirichletEnergy p u₁ =
        ∫⁻ x in Metric.ball (0 : E) R, ENNReal.ofReal (‖W1p.gradient u₁ x‖ ^ p) := by
      rw [dirichletEnergy_def]
      exact congr_arg (fun μ => ∫⁻ x, ENNReal.ofReal (‖W1p.gradient u₁ x‖ ^ p) ∂μ) hset
    rw [hred_v_eq, hdir_ball,
      ← ofReal_integral_eq_lintegral_ofReal hgrad_rpow_int_Ω
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hint_le_ball
  exact hcap_le_en.trans (hen_le_dir.trans hu₁_en)

/-- **Exactness in the radial model** (`\label{prop:exactitud-modelo-radial}`,
`50_ejemplos.tex:447-617`): for $n \ge 1$, $p > 1$, and $0 < r_E < r_F < R_F < R$,
$$\mathrm{Cap}_{p,\Omega}(E, F) =
\omega_{n-1}\left(\int_{r_E}^{r_F} t^{-\frac{n-1}{p-1}}\,\mathrm{d}t\right)^{1-p} =
\mathrm{cap}_{p,\theta}(r_E, r_F).$$ -/
theorem relativeCapacity_radialPlates_eq {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {rE rF RF R : ℝ}
    (hrE : 0 < rE) (hrEF : rE < rF) (hrFRF : rF < RF) (hRF : RF < R) :
    relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
        (radialOuterPlate rF RF) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        (∫ t in rE..rF, t ^ (-(((n : ℝ) - 1) / (p - 1)))) ^ (1 - p)) ∧
    relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
        (radialOuterPlate rF RF) =
      reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF := by
  have heq : relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
      (radialOuterPlate rF RF) =
      reducedCapacity p (radialDomain (n := n) R : Set (EuclideanSpace ℝ (Fin n)))
        radialPhase rE rF :=
    le_antisymm (relativeCapacity_radialPlates_le hp hrEF)
      (relativeCapacity_radialPlates_ge hn hp hrE hrEF hrFRF hRF)
  refine ⟨?_, heq⟩
  rw [heq, reducedCapacity_radialDomain hn hp hrE hrEF (hrFRF.trans hRF).le]

/-- **Exact closed form of radial capacity in the noncritical regime $p \neq n$**. -/
theorem relativeCapacity_radialPlates_eq_ne {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    (hpn : p ≠ (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)] {rE rF RF R : ℝ}
    (hrE : 0 < rE) (hrEF : rE < rF) (hrFRF : rF < RF) (hRF : RF < R) :
    relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
        (radialOuterPlate rF RF) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        (((p - 1) / (p - n)) *
          (rF ^ ((p - n) / (p - 1)) - rE ^ ((p - n) / (p - 1)))) ^ (1 - p)) := by
  rw [(relativeCapacity_radialPlates_eq hn hp hrE hrEF hrFRF hRF).2,
    reducedCapacity_radialDomain_ne hn hp hpn hrE hrEF (hrFRF.trans hRF).le]

/-- **Exact closed form of radial capacity in the critical regime $p = n$**. -/
theorem relativeCapacity_radialPlates_eq_eq {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    (hpn : p = (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)] {rE rF RF R : ℝ}
    (hrE : 0 < rE) (hrEF : rE < rF) (hrFRF : rF < RF) (hRF : RF < R) :
    relativeCapacity p (radialDomain (n := n) R) (radialInnerPlate rE)
        (radialOuterPlate rF RF) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) * (Real.log (rF / rE)) ^ (1 - p)) := by
  rw [(relativeCapacity_radialPlates_eq hn hp hrE hrEF hrFRF hRF).2,
    reducedCapacity_radialDomain_eq hn hp hpn hrE hrEF (hrFRF.trans hRF).le]

private noncomputable def castW1p {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ = q₂)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q₁) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q₂ :=
  let hv : MemLp (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) q₂
      (volume.restrict (Ω : Set _)) := hq ▸ Lp.memLp (W1p.value u)
  let hg : MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) q₂
      (volume.restrict (Ω : Set _)) := hq ▸ Lp.memLp (W1p.gradient u)
  have hw : HasWeakFDerivOn volume Ω (hv.toLp (W1p.value u))
      (fun x => innerSL ℝ (hg.toLp (W1p.gradient u) x)) :=
    ((W1p.hasWeakFDerivOn u).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv (by
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx])
  W1p.mk (hv.toLp (W1p.value u)) (hg.toLp (W1p.gradient u)) hw

private lemma value_castW1p_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ = q₂)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q₁) :
    (W1p.value (castW1p hq u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] W1p.value u := by
  dsimp only [castW1p]
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

private lemma dirichletEnergy_castW1p {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₁ = q₂)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω q₁) :
    dirichletEnergy 2 (castW1p hq u) = dirichletEnergy 2 u := by
  rw [dirichletEnergy_def, dirichletEnergy_def]
  refine lintegral_congr_ae ?_
  have hgrad : (W1p.gradient (castW1p hq u) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set _)] W1p.gradient u := by
    dsimp only [castW1p]
    rw [W1p.gradient_mk]
    exact MemLp.coeFn_toLp _
  filter_upwards [hgrad] with x hx
  rw [hx]

/-- **Concrete joint witness for the linear fibered defect framework**
(`50_ejemplos.tex`, Sections 6.4--6.5): in $\Omega = B(0, 4) \subset \mathbb{R}^3$ ($p = 2$) with
radial phase $\theta(x) = |x|$ and plates $E = \overline{B(0, 1)}$, $F = \{2 \le |x| \le 3\}$,
there exists an explicit radial potential $u_* \in \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)
\subseteq \mathcal{K}_{E,F}(\Omega)$ realizing $\mathrm{Cap}_{2,\Omega}(E, F) = 2\omega_2$ and
minimizing the $2$-Dirichlet energy on $\mathcal{K}_{E,F}(\Omega)$, so all structural assumptions of
the linear defect framework hold jointly on a non-degenerate 3D condenser and yield
$\mathrm{Gap}_\theta(E, F) = 0$. -/
theorem radial_3d_linearDefect_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := radialDomain 4
    let E : Set (EuclideanSpace ℝ (Fin 3)) := radialInnerPlate 1
    let F : Set (EuclideanSpace ℝ (Fin 3)) := radialOuterPlate 2 3
    IsInteriorCondenser (Ω : Set _) E F ∧
      ∃ uStar : W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2,
        uStar ∈ DirichletKernelClass Ω E F ∧
        (∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u) ∧
        @relativeCapacity 3 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar ∧
        uStar ∈ FiberedKernelClass Ω (radialPhase (n := 3)) E F ∧
        @relativeCapacity 3 2 fact_one_le_ofReal_two Ω E F =
          sInf { c : ℝ≥0∞ | ∃ uf ∈ FiberedKernelClass Ω (radialPhase (n := 3)) E F,
            c = dirichletEnergy 2 uf } ∧
        fiberedGap Ω (radialPhase (n := 3)) E F = 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := radialDomain 4
  let E : Set (EuclideanSpace ℝ (Fin 3)) := radialInnerPlate 1
  let F : Set (EuclideanSpace ℝ (Fin 3)) := radialOuterPlate 2 3
  have hcond : IsInteriorCondenser (Ω : Set _) E F :=
    isInteriorCondenser_radialPlates (by norm_num) (by norm_num) (by norm_num)
  have : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal_two
  let v : ℝ → ℝ := fun t => 2 - 2 * t⁻¹
  have hva : v 1 = 0 := by norm_num [v]
  have hvb : v 2 = 1 := by norm_num [v]
  have hv_lip : LipschitzOnWith 2 v (Icc 1 2) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hst1 : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs.1 ht.1
    change |(2 - 2 * s⁻¹) - (2 - 2 * t⁻¹)| ≤ (2 : ℝ) * |s - t|
    rw [show (2 - 2 * s⁻¹) - (2 - 2 * t⁻¹) = 2 * ((s - t) / (s * t)) by
        field_simp [hs0.ne', ht0.ne']; ring,
      abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos (mul_pos hs0 ht0)]
    exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hst1) zero_le_two
  have hθ_lip : LipschitzOnWith 1 (radialPhase (n := 3))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    lipschitzWith_radialPhase.lipschitzOnWith
  obtain ⟨u₀, hu₀_val, _⟩ :=
    mem_w1p_comp_phase_and_gradient_ae (p := 2) (isBounded_radialDomain 4) hθ_lip
      one_lt_two hv_lip hva hvb
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
  let uStar : W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω 2 := castW1p h2 u₀
  have huStar_val : (W1p.value uStar : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] (fun x => truncatedProfile 1 2 v (radialPhase x)) :=
    (value_castW1p_ae h2 u₀).trans hu₀_val
  let ut : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => truncatedProfile 1 2 v (radialPhase x)
  have hut_qc : IsQuasiContinuousRep 2 uStar ut :=
    isQuasiContinuousRep_of_continuousOn one_le_two uStar
      ((lipschitzWith_truncatedProfile one_lt_two hv_lip hva hvb).continuous.comp
        lipschitzWith_radialPhase.continuous).continuousOn huStar_val
  have hE_qe : QuasiEverywhereOn 2 E (fun x => ut x = 0) :=
    ⟨∅, sobolevCapacity_empty one_le_two, fun _ hx =>
      truncatedProfile_of_le _
        (by simpa [radialPhase_apply, E, mem_radialInnerPlate_iff] using hx.1)⟩
  have hF_qe : QuasiEverywhereOn 2 F (fun x => ut x = 1) :=
    ⟨∅, sobolevCapacity_empty one_le_two, fun _ hx =>
      truncatedProfile_of_ge one_lt_two _
        (by simpa [radialPhase_apply, F, mem_radialOuterPlate_iff] using hx.1.1)⟩
  have huStar_dkc : uStar ∈ DirichletKernelClass Ω E F := ⟨ut, hut_qc, hE_qe, hF_qe⟩
  have huStar_fib : uStar ∈ FiberedKernelClass Ω (radialPhase (n := 3)) E F :=
    ⟨huStar_dkc, truncatedProfile 1 2 v, huStar_val⟩
  have hred_v :
      reducedEnergy 2 (Ω : Set (EuclideanSpace ℝ (Fin 3))) radialPhase v 1 2 =
        ENNReal.ofReal (TauCeti.roundSphereVolume 2 * 2) := by
    rw [reducedEnergy_radialDomain (by omega : 0 < 3) 2 zero_le_one (by norm_num) v]
    have hcon : EqOn (fun t : ℝ => ENNReal.ofReal (|deriv v t| ^ (2 : ℝ) * t ^ (3 - 1)))
        (fun t : ℝ => ENNReal.ofReal (4 * t ^ (-2 : ℝ))) (Ioo 1 2) := fun t ht => by
      dsimp only
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      have hdv : HasDerivAt v (2 * (t ^ 2)⁻¹) t := by
        have h1 : HasDerivAt (fun s : ℝ => (2 : ℝ) - 2 * s⁻¹) (0 - 2 * (-(t ^ 2)⁻¹)) t :=
          (hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_inv ht0.ne').const_mul (2 : ℝ))
        exact h1.congr_deriv (by ring)
      rw [hdv.deriv, abs_of_pos (mul_pos zero_lt_two (inv_pos.mpr (sq_pos_of_pos ht0)))]
      congr 1
      have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
      rw [Real.rpow_two, hpow, show (3 - 1 : ℕ) = 2 by rfl]
      field_simp [ht0.ne']
      ring
    have hint_eq : (∫ t in (1 : ℝ)..2, (4 : ℝ) * t ^ (-2 : ℝ)) = 2 := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt zero_lt_one (by norm_num)⟩)]
      norm_num
    have hint_ioo : IntegrableOn (fun t : ℝ => (4 : ℝ) * t ^ (-2 : ℝ)) (Ioo 1 2) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
        Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
    rw [setLIntegral_congr_fun measurableSet_Ioo hcon,
      ← ofReal_integral_eq_lintegral_ofReal hint_ioo ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht =>
          mul_nonneg (by norm_num) (Real.rpow_nonneg (lt_trans zero_lt_one ht.1).le _))),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), hint_eq,
      ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos 2).le]
  have hcap_val :
      @relativeCapacity 3 2 fact_one_le_ofReal_two Ω E F =
        ENNReal.ofReal (TauCeti.roundSphereVolume 2 * 2) := by
    have hcalc := relativeCapacity_radialPlates_eq_ne (by omega : 0 < 3) one_lt_two
      (by norm_num : (2 : ℝ) ≠ 3) zero_lt_one one_lt_two (by norm_num) (by norm_num : (3 : ℝ) < 4)
    have hrpow :
        ((((2 : ℝ) - 1) / (2 - ((3 : ℕ) : ℝ))) *
          ((2 : ℝ) ^ ((2 - ((3 : ℕ) : ℝ)) / (2 - 1)) -
            1 ^ ((2 - ((3 : ℕ) : ℝ)) / (2 - 1)))) ^ (1 - (2 : ℝ)) = 2 := by
      rw [show (2 - ((3 : ℕ) : ℝ)) / (2 - 1) = -1 by norm_num, Real.rpow_neg_one,
        Real.rpow_neg_one, show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    rwa [hrpow] at hcalc
  have hdir_uStar : dirichletEnergy 2 uStar = ENNReal.ofReal (TauCeti.roundSphereVolume 2 * 2) := by
    rw [dirichletEnergy_castW1p h2 u₀,
      dirichletEnergy_comp_phase_eq_reducedEnergy one_lt_two hθ_lip one_lt_two hv_lip hva hvb
        u₀ hu₀_val,
      hred_v]
  have hcap : @relativeCapacity 3 2 fact_one_le_ofReal_two Ω E F = dirichletEnergy 2 uStar :=
    hcap_val.trans hdir_uStar.symm
  have hmin : ∀ u ∈ DirichletKernelClass Ω E F, dirichletEnergy 2 uStar ≤ dirichletEnergy 2 u := by
    intro u hu
    rcases mem_dirichletKernelClass_iff.mp hu with ⟨ut', hut'_qc, ⟨NE, hNE_cap, hNE⟩,
      ⟨NF, hNF_cap, hNF⟩⟩
    let u' : W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω (ENNReal.ofReal 2) :=
      castW1p h2.symm u
    have hu'_val := value_castW1p_ae h2.symm u
    have hu'_qc : IsQuasiContinuousRep 2 u' ut' :=
      ⟨hu'_val.trans hut'_qc.1, hut'_qc.2⟩
    have hu'_adm : u' ∈ AdmissibleCondenserClass 2 Ω E F :=
      ⟨ut', hu'_qc, ⟨NE, hNE_cap, fun x hx => (hNE x hx).le⟩,
        ⟨NF, hNF_cap, fun x hx => (hNF x hx).ge⟩⟩
    calc dirichletEnergy 2 uStar = @relativeCapacity 3 2 fact_one_le_ofReal_two Ω E F := hcap.symm
      _ ≤ dirichletEnergy 2 u' := by
          rw [relativeCapacity_def]
          exact sInf_le ⟨u', hu'_adm, rfl⟩
      _ = dirichletEnergy 2 u := dirichletEnergy_castW1p h2.symm u
  exact ⟨hcond, uStar, huStar_dkc, hmin, hcap, huStar_fib,
    fibered_exactness_of_minimizer_mem hmin hcap huStar_fib,
    fiberedGap_eq_zero_of_minimizer_mem hmin hcap huStar_fib⟩

end RadialExactness

end Papers.arxiv_2604_11448

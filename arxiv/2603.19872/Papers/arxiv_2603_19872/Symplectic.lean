module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Tabachnikov, "On continuous 2-frieze
   patterns", arXiv:2603.19872, https://arxiv.org/abs/2603.19872. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19872.Defs
public import Papers.arxiv_2603_19872.SymplecticCore
public import Papers.arxiv_2603_19872.ProjectiveCurves
public import Papers.arxiv_2603_19872.ClosedFriezeCorrespondence
public import Papers.arxiv_2603_19872.SymplecticGauge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symplectic Structure on Closed Convex Projective Curves and Cluster Continuous Limit

Formalizes Section 5 (`\label{sect:symp}`, lines 722–890) of Serge Tabachnikov's *On continuous
2-frieze patterns* (`arXiv:2603.19872`): curve-level directional derivatives, Lemmas 15–16, the
Adler–Gelfand–Dikii symplectic form in $(F, G)$ coordinates and its descent to the moduli space of
closed convex projective curves, the continuous limit from the cluster pre-symplectic 2-form on
positive closed continuous 2-friezes (`\label{thm:clim}`), and the explicit $-6\pi$ non-zero
symplectic pairing benchmark. All results are proved unconditionally under standard Lean axioms.

## Main declarations

* Curve-level directional derivatives & Lemmas 15–16: `tilingVarF`, `tilingVarG`,
  `deriv_deform_tilingFromCurves_F`, `deriv_deform_tilingFromCurves_G`,
  `tilingVarF_sl3Lie_eq_zero`, `tilingVarG_sl3Lie_eq_zero`, `tilingVarF_gaugeFixTangentVec`,
  `tilingVarF_sl3_invariant`, `tilingVarF_slice_zero_eq_u1`,
  `tilingVarG_slice_zero_eq_dirDerivWronskian`, `curve_deriv_logDeriv_y1`,
  `curve_deriv_logDeriv_planarWronskian`, `contDiff_periodic_logVars_of_flag_gaugeFixed`.
* AGD symplectic form, Eq. (10), moduli descent & Theorem 4: `agdCurveSymplecticForm`,
  `agdCurveSymplecticForm_of_flag_gaugeFixed`, `agdCurveSymplecticForm_eq_expanded`,
  `agdCurveSymplecticForm_sl3_invariant`, `agdCurveSymplecticForm_gauge_left`,
  `agdCurveSymplecticForm_gauge_right`, `agdCurveSymplecticForm_skew`,
  `agdCurveSymplecticForm_eq_formDensity_integral`, `ModuliTangentPair3`,
  `ModuliTangentPairSetoid`, `moduliTangentPairBase`, `agdModuliSymplecticForm`,
  `tendsto_clusterSymplectic_compact_interval`,
  `tendsto_clusterSymplectic_exhaustion_agdCurveSymplecticForm`,
  `clusterSymplectic_continuous_limit_eq_agdCurveSymplecticForm`.
* Non-zero benchmark: `virasoroTangentVec`, `flagCircleLift`, `flagCircleVarXi`,
  `flagCircleVarEta`, `agdCurveSymplecticForm_flagCircleLift_eq`,
  `agdCurveSymplecticForm_flagCircleLift_ne_zero`.

## Source correspondence

* Section 5 (`\label{sect:symp}`, lines 722–890 of `Draft5.tex`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory intervalIntegral Matrix Set
open scoped ContDiff Matrix MatrixGroups Topology

namespace Papers.arxiv_2603_19872

/-! ### 3. Curve-Level Directional Derivatives, Symplectic Form, Moduli Descent & Theorem 4 -/

/-- Infinitesimal variation $dF_u(x, y)$ of $F(x, y) = \det(\Gamma(x), \Gamma(y), \Gamma'(y))$. -/
def tilingVarF (Γ u : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  det3 (u p.1) (Γ p.2) (deriv Γ p.2) + det3 (Γ p.1) (u p.2) (deriv Γ p.2) +
    det3 (Γ p.1) (Γ p.2) (deriv u p.2)
/-- Definitional unfolding of `tilingVarF`. -/
theorem tilingVarF_def (Γ u : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : tilingVarF Γ u p =
    det3 (u p.1) (Γ p.2) (deriv Γ p.2) + det3 (Γ p.1) (u p.2) (deriv Γ p.2) +
      det3 (Γ p.1) (Γ p.2) (deriv u p.2) := by rfl
/-- Evaluation of `tilingVarF`. -/
@[simp, grind =] theorem tilingVarF_apply (Γ u : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : tilingVarF Γ u p =
    det3 (u p.1) (Γ p.2) (deriv Γ p.2) + det3 (Γ p.1) (u p.2) (deriv Γ p.2) +
      det3 (Γ p.1) (Γ p.2) (deriv u p.2) := by rfl

/-- Infinitesimal variation $dG_u(x, y) = dF_u(y, x)$ of $G(x, y) = F(y, x)$ along $u$. -/
def tilingVarG (Γ u : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ := tilingVarF Γ u p.swap
/-- Definitional unfolding of `tilingVarG`. -/
theorem tilingVarG_def (Γ u : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) :
    tilingVarG Γ u p = tilingVarF Γ u p.swap := by rfl
/-- Evaluation of `tilingVarG`. -/
@[simp, grind =] theorem tilingVarG_apply (Γ u : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) :
    tilingVarG Γ u p = tilingVarF Γ u p.swap := by rfl

/-- Smoothness of `tilingVarF Γ u` for smooth $\Gamma$ and $u$. -/
theorem contDiff_tilingVarF {Γ u : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (tilingVarF Γ u) :=
  ((contDiff_det3_any (hu.comp contDiff_fst) (hΓ.comp contDiff_snd)
      ((hΓ.iterate_deriv 1).comp contDiff_snd)).add
    (contDiff_det3_any (hΓ.comp contDiff_fst) (hu.comp contDiff_snd)
      ((hΓ.iterate_deriv 1).comp contDiff_snd))).add
    (contDiff_det3_any (hΓ.comp contDiff_fst) (hΓ.comp contDiff_snd)
      ((hu.iterate_deriv 1).comp contDiff_snd))

/-- Smoothness of `tilingVarG Γ u` for smooth $\Gamma$ and $u$. -/
theorem contDiff_tilingVarG {Γ u : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (tilingVarG Γ u) :=
  (contDiff_tilingVarF hΓ hu).comp (contDiff_snd.prodMk contDiff_fst)

/-- Genuine directional derivative of $F_{\gamma_s}(p)$ at $s = 0$ along $\gamma_s$. -/
theorem deriv_deform_tilingFromCurves_F {Γ : ℝ → Fin 3 → ℝ} {γ_fam : ℝ → ℝ → Fin 3 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) (h0 : γ_fam 0 = Γ) (p : ℝ × ℝ) :
    deriv (fun s ↦ tilingFromCurves (γ_fam s) (dualLift3 (γ_fam s)) p) 0 =
      tilingVarF Γ (fun x ↦ deriv (fun s ↦ γ_fam s x) 0) p := by
  obtain ⟨-, hd0, hd1, -⟩ := family_jet_hasDerivAt hγ
  rw [show (fun s ↦ tilingFromCurves (γ_fam s) (dualLift3 (γ_fam s)) p) =
      fun s ↦ det3 (γ_fam s p.1) (γ_fam s p.2) (deriv (γ_fam s) p.2) from
    funext fun s ↦ by rw [tilingFromCurves_apply, dualLift3_def, ← det3_eq_dot_cross]]
  have hd := (hasDerivAt_det3_vec (hd0 p.1) (hd0 p.2) (hd1 p.2)).deriv; rwa [h0] at hd

/-- Genuine directional derivative of $G_{\gamma_s}(p)$ at $s = 0$ along $\gamma_s$. -/
theorem deriv_deform_tilingFromCurves_G {Γ : ℝ → Fin 3 → ℝ} {γ_fam : ℝ → ℝ → Fin 3 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) (h0 : γ_fam 0 = Γ) (p : ℝ × ℝ) :
    deriv (fun s ↦ tilingFromCurves (dualLift3 (γ_fam s)) (γ_fam s) p) 0 =
      tilingVarG Γ (fun x ↦ deriv (fun s ↦ γ_fam s x) 0) p := by
  rw [show (fun s ↦ tilingFromCurves (dualLift3 (γ_fam s)) (γ_fam s) p) =
      fun s ↦ tilingFromCurves (γ_fam s) (dualLift3 (γ_fam s)) p.swap from
    funext fun s ↦ by simp [tilingFromCurves_apply, dotProduct_comm],
    deriv_deform_tilingFromCurves_F hγ h0 p.swap, tilingVarG_apply]

/-- Infinitesimal $\mathfrak{sl}_3(\mathbb{R})$ variations annihilate `tilingVarF`. -/
theorem tilingVarF_sl3Lie_eq_zero {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.trace = 0) :
    tilingVarF Γ (fun x ↦ X *ᵥ Γ x) = 0 := by
  funext p; rw [tilingVarF_apply, Pi.zero_apply,
    deriv_mulVec_const3 X (hΓ.differentiable (by simp) p.2), det3_mulVec_add, hX, zero_mul]

/-- Infinitesimal $\mathfrak{sl}_3(\mathbb{R})$ variations annihilate `tilingVarG`. -/
theorem tilingVarG_sl3Lie_eq_zero {Γ : ℝ → Fin 3 → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.trace = 0) :
    tilingVarG Γ (fun x ↦ X *ᵥ Γ x) = 0 := by
  funext p; rw [tilingVarG_apply, tilingVarF_sl3Lie_eq_zero hΓ hX, Pi.zero_apply, Pi.zero_apply]

private lemma tilingVarF_add {Γ u v : ℝ → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    tilingVarF Γ (u + v) = tilingVarF Γ u + tilingVarF Γ v := by
  funext p; rw [Pi.add_apply, tilingVarF_apply, tilingVarF_apply, tilingVarF_apply,
    deriv_add (hu.differentiable (by simp) p.2) (hv.differentiable (by simp) p.2)]
  simp only [Pi.add_apply, det3_add_left, det3_add_mid, det3_add_right]; ring

private lemma tilingVarF_sub {Γ u v : ℝ → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    tilingVarF Γ (u - v) = tilingVarF Γ u - tilingVarF Γ v := by
  funext p; rw [Pi.sub_apply, tilingVarF_apply, tilingVarF_apply, tilingVarF_apply,
    deriv_sub (hu.differentiable (by simp) p.2) (hv.differentiable (by simp) p.2)]
  simp only [Pi.sub_apply, sub_eq_add_neg, show ∀ z : Fin 3 → ℝ, -z = (-1 : ℝ) • z from fun z ↦ by
    ext i; simp, det3_add_left, det3_add_mid, det3_add_right, det3_smul_left, det3_smul_mid,
    det3_smul_right]; ring

private lemma tilingVarF_smul (c : ℝ) {Γ u : ℝ → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    tilingVarF Γ (c • u) = c • tilingVarF Γ u := by
  funext p; rw [Pi.smul_apply, smul_eq_mul, tilingVarF_apply, tilingVarF_apply,
    deriv_const_smul c (hu.differentiable (by simp) p.2)]
  simp only [Pi.smul_apply, det3_smul_left, det3_smul_mid, det3_smul_right]; ring

/-- $\mathfrak{sl}_3(\mathbb{R})$ gauge invariance of `tilingVarF` under `gaugeFixTangentVec`. -/
theorem tilingVarF_gaugeFixTangentVec {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hu : IsUnimodularTangentVec T Γ u) :
    tilingVarF Γ (gaugeFixTangentVec Γ u) = tilingVarF Γ u := by
  have hw := contDiff_mulVec_const3 (gaugeFixMatrix Γ u) hΓ.contDiff
  rw [show gaugeFixTangentVec Γ u = u - fun x ↦ gaugeFixMatrix Γ u *ᵥ Γ x from
      funext fun x ↦ gaugeFixTangentVec_apply Γ u x,
    tilingVarF_sub hu.contDiff hw,
    tilingVarF_sl3Lie_eq_zero hΓ.contDiff (gaugeFixMatrix_trace_eq_zero hΓ hu), sub_zero]

/-- $\mathfrak{sl}_3(\mathbb{R})$ gauge invariance of `tilingVarG` under `gaugeFixTangentVec`. -/
theorem tilingVarG_gaugeFixTangentVec {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hu : IsUnimodularTangentVec T Γ u) :
    tilingVarG Γ (gaugeFixTangentVec Γ u) = tilingVarG Γ u := by
  funext p; rw [tilingVarG_apply, tilingVarF_gaugeFixTangentVec hΓ hu, tilingVarG_apply]

/-- $\mathrm{SL}_3(\mathbb{R})$ invariance of `tilingVarF`. -/
theorem tilingVarF_sl3_invariant (g : SL(3, ℝ)) (Γ u : ℝ → Fin 3 → ℝ) :
    tilingVarF (fun x ↦ g • Γ x) (fun x ↦ g • u x) = tilingVarF Γ u := by
  funext p
  have hΓ1 := iterate_deriv_sl3_smul_any g Γ 1 p.2; have hu1 := iterate_deriv_sl3_smul_any g u 1 p.2
  simp only [Function.iterate_one] at hΓ1 hu1
  rw [tilingVarF_apply, tilingVarF_apply, hΓ1, hu1, det3_sl3_smul, det3_sl3_smul, det3_sl3_smul]

/-- $\mathrm{SL}_3(\mathbb{R})$ invariance of `tilingVarG`. -/
theorem tilingVarG_sl3_invariant (g : SL(3, ℝ)) (Γ u : ℝ → Fin 3 → ℝ) :
    tilingVarG (fun x ↦ g • Γ x) (fun x ↦ g • u x) = tilingVarG Γ u := by
  funext p; rw [tilingVarG_apply, tilingVarF_sl3_invariant, tilingVarG_apply]

/-- Under flag normalization of $\Gamma$ and gauge-fixing of $u$, $dF_u(x, 0) = u_0(x)$. -/
theorem tilingVarF_slice_zero_eq_u1 {Γ u : ℝ → Fin 3 → ℝ}
    (hflag : IsFlagNormalizedLift3 Γ) (huf : IsGaugeFixedTangentVec u) (x : ℝ) :
    tilingVarF Γ u (x, 0) = u x 0 := by
  rw [tilingVarF_apply]; dsimp only
  rw [huf.eval_zero, huf.deriv_zero, det3_eq_dot_cross, ← dualLift3_def,
    dualLift3_zero_of_isFlagNormalizedLift3 hflag, det3_eq_dot_cross, det3_eq_dot_cross]
  simp [dotProduct, Fin.sum_univ_three]

/-- Under flag normalization and gauge-fixing, $dG_u(x, 0)$ equals `dirDerivWronskian`. -/
theorem tilingVarG_slice_zero_eq_dirDerivWronskian {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hflag : IsFlagNormalizedLift3 Γ)
    (hu : ContDiff ℝ ∞ u) (huf : IsGaugeFixedTangentVec u) (x : ℝ) :
    tilingVarG Γ u (x, 0) =
      dirDerivWronskian (fun z ↦ Γ z 0) (fun z ↦ Γ z 1) (fun z ↦ u z 0) (fun z ↦ u z 1) x := by
  rw [tilingVarG_apply, tilingVarF_apply]; dsimp only [Prod.swap]
  rw [huf.eval_zero, hflag.eval_zero, dirDerivWronskian_apply, ← deriv_coord hΓ 0 x,
    ← deriv_coord hΓ 1 x, ← deriv_coord hu 0 x, ← deriv_coord hu 1 x, det3_eq_dot_cross,
    det3_eq_dot_cross, det3_eq_dot_cross]
  simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring

/-- Curve-level **Lemma 15 (`\label{lm:dirder}`, part 1)**: $u(y_1' / y_1) = (u_1 / y_1)'$. -/
theorem curve_deriv_logDeriv_y1 {Γ : ℝ → Fin 3 → ℝ} {γ_fam : ℝ → ℝ → Fin 3 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) (h0 : γ_fam 0 = Γ) {x : ℝ}
    (hy₁ : Γ x 0 ≠ 0) :
    deriv (fun s ↦ deriv (fun z ↦ γ_fam s z 0) x / γ_fam s x 0) 0 =
      deriv (dirDerivLogY1 (fun z ↦ Γ z 0) (fun z ↦ deriv (fun s ↦ γ_fam s z) 0 0)) x := by
  have hy0 : ContDiff ℝ ∞ (Function.uncurry fun s z ↦ γ_fam s z 0) := (contDiff_pi.mp hγ) 0
  rw [deriv_deform_logDeriv_y1 hy0 (h0 ▸ hy₁)]; congr 1; funext z
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ γ_fam s z j) 0 := fun j ↦
    (((contDiff_pi.mp hγ) j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  rw [h0, dirDerivLogY1_apply, congrFun (deriv_pi hd) 0]

/-- Curve-level **Lemma 15 (`\label{lm:dirder}`, part 2)**: $u(W' / W) = (u(W) / W)'$. -/
theorem curve_deriv_logDeriv_planarWronskian {Γ : ℝ → Fin 3 → ℝ} {γ_fam : ℝ → ℝ → Fin 3 → ℝ}
    (hγ : ContDiff ℝ ∞ (Function.uncurry γ_fam)) (h0 : γ_fam 0 = Γ) {x : ℝ}
    (hW : planarWronskian (fun z ↦ Γ z 0) (fun z ↦ Γ z 1) x ≠ 0) :
    deriv (fun s ↦ deriv (planarWronskian (fun z ↦ γ_fam s z 0) (fun z ↦ γ_fam s z 1)) x /
        planarWronskian (fun z ↦ γ_fam s z 0) (fun z ↦ γ_fam s z 1) x) 0 =
      deriv (dirDerivLogWronskian (fun z ↦ Γ z 0) (fun z ↦ Γ z 1)
        (fun z ↦ deriv (fun s ↦ γ_fam s z) 0 0) (fun z ↦ deriv (fun s ↦ γ_fam s z) 0 1)) x := by
  have hy0 : ContDiff ℝ ∞ (Function.uncurry fun s z ↦ γ_fam s z 0) := (contDiff_pi.mp hγ) 0
  have hy1 : ContDiff ℝ ∞ (Function.uncurry fun s z ↦ γ_fam s z 1) := (contDiff_pi.mp hγ) 1
  have hd : ∀ z (j : Fin 3), DifferentiableAt ℝ (fun s ↦ γ_fam s z j) 0 := fun z j ↦
    (((contDiff_pi.mp hγ) j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  have hc : ∀ (j : Fin 3),
      (fun z ↦ deriv (fun s ↦ γ_fam s z j) 0) = fun z ↦ deriv (fun s ↦ γ_fam s z) 0 j :=
    fun j ↦ funext fun z ↦ (congrFun (deriv_pi (hd z)) j).symm
  rw [deriv_deform_logDeriv_planarWronskian hy0 hy1 (h0 ▸ hW), h0, hc 0, hc 1]

/-- Global $C^\infty$ smoothness, $T$-periodicity, and 2-frieze quotient identity for $A_u, B_u$
on a flag-normalized convex unimodular lift $\Gamma$ and gauge-fixed tangent vector $u$. -/
theorem contDiff_periodic_logVars_of_flag_gaugeFixed {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) (hflag : IsFlagNormalizedLift3 Γ)
    (hu : IsUnimodularTangentVec T Γ u) (huf : IsGaugeFixedTangentVec u) :
    let y₁ := fun z ↦ Γ z 0; let y₂ := fun z ↦ Γ z 1
    let Au := dirDerivLogY1 y₁ (fun z ↦ u z 0)
    let Bu := dirDerivLogWronskian y₁ y₂ (fun z ↦ u z 0) (fun z ↦ u z 1)
    (Au = fun x ↦ tilingVarF Γ u (x, 0) / tilingFromCurves Γ (dualLift3 Γ) (x, 0)) ∧
      (Bu = fun x ↦ tilingVarG Γ u (x, 0) / tilingFromCurves (dualLift3 Γ) Γ (x, 0)) ∧
      ContDiff ℝ ∞ Au ∧ Function.Periodic Au T ∧
      ContDiff ℝ ∞ Bu ∧ Function.Periodic Bu T := by
  intro y₁ y₂ Au Bu; have hΓc := hconv.isClosedUnimodularLift3
  have hy₁ := (contDiff_pi.mp hΓc.contDiff) 0; have hy₂ := (contDiff_pi.mp hΓc.contDiff) 1
  have hu₁ := (contDiff_pi.mp hu.contDiff) 0; have hu₂ := (contDiff_pi.mp hu.contDiff) 1
  obtain ⟨⟨hy₁0, hdy₁0, hddy₁0⟩, -⟩ :=
    y1_wronskian_basepoint_jet_of_isFlagNormalized hΓc.contDiff hflag
  have hdu0 : ∀ j : Fin 3, deriv (fun z ↦ u z j) 0 = 0 := fun j ↦ by
    rw [← deriv_coord hu.contDiff j 0, huf.deriv_zero]; rfl
  have hddu0 : ∀ j : Fin 3, deriv (deriv fun z ↦ u z j) 0 = 0 := fun j ↦ by
    rw [← deriv_deriv_coord hu.contDiff j 0, huf.deriv_deriv_zero]; rfl
  obtain ⟨hAu_sm, hAu_per, -⟩ := contDiff_dirDerivLogY1_of_basepoint hy₁ hu₁
    (fun x ↦ congrFun (hΓc.periodic x) 0) (fun x ↦ congrFun (hu.periodic x) 0) hΓc.period_pos
    (fun x hx0 hxT ↦ y1_pos_of_isConvex_isFlagNormalized hconv hflag hx0 hxT)
    hy₁0 hdy₁0 (by linarith) (by simp [huf.eval_zero]) (hdu0 0) (hddu0 0)
  obtain ⟨hBu_sm, hBu_per, -⟩ := contDiff_dirDerivLogWronskian_of_basepoint hy₁ hy₂ hu₁ hu₂
    (fun x ↦ congrFun (hΓc.periodic x) 0) (fun x ↦ congrFun (hΓc.periodic x) 1)
    (fun x ↦ congrFun (hu.periodic x) 0) (fun x ↦ congrFun (hu.periodic x) 1) hΓc.period_pos
    (fun x hx0 hxT ↦ planarWronskian_pos_of_isConvex_isFlagNormalized hconv hflag hx0 hxT)
    hy₁0 hdy₁0 hddy₁0 (by simp [hflag.eval_zero])
    (by rw [← deriv_coord hΓc.contDiff 1 0]; simp [hflag.deriv_zero])
    (by simp [huf.eval_zero]) (hdu0 0) (hddu0 0) (by simp [huf.eval_zero]) (hdu0 1) (hddu0 1)
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, hAu_sm, hAu_per, hBu_sm, hBu_per⟩
  · rw [tilingVarF_slice_zero_eq_u1 hflag huf x, tilingFromCurves_slice_zero_eq_y1 hflag x]
    exact dirDerivLogY1_apply y₁ (fun z ↦ u z 0) x
  · rw [tilingVarG_slice_zero_eq_dirDerivWronskian hΓc.contDiff hflag hu.contDiff huf x,
      tilingFromCurves_dual_slice_zero_eq_planarWronskian hΓc.contDiff hflag x]
    exact dirDerivLogWronskian_apply y₁ y₂ (fun z ↦ u z 0) (fun z ↦ u z 1) x

/-- $\mathrm{SL}_3$- and $\mathfrak{sl}_3$-gauge-invariant Adler–Gelfand–Dikii symplectic form
$\omega(u, v)$. -/
def agdCurveSymplecticForm (T : ℝ) (Γ u v : ℝ → Fin 3 → ℝ) : ℝ :=
  let g₀ := flagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x
  let un := gaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ u x)
  let vn := gaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ v x)
  let y₁ := fun x ↦ Γn x 0; let y₂ := fun x ↦ Γn x 1
  agdSymplecticIntegral T (dirDerivLogY1 y₁ (fun x ↦ un x 0))
    (dirDerivLogWronskian y₁ y₂ (fun x ↦ un x 0) (fun x ↦ un x 1))
    (dirDerivLogY1 y₁ (fun x ↦ vn x 0))
    (dirDerivLogWronskian y₁ y₂ (fun x ↦ vn x 0) (fun x ↦ vn x 1))

/-- Definitional unfolding of `agdCurveSymplecticForm`. -/
theorem agdCurveSymplecticForm_def (T : ℝ) (Γ u v : ℝ → Fin 3 → ℝ) :
    agdCurveSymplecticForm T Γ u v =
      let g₀ := flagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x
      let un := gaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ u x)
      let vn := gaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ v x)
      let y₁ := fun x ↦ Γn x 0; let y₂ := fun x ↦ Γn x 1
      agdSymplecticIntegral T (dirDerivLogY1 y₁ (fun x ↦ un x 0))
        (dirDerivLogWronskian y₁ y₂ (fun x ↦ un x 0) (fun x ↦ un x 1))
        (dirDerivLogY1 y₁ (fun x ↦ vn x 0))
        (dirDerivLogWronskian y₁ y₂ (fun x ↦ vn x 0) (fun x ↦ vn x 1)) := by rfl

/-- Under flag normalization and gauge-fixing, `agdCurveSymplecticForm` equals
`agdSymplecticIntegral`. -/
theorem agdCurveSymplecticForm_of_flag_gaugeFixed (T : ℝ) {Γ u v : ℝ → Fin 3 → ℝ}
    (hflag : IsFlagNormalizedLift3 Γ) (huf : IsGaugeFixedTangentVec u)
    (hvf : IsGaugeFixedTangentVec v) :
    let y₁ := fun x ↦ Γ x 0; let y₂ := fun x ↦ Γ x 1
    agdCurveSymplecticForm T Γ u v =
      agdSymplecticIntegral T (dirDerivLogY1 y₁ (fun x ↦ u x 0))
        (dirDerivLogWronskian y₁ y₂ (fun x ↦ u x 0) (fun x ↦ u x 1))
        (dirDerivLogY1 y₁ (fun x ↦ v x 0))
        (dirDerivLogWronskian y₁ y₂ (fun x ↦ v x 0) (fun x ↦ v x 1)) := by
  intro y₁ y₂; rw [agdCurveSymplecticForm_def]; dsimp only
  rw [flagNormMatrix_of_isFlagNormalized hflag]; simp only [one_mulVec]
  rw [gaugeFixTangentVec_eq_self_of_isGaugeFixed huf,
    gaugeFixTangentVec_eq_self_of_isGaugeFixed hvf]

/-- Curve-level **Lemma 16 (`\label{lm:om}`)**: expanded quadratic-derivative formula. -/
theorem agdCurveSymplecticForm_eq_expanded (T : ℝ) {Γ u v : ℝ → Fin 3 → ℝ}
    (hflag : IsFlagNormalizedLift3 Γ) (huf : IsGaugeFixedTangentVec u)
    (hvf : IsGaugeFixedTangentVec v) :
    let y₁ := fun x ↦ Γ x 0; let y₂ := fun x ↦ Γ x 1
    let Au := dirDerivLogY1 y₁ (fun x ↦ u x 0)
    let Bu := dirDerivLogWronskian y₁ y₂ (fun x ↦ u x 0) (fun x ↦ u x 1)
    let Av := dirDerivLogY1 y₁ (fun x ↦ v x 0)
    let Bv := dirDerivLogWronskian y₁ y₂ (fun x ↦ v x 0) (fun x ↦ v x 1)
    agdCurveSymplecticForm T Γ u v = ∫ x in (0 : ℝ)..T,
      (2 * Au x * deriv Av x - Bu x * deriv Av x - Au x * deriv Bv x + 2 * Bu x * deriv Bv x) := by
  intro y₁ y₂ Au Bu Av Bv
  rw [agdCurveSymplecticForm_of_flag_gaugeFixed T hflag huf hvf, agdSymplecticIntegral_eq_expanded]

/-- $\mathrm{SL}_3(\mathbb{R})$ invariance of `agdCurveSymplecticForm`. -/
theorem agdCurveSymplecticForm_sl3_invariant (g : SL(3, ℝ)) (T : ℝ) {Γ : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (u v : ℝ → Fin 3 → ℝ) :
    agdCurveSymplecticForm T (fun x ↦ g • Γ x) (fun x ↦ g • u x) (fun x ↦ g • v x) =
      agdCurveSymplecticForm T Γ u v := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := g
  have hG : IsUnit G.det := by rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one
  have hU : IsUnit (frameMatrix3 Γ 0).det := frameMatrix3_det_unit hΓ
  have hinv : (G * frameMatrix3 Γ 0)⁻¹ = (frameMatrix3 Γ 0)⁻¹ * G⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frameMatrix3 Γ 0) _,
      Matrix.mul_nonsing_inv _ hU, Matrix.one_mul, Matrix.mul_nonsing_inv _ hG])
  have hnorm : flagNormMatrix (fun x ↦ g • Γ x) = flagNormMatrix Γ * G⁻¹ := by
    have heq : (fun x ↦ g • Γ x) = fun x ↦ G *ᵥ Γ x :=
      funext fun x ↦ by rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
    rw [flagNormMatrix_def, heq, frameMatrix3_mulVec_left hG Γ 0, hinv, ← Matrix.mul_assoc,
      ← flagNormMatrix_def]
  have hpt : ∀ (w : ℝ → Fin 3 → ℝ) (x : ℝ),
      flagNormMatrix (fun z ↦ g • Γ z) *ᵥ (g • w x) = flagNormMatrix Γ *ᵥ w x := fun w x ↦ by
    rw [hnorm, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
    change (flagNormMatrix Γ * G⁻¹) *ᵥ (G *ᵥ w x) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
  rw [agdCurveSymplecticForm_def, agdCurveSymplecticForm_def]; dsimp only; simp_rw [hpt]

/-- Left $\mathfrak{sl}_3(\mathbb{R})$ gauge invariance of `agdCurveSymplecticForm`. -/
theorem agdCurveSymplecticForm_gauge_left (T : ℝ) {Γ u : ℝ → Fin 3 → ℝ}
    (hΓ : IsUnimodularLift3 Γ) (hu : ContDiff ℝ ∞ u) (v : ℝ → Fin 3 → ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    agdCurveSymplecticForm T Γ (fun x ↦ u x + X *ᵥ Γ x) v =
      agdCurveSymplecticForm T Γ u v := by
  let g₀ := flagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x
  have hg₀ : IsUnit g₀.det := by rw [flagNormMatrix_det_eq_one hΓ]; exact isUnit_one
  have hΓn : IsUnimodularLift3 Γn := by
    rw [show Γn = fun x ↦ flagNormSL3 hΓ • Γ x from funext fun x ↦ by
      rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_flagNormSL3]]
    exact hΓ.sl3_smul (flagNormSL3 hΓ)
  have h_inv : g₀ * X * g₀⁻¹ * g₀ = g₀ * X := by
    rw [Matrix.mul_assoc (g₀ * X), Matrix.nonsing_inv_mul _ hg₀, Matrix.mul_one]
  have hun : (fun x ↦ g₀ *ᵥ (u x + X *ᵥ Γ x)) =
      fun x ↦ g₀ *ᵥ u x + (g₀ * X * g₀⁻¹) *ᵥ Γn x := funext fun x ↦ by
    rw [mulVec_add]; congr 1; dsimp [Γn]; rw [mulVec_mulVec, mulVec_mulVec, h_inv]
  rw [agdCurveSymplecticForm_def, agdCurveSymplecticForm_def]; dsimp only
  rw [hun, gaugeFixTangentVec_add_mulVec hΓn (contDiff_mulVec_const3 g₀ hu) (g₀ * X * g₀⁻¹)]

private lemma normalized_logVars_bridge {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) (hu : IsUnimodularTangentVec T Γ u) :
    let g₀ := flagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x
    let un := gaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ u x)
    let Au := dirDerivLogY1 (fun x ↦ Γn x 0) (fun x ↦ un x 0)
    let Bu := dirDerivLogWronskian (fun x ↦ Γn x 0) (fun x ↦ Γn x 1)
      (fun x ↦ un x 0) (fun x ↦ un x 1)
    let F := tilingFromCurves Γ (dualLift3 Γ); let G := tilingFromCurves (dualLift3 Γ) Γ
    (Au = fun x ↦ tilingVarF Γ u (x, 0) / F (x, 0)) ∧
      (Bu = fun x ↦ tilingVarG Γ u (x, 0) / G (x, 0)) ∧
      ContDiff ℝ ∞ Au ∧ Function.Periodic Au T ∧
      ContDiff ℝ ∞ Bu ∧ Function.Periodic Bu T := by
  intro g₀ Γn un Au Bu F G; have hΓu := hconv.isClosedUnimodularLift3.isUnimodularLift3
  let g : SL(3, ℝ) := flagNormSL3 hΓu
  have hΓn_eq : Γn = fun x ↦ g • Γ x := funext fun x ↦ by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_flagNormSL3]
  have hgu_eq : (fun x ↦ g₀ *ᵥ u x) = fun x ↦ g • u x := funext fun x ↦ by
    rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, coe_flagNormSL3]
  have hconv_n : IsConvexUnimodularLift3 T Γn := hΓn_eq ▸ hconv.sl3_smul g
  have hgu_tan : IsUnimodularTangentVec T Γn (fun x ↦ g₀ *ᵥ u x) := by
    rw [hΓn_eq, hgu_eq]; exact hu.sl3_smul g
  obtain ⟨hAu_eq, hBu_eq, hAu_sm, hAu_per, hBu_sm, hBu_per⟩ :=
    contDiff_periodic_logVars_of_flag_gaugeFixed hconv_n
      (hΓn_eq ▸ isFlagNormalizedLift3_flagNormSL3 hΓu)
      (isUnimodularTangentVec_gaugeFixTangentVec hconv_n.isClosedUnimodularLift3 hgu_tan)
      (isGaugeFixedTangentVec_gaugeFixTangentVec hconv_n.isClosedUnimodularLift3.isUnimodularLift3
        hgu_tan.contDiff)
  have hdual_n : dualLift3 Γn = fun y ↦ dualSL3Act g • dualLift3 Γ y :=
    funext fun y ↦ by rw [hΓn_eq, dualLift3_sl3_smul g hΓu.contDiff y]
  have hF_eq : tilingFromCurves Γn (dualLift3 Γn) = F := by
    rw [hdual_n, hΓn_eq]; exact tilingFromCurves_sl3_invariant g Γ (dualLift3 Γ)
  have hG_eq : tilingFromCurves (dualLift3 Γn) Γn = G := by
    rw [hdual_n, hΓn_eq]; have hi := tilingFromCurves_sl3_invariant (dualSL3Act g) (dualLift3 Γ) Γ
    rwa [dualSL3Act_dualSL3Act] at hi
  have hdFu_eq : tilingVarF Γn un = tilingVarF Γ u := by
    dsimp [un]; rw [tilingVarF_gaugeFixTangentVec hconv_n.isClosedUnimodularLift3.isUnimodularLift3
      hgu_tan, hΓn_eq, hgu_eq, tilingVarF_sl3_invariant]
  have hdGu_eq : tilingVarG Γn un = tilingVarG Γ u := by
    funext p; rw [tilingVarG_apply, hdFu_eq, tilingVarG_apply]
  rw [hdFu_eq, hF_eq] at hAu_eq; rw [hdGu_eq, hG_eq] at hBu_eq
  exact ⟨hAu_eq, hBu_eq, hAu_sm, hAu_per, hBu_sm, hBu_per⟩

/-- Skew-symmetry of `agdCurveSymplecticForm`: $\omega(v, u) = -\omega(u, v)$. -/
theorem agdCurveSymplecticForm_skew {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    agdCurveSymplecticForm T Γ v u = -agdCurveSymplecticForm T Γ u v := by
  obtain ⟨-, -, hAu_sm, hAu_per, hBu_sm, hBu_per⟩ := normalized_logVars_bridge hconv hu
  obtain ⟨-, -, hAv_sm, hAv_per, hBv_sm, hBv_per⟩ := normalized_logVars_bridge hconv hv
  have h0 : ∀ {f : ℝ → ℝ}, Function.Periodic f T → f T = f 0 := fun hf ↦ by simpa using hf 0
  exact agdSymplecticIntegral_skew (hAu_sm.of_le (by simp)) (hBu_sm.of_le (by simp))
    (hAv_sm.of_le (by simp)) (hBv_sm.of_le (by simp))
    (h0 hAu_per) (h0 hBu_per) (h0 hAv_per) (h0 hBv_per)

/-- Alternating property of `agdCurveSymplecticForm`: $\omega(u, u) = 0$. -/
theorem agdCurveSymplecticForm_self {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) (hu : IsUnimodularTangentVec T Γ u) :
    agdCurveSymplecticForm T Γ u u = 0 := by linarith [agdCurveSymplecticForm_skew hconv hu hu]

/-- Right $\mathfrak{sl}_3(\mathbb{R})$ gauge invariance of `agdCurveSymplecticForm`. -/
theorem agdCurveSymplecticForm_gauge_right {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.trace = 0) :
    agdCurveSymplecticForm T Γ u (fun x ↦ v x + X *ᵥ Γ x) =
      agdCurveSymplecticForm T Γ u v := by
  have hvX : IsUnimodularTangentVec T Γ (fun x ↦ v x + X *ᵥ Γ x) :=
    hv.add (isUnimodularTangentVec_sl3Lie hconv.isClosedUnimodularLift3.contDiff
      hconv.isClosedUnimodularLift3.periodic hX)
  rw [← neg_neg (agdCurveSymplecticForm T Γ u (fun x ↦ v x + X *ᵥ Γ x)),
    ← agdCurveSymplecticForm_skew hconv hu hvX,
    agdCurveSymplecticForm_gauge_left T hconv.isClosedUnimodularLift3.isUnimodularLift3 hv.contDiff
      u X, agdCurveSymplecticForm_skew hconv hu hv, neg_neg]

/-- Left additivity of `agdCurveSymplecticForm` in the first tangent argument. -/
theorem agdCurveSymplecticForm_add_left {T : ℝ} {Γ u₁ u₂ v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu₁ : IsUnimodularTangentVec T Γ u₁) (hu₂ : IsUnimodularTangentVec T Γ u₂)
    (hv : IsUnimodularTangentVec T Γ v) :
    agdCurveSymplecticForm T Γ (u₁ + u₂) v =
      agdCurveSymplecticForm T Γ u₁ v + agdCurveSymplecticForm T Γ u₂ v := by
  obtain ⟨hAu₁, hBu₁, hAu₁_sm, -, hBu₁_sm, -⟩ := normalized_logVars_bridge hconv hu₁
  obtain ⟨hAu₂, hBu₂, hAu₂_sm, -, hBu₂_sm, -⟩ := normalized_logVars_bridge hconv hu₂
  obtain ⟨_, _, hAv_sm, -, hBv_sm, -⟩ := normalized_logVars_bridge hconv hv
  obtain ⟨hAu12, hBu12, -, -, -, -⟩ := normalized_logVars_bridge hconv (hu₁.add hu₂)
  let g₀ := flagNormMatrix Γ; let Γn := fun x ↦ g₀ *ᵥ Γ x
  let vn := gaugeFixTangentVec Γn (fun x ↦ g₀ *ᵥ v x)
  let Av := dirDerivLogY1 (fun x ↦ Γn x 0) (fun x ↦ vn x 0)
  let Bv := dirDerivLogWronskian (fun x ↦ Γn x 0) (fun x ↦ Γn x 1) (fun x ↦ vn x 0) (fun x ↦ vn x 1)
  have mk_ci : ∀ {A B : ℝ → ℝ}, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      IntervalIntegrable (fun x ↦ 2 * A x * deriv Av x - B x * deriv Av x -
        A x * deriv Bv x + 2 * B x * deriv Bv x) volume 0 T := fun hA hB ↦
    (((((continuous_const.mul hA.continuous).mul (hAv_sm.iterate_deriv 1).continuous).sub
      (hB.continuous.mul (hAv_sm.iterate_deriv 1).continuous)).sub
      (hA.continuous.mul (hBv_sm.iterate_deriv 1).continuous)).add
      ((continuous_const.mul hB.continuous).mul
        (hBv_sm.iterate_deriv 1).continuous)).intervalIntegrable 0 T
  rw [agdCurveSymplecticForm_def, agdCurveSymplecticForm_def, agdCurveSymplecticForm_def]
  dsimp only; rw [agdSymplecticIntegral_eq_expanded, agdSymplecticIntegral_eq_expanded,
    agdSymplecticIntegral_eq_expanded,
    ← intervalIntegral.integral_add (mk_ci hAu₁_sm hBu₁_sm) (mk_ci hAu₂_sm hBu₂_sm)]
  congr 1; funext x
  have eA12 := congrFun hAu12 x; have eB12 := congrFun hBu12 x
  have eA1 := congrFun hAu₁ x; have eB1 := congrFun hBu₁ x
  have eA2 := congrFun hAu₂ x; have eB2 := congrFun hBu₂ x
  dsimp only at eA12 eB12 eA1 eB1 eA2 eB2
  rw [eA12, eB12, tilingVarF_add hu₁.contDiff hu₂.contDiff, tilingVarG_apply,
    tilingVarF_add hu₁.contDiff hu₂.contDiff, Pi.add_apply, Pi.add_apply,
    ← tilingVarG_apply, ← tilingVarG_apply, add_div, add_div, ← eA1, ← eB1, ← eA2, ← eB2]; ring

/-- Left scalar homogeneity of `agdCurveSymplecticForm`. -/
theorem agdCurveSymplecticForm_smul_left (c : ℝ) {T : ℝ} {Γ u : ℝ → Fin 3 → ℝ}
    (v : ℝ → Fin 3 → ℝ) (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) :
    agdCurveSymplecticForm T Γ (c • u) v = c * agdCurveSymplecticForm T Γ u v := by
  obtain ⟨hAu, hBu, -, -, -, -⟩ := normalized_logVars_bridge hconv hu
  obtain ⟨hAuc, hBuc, -, -, -, -⟩ := normalized_logVars_bridge hconv (hu.smul c)
  rw [agdCurveSymplecticForm_def, agdCurveSymplecticForm_def]; dsimp only
  rw [agdSymplecticIntegral_eq_expanded, agdSymplecticIntegral_eq_expanded,
    ← intervalIntegral.integral_const_mul]
  congr 1; funext x
  have eAc := congrFun hAuc x; have eBc := congrFun hBuc x
  have eA := congrFun hAu x; have eB := congrFun hBu x
  dsimp only at eAc eBc eA eB
  have htF : tilingVarF Γ (c • u) (x, 0) = c * tilingVarF Γ u (x, 0) := by
    rw [tilingVarF_smul c hu.contDiff, Pi.smul_apply, smul_eq_mul]
  have htG : tilingVarG Γ (c • u) (x, 0) = c * tilingVarG Γ u (x, 0) := by
    rw [tilingVarG_apply, tilingVarF_smul c hu.contDiff, Pi.smul_apply, smul_eq_mul,
      ← tilingVarG_apply]
  rw [eAc, eBc, htF, htG, mul_div_assoc, mul_div_assoc, ← eA, ← eB]; ring

/-- Right additivity of `agdCurveSymplecticForm` in the second tangent argument. -/
theorem agdCurveSymplecticForm_add_right {T : ℝ} {Γ u v₁ v₂ : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ) (hu : IsUnimodularTangentVec T Γ u)
    (hv₁ : IsUnimodularTangentVec T Γ v₁) (hv₂ : IsUnimodularTangentVec T Γ v₂) :
    agdCurveSymplecticForm T Γ u (v₁ + v₂) =
      agdCurveSymplecticForm T Γ u v₁ + agdCurveSymplecticForm T Γ u v₂ := by
  rw [← neg_neg (agdCurveSymplecticForm T Γ u (v₁ + v₂)),
    ← agdCurveSymplecticForm_skew hconv hu (hv₁.add hv₂),
    agdCurveSymplecticForm_add_left hconv hv₁ hv₂ hu,
    agdCurveSymplecticForm_skew hconv hu hv₁, agdCurveSymplecticForm_skew hconv hu hv₂]; ring

/-- Right scalar homogeneity of `agdCurveSymplecticForm`. -/
theorem agdCurveSymplecticForm_smul_right (c : ℝ) {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    agdCurveSymplecticForm T Γ u (c • v) = c * agdCurveSymplecticForm T Γ u v := by
  rw [← neg_neg (agdCurveSymplecticForm T Γ u (c • v)),
    ← agdCurveSymplecticForm_skew hconv hu (hv.smul c),
    agdCurveSymplecticForm_smul_left c u hconv hv, agdCurveSymplecticForm_skew hconv hu hv]; ring

private lemma agdCurveSymplecticForm_exhaustion_pair {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    let F := tilingFromCurves Γ (dualLift3 Γ); let G := tilingFromCurves (dualLift3 Γ) Γ
    agdCurveSymplecticForm T Γ u v = (∫ x in (0 : ℝ)..T, agdFormDensity2D F G
        (tilingVarF Γ u) (tilingVarF Γ v) (tilingVarG Γ u) (tilingVarG Γ v) (x, 0)) ∧
      Tendsto (fun δ ↦ -∫ x in δ..(T - δ), agdFormDensity2D F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (x, 0))
        (𝓝[>] 0) (𝓝 (-agdCurveSymplecticForm T Γ u v)) := by
  intro F G; have hΓc := hconv.isClosedUnimodularLift3
  obtain ⟨hAu_eq, hBu_eq, hAu_sm, hAu_per, hBu_sm, hBu_per⟩ := normalized_logVars_bridge hconv hu
  obtain ⟨hAv_eq, hBv_eq, hAv_sm, hAv_per, hBv_sm, hBv_per⟩ := normalized_logVars_bridge hconv hv
  have h0T : ∀ {f : ℝ → ℝ}, Function.Periodic f T → f T = f 0 := fun hf ↦ by simpa using hf 0
  have hbridge := tendsto_cluster_exhaustion_agdSymplecticIntegral hΓc.period_pos
    (contDiff_tilingFromCurves hΓc.contDiff hΓc.dualLift3.contDiff)
    (contDiff_tilingFromCurves hΓc.dualLift3.contDiff hΓc.contDiff)
    (contDiff_tilingVarF hΓc.contDiff hu.contDiff) (contDiff_tilingVarF hΓc.contDiff hv.contDiff)
    (contDiff_tilingVarG hΓc.contDiff hu.contDiff) (contDiff_tilingVarG hΓc.contDiff hv.contDiff)
    (fun x hx0 hxT ↦ tilingFromCurves_slice_zero_pos hconv hx0 hxT)
    (fun x hx0 hxT ↦ tilingFromCurves_dual_slice_zero_pos hconv hx0 hxT)
    (hAu_eq ▸ hAu_sm.of_le (by simp)) (hBu_eq ▸ hBu_sm.of_le (by simp))
    (hAv_eq ▸ hAv_sm.of_le (by simp)) (hBv_eq ▸ hBv_sm.of_le (by simp))
    (h0T (hAu_eq ▸ hAu_per)) (h0T (hBu_eq ▸ hBu_per))
    (h0T (hAv_eq ▸ hAv_per)) (h0T (hBv_eq ▸ hBv_per))
  rw [agdCurveSymplecticForm_def]; dsimp only; rwa [hAu_eq, hBu_eq, hAv_eq, hBv_eq]

/-- Curve-level **Equation (10) (`\label{eq:om}`, lines 850–859)**: representation of
`agdCurveSymplecticForm` as the $[0, T]$-integral of `agdFormDensity2D` along $y = 0$. -/
theorem agdCurveSymplecticForm_eq_formDensity_integral {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    let F := tilingFromCurves Γ (dualLift3 Γ); let G := tilingFromCurves (dualLift3 Γ) Γ
    agdCurveSymplecticForm T Γ u v = ∫ x in (0 : ℝ)..T,
      agdFormDensity2D F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (x, 0) :=
  (agdCurveSymplecticForm_exhaustion_pair hconv hu hv).1

/-- Pointed tangent-vector pairs $(\Gamma, u, v)$ over convex closed unimodular lifts of period
$T$. -/
abbrev ModuliTangentPair3 (T : ℝ) : Type :=
  {q : (ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ) //
    IsConvexUnimodularLift3 T q.1 ∧
      IsUnimodularTangentVec T q.1 q.2.1 ∧ IsUnimodularTangentVec T q.1 q.2.2}

private lemma trace_conj_sl3 (g : SL(3, ℝ)) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ((g : Matrix (Fin 3) (Fin 3) ℝ) * X * (g⁻¹ : SL(3, ℝ))).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Joint $\mathrm{SL}_3(\mathbb{R}) \ltimes \mathfrak{sl}_3(\mathbb{R})$ equivalence relation on
`ModuliTangentPair3 T` identifying curves and tangent vectors on the moduli space. -/
def ModuliTangentPairSetoid (T : ℝ) : Setoid (ModuliTangentPair3 T) where
  r q₁ q₂ := ∃ (g : SL(3, ℝ)) (X Y : Matrix (Fin 3) (Fin 3) ℝ),
    X.trace = 0 ∧ Y.trace = 0 ∧ (∀ x, q₂.1.1 x = g • q₁.1.1 x) ∧
      (∀ x, q₂.1.2.1 x = g • q₁.1.2.1 x + X *ᵥ q₂.1.1 x) ∧
      (∀ x, q₂.1.2.2 x = g • q₁.1.2.2 x + Y *ᵥ q₂.1.1 x)
  iseqv :=
    { refl := fun _ ↦ ⟨1, 0, 0, Matrix.trace_zero _ _, Matrix.trace_zero _ _,
        fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
      symm := by
        rintro q₁ q₂ ⟨g, X, Y, hX, hY, hΓ, hu, hv⟩
        let G : Matrix (Fin 3) (Fin 3) ℝ := g
        let Gi : Matrix (Fin 3) (Fin 3) ℝ := (g⁻¹ : SL(3, ℝ))
        have htr : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ}, M.trace = 0 → (-(Gi * M * G)).trace = 0 :=
          fun {M} hM ↦ by
            rw [Matrix.trace_neg, show (Gi * M * G).trace = M.trace from by
              simpa [Gi, G] using trace_conj_sl3 g⁻¹ M, hM, neg_zero]
        refine ⟨g⁻¹, -(Gi * X * G), -(Gi * Y * G), htr hX, htr hY,
          fun x ↦ by rw [hΓ x, inv_smul_smul], fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        · first | rw [hu x, hΓ x] | rw [hv x, hΓ x]
          rw [smul_add, inv_smul_smul]
          simp only [G, Gi, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
            neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]; abel
      trans := by
        rintro q₁ q₂ q₃ ⟨g₁, X₁, Y₁, hX₁, hY₁, hΓ₁, hu₁, hv₁⟩
          ⟨g₂, X₂, Y₂, hX₂, hY₂, hΓ₂, hu₂, hv₂⟩
        let G₂ : Matrix (Fin 3) (Fin 3) ℝ := g₂
        let G₂i : Matrix (Fin 3) (Fin 3) ℝ := (g₂⁻¹ : SL(3, ℝ))
        have hG₂_mul : G₂i * G₂ = 1 := by
          change ((g₂⁻¹ * g₂ : SL(3, ℝ)) : Matrix (Fin 3) (Fin 3) ℝ) = 1
          rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
        refine ⟨g₂ * g₁, G₂ * X₁ * G₂i + X₂, G₂ * Y₁ * G₂i + Y₂,
          by rw [Matrix.trace_add, trace_conj_sl3 g₂ X₁, hX₁, hX₂, add_zero],
          by rw [Matrix.trace_add, trace_conj_sl3 g₂ Y₁, hY₁, hY₂, add_zero],
          fun x ↦ by rw [hΓ₂ x, hΓ₁ x, mul_smul], fun x ↦ ?_, fun x ↦ ?_⟩ <;>
        · first | rw [hu₂ x, hu₁ x] | rw [hv₂ x, hv₁ x]
          rw [smul_add, mul_smul, add_mulVec, add_assoc]; congr 2; rw [hΓ₂ x]
          simp only [G₂, G₂i, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
            mulVec_mulVec, Matrix.mul_assoc, hG₂_mul, Matrix.mul_one] }

/-- Canonical basepoint projection from `Quotient (ModuliTangentPairSetoid T)` onto the moduli
space `Quotient (SL3ConvexProjCurveSetoid T)` of convex closed projective curves. -/
def moduliTangentPairBase (T : ℝ) :
    Quotient (ModuliTangentPairSetoid T) → Quotient (SL3ConvexProjCurveSetoid T) :=
  Quotient.lift
    (fun q ↦ (positiveClosedTwoFriezeCurveEquiv T).symm
      ⟨(tilingFromCurves q.1.1 (dualLift3 q.1.1), tilingFromCurves (dualLift3 q.1.1) q.1.1),
        (isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff
          q.2.1.isClosedUnimodularLift3).mpr q.2.1⟩)
    fun ⟨⟨Γ₁, _, _⟩, hq₁⟩ ⟨⟨Γ₂, _, _⟩, _⟩ ⟨g, _, _, _, _, hΓ, _, _⟩ ↦ by
      have hΓ_eq : Γ₂ = fun x ↦ g • Γ₁ x := funext hΓ
      have hdual : dualLift3 (fun x ↦ g • Γ₁ x) = fun y ↦ dualSL3Act g • dualLift3 Γ₁ y :=
        funext fun y ↦ dualLift3_sl3_smul g hq₁.1.isClosedUnimodularLift3.contDiff y
      have hF : tilingFromCurves Γ₂ (dualLift3 Γ₂) = tilingFromCurves Γ₁ (dualLift3 Γ₁) := by
        rw [hΓ_eq, hdual, tilingFromCurves_sl3_invariant]
      have hG : tilingFromCurves (dualLift3 Γ₂) Γ₂ = tilingFromCurves (dualLift3 Γ₁) Γ₁ := by
        rw [hΓ_eq, hdual]
        simpa [dualSL3Act_dualSL3Act] using
          tilingFromCurves_sl3_invariant (dualSL3Act g) (dualLift3 Γ₁) Γ₁
      congr 1; exact Subtype.ext (Prod.ext hF.symm hG.symm)

/-- Well-defined Adler–Gelfand–Dikii symplectic pairing descended to
`Quotient (ModuliTangentPairSetoid T)` over `Quotient (SL3ConvexProjCurveSetoid T)`. -/
def agdModuliSymplecticForm (T : ℝ) : Quotient (ModuliTangentPairSetoid T) → ℝ :=
  Quotient.lift (fun q ↦ agdCurveSymplecticForm T q.1.1 q.1.2.1 q.1.2.2)
    fun ⟨⟨Γ₁, u₁, v₁⟩, hconv₁, hu₁, hv₁⟩ ⟨⟨Γ₂, u₂, v₂⟩, hconv₂, _, _⟩
        ⟨g, X, Y, hX, hY, hΓ, hu, hv⟩ ↦ by
      have hΓ_eq : Γ₂ = fun x ↦ g • Γ₁ x := funext hΓ
      have hu_eq : u₂ = fun x ↦ g • u₁ x + X *ᵥ Γ₂ x := funext hu
      have hv_eq : v₂ = fun x ↦ g • v₁ x + Y *ᵥ Γ₂ x := funext hv
      have hgu : IsUnimodularTangentVec T Γ₂ (fun x ↦ g • u₁ x) := hΓ_eq ▸ hu₁.sl3_smul g
      have hgv : IsUnimodularTangentVec T Γ₂ (fun x ↦ g • v₁ x) := hΓ_eq ▸ hv₁.sl3_smul g
      have hguX : IsUnimodularTangentVec T Γ₂ (fun x ↦ g • u₁ x + X *ᵥ Γ₂ x) :=
        hgu.add (isUnimodularTangentVec_sl3Lie hconv₂.isClosedUnimodularLift3.contDiff
          hconv₂.isClosedUnimodularLift3.periodic hX)
      change agdCurveSymplecticForm T Γ₁ u₁ v₁ = agdCurveSymplecticForm T Γ₂ u₂ v₂
      rw [hu_eq, hv_eq, agdCurveSymplecticForm_gauge_right hconv₂ hguX hgv hY,
        agdCurveSymplecticForm_gauge_left T hconv₂.isClosedUnimodularLift3.isUnimodularLift3
          hgu.contDiff _ X, hΓ_eq,
        agdCurveSymplecticForm_sl3_invariant g T hconv₁.isClosedUnimodularLift3.isUnimodularLift3]

/-- Evaluation of `agdModuliSymplecticForm` on a representative `q : ModuliTangentPair3 T`. -/
@[simp, grind =] theorem agdModuliSymplecticForm_mk (T : ℝ) (q : ModuliTangentPair3 T) :
    agdModuliSymplecticForm T ⟦q⟧ = agdCurveSymplecticForm T q.1.1 q.1.2.1 q.1.2.2 := by rfl

/-- **Theorem 4 (`\label{thm:clim}`, part 1)**: compact sub-interval Riemann-sum convergence. -/
theorem tendsto_clusterSymplectic_compact_interval {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    let F := tilingFromCurves Γ (dualLift3 Γ); let G := tilingFromCurves (dualLift3 Γ) Γ
    Tendsto (fun M : ℕ ↦ let εM := (b - a) / (2 * (M : ℝ))
      ∑ k : Fin M, clusterLatticeSummand F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (a + (k : ℝ) * (2 * εM), 0) εM) atTop
      (𝓝 (-∫ x in a..b, agdFormDensity2D F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (x, 0))) := by
  have hΓc := hconv.isClosedUnimodularLift3
  exact tendsto_clusterLatticeSum_compact_interval
    (contDiff_tilingFromCurves hΓc.contDiff hΓc.dualLift3.contDiff)
    (contDiff_tilingFromCurves hΓc.dualLift3.contDiff hΓc.contDiff)
    (contDiff_tilingVarF hΓc.contDiff hu.contDiff) (contDiff_tilingVarF hΓc.contDiff hv.contDiff)
    (contDiff_tilingVarG hΓc.contDiff hu.contDiff) (contDiff_tilingVarG hΓc.contDiff hv.contDiff)
    hab (fun x hx ↦ tilingFromCurves_slice_zero_pos hconv (lt_of_lt_of_le ha0 hx.1)
      (lt_of_le_of_lt hx.2 hbT))
    (fun x hx ↦ tilingFromCurves_dual_slice_zero_pos hconv (lt_of_lt_of_le ha0 hx.1)
      (lt_of_le_of_lt hx.2 hbT))

/-- **Theorem 4 (`\label{thm:clim}`, part 2)**: exhaustion convergence as $\delta \to 0^+$ to
`-agdCurveSymplecticForm T Γ u v`. -/
theorem tendsto_clusterSymplectic_exhaustion_agdCurveSymplecticForm
    {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    let F := tilingFromCurves Γ (dualLift3 Γ); let G := tilingFromCurves (dualLift3 Γ) Γ
    Tendsto (fun δ ↦ -∫ x in δ..(T - δ), agdFormDensity2D F G (tilingVarF Γ u) (tilingVarF Γ v)
      (tilingVarG Γ u) (tilingVarG Γ v) (x, 0)) (𝓝[>] 0) (𝓝 (-agdCurveSymplecticForm T Γ u v)) :=
  (agdCurveSymplecticForm_exhaustion_pair hconv hu hv).2

/-- **Theorem 4 (`\label{thm:clim}`, lines 887–889)**: continuous limit of the cluster symplectic
form equals `-agdCurveSymplecticForm`. -/
theorem clusterSymplectic_continuous_limit_eq_agdCurveSymplecticForm
    {T : ℝ} {Γ u v : ℝ → Fin 3 → ℝ}
    (hconv : IsConvexUnimodularLift3 T Γ)
    (hu : IsUnimodularTangentVec T Γ u) (hv : IsUnimodularTangentVec T Γ v) :
    let F := tilingFromCurves Γ (dualLift3 Γ); let G := tilingFromCurves (dualLift3 Γ) Γ
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T → Tendsto (fun M : ℕ ↦ let εM := (b - a) / (2 * (M : ℝ))
      ∑ k : Fin M, clusterLatticeSummand F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (a + (k : ℝ) * (2 * εM), 0) εM) atTop
      (𝓝 (-∫ x in a..b, agdFormDensity2D F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (x, 0)))) ∧
      Tendsto (fun δ ↦ -∫ x in δ..(T - δ), agdFormDensity2D F G (tilingVarF Γ u) (tilingVarF Γ v)
        (tilingVarG Γ u) (tilingVarG Γ v) (x, 0)) (𝓝[>] 0) (𝓝 (-agdCurveSymplecticForm T Γ u v)) :=
  ⟨fun _ _ ha0 hab hbT ↦ tendsto_clusterSymplectic_compact_interval hconv hu hv ha0 hab hbT,
   tendsto_clusterSymplectic_exhaustion_agdCurveSymplecticForm hconv hu hv⟩

/-! ### 4. Joint Non-Vacuity & Non-Zero Symplectic Pairing Benchmark -/

/-- Infinitesimal Virasoro variation $u_\xi(x) = \xi(x)\,\Gamma'(x) - \xi'(x)\,\Gamma(x)$. -/
def virasoroTangentVec (Γ : ℝ → Fin 3 → ℝ) (ξ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  ξ x • deriv Γ x - deriv ξ x • Γ x
/-- Definitional unfolding of `virasoroTangentVec`. -/
theorem virasoroTangentVec_def (Γ : ℝ → Fin 3 → ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    virasoroTangentVec Γ ξ x = ξ x • deriv Γ x - deriv ξ x • Γ x := by rfl
/-- Evaluation of `virasoroTangentVec`. -/
@[simp, grind =] theorem virasoroTangentVec_apply (Γ : ℝ → Fin 3 → ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    virasoroTangentVec Γ ξ x = ξ x • deriv Γ x - deriv ξ x • Γ x := by rfl

private lemma virasoroTangentVec_derivs {Γ : ℝ → Fin 3 → ℝ} {ξ : ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hξ : ContDiff ℝ ∞ ξ) :
    deriv (virasoroTangentVec Γ ξ) =
        (fun x ↦ ξ x • deriv (deriv Γ) x - deriv (deriv ξ) x • Γ x) ∧
      deriv (deriv (virasoroTangentVec Γ ξ)) =
        fun x ↦ deriv ξ x • deriv (deriv Γ) x + ξ x • deriv (deriv (deriv Γ)) x -
          (deriv (deriv (deriv ξ)) x • Γ x + deriv (deriv ξ) x • deriv Γ x) := by
  have smul_d : ∀ {f : ℝ → ℝ} {w : ℝ → Fin 3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ w →
      ∀ x, HasDerivAt (fun t ↦ f t • w t) (deriv f x • w x + f x • deriv w x) x :=
    fun hf hw x ↦ hasDerivAt_pi.mpr fun i ↦ by
      have hwi := ((contDiff_pi.mp hw) i).differentiable (by simp) x |>.hasDerivAt
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, deriv_coord hw i x] using
        ((hf.differentiable (by simp) x).hasDerivAt).fun_mul hwi
  have hd1 : deriv (virasoroTangentVec Γ ξ) =
      fun x ↦ ξ x • deriv (deriv Γ) x - deriv (deriv ξ) x • Γ x := funext fun x ↦ by
    have h := ((smul_d hξ (hΓ.iterate_deriv 1) x).sub (smul_d (hξ.iterate_deriv 1) hΓ x)).deriv
    change deriv (fun t ↦ ξ t • deriv Γ t - deriv ξ t • Γ t) x = _ at h
    rw [show virasoroTangentVec Γ ξ = fun t ↦ ξ t • deriv Γ t - deriv ξ t • Γ t from rfl, h]
    ext i; simp only [Function.iterate_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
  refine ⟨hd1, funext fun x ↦ ?_⟩; rw [hd1]
  exact ((smul_d hξ (hΓ.iterate_deriv 2) x).sub (smul_d (hξ.iterate_deriv 2) hΓ x)).deriv

/-- Every smooth $T$-periodic $\xi$ induces a unimodular tangent vector `virasoroTangentVec Γ ξ`. -/
theorem isUnimodularTangentVec_virasoroTangentVec {T : ℝ} {Γ : ℝ → Fin 3 → ℝ} {ξ : ℝ → ℝ}
    (hΓ : IsClosedUnimodularLift3 T Γ) (hξ : ContDiff ℝ ∞ ξ) (hpξ : Function.Periodic ξ T) :
    IsUnimodularTangentVec T Γ (virasoroTangentVec Γ ξ) := by
  obtain ⟨hd1, hd2⟩ := virasoroTangentVec_derivs hΓ.contDiff hξ
  have hpΓ1 := periodic_deriv3 hΓ.periodic
  have hpξ1 : Function.Periodic (deriv ξ) T := fun x ↦ by
    rw [← deriv_comp_add_const ξ T x]; exact congrArg (fun f ↦ deriv f x) (funext hpξ)
  rw [isUnimodularTangentVec_iff]
  refine ⟨contDiff_pi.mpr fun i ↦ (hξ.mul ((contDiff_pi.mp (hΓ.contDiff.iterate_deriv 1)) i)).sub
      ((hξ.iterate_deriv 1).mul ((contDiff_pi.mp hΓ.contDiff) i)),
    fun x ↦ by simp [virasoroTangentVec_apply, hpξ x, hpξ1 x, hΓ.periodic x, hpΓ1 x], fun x ↦ ?_⟩
  rw [hd2, hd1, virasoroTangentVec_apply]
  simp only [sub_eq_add_neg, show ∀ v : Fin 3 → ℝ, -v = (-1 : ℝ) • v from fun v ↦ by
    ext i; simp, det3_add_left, det3_add_mid, det3_add_right, det3_smul_left, det3_smul_mid,
    det3_smul_right, det3_self_left, det3_self_right, det3_self_outer, hΓ.det3_eq_one x,
    hΓ.isUnimodularLift3.det3_deriv_three_eq_zero x]; ring

/-- If $\xi$ vanishes to third order at $0$, `virasoroTangentVec Γ ξ` is gauge-fixed at $0$. -/
theorem isGaugeFixedTangentVec_virasoroTangentVec {Γ : ℝ → Fin 3 → ℝ} {ξ : ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (hξ : ContDiff ℝ ∞ ξ) (h0 : ξ 0 = 0) (h1 : deriv ξ 0 = 0)
    (h2 : deriv (deriv ξ) 0 = 0) (h3 : deriv (deriv (deriv ξ)) 0 = 0) :
    IsGaugeFixedTangentVec (virasoroTangentVec Γ ξ) := by
  obtain ⟨hd1, hd2⟩ := virasoroTangentVec_derivs hΓ hξ
  rw [isGaugeFixedTangentVec_iff]
  refine ⟨by simp [virasoroTangentVec_apply, h0, h1], by rw [hd1]; simp [h0, h2],
    by rw [hd2]; simp [h0, h1, h2, h3]⟩

/-- Flag-normalized circle lift $\Gamma_{\circ}(x) = (1 - \cos x, -\sin x, 1)$ of period $2\pi$. -/
def flagCircleLift (x : ℝ) : Fin 3 → ℝ := ![1 - Real.cos x, -Real.sin x, 1]
/-- Evaluation of `flagCircleLift`. -/
@[simp, grind =] theorem flagCircleLift_apply (x : ℝ) :
    flagCircleLift x = ![1 - Real.cos x, -Real.sin x, 1] := by rfl

private lemma flagCircleLift_jet :
    ContDiff ℝ ∞ flagCircleLift ∧ deriv flagCircleLift = (fun x ↦ ![Real.sin x, -Real.cos x, 0]) ∧
      deriv (deriv flagCircleLift) = (fun x ↦ ![Real.cos x, Real.sin x, 0]) := by
  have hsm : ContDiff ℝ ∞ flagCircleLift := contDiff_pi.mpr fun
    | 0 => contDiff_const.sub Real.contDiff_cos | 1 => Real.contDiff_sin.neg | 2 => contDiff_const
  have hd1 : deriv flagCircleLift = fun x ↦ ![Real.sin x, -Real.cos x, 0] := funext fun x ↦
    (hasDerivAt_pi.mpr fun
      | 0 => ((hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)).congr_deriv (by simp)
      | 1 => (Real.hasDerivAt_sin x).fun_neg | 2 => hasDerivAt_const x (1 : ℝ)).deriv
  have hd2 : deriv (deriv flagCircleLift) = fun x ↦ ![Real.cos x, Real.sin x, 0] :=
    funext fun x ↦ by rw [hd1]; exact (hasDerivAt_pi.mpr fun
      | 0 => Real.hasDerivAt_sin x
      | 1 => ((Real.hasDerivAt_cos x).fun_neg).congr_deriv (by simp)
      | 2 => hasDerivAt_const x (0 : ℝ)).deriv
  exact ⟨hsm, hd1, hd2⟩

/-- `flagCircleLift` is flag-normalized at $x = 0$. -/
theorem isFlagNormalizedLift3_flagCircleLift : IsFlagNormalizedLift3 flagCircleLift := by
  obtain ⟨-, hd1, hd2⟩ := flagCircleLift_jet; rw [isFlagNormalizedLift3_iff, hd2, hd1]
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `flagCircleLift` is a closed unimodular lift of period $2\pi$. -/
theorem isClosedUnimodularLift3_flagCircleLift :
    IsClosedUnimodularLift3 (2 * Real.pi) flagCircleLift := by
  obtain ⟨hsm, hd1, hd2⟩ := flagCircleLift_jet
  refine (isClosedUnimodularLift3_iff _ _).mpr ⟨by positivity, (isUnimodularLift3_iff _).mpr
    ⟨hsm, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [hd2, hd1, flagCircleLift_apply, det3_eq_dot_cross]
    simp [dotProduct, Fin.sum_univ_three, cross_apply]; linear_combination Real.sin_sq_add_cos_sq x
  · ext i; fin_cases i <;> simp [flagCircleLift_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The 2-frieze generated by `flagCircleLift` is `(cosineTwoFrieze, cosineTwoFrieze)`. -/
theorem tilingFromCurves_flagCircleLift_eq_cosineTwoFrieze :
    tilingFromCurves flagCircleLift (dualLift3 flagCircleLift) = cosineTwoFrieze ∧
      tilingFromCurves (dualLift3 flagCircleLift) flagCircleLift = cosineTwoFrieze := by
  obtain ⟨-, hd1, -⟩ := flagCircleLift_jet
  have hdual : ∀ y, dualLift3 flagCircleLift y = ![Real.cos y, Real.sin y, 1 - Real.cos y] :=
    fun y ↦ by rw [dualLift3_def, hd1, flagCircleLift_apply]; ext i; fin_cases i <;>
      simp [cross_apply]; linear_combination Real.sin_sq_add_cos_sq y
  refine ⟨funext fun ⟨x, y⟩ ↦ ?_, funext fun ⟨x, y⟩ ↦ ?_⟩ <;>
  · rw [tilingFromCurves_apply, hdual, flagCircleLift_apply, cosineTwoFrieze_apply, Real.cos_sub]
    simp [dotProduct, Fin.sum_univ_three]; ring

/-- `flagCircleLift` is a convex closed unimodular lift of period $2\pi$. -/
theorem isConvexUnimodularLift3_flagCircleLift :
    IsConvexUnimodularLift3 (2 * Real.pi) flagCircleLift := by
  obtain ⟨hF, hG⟩ := tilingFromCurves_flagCircleLift_eq_cosineTwoFrieze
  refine (isPositiveClosedContinuousTwoFrieze_tilingFromCurves_iff
    isClosedUnimodularLift3_flagCircleLift).mp ?_
  rw [hF, hG]; exact isPositiveClosedContinuousTwoFrieze_cosineTwoFrieze

/-- First Virasoro generator $\xi(x) = (1 - \cos x)^2$ with a 4th-order zero at $x = 0$. -/
def flagCircleXi (x : ℝ) : ℝ := (1 - Real.cos x) ^ 2
/-- Second Virasoro generator $\eta(x) = (1 - \cos x)^2 \sin x$ with a 5th-order zero at $x = 0$. -/
def flagCircleEta (x : ℝ) : ℝ := (1 - Real.cos x) ^ 2 * Real.sin x
/-- First gauge-fixed unimodular tangent vector $u_\xi$ along `flagCircleLift`. -/
def flagCircleVarXi : ℝ → Fin 3 → ℝ := virasoroTangentVec flagCircleLift flagCircleXi
/-- Second gauge-fixed unimodular tangent vector $u_\eta$ along `flagCircleLift`. -/
def flagCircleVarEta : ℝ → Fin 3 → ℝ := virasoroTangentVec flagCircleLift flagCircleEta

private lemma flagCircleXi_props :
    ContDiff ℝ ∞ flagCircleXi ∧ Function.Periodic flagCircleXi (2 * Real.pi) ∧
      deriv flagCircleXi = (fun x ↦ 2 * (1 - Real.cos x) * Real.sin x) ∧
      flagCircleXi 0 = 0 ∧ deriv flagCircleXi 0 = 0 ∧
      deriv (deriv flagCircleXi) 0 = 0 ∧ deriv (deriv (deriv flagCircleXi)) 0 = 0 := by
  have hsm : ContDiff ℝ ∞ flagCircleXi := (contDiff_const.sub Real.contDiff_cos).pow 2
  have hd1 : deriv flagCircleXi = fun x ↦ 2 * (1 - Real.cos x) * Real.sin x := funext fun x ↦ by
    have h := (((hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)).pow 2).deriv
    change deriv (fun t ↦ (1 - Real.cos t) ^ 2) x = _ at h
    rw [show flagCircleXi = fun t ↦ (1 - Real.cos t) ^ 2 from rfl, h]; ring
  have hd2 : deriv (deriv flagCircleXi) =
      fun x ↦ 2 * Real.sin x ^ 2 + 2 * (1 - Real.cos x) * Real.cos x := funext fun x ↦ by
    rw [hd1]; exact ((((hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)).const_mul
      2).fun_mul (Real.hasDerivAt_sin x)).congr_deriv (by ring) |>.deriv
  have hd3_0 : deriv (deriv (deriv flagCircleXi)) 0 = 0 := by
    rw [hd2]; exact ((((Real.hasDerivAt_sin 0).pow 2).const_mul 2).fun_add
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (Real.hasDerivAt_cos 0)).const_mul 2).fun_mul
        (Real.hasDerivAt_cos 0))).congr_deriv (by simp) |>.deriv
  exact ⟨hsm, fun x ↦ by simp [flagCircleXi, Real.cos_add_two_pi], hd1,
    by simp [flagCircleXi], by rw [hd1]; simp, by rw [hd2]; simp, hd3_0⟩

private lemma flagCircleEta_props :
    ContDiff ℝ ∞ flagCircleEta ∧ Function.Periodic flagCircleEta (2 * Real.pi) ∧
      deriv flagCircleEta = (fun x ↦ (1 - Real.cos x) ^ 2 * (2 + 3 * Real.cos x)) ∧
      flagCircleEta 0 = 0 ∧ deriv flagCircleEta 0 = 0 ∧
      deriv (deriv flagCircleEta) 0 = 0 ∧ deriv (deriv (deriv flagCircleEta)) 0 = 0 := by
  obtain ⟨hξ_sm, -, hξ_d1, -, -, -, -⟩ := flagCircleXi_props
  have hsm : ContDiff ℝ ∞ flagCircleEta := hξ_sm.mul Real.contDiff_sin
  have hd1 : deriv flagCircleEta =
      fun x ↦ (1 - Real.cos x) ^ 2 * (2 + 3 * Real.cos x) := funext fun x ↦ by
    have hξx : HasDerivAt flagCircleXi (2 * (1 - Real.cos x) * Real.sin x) x := by
      rw [← congrFun hξ_d1 x]; exact (hξ_sm.differentiable (by simp) x).hasDerivAt
    rw [show flagCircleEta = fun t ↦ flagCircleXi t * Real.sin t from rfl,
      (hξx.fun_mul (Real.hasDerivAt_sin x)).deriv]
    dsimp [flagCircleXi]; linear_combination 2 * (1 - Real.cos x) * Real.sin_sq_add_cos_sq x
  have hd2 : deriv (deriv flagCircleEta) =
      fun x ↦ (1 - Real.cos x) * (1 + 9 * Real.cos x) * Real.sin x := funext fun x ↦ by
    rw [hd1]
    have hξx : HasDerivAt (fun t ↦ (1 - Real.cos t) ^ 2) (2 * (1 - Real.cos x) * Real.sin x) x := by
      change HasDerivAt flagCircleXi _ x; rw [← congrFun hξ_d1 x]
      exact (hξ_sm.differentiable (by simp) x).hasDerivAt
    rw [(hξx.fun_mul ((hasDerivAt_const x (2 : ℝ)).fun_add
      ((Real.hasDerivAt_cos x).const_mul 3))).deriv]; ring
  have hd3_0 : deriv (deriv (deriv flagCircleEta)) 0 = 0 := by
    rw [hd2]; exact (((((differentiableAt_const (1 : ℝ)).sub Real.differentiableAt_cos).mul
      ((differentiableAt_const (1 : ℝ)).add (Real.differentiableAt_cos.const_mul 9))).hasDerivAt
        ).fun_mul (Real.hasDerivAt_sin 0)).deriv |>.trans (by simp)
  exact ⟨hsm, fun x ↦ by simp [flagCircleEta, Real.cos_add_two_pi, Real.sin_add_two_pi],
    hd1, by simp [flagCircleEta], by rw [hd1]; simp, by rw [hd2]; simp, hd3_0⟩

/-- `flagCircleVarXi` is a gauge-fixed unimodular tangent vector along `flagCircleLift`. -/
theorem isUnimodularGaugeFixed_flagCircleVarXi :
    IsUnimodularTangentVec (2 * Real.pi) flagCircleLift flagCircleVarXi ∧
      IsGaugeFixedTangentVec flagCircleVarXi := by
  obtain ⟨hsm, hper, -, h0, h1, h2, h3⟩ := flagCircleXi_props
  exact ⟨isUnimodularTangentVec_virasoroTangentVec isClosedUnimodularLift3_flagCircleLift hsm hper,
    isGaugeFixedTangentVec_virasoroTangentVec isClosedUnimodularLift3_flagCircleLift.contDiff hsm
      h0 h1 h2 h3⟩

/-- `flagCircleVarEta` is a gauge-fixed unimodular tangent vector along `flagCircleLift`. -/
theorem isUnimodularGaugeFixed_flagCircleVarEta :
    IsUnimodularTangentVec (2 * Real.pi) flagCircleLift flagCircleVarEta ∧
      IsGaugeFixedTangentVec flagCircleVarEta := by
  obtain ⟨hsm, hper, -, h0, h1, h2, h3⟩ := flagCircleEta_props
  exact ⟨isUnimodularTangentVec_virasoroTangentVec isClosedUnimodularLift3_flagCircleLift hsm hper,
    isGaugeFixedTangentVec_virasoroTangentVec isClosedUnimodularLift3_flagCircleLift.contDiff hsm
      h0 h1 h2 h3⟩

private lemma flagCircleLift_virasoro_Bu_eq_Au {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let y₁ := fun x ↦ flagCircleLift x 0; let y₂ := fun x ↦ flagCircleLift x 1
    let w := virasoroTangentVec flagCircleLift φ
    dirDerivLogWronskian y₁ y₂ (fun x ↦ w x 0) (fun x ↦ w x 1) =
      dirDerivLogY1 y₁ (fun x ↦ w x 0) := by
  intro y₁ y₂ w; obtain ⟨hΓ_sm, hd1, hd2⟩ := flagCircleLift_jet
  obtain ⟨hw_d1, -⟩ := virasoroTangentVec_derivs hΓ_sm hφ
  have hw_sm : ContDiff ℝ ∞ w := contDiff_pi.mpr fun i ↦
    (hφ.mul ((contDiff_pi.mp (hΓ_sm.iterate_deriv 1)) i)).sub
      ((hφ.iterate_deriv 1).mul ((contDiff_pi.mp hΓ_sm) i))
  funext x
  have hW : planarWronskian y₁ y₂ x = 1 - Real.cos x := by
    rw [planarWronskian_apply, ← deriv_coord hΓ_sm 0 x, ← deriv_coord hΓ_sm 1 x, hd1]
    simp [y₁, y₂, flagCircleLift_apply]; linear_combination Real.sin_sq_add_cos_sq x
  have hdW : dirDerivWronskian y₁ y₂ (fun z ↦ w z 0) (fun z ↦ w z 1) x = w x 0 := by
    rw [dirDerivWronskian_apply, ← deriv_coord hΓ_sm 0 x, ← deriv_coord hΓ_sm 1 x,
      ← deriv_coord hw_sm 0 x, ← deriv_coord hw_sm 1 x, hw_d1, hd2, hd1]
    dsimp [y₁, y₂, w]; rw [virasoroTangentVec_apply, hd1, flagCircleLift_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -deriv φ x * Real.sin_sq_add_cos_sq x
  rw [dirDerivLogWronskian_apply, dirDerivLogY1_apply, hdW, hW]; simp [y₁, flagCircleLift_apply]

/-- Explicit non-zero symplectic pairing benchmark:
$\omega(u_\xi, u_\eta) = -6\pi$ on `flagCircleLift`. -/
theorem agdCurveSymplecticForm_flagCircleLift_eq :
    agdCurveSymplecticForm (2 * Real.pi) flagCircleLift flagCircleVarXi flagCircleVarEta =
      -6 * Real.pi := by
  obtain ⟨hξ_sm, -, hξ_d1, -, -, -, -⟩ := flagCircleXi_props
  obtain ⟨hη_sm, -, hη_d1, -, -, -, -⟩ := flagCircleEta_props
  obtain ⟨-, hd1, -⟩ := flagCircleLift_jet
  rw [agdCurveSymplecticForm_eq_expanded (2 * Real.pi) isFlagNormalizedLift3_flagCircleLift
    isUnimodularGaugeFixed_flagCircleVarXi.2 isUnimodularGaugeFixed_flagCircleVarEta.2]
  dsimp only [flagCircleVarXi, flagCircleVarEta]
  rw [flagCircleLift_virasoro_Bu_eq_Au hξ_sm, flagCircleLift_virasoro_Bu_eq_Au hη_sm]
  let Au := dirDerivLogY1 (fun x ↦ flagCircleLift x 0) (fun x ↦ flagCircleVarXi x 0)
  let Av := dirDerivLogY1 (fun x ↦ flagCircleLift x 0) (fun x ↦ flagCircleVarEta x 0)
  have hAu : Au = fun x ↦ -(1 - Real.cos x) * Real.sin x := funext fun x ↦ by
    dsimp [Au, flagCircleVarXi]
    rw [dirDerivLogY1_apply, virasoroTangentVec_apply, hd1, hξ_d1, flagCircleLift_apply]
    simp only [flagCircleXi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    by_cases hc : 1 - Real.cos x = 0
    · simp [hc]
    · rw [show (1 - Real.cos x) ^ 2 * Real.sin x -
          2 * (1 - Real.cos x) * Real.sin x * (1 - Real.cos x) =
        (1 - Real.cos x) * (-(1 - Real.cos x) * Real.sin x) by ring, mul_div_cancel_left₀ _ hc]
  have hAv : Av = fun x ↦ -1 + 3 * Real.cos x ^ 2 - 2 * Real.cos x ^ 3 := funext fun x ↦ by
    dsimp [Av, flagCircleVarEta]
    rw [dirDerivLogY1_apply, virasoroTangentVec_apply, hd1, hη_d1, flagCircleLift_apply]
    simp only [flagCircleEta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    by_cases hc : 1 - Real.cos x = 0
    · have hcos1 : Real.cos x = 1 := by linarith
      simp [hcos1]; norm_num
    · have hnum : (1 - Real.cos x) ^ 2 * Real.sin x * Real.sin x -
          (1 - Real.cos x) ^ 2 * (2 + 3 * Real.cos x) * (1 - Real.cos x) =
          (1 - Real.cos x) * (-1 + 3 * Real.cos x ^ 2 - 2 * Real.cos x ^ 3) := by
        linear_combination (1 - Real.cos x) ^ 2 * Real.sin_sq_add_cos_sq x
      rw [hnum, mul_div_cancel_left₀ _ hc]
  have hdAv : ∀ x, deriv Av x = -6 * Real.cos x * (1 - Real.cos x) * Real.sin x := fun x ↦ by
    rw [hAv]; exact ((((hasDerivAt_const x (-1 : ℝ)).fun_add (((Real.hasDerivAt_cos x).pow
      2).const_mul 3)).fun_sub (((Real.hasDerivAt_cos x).pow 3).const_mul 2)).congr_deriv
        (by ring)).deriv
  have hint_eq : (fun x ↦ 2 * Au x * deriv Av x - Au x * deriv Av x - Au x * deriv Av x +
      2 * Au x * deriv Av x) = fun x ↦ 12 * Real.cos x * (1 - Real.cos x) ^ 2 * Real.sin x ^ 2 :=
    funext fun x ↦ by rw [hdAv x, hAu]; ring
  change (∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Au x * deriv Av x - Au x * deriv Av x -
    Au x * deriv Av x + 2 * Au x * deriv Av x)) = _
  rw [hint_eq]
  let Φ : ℝ → ℝ := fun x ↦ -3 * x - 3 * Real.sin x * Real.cos x + 6 * Real.sin x * Real.cos x ^ 3 +
    8 * Real.sin x ^ 3 - (12 / 5) * Real.sin x ^ 5
  have hΦ : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt Φ (12 * Real.cos x * (1 - Real.cos x) ^ 2 * Real.sin x ^ 2) x := fun x _ ↦ by
    have t1 := (hasDerivAt_id' x).const_mul (-3)
    have t2 := ((Real.hasDerivAt_sin x).const_mul 3).fun_mul (Real.hasDerivAt_cos x)
    have t3 := ((Real.hasDerivAt_sin x).const_mul 6).fun_mul ((Real.hasDerivAt_cos x).pow 3)
    have t4 := ((Real.hasDerivAt_sin x).pow 3).const_mul 8
    have t5 := ((Real.hasDerivAt_sin x).pow 5).const_mul (12 / 5)
    refine ((((t1.fun_sub t2).fun_add t3).fun_add t4).fun_sub t5).congr_deriv ?_
    simp only [Nat.add_one_sub_one, Pi.pow_apply]; linear_combination
      (3 * (Real.sin x ^ 2 + Real.cos x ^ 2 + 1) + 3 * (Real.cos x ^ 2 - Real.sin x ^ 2) -
        12 * Real.sin x ^ 2 * Real.cos x) * Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ
    ((by continuity : Continuous _).intervalIntegrable 0 (2 * Real.pi))]
  simp [Φ, Real.sin_two_pi]; ring

/-- Non-degeneracy witness: `agdCurveSymplecticForm` is strictly non-zero on `flagCircleLift`. -/
theorem agdCurveSymplecticForm_flagCircleLift_ne_zero :
    agdCurveSymplecticForm (2 * Real.pi) flagCircleLift flagCircleVarXi flagCircleVarEta ≠ 0 := by
  rw [agdCurveSymplecticForm_flagCircleLift_eq]; linarith [Real.pi_pos]

end Papers.arxiv_2603_19872

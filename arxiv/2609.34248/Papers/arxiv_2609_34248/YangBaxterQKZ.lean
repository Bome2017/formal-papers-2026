/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "RG Limit Cycles
   in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$
   WZW Model", arXiv:2609.34248 (v1), https://arxiv.org/abs/2609.34248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34248.Defs
public import Papers.arxiv_2609_34248.BKTFlow
public import Papers.arxiv_2609_34248.GeneralizedBetheAnsatz
public import PaperLib.Algebra.QuantumGroup.SixVertex
public import PaperLib.Algebra.QuantumGroup.QuantumKnizhnikZamolodchikov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Yang--Baxter Rigidity, Thirring qKZ Zero Curvature, and Weak-Coupling RG Flow

Formalizes Sections 3.2 and 3.3 (, `RGcycle.tex`, `arXiv:2609.34248v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Two-particle mixed- and same-chirality $S$-matrices, forward Yang--Baxter equations, and the
   hyperbolic and trigonometric integrability rigidity theorems (`u` constant, `f` affine).
2. Unconditional unitarity and difference-form YBE for real-parameter XXZ $R$-matrices, Thirring
   qKZ transport operators, discrete zero curvature, and two-step qKZ consistency.
3. Weak-coupling limit deriving the BKT time-flow ODEs, linear RG scale $\ell = \frac{\alpha}{4c}t
   + \ell_0$, and trajectory agreement with `afTrajectory` / `wcTrajectory`.

## Source correspondence

* , , , :
  `twoParticleSMatrix`, `twoParticleTrigSMatrix`, `sameChiralitySMatrix`,
  `sameChiralityTrigSMatrix`, `hyperbolic_mixed_ybe`, `hyperbolic_same_ybe`, `trig_mixed_ybe`,
  `trig_same_ybe`, `hyperbolic_integrability_rigidity`, `trig_integrability_rigidity`,
  `hyperbolic_rigidity_nonvacuity`, `trig_rigidity_nonvacuity`.
* , , : `xxzRMatrix_isUnitaryR`,
  `xxzRMatrix_satisfiesDiffYBE`, `xxzTrigRMatrix_isUnitaryR`, `xxzTrigRMatrix_satisfiesDiffYBE`,
  `thirringHyperbolicTransport`, `thirringTrigTransport`,
  `thirringHyperbolicTransport_twoParticle_right`, `thirringHyperbolicTransport_twoParticle_left`,
  `thirring_zero_curvature_hyperbolic`, `thirring_zero_curvature_trig`,
  `thirring_qkz_twoStep_hyperbolic`, `thirring_qkz_consistency_hyperbolic`,
  `thirring_qkz_consistency_trig`.
* , , , :
  `arccothReal_weak_coupling`, `weakCoupling_hasDerivAt_gPar`, `weakCoupling_hasDerivAt_gPerp`,
  `rgTimeScale`, `physTimeOfRG`, `isBKTFlowOn_iff_timeFlow`, `weakCoupling_eq_afTrajectory`,
  `weakCoupling_eq_wcTrajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34248

open scoped Matrix
open EllipticDynamicalRMatrix Filter QuantumKnizhnikZamolodchikov SixVertex

/-! ### 1. Two-particle $S$-matrices and $N \ge 3$ Yang--Baxter integrability rigidity -/

/-- Two-particle mixed-chirality hyperbolic $S$-matrix
$S_{12}(z_1, \bar z_2) = e^{i\phi((\bar z_2 - z_1)/2)} R_{12}(u(t), f(t))$. -/
noncomputable def twoParticleSMatrix (φ : ℝ → ℂ) (u f : ℝ → ℝ) (z1 z2Bar : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Complex.exp (Complex.I * φ (crossingTime z1 z2Bar)) •
    xxzRMatrix (u (crossingTime z1 z2Bar)) (f (crossingTime z1 z2Bar))

theorem twoParticleSMatrix_def (φ : ℝ → ℂ) (u f : ℝ → ℝ) (z1 z2Bar : ℝ) :
    twoParticleSMatrix φ u f z1 z2Bar =
      Complex.exp (Complex.I * φ (crossingTime z1 z2Bar)) •
        xxzRMatrix (u (crossingTime z1 z2Bar)) (f (crossingTime z1 z2Bar)) := by rfl

@[simp, grind =] theorem twoParticleSMatrix_apply (φ : ℝ → ℂ) (u f : ℝ → ℝ) (z1 z2Bar : ℝ) :
    twoParticleSMatrix φ u f z1 z2Bar =
      Complex.exp (Complex.I * φ (crossingTime z1 z2Bar)) •
        xxzRMatrix (u (crossingTime z1 z2Bar)) (f (crossingTime z1 z2Bar)) := by rfl

/-- Two-particle mixed-chirality trigonometric $S$-matrix (`|g_\parallel| < |g_\perp|`). -/
noncomputable def twoParticleTrigSMatrix (φ : ℝ → ℂ) (uBar fBar : ℝ → ℝ) (z1 z2Bar : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Complex.exp (Complex.I * φ (crossingTime z1 z2Bar)) •
    xxzTrigRMatrix (uBar (crossingTime z1 z2Bar)) (fBar (crossingTime z1 z2Bar))

theorem twoParticleTrigSMatrix_def (φ : ℝ → ℂ) (uBar fBar : ℝ → ℝ) (z1 z2Bar : ℝ) :
    twoParticleTrigSMatrix φ uBar fBar z1 z2Bar =
      Complex.exp (Complex.I * φ (crossingTime z1 z2Bar)) •
        xxzTrigRMatrix (uBar (crossingTime z1 z2Bar)) (fBar (crossingTime z1 z2Bar)) := by rfl

@[simp, grind =] theorem twoParticleTrigSMatrix_apply (φ : ℝ → ℂ) (uBar fBar : ℝ → ℝ)
    (z1 z2Bar : ℝ) :
    twoParticleTrigSMatrix φ uBar fBar z1 z2Bar =
      Complex.exp (Complex.I * φ (crossingTime z1 z2Bar)) •
        xxzTrigRMatrix (uBar (crossingTime z1 z2Bar)) (fBar (crossingTime z1 z2Bar)) := by rfl

/-- Same-chirality hyperbolic $S$-matrix $e^{i\psi(w_1,w_2)} R_{\mathrm{XXZ}}(u, \frac{\alpha}{2}
(w_2-w_1))$ (with spatial arguments $w_1, w_2$ denoting $z_1, z_2$). -/
noncomputable def sameChiralitySMatrix (ψ : ℝ → ℝ → ℂ) (u α w1 w2 : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Complex.exp (Complex.I * ψ w1 w2) • xxzRMatrix (u : ℂ) ((α * (w2 - w1) / 2 : ℝ) : ℂ)

theorem sameChiralitySMatrix_def (ψ : ℝ → ℝ → ℂ) (u α w1 w2 : ℝ) :
    sameChiralitySMatrix ψ u α w1 w2 =
      Complex.exp (Complex.I * ψ w1 w2) •
        xxzRMatrix (u : ℂ) ((α * (w2 - w1) / 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem sameChiralitySMatrix_apply (ψ : ℝ → ℝ → ℂ) (u α w1 w2 : ℝ) :
    sameChiralitySMatrix ψ u α w1 w2 =
      Complex.exp (Complex.I * ψ w1 w2) •
        xxzRMatrix (u : ℂ) ((α * (w2 - w1) / 2 : ℝ) : ℂ) := by rfl

/-- Same-chirality trigonometric $S$-matrix. -/
noncomputable def sameChiralityTrigSMatrix (ψ : ℝ → ℝ → ℂ) (uBar αI w1 w2 : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Complex.exp (Complex.I * ψ w1 w2) • xxzTrigRMatrix (uBar : ℂ) ((αI * (w2 - w1) / 2 : ℝ) : ℂ)

theorem sameChiralityTrigSMatrix_def (ψ : ℝ → ℝ → ℂ) (uBar αI w1 w2 : ℝ) :
    sameChiralityTrigSMatrix ψ uBar αI w1 w2 =
      Complex.exp (Complex.I * ψ w1 w2) •
        xxzTrigRMatrix (uBar : ℂ) ((αI * (w2 - w1) / 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem sameChiralityTrigSMatrix_apply (ψ : ℝ → ℝ → ℂ) (uBar αI w1 w2 : ℝ) :
    sameChiralityTrigSMatrix ψ uBar αI w1 w2 =
      Complex.exp (Complex.I * ψ w1 w2) •
        xxzTrigRMatrix (uBar : ℂ) ((αI * (w2 - w1) / 2 : ℝ) : ℂ) := by rfl

/-- For real $x, u$ with $\sin u \neq 0$, $\sinh(x + i u) \neq 0$ unconditionally. -/
theorem complex_sinh_ofReal_add_I_mul_ofReal_ne_zero {x u : ℝ} (hu : Real.sin u ≠ 0) :
    Complex.sinh ((x : ℂ) + Complex.I * (u : ℂ)) ≠ 0 := by
  intro h
  have h1 : Complex.sinh ((x : ℂ) + (u : ℂ) * Complex.I) = 0 := by rwa [mul_comm (u : ℂ) Complex.I]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos] at h1
  have him := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_im] at him
  exact (mul_ne_zero (Real.cosh_pos x).ne' hu) (by linarith)

/-- For real $x, \bar u \neq 0$, $\sin(x + i \bar u) \neq 0$ unconditionally. -/
theorem complex_sin_ofReal_add_I_mul_ofReal_ne_zero {x uBar : ℝ} (hu : uBar ≠ 0) :
    Complex.sin ((x : ℂ) + Complex.I * (uBar : ℂ)) ≠ 0 := by
  intro h
  have h1 : Complex.sin ((x : ℂ) + (uBar : ℂ) * Complex.I) = 0 := by
    rwa [mul_comm (uBar : ℂ) Complex.I]
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh] at h1
  have hre := congrArg Complex.re h1; have him := congrArg Complex.im h1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
  have hsinh : Real.sinh uBar ≠ 0 :=
    fun hz ↦ hu (Real.sinh_injective (hz.trans Real.sinh_zero.symm))
  have hsin : Real.sin x = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_right (Real.cosh_pos uBar).ne'
  have hcos : Real.cos x = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hsinh
  have hsq := Real.sin_sq_add_cos_sq x; rw [hsin, hcos] at hsq; norm_num at hsq

private lemma embed_smul_ybe_cancel {c₁ c₂ c₃ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    {A B C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hybe : embed12 (c₁ • A) * embed13 (c₂ • B) * embed23 (c₃ • C) =
      embed23 (c₃ • C) * embed13 (c₂ • B) * embed12 (c₁ • A)) :
    embed12 A * embed13 B * embed23 C = embed23 C * embed13 B * embed12 A := by
  simp only [embed12_smul, embed13_smul, embed23_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul] at hybe
  have hlin : (c₁ * c₂ * c₃) • (embed12 A * embed13 B * embed23 C) =
      (c₁ * c₂ * c₃) • (embed23 C * embed13 B * embed12 A) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hybe
  exact smul_right_injective (Matrix _ _ ℂ) (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃) hlin

private lemma embed_smul_ybe {c₁ c₂ c₃ : ℂ} {A B C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hybe : embed12 A * embed13 B * embed23 C = embed23 C * embed13 B * embed12 A) :
    embed12 (c₁ • A) * embed13 (c₂ • B) * embed23 (c₃ • C) =
      embed23 (c₃ • C) * embed13 (c₂ • B) * embed12 (c₁ • A) := by
  simp only [embed12_smul, embed13_smul, embed23_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hybe]; congr 1; ring

/-- Forward mixed-chirality YBE (Eq. ) in the hyperbolic sector. -/
theorem hyperbolic_mixed_ybe (φ : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) {u α β : ℝ}
    (hu : Real.sin u ≠ 0) (z1 zBar2 zBar3 : ℝ) :
    embed12 (twoParticleSMatrix φ (fun _ ↦ u) (fun t ↦ α * t + β) z1 zBar2) *
      embed13 (twoParticleSMatrix φ (fun _ ↦ u) (fun t ↦ α * t + β) z1 zBar3) *
      embed23 (sameChiralitySMatrix ψ u α zBar2 zBar3) =
      embed23 (sameChiralitySMatrix ψ u α zBar2 zBar3) *
      embed13 (twoParticleSMatrix φ (fun _ ↦ u) (fun t ↦ α * t + β) z1 zBar3) *
      embed12 (twoParticleSMatrix φ (fun _ ↦ u) (fun t ↦ α * t + β) z1 zBar2) := by
  simp only [twoParticleSMatrix_apply, sameChiralitySMatrix_apply, crossingTime_apply]
  refine embed_smul_ybe ?_
  have h12 : ((α * ((zBar2 - z1) / 2) + β : ℝ) : ℂ) =
      ((α * ((zBar3 - z1) / 2) + β : ℝ) : ℂ) - ((α * (zBar3 - zBar2) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h12]
  exact xxzRMatrix_ybe (by rw [← h12]; exact complex_sinh_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero hu)

/-- Forward same-chirality YBE (Eq. ) in the hyperbolic sector. -/
theorem hyperbolic_same_ybe (ψ : ℝ → ℝ → ℂ) {u : ℝ} (hu : Real.sin u ≠ 0) (α w1 w2 w3 : ℝ) :
    embed12 (sameChiralitySMatrix ψ u α w1 w2) * embed13 (sameChiralitySMatrix ψ u α w1 w3) *
      embed23 (sameChiralitySMatrix ψ u α w2 w3) =
      embed23 (sameChiralitySMatrix ψ u α w2 w3) * embed13 (sameChiralitySMatrix ψ u α w1 w3) *
      embed12 (sameChiralitySMatrix ψ u α w1 w2) := by
  simp only [sameChiralitySMatrix_apply]; refine embed_smul_ybe ?_
  have h12 : ((α * (w2 - w1) / 2 : ℝ) : ℂ) =
      ((α * (w3 - w1) / 2 : ℝ) : ℂ) - ((α * (w3 - w2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h12]
  exact xxzRMatrix_ybe (by rw [← h12]; exact complex_sinh_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero hu)

/-- Forward mixed-chirality YBE in the trigonometric sector. -/
theorem trig_mixed_ybe (φ : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) {uBar αI βI : ℝ}
    (hu : uBar ≠ 0) (z1 zBar2 zBar3 : ℝ) :
    embed12 (twoParticleTrigSMatrix φ (fun _ ↦ uBar) (fun t ↦ αI * t + βI) z1 zBar2) *
      embed13 (twoParticleTrigSMatrix φ (fun _ ↦ uBar) (fun t ↦ αI * t + βI) z1 zBar3) *
      embed23 (sameChiralityTrigSMatrix ψ uBar αI zBar2 zBar3) =
      embed23 (sameChiralityTrigSMatrix ψ uBar αI zBar2 zBar3) *
      embed13 (twoParticleTrigSMatrix φ (fun _ ↦ uBar) (fun t ↦ αI * t + βI) z1 zBar3) *
      embed12 (twoParticleTrigSMatrix φ (fun _ ↦ uBar) (fun t ↦ αI * t + βI) z1 zBar2) := by
  simp only [twoParticleTrigSMatrix_apply, sameChiralityTrigSMatrix_apply, crossingTime_apply]
  refine embed_smul_ybe ?_
  have h12 : ((αI * ((zBar2 - z1) / 2) + βI : ℝ) : ℂ) =
      ((αI * ((zBar3 - z1) / 2) + βI : ℝ) : ℂ) - ((αI * (zBar3 - zBar2) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h12]
  exact xxzTrigRMatrix_ybe (by rw [← h12]; exact complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu)

/-- Forward same-chirality YBE in the trigonometric sector. -/
theorem trig_same_ybe (ψ : ℝ → ℝ → ℂ) {uBar : ℝ} (hu : uBar ≠ 0) (αI w1 w2 w3 : ℝ) :
    embed12 (sameChiralityTrigSMatrix ψ uBar αI w1 w2) *
      embed13 (sameChiralityTrigSMatrix ψ uBar αI w1 w3) *
      embed23 (sameChiralityTrigSMatrix ψ uBar αI w2 w3) =
      embed23 (sameChiralityTrigSMatrix ψ uBar αI w2 w3) *
      embed13 (sameChiralityTrigSMatrix ψ uBar αI w1 w3) *
      embed12 (sameChiralityTrigSMatrix ψ uBar αI w1 w2) := by
  simp only [sameChiralityTrigSMatrix_apply]; refine embed_smul_ybe ?_
  have h12 : ((αI * (w2 - w1) / 2 : ℝ) : ℂ) =
      ((αI * (w3 - w1) / 2 : ℝ) : ℂ) - ((αI * (w3 - w2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h12]
  exact xxzTrigRMatrix_ybe (by rw [← h12]; exact complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu)
    (complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu)

private lemma xxzRMatrix_cos_eq_of_aniso {u₁ u₂ lam₁ lam₂ : ℂ}
    (hlam₁ : Complex.sinh lam₁ ≠ 0) (hlam₂ : Complex.sinh lam₂ ≠ 0)
    (hd₁ : Complex.sinh (lam₁ + Complex.I * u₁) ≠ 0)
    (hd₂ : Complex.sinh (lam₂ + Complex.I * u₂) ≠ 0)
    (hxy : (1 + (Complex.sinh lam₁ / Complex.sinh (lam₁ + Complex.I * u₁)) ^ 2 -
        (Complex.I * Complex.sin u₁ / Complex.sinh (lam₁ + Complex.I * u₁)) ^ 2) *
        (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂)) =
      (1 + (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2 -
        (Complex.I * Complex.sin u₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2) *
        (Complex.sinh lam₁ / Complex.sinh (lam₁ + Complex.I * u₁))) :
    Complex.cos u₁ = Complex.cos u₂ := by
  have hdiv : (1 + (Complex.sinh lam₁ / Complex.sinh (lam₁ + Complex.I * u₁)) ^ 2 -
        (Complex.I * Complex.sin u₁ / Complex.sinh (lam₁ + Complex.I * u₁)) ^ 2) /
      (2 * (Complex.sinh lam₁ / Complex.sinh (lam₁ + Complex.I * u₁))) =
      (1 + (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2 -
        (Complex.I * Complex.sin u₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2) /
      (2 * (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂))) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (div_ne_zero hlam₁ hd₁))
      (mul_ne_zero two_ne_zero (div_ne_zero hlam₂ hd₂))]
    linear_combination 2 * hxy
  exact (xxzRMatrix_anisotropy hlam₁ hd₁).symm.trans (hdiv.trans (xxzRMatrix_anisotropy hlam₂ hd₂))

private lemma xxzRMatrix_cos_12_of_ybe {u₁ u₂ u₃ lam₁ lam₂ lam₃ : ℂ}
    (hybe : embed12 (xxzRMatrix u₁ lam₁) * embed13 (xxzRMatrix u₂ lam₂) *
        embed23 (xxzRMatrix u₃ lam₃) =
      embed23 (xxzRMatrix u₃ lam₃) * embed13 (xxzRMatrix u₂ lam₂) *
        embed12 (xxzRMatrix u₁ lam₁))
    (hlam₁ : Complex.sinh lam₁ ≠ 0) (hlam₂ : Complex.sinh lam₂ ≠ 0) (hu₃ : Complex.sin u₃ ≠ 0)
    (hd₁ : Complex.sinh (lam₁ + Complex.I * u₁) ≠ 0)
    (hd₂ : Complex.sinh (lam₂ + Complex.I * u₂) ≠ 0)
    (hd₃ : Complex.sinh (lam₃ + Complex.I * u₃) ≠ 0) : Complex.cos u₁ = Complex.cos u₂ := by
  simp only [xxzRMatrix_def] at hybe
  exact xxzRMatrix_cos_eq_of_aniso hlam₁ hlam₂ hd₁ hd₂
    (sixVertexMatrix_anisotropy_12_of_ybe hybe
      (div_ne_zero (mul_ne_zero Complex.I_ne_zero hu₃) hd₃))

private lemma xxzRMatrix_cos_23_of_ybe {u₁ u₂ u₃ lam₁ lam₂ lam₃ : ℂ}
    (hybe : embed12 (xxzRMatrix u₁ lam₁) * embed13 (xxzRMatrix u₂ lam₂) *
        embed23 (xxzRMatrix u₃ lam₃) =
      embed23 (xxzRMatrix u₃ lam₃) * embed13 (xxzRMatrix u₂ lam₂) *
        embed12 (xxzRMatrix u₁ lam₁))
    (hlam₂ : Complex.sinh lam₂ ≠ 0) (hlam₃ : Complex.sinh lam₃ ≠ 0) (hu₁ : Complex.sin u₁ ≠ 0)
    (hd₁ : Complex.sinh (lam₁ + Complex.I * u₁) ≠ 0)
    (hd₂ : Complex.sinh (lam₂ + Complex.I * u₂) ≠ 0)
    (hd₃ : Complex.sinh (lam₃ + Complex.I * u₃) ≠ 0) : Complex.cos u₂ = Complex.cos u₃ := by
  simp only [xxzRMatrix_def] at hybe
  exact xxzRMatrix_cos_eq_of_aniso hlam₂ hlam₃ hd₂ hd₃
    (sixVertexMatrix_anisotropy_23_of_ybe hybe
      (div_ne_zero (mul_ne_zero Complex.I_ne_zero hu₁) hd₁))

private lemma continuous_eq_const_of_eqOn_dense {g : ℝ → ℝ} (hg : Continuous g)
    {S : Set ℝ} (hS : Dense S) {c : ℝ} (heq : ∀ t ∈ S, g t = c) (t : ℝ) : g t = c :=
  have hsub : S ⊆ {x | g x = c} := heq
  (hS.closure_eq ▸ closure_minimal hsub (isClosed_eq hg continuous_const)) (Set.mem_univ t)

private lemma real_sin_ne_zero_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) : Real.sin u ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'

private lemma complex_sinh_ofReal_ne_zero {x : ℝ} (hx : Real.sinh x ≠ 0) :
    Complex.sinh (x : ℂ) ≠ 0 := by rw [← Complex.ofReal_sinh]; exact Complex.ofReal_ne_zero.mpr hx

private lemma complex_sin_ofReal_ne_zero {x : ℝ} (hx : Real.sin x ≠ 0) :
    Complex.sin (x : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hx

/-- **Hyperbolic Integrability Rigidity Theorem** (Eqs. , ,
): mixed-chirality YBE forces constant `u` and affine `f(t) = α t + β`. -/
theorem hyperbolic_integrability_rigidity
    {φ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ} {u f : ℝ → ℝ} {u₂₃ lam₂₃ : ℝ → ℝ → ℝ}
    (hu_cont : Continuous u) (hf_cont : Continuous f)
    (hu_range : ∀ t : ℝ, u t ∈ Set.Ioo 0 Real.pi)
    (hf_dense : Dense {t : ℝ | Real.sinh (f t) ≠ 0})
    (hu₂₃_range : ∀ a b : ℝ, u₂₃ a b ∈ Set.Ioo 0 Real.pi)
    (hybe : ∀ z1 zBar2 zBar3 : ℝ,
      embed12 (twoParticleSMatrix φ u f z1 zBar2) *
        embed13 (twoParticleSMatrix φ u f z1 zBar3) *
        embed23 (Complex.exp (Complex.I * ψ zBar2 zBar3) •
          xxzRMatrix (u₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) =
      embed23 (Complex.exp (Complex.I * ψ zBar2 zBar3) •
          xxzRMatrix (u₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) *
        embed13 (twoParticleSMatrix φ u f z1 zBar3) *
        embed12 (twoParticleSMatrix φ u f z1 zBar2)) :
    (∀ t₁ t₂ : ℝ, u t₁ = u t₂) ∧ ∃ α β : ℝ, ∀ t : ℝ, f t = α * t + β := by
  have hybe0 : ∀ z1 zBar2 zBar3 : ℝ,
      embed12 (xxzRMatrix (u (crossingTime z1 zBar2)) (f (crossingTime z1 zBar2))) *
        embed13 (xxzRMatrix (u (crossingTime z1 zBar3)) (f (crossingTime z1 zBar3))) *
        embed23 (xxzRMatrix (u₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) =
      embed23 (xxzRMatrix (u₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) *
        embed13 (xxzRMatrix (u (crossingTime z1 zBar3)) (f (crossingTime z1 zBar3))) *
        embed12 (xxzRMatrix (u (crossingTime z1 zBar2)) (f (crossingTime z1 zBar2))) :=
    fun z1 zBar2 zBar3 ↦ by
      simpa only [twoParticleSMatrix_apply] using embed_smul_ybe_cancel
        (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
        (hybe z1 zBar2 zBar3)
  obtain ⟨t₀, ht₀⟩ := hf_dense.nonempty
  have hcos_inj : ∀ {x y : ℝ}, x ∈ Set.Ioo 0 Real.pi → y ∈ Set.Ioo 0 Real.pi →
      Complex.cos (x : ℂ) = Complex.cos (y : ℂ) → x = y := fun hx hy h ↦ by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Complex.ofReal_inj] at h
    exact Real.injOn_cos (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) h
  have hu_const : ∀ t : ℝ, u t = u t₀ := continuous_eq_const_of_eqOn_dense hu_cont hf_dense
    fun t ht ↦ by
      have h := hybe0 0 (2 * t) (2 * t₀)
      have h1 : crossingTime 0 (2 * t) = t := by simp only [crossingTime_apply]; ring
      have h2 : crossingTime 0 (2 * t₀) = t₀ := by simp only [crossingTime_apply]; ring
      rw [h1, h2] at h
      exact hcos_inj (hu_range t) (hu_range t₀) (xxzRMatrix_cos_12_of_ybe h
        (complex_sinh_ofReal_ne_zero ht) (complex_sinh_ofReal_ne_zero ht₀)
        (complex_sin_ofReal_ne_zero (real_sin_ne_zero_of_mem_Ioo (hu₂₃_range _ _)))
        (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (real_sin_ne_zero_of_mem_Ioo (hu_range t)))
        (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (real_sin_ne_zero_of_mem_Ioo (hu_range t₀)))
        (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero
          (real_sin_ne_zero_of_mem_Ioo (hu₂₃_range _ _))))
  have hsu₀ := complex_sin_ofReal_ne_zero (real_sin_ne_zero_of_mem_Ioo (hu_range t₀))
  have hd₀ : ∀ x : ℝ, Complex.sinh ((x : ℂ) + Complex.I * (u t₀ : ℂ)) ≠ 0 := fun x ↦
    complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (real_sin_ne_zero_of_mem_Ioo (hu_range t₀))
  have hdiff : ∃ ψf : ℝ → ℝ, ∀ a s : ℝ, f (a + s) - f a = ψf s := by
    refine ⟨fun s ↦ lam₂₃ 0 (2 * s), fun a s ↦ ?_⟩
    have h := hybe0 (-2 * a) 0 (2 * s)
    have hc1 : crossingTime (-2 * a) 0 = a := by simp only [crossingTime_apply]; ring
    have hc2 : crossingTime (-2 * a) (2 * s) = a + s := by simp only [crossingTime_apply]; ring
    rw [hc1, hc2, hu_const a, hu_const (a + s)] at h
    have hR23 : xxzRMatrix (u₂₃ 0 (2 * s)) (lam₂₃ 0 (2 * s)) =
        xxzRMatrix (u t₀) (lam₂₃ 0 (2 * s)) := by
      by_cases hs0 : Real.sinh (lam₂₃ 0 (2 * s)) = 0
      · have hl0 : lam₂₃ 0 (2 * s) = 0 := Real.sinh_injective (hs0.trans Real.sinh_zero.symm)
        rw [hl0, Complex.ofReal_zero, xxzRMatrix_zero
          (complex_sin_ofReal_ne_zero (real_sin_ne_zero_of_mem_Ioo (hu₂₃_range 0 (2 * s)))),
          xxzRMatrix_zero hsu₀]
      · have h' := hybe0 (2 * s - 2 * t₀) 0 (2 * s)
        have hc1' : crossingTime (2 * s - 2 * t₀) 0 = t₀ - s := by
          simp only [crossingTime_apply]; ring
        have hc2' : crossingTime (2 * s - 2 * t₀) (2 * s) = t₀ := by
          simp only [crossingTime_apply]; ring
        rw [hc1', hc2', hu_const (t₀ - s), hu_const t₀] at h'
        rw [hcos_inj (hu_range t₀) (hu₂₃_range 0 (2 * s)) (xxzRMatrix_cos_23_of_ybe h'
          (complex_sinh_ofReal_ne_zero ht₀) (complex_sinh_ofReal_ne_zero hs0) hsu₀
          (hd₀ _) (hd₀ _)
          (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero
            (real_sin_ne_zero_of_mem_Ioo (hu₂₃_range 0 (2 * s)))))]
    rw [hR23] at h
    exact (xxzRMatrix_ybe_forces_difference_real hsu₀ (hd₀ _) (hd₀ _) (hd₀ _) h).symm
  exact ⟨fun t₁ t₂ ↦ (hu_const t₁).trans (hu_const t₂).symm,
    continuous_affine_of_diff_indep hf_cont hdiff⟩

/-- Continuous phase-lift lemma on `ℝ`: if `g` is continuous with `g 0 = 0` and
$\exp(i g(a)) = 1$ for all `a`, then `g ≡ 0`. -/
theorem continuous_eq_zero_of_exp_I_eq_one {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (hexp : ∀ a : ℝ, Complex.exp (Complex.I * (g a : ℂ)) = 1) (a : ℝ) : g a = 0 := by
  have hint : ∀ x : ℝ, ∃ n : ℤ, g x = n * (2 * Real.pi) := fun x ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp x)
    have hn' : (g x : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hn)
    exact ⟨n, by exact_mod_cast hn'⟩
  by_contra hne
  obtain ⟨m, hm⟩ := hint a
  have hm_ne : m ≠ 0 := by
    rintro rfl; rw [Int.cast_zero, zero_mul] at hm; exact hne hm
  have hpi_le : Real.pi ≤ |g a| := by
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
    rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hmem : Real.pi ∈ Set.Icc (|g 0|) (|g a|) :=
    ⟨by rw [hg0, abs_zero]; exact Real.pi_pos.le, hpi_le⟩
  have hex : ∃ c, |g c| = Real.pi := by
    rcases le_total 0 a with ha | ha
    · obtain ⟨c, -, hc⟩ := intermediate_value_Icc ha (continuous_abs.comp hg).continuousOn hmem
      exact ⟨c, hc⟩
    · obtain ⟨c, -, hc⟩ := intermediate_value_Icc' ha (continuous_abs.comp hg).continuousOn hmem
      exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hex; obtain ⟨k, hk⟩ := hint c
  have h2k : 2 * |k| = 1 := Int.cast_injective (α := ℝ) <| by
    have habs : |g c| = (|k| : ℝ) * (2 * Real.pi) := by
      rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← Int.cast_abs]
    push_cast; nlinarith [Real.pi_pos]
  omega

private lemma trig_denom_ne_zero {x u : ℝ} (hu : u ≠ 0) :
    Complex.sinh (Complex.I * (x : ℂ) + Complex.I * (Complex.I * (u : ℂ))) ≠ 0 := by
  rw [← mul_add, mul_comm Complex.I _, Complex.sinh_mul_I]
  exact mul_ne_zero (complex_sin_ofReal_add_I_mul_ofReal_ne_zero hu) Complex.I_ne_zero

private lemma trig_sin_I_ne_zero {u : ℝ} (hu : u ≠ 0) : Complex.sin (Complex.I * (u : ℂ)) ≠ 0 := by
  rw [mul_comm, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr fun hz ↦ hu (Real.sinh_injective (hz.trans Real.sinh_zero.symm)))
    Complex.I_ne_zero

private lemma trig_sinh_I_ne_zero {x : ℝ} (hx : Real.sin x ≠ 0) :
    Complex.sinh (Complex.I * (x : ℂ)) ≠ 0 := by
  rw [mul_comm, Complex.sinh_mul_I]
  exact mul_ne_zero (complex_sin_ofReal_ne_zero hx) Complex.I_ne_zero

/-- **Trigonometric Integrability Rigidity Theorem**: in the crossover regime, mixed-chirality YBE
forces constant `uBar` and affine `fBar(t) = α_I t + β_I`. -/
theorem trig_integrability_rigidity
    {φ : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ} {uBar fBar : ℝ → ℝ} {uBar₂₃ lam₂₃ : ℝ → ℝ → ℝ}
    (hu_cont : Continuous uBar) (hf_cont : Continuous fBar)
    (hu_pos : ∀ t : ℝ, 0 < uBar t) (hf_dense : Dense {t : ℝ | Real.sin (fBar t) ≠ 0})
    (hu₂₃_pos : ∀ a b : ℝ, 0 < uBar₂₃ a b)
    (hybe : ∀ z1 zBar2 zBar3 : ℝ,
      embed12 (twoParticleTrigSMatrix φ uBar fBar z1 zBar2) *
        embed13 (twoParticleTrigSMatrix φ uBar fBar z1 zBar3) *
        embed23 (Complex.exp (Complex.I * ψ zBar2 zBar3) •
          xxzTrigRMatrix (uBar₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) =
      embed23 (Complex.exp (Complex.I * ψ zBar2 zBar3) •
          xxzTrigRMatrix (uBar₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) *
        embed13 (twoParticleTrigSMatrix φ uBar fBar z1 zBar3) *
        embed12 (twoParticleTrigSMatrix φ uBar fBar z1 zBar2)) :
    (∀ t₁ t₂ : ℝ, uBar t₁ = uBar t₂) ∧ ∃ αI βI : ℝ, ∀ t : ℝ, fBar t = αI * t + βI := by
  have hybe0 : ∀ z1 zBar2 zBar3 : ℝ,
      embed12 (xxzTrigRMatrix (uBar (crossingTime z1 zBar2)) (fBar (crossingTime z1 zBar2))) *
        embed13 (xxzTrigRMatrix (uBar (crossingTime z1 zBar3)) (fBar (crossingTime z1 zBar3))) *
        embed23 (xxzTrigRMatrix (uBar₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) =
      embed23 (xxzTrigRMatrix (uBar₂₃ zBar2 zBar3) (lam₂₃ zBar2 zBar3)) *
        embed13 (xxzTrigRMatrix (uBar (crossingTime z1 zBar3)) (fBar (crossingTime z1 zBar3))) *
        embed12 (xxzTrigRMatrix (uBar (crossingTime z1 zBar2)) (fBar (crossingTime z1 zBar2))) :=
    fun z1 zBar2 zBar3 ↦ by
      simpa only [twoParticleTrigSMatrix_apply] using embed_smul_ybe_cancel
        (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
        (hybe z1 zBar2 zBar3)
  obtain ⟨t₀, ht₀⟩ := hf_dense.nonempty
  have hcosh_inj : ∀ {x y : ℝ}, 0 < x → 0 < y →
      Complex.cos (Complex.I * (x : ℂ)) = Complex.cos (Complex.I * (y : ℂ)) → x = y :=
    fun hx hy h ↦ by
      rw [mul_comm Complex.I _, Complex.cos_mul_I, mul_comm Complex.I _, Complex.cos_mul_I,
        ← Complex.ofReal_cosh, ← Complex.ofReal_cosh, Complex.ofReal_inj] at h
      exact Real.cosh_strictMonoOn.injOn hx.le hy.le h
  have hu_const : ∀ t : ℝ, uBar t = uBar t₀ := continuous_eq_const_of_eqOn_dense hu_cont hf_dense
    fun t ht ↦ by
      have h := hybe0 0 (2 * t) (2 * t₀)
      have h1 : crossingTime 0 (2 * t) = t := by simp only [crossingTime_apply]; ring
      have h2 : crossingTime 0 (2 * t₀) = t₀ := by simp only [crossingTime_apply]; ring
      rw [h1, h2, xxzTrigRMatrix_def, xxzTrigRMatrix_def, xxzTrigRMatrix_def] at h
      exact hcosh_inj (hu_pos t) (hu_pos t₀) (xxzRMatrix_cos_12_of_ybe h
        (trig_sinh_I_ne_zero ht) (trig_sinh_I_ne_zero ht₀)
        (trig_sin_I_ne_zero (hu₂₃_pos _ _).ne') (trig_denom_ne_zero (hu_pos t).ne')
        (trig_denom_ne_zero (hu_pos t₀).ne') (trig_denom_ne_zero (hu₂₃_pos _ _).ne'))
  have hu₀_ne : uBar t₀ ≠ 0 := (hu_pos t₀).ne'
  have hdiff : ∃ ψf : ℝ → ℝ, ∀ a s : ℝ, fBar (a + s) - fBar a = ψf s := by
    refine ⟨fun s ↦ fBar s - fBar 0, fun a s ↦ ?_⟩
    have hexp_eq : ∀ x : ℝ, Complex.exp (Complex.I * ((fBar (x + s) - fBar x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (lam₂₃ 0 (2 * s) : ℂ)) := fun x ↦ by
      have h := hybe0 (-2 * x) 0 (2 * s)
      have hct1 : crossingTime (-2 * x) 0 = x := by simp only [crossingTime_apply]; ring
      have hct2 : crossingTime (-2 * x) (2 * s) = x + s := by simp only [crossingTime_apply]; ring
      rw [hct1, hct2, hu_const x, hu_const (x + s)] at h
      have hR23 : xxzTrigRMatrix (uBar₂₃ 0 (2 * s)) (lam₂₃ 0 (2 * s)) =
          xxzTrigRMatrix (uBar t₀) (lam₂₃ 0 (2 * s)) := by
        by_cases hs0 : Real.sin (lam₂₃ 0 (2 * s)) = 0
        · have hsin_c : Complex.sin (lam₂₃ 0 (2 * s) : ℂ) = 0 := by
            rw [← Complex.ofReal_sin, hs0, Complex.ofReal_zero]
          have hc0 : Complex.cos (lam₂₃ 0 (2 * s) : ℂ) ≠ 0 := fun hc ↦ by
            rw [← Complex.ofReal_cos, Complex.ofReal_eq_zero] at hc
            have hsq := Real.sin_sq_add_cos_sq (lam₂₃ 0 (2 * s)); rw [hs0, hc] at hsq
            norm_num at hsq
          have hinv : ∀ {v : ℝ}, v ≠ 0 → Complex.I * Complex.sinh (v : ℂ) /
              Complex.sin ((lam₂₃ 0 (2 * s) : ℂ) + Complex.I * (v : ℂ)) =
              (Complex.cos (lam₂₃ 0 (2 * s) : ℂ))⁻¹ := fun {v} hv ↦ by
            have hsv : Complex.sinh (v : ℂ) ≠ 0 := by
              rw [← Complex.ofReal_sinh]; exact Complex.ofReal_ne_zero.mpr
                (fun hz ↦ hv (Real.sinh_injective (hz.trans Real.sinh_zero.symm)))
            rw [Complex.sin_add, hsin_c, zero_mul, zero_add, mul_comm Complex.I (v : ℂ),
              Complex.sin_mul_I, div_eq_iff (mul_ne_zero hc0 (mul_ne_zero hsv Complex.I_ne_zero)),
              ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]; ring
          simp only [xxzTrigRMatrix_entries, hsin_c, zero_div,
            hinv (hu₂₃_pos 0 (2 * s)).ne', hinv hu₀_ne]
        · have h' := hybe0 (2 * s - 2 * t₀) 0 (2 * s)
          have hc1' : crossingTime (2 * s - 2 * t₀) 0 = t₀ - s := by
            simp only [crossingTime_apply]; ring
          have hc2' : crossingTime (2 * s - 2 * t₀) (2 * s) = t₀ := by
            simp only [crossingTime_apply]; ring
          rw [hc1', hc2', hu_const (t₀ - s), hu_const t₀, xxzTrigRMatrix_def, xxzTrigRMatrix_def,
            xxzTrigRMatrix_def] at h'
          rw [hcosh_inj (hu_pos t₀) (hu₂₃_pos 0 (2 * s)) (xxzRMatrix_cos_23_of_ybe h'
            (trig_sinh_I_ne_zero ht₀) (trig_sinh_I_ne_zero hs0) (trig_sin_I_ne_zero hu₀_ne)
            (trig_denom_ne_zero hu₀_ne) (trig_denom_ne_zero hu₀_ne)
            (trig_denom_ne_zero (hu₂₃_pos 0 (2 * s)).ne'))]
      rw [hR23] at h
      exact (xxzTrigRMatrix_ybe_forces_difference_real hu₀_ne h).symm
    let g : ℝ → ℝ := fun a ↦ (fBar (a + s) - fBar a) - (fBar s - fBar 0)
    have hg_cont : Continuous g :=
      ((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont).sub continuous_const
    have hexp1 : ∀ a : ℝ, Complex.exp (Complex.I * (g a : ℂ)) = 1 := fun a ↦ by
      have h0 := hexp_eq 0; rw [zero_add] at h0
      have hmul := congrArg (· * Complex.exp (-(Complex.I * ((fBar s - fBar 0 : ℝ) : ℂ))))
        ((hexp_eq a).trans h0.symm)
      rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
      rwa [show Complex.I * ((fBar (a + s) - fBar a : ℝ) : ℂ) +
          -(Complex.I * ((fBar s - fBar 0 : ℝ) : ℂ)) = Complex.I * (g a : ℂ) by
        simp only [g]; push_cast; ring] at hmul
    exact sub_eq_zero.mp (continuous_eq_zero_of_exp_I_eq_one hg_cont (by simp [g]) hexp1 a)
  exact ⟨fun t₁ t₂ ↦ (hu_const t₁).trans (hu_const t₂).symm,
    continuous_affine_of_diff_indep hf_cont hdiff⟩

/-- Non-vacuity witness for `hyperbolic_integrability_rigidity`. -/
theorem hyperbolic_rigidity_nonvacuity :
    ∃ (u f : ℝ → ℝ), Continuous u ∧ Continuous f ∧ (∀ t, u t ∈ Set.Ioo 0 Real.pi) ∧
      Dense {t : ℝ | Real.sinh (f t) ≠ 0} ∧ (∃ α β : ℝ, α ≠ 0 ∧ ∀ t, f t = α * t + β) ∧
      ∀ z1 zBar2 zBar3 : ℝ,
        embed12 (twoParticleSMatrix (fun _ ↦ 0) u f z1 zBar2) *
          embed13 (twoParticleSMatrix (fun _ ↦ 0) u f z1 zBar3) *
          embed23 (sameChiralitySMatrix (fun _ _ ↦ 0) (Real.pi / 3) 1 zBar2 zBar3) =
        embed23 (sameChiralitySMatrix (fun _ _ ↦ 0) (Real.pi / 3) 1 zBar2 zBar3) *
          embed13 (twoParticleSMatrix (fun _ ↦ 0) u f z1 zBar3) *
          embed12 (twoParticleSMatrix (fun _ ↦ 0) u f z1 zBar2) := by
  refine ⟨fun _ ↦ Real.pi / 3, fun t ↦ t, continuous_const, continuous_id,
    fun _ ↦ ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩, ?_,
    ⟨1, 0, one_ne_zero, fun t ↦ by ring⟩, fun z1 zBar2 zBar3 ↦ ?_⟩
  · have hcompl : {t : ℝ | Real.sinh t ≠ 0} = ({0} : Set ℝ)ᶜ := by
      ext t; exact not_iff_not.mpr ⟨fun h ↦ Real.sinh_injective (h.trans Real.sinh_zero.symm),
        fun h ↦ h ▸ Real.sinh_zero⟩
    rw [hcompl]; exact dense_compl_singleton (0 : ℝ)
  · have hfun : (fun t : ℝ ↦ (1 : ℝ) * t + 0) = (fun t : ℝ ↦ t) := by ext t; ring
    have hpi3 : Real.pi / 3 ∈ Set.Ioo 0 Real.pi :=
      ⟨div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3), by linarith [Real.pi_pos]⟩
    have hy := hyperbolic_mixed_ybe (fun _ ↦ 0) (fun _ _ ↦ 0) (α := 1) (β := 0)
      (real_sin_ne_zero_of_mem_Ioo hpi3) z1 zBar2 zBar3
    rwa [hfun] at hy

/-- Non-vacuity witness for `trig_integrability_rigidity`. -/
theorem trig_rigidity_nonvacuity :
    ∃ (uBar fBar : ℝ → ℝ), Continuous uBar ∧ Continuous fBar ∧ (∀ t, 0 < uBar t) ∧
      Dense {t : ℝ | Real.sin (fBar t) ≠ 0} ∧ (∃ αI βI : ℝ, αI ≠ 0 ∧ ∀ t, fBar t = αI * t + βI) ∧
      ∀ z1 zBar2 zBar3 : ℝ,
        embed12 (twoParticleTrigSMatrix (fun _ ↦ 0) uBar fBar z1 zBar2) *
          embed13 (twoParticleTrigSMatrix (fun _ ↦ 0) uBar fBar z1 zBar3) *
          embed23 (sameChiralityTrigSMatrix (fun _ _ ↦ 0) 1 1 zBar2 zBar3) =
        embed23 (sameChiralityTrigSMatrix (fun _ _ ↦ 0) 1 1 zBar2 zBar3) *
          embed13 (twoParticleTrigSMatrix (fun _ ↦ 0) uBar fBar z1 zBar3) *
          embed12 (twoParticleTrigSMatrix (fun _ ↦ 0) uBar fBar z1 zBar2) := by
  refine ⟨fun _ ↦ 1, fun t ↦ t, continuous_const, continuous_id, fun _ ↦ one_pos, ?_,
    ⟨1, 0, one_ne_zero, fun t ↦ by ring⟩, fun z1 zBar2 zBar3 ↦ ?_⟩
  · rw [Metric.dense_iff]; intro x r hr
    by_cases hx : Real.sin x = 0
    · set d := min (r / 2) (Real.pi / 2)
      have hd_pos : 0 < d := lt_min (half_pos hr) (half_pos Real.pi_pos)
      have hd_lt : d < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
      have hdr : d < r := (min_le_left (r / 2) (Real.pi / 2)).trans_lt (half_lt_self hr)
      have hcos : Real.cos x ≠ 0 := fun hc ↦ by
        have := Real.sin_sq_add_cos_sq x; rw [hx, hc] at this; norm_num at this
      refine ⟨x + d, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]; exact hdr
      · change Real.sin (x + d) ≠ 0
        rw [Real.sin_add, hx, zero_mul, zero_add]
        exact mul_ne_zero hcos (real_sin_ne_zero_of_mem_Ioo ⟨hd_pos, hd_lt⟩)
    · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  · have hfun : (fun t : ℝ ↦ (1 : ℝ) * t + 0) = (fun t : ℝ ↦ t) := by ext t; ring
    have hy := trig_mixed_ybe (fun _ ↦ 0) (fun _ _ ↦ 0) (αI := 1) (βI := 0)
      one_ne_zero z1 zBar2 zBar3
    rwa [hfun] at hy

/-! ### 2. Thirring qKZ transport operators and discrete zero curvature -/

/-- Unconditional unitarity of the real-parameter hyperbolic XXZ $R$-matrix for $\sin u \neq 0$. -/
theorem xxzRMatrix_isUnitaryR {u : ℝ} (hu : Real.sin u ≠ 0) :
    IsUnitaryR (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) := by
  rw [isUnitaryR_iff]; intro d; rw [Complex.ofReal_neg]
  exact xxzRMatrix_unitarity (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (x := d) hu)
    (by rw [← Complex.ofReal_neg]; exact complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (x := -d) hu)

/-- Unconditional difference-form YBE of the real-parameter hyperbolic XXZ $R$-matrix. -/
theorem xxzRMatrix_satisfiesDiffYBE {u : ℝ} (hu : Real.sin u ≠ 0) :
    SatisfiesDiffYBE (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) := by
  rw [satisfiesDiffYBE_iff]; intro d₁ d₂; rw [Complex.ofReal_sub]
  exact xxzRMatrix_ybe
    (by rw [← Complex.ofReal_sub]
        exact complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (x := d₁ - d₂) hu)
    (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (x := d₁) hu)
    (complex_sinh_ofReal_add_I_mul_ofReal_ne_zero (x := d₂) hu)

/-- Unconditional unitarity of the real-parameter trigonometric XXZ $R$-matrix for
$\bar u \neq 0$. -/
theorem xxzTrigRMatrix_isUnitaryR {uBar : ℝ} (hu : uBar ≠ 0) :
    IsUnitaryR (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) := by
  rw [isUnitaryR_iff]; intro d; rw [Complex.ofReal_neg]
  exact xxzTrigRMatrix_unitarity (complex_sin_ofReal_add_I_mul_ofReal_ne_zero (x := d) hu)
    (by rw [← Complex.ofReal_neg]; exact complex_sin_ofReal_add_I_mul_ofReal_ne_zero (x := -d) hu)

/-- Unconditional difference-form YBE of the real-parameter trigonometric XXZ $R$-matrix. -/
theorem xxzTrigRMatrix_satisfiesDiffYBE {uBar : ℝ} (hu : uBar ≠ 0) :
    SatisfiesDiffYBE (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) := by
  rw [satisfiesDiffYBE_iff]; intro d₁ d₂; rw [Complex.ofReal_sub]
  exact xxzTrigRMatrix_ybe
    (by rw [← Complex.ofReal_sub]
        exact complex_sin_ofReal_add_I_mul_ofReal_ne_zero (x := d₁ - d₂) hu)
    (complex_sin_ofReal_add_I_mul_ofReal_ne_zero (x := d₁) hu)
    (complex_sin_ofReal_add_I_mul_ofReal_ne_zero (x := d₂) hu)

/-- Two-chirality qKZ transport operator $Z_j$ in the hyperbolic sector
($|g_\parallel| > |g_\perp|$). -/
noncomputable def thirringHyperbolicTransport (N N_L : ℕ) (u κ : ℝ)
    (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) (j : Fin N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  chiralTransportOp 2 N N_L (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ wBar w j

theorem thirringHyperbolicTransport_def (N N_L : ℕ) (u κ : ℝ)
    (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) (j : Fin N) :
    thirringHyperbolicTransport N N_L u κ wBar w j =
      chiralTransportOp 2 N N_L (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ wBar w j := by rfl

@[simp, grind =] theorem thirringHyperbolicTransport_apply (N N_L : ℕ) (u κ : ℝ)
    (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) (j : Fin N) :
    thirringHyperbolicTransport N N_L u κ wBar w j =
      chiralTransportOp 2 N N_L (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ wBar w j := by rfl

/-- Two-chirality qKZ transport operator $Z_j$ in the trigonometric crossover sector. -/
noncomputable def thirringTrigTransport (N N_L : ℕ) (uBar κ : ℝ)
    (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) (j : Fin N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  chiralTransportOp 2 N N_L (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ wBar w j

theorem thirringTrigTransport_def (N N_L : ℕ) (uBar κ : ℝ)
    (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) (j : Fin N) :
    thirringTrigTransport N N_L uBar κ wBar w j =
      chiralTransportOp 2 N N_L (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ wBar w j := by
  rfl

@[simp, grind =] theorem thirringTrigTransport_apply (N N_L : ℕ) (uBar κ : ℝ)
    (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) (j : Fin N) :
    thirringTrigTransport N N_L uBar κ wBar w j =
      chiralTransportOp 2 N N_L (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ wBar w j := by
  rfl

/-- Two-particle (`N = 2, N_L = 1`) right-mover transport specialization (Eq. ).
-/
theorem thirringHyperbolicTransport_twoParticle_right (u κ : ℝ) (wBar w : Fin 1 → ℝ) :
    thirringHyperbolicTransport 2 1 u κ wBar w 1 =
      embedLeg 2 2 1 0 (by decide) (xxzRMatrix (u : ℂ) ((wBar 0 - w 0 : ℝ) : ℂ)) := by
  rw [thirringHyperbolicTransport_apply, chiralTransportOp_def, transportOp_def]
  have hf1 : (List.finRange 2).filter (fun m : Fin 2 ↦ decide ((1 : Fin 2) < m)) = [] := by decide
  have hf2 : (List.finRange 2).filter (fun m : Fin 2 ↦ decide (m < (1 : Fin 2))) = [0] := by decide
  rw [hf1, hf2, List.map_nil, legProd_nil, one_mul, List.map_cons, List.map_nil,
    legProd_cons_of_ne 2 2 _ (by decide : (1 : Fin 2) ≠ 0), legProd_nil, mul_one]
  congr 2; simp [chiralParams_lt, chiralParams_ge]

/-- Two-particle (`N = 2, N_L = 1`) left-mover transport specialization with shift `-κ`. -/
theorem thirringHyperbolicTransport_twoParticle_left (u κ : ℝ) (wBar w : Fin 1 → ℝ) :
    thirringHyperbolicTransport 2 1 u (-κ) wBar w 0 =
      embedLeg 2 2 0 1 (by decide) (xxzRMatrix (u : ℂ) ((w 0 - wBar 0 - κ : ℝ) : ℂ)) := by
  rw [thirringHyperbolicTransport_apply, chiralTransportOp_def, transportOp_def]
  have hf1 : (List.finRange 2).filter (fun m : Fin 2 ↦ decide ((0 : Fin 2) < m)) = [1] := by decide
  have hf2 : (List.finRange 2).filter (fun m : Fin 2 ↦ decide (m < (0 : Fin 2))) = [] := by decide
  rw [hf1, hf2, List.map_nil, legProd_nil, mul_one, List.map_cons, List.map_nil,
    legProd_cons_of_ne 2 2 _ (by decide : (0 : Fin 2) ≠ 1), legProd_nil, mul_one]
  congr 2; simp [chiralParams_lt, chiralParams_ge, sub_eq_add_neg]

/-- Discrete zero-curvature relation (Eq. ) in the hyperbolic sector. -/
theorem thirring_zero_curvature_hyperbolic {N N_L : ℕ} {u : ℝ} (hu : Real.sin u ≠ 0)
    (κ : ℝ) (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) {j k : Fin N} (hjk : j ≠ k) :
    thirringHyperbolicTransport N N_L u κ
          (if hk : k.1 < N_L then Function.update wBar ⟨k.1, hk⟩ (wBar ⟨k.1, hk⟩ - κ) else wBar)
          (if hk : N_L ≤ k.1 then
            Function.update w ⟨k.1 - N_L, by omega⟩ (w ⟨k.1 - N_L, by omega⟩ - κ) else w) j *
        thirringHyperbolicTransport N N_L u κ wBar w k =
      thirringHyperbolicTransport N N_L u κ
          (if hj : j.1 < N_L then Function.update wBar ⟨j.1, hj⟩ (wBar ⟨j.1, hj⟩ - κ) else wBar)
          (if hj : N_L ≤ j.1 then
            Function.update w ⟨j.1 - N_L, by omega⟩ (w ⟨j.1 - N_L, by omega⟩ - κ) else w) k *
        thirringHyperbolicTransport N N_L u κ wBar w j := by
  simpa only [thirringHyperbolicTransport_apply] using chiralTransportOp_comm
    (xxzRMatrix_isUnitaryR hu) (xxzRMatrix_satisfiesDiffYBE hu) κ wBar w hjk

/-- Right-mover discrete zero-curvature relation in the hyperbolic sector (`N_L ≤ j, k`). -/
theorem thirring_zero_curvature_hyperbolic_right {N N_L : ℕ} {u : ℝ} (hu : Real.sin u ≠ 0)
    (κ : ℝ) (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ)
    {j k : Fin N} (hj : N_L ≤ j.1) (hk : N_L ≤ k.1) (hjk : j ≠ k) :
    thirringHyperbolicTransport N N_L u κ wBar
          (Function.update w ⟨k.1 - N_L, by omega⟩ (w ⟨k.1 - N_L, by omega⟩ - κ)) j *
        thirringHyperbolicTransport N N_L u κ wBar w k =
      thirringHyperbolicTransport N N_L u κ wBar
          (Function.update w ⟨j.1 - N_L, by omega⟩ (w ⟨j.1 - N_L, by omega⟩ - κ)) k *
        thirringHyperbolicTransport N N_L u κ wBar w j := by
  simpa only [thirringHyperbolicTransport_apply] using chiralTransportOp_comm_right
    (xxzRMatrix_isUnitaryR hu) (xxzRMatrix_satisfiesDiffYBE hu) κ wBar w hj hk hjk

/-- Left-mover discrete zero-curvature relation in the hyperbolic sector (`j, k < N_L`). -/
theorem thirring_zero_curvature_hyperbolic_left {N N_L : ℕ} {u : ℝ} (hu : Real.sin u ≠ 0)
    (κ : ℝ) (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ)
    {j k : Fin N} (hj : j.1 < N_L) (hk : k.1 < N_L) (hjk : j ≠ k) :
    thirringHyperbolicTransport N N_L u (-κ)
          (Function.update wBar ⟨k.1, hk⟩ (wBar ⟨k.1, hk⟩ + κ)) w j *
        thirringHyperbolicTransport N N_L u (-κ) wBar w k =
      thirringHyperbolicTransport N N_L u (-κ)
          (Function.update wBar ⟨j.1, hj⟩ (wBar ⟨j.1, hj⟩ + κ)) w k *
        thirringHyperbolicTransport N N_L u (-κ) wBar w j := by
  simpa only [thirringHyperbolicTransport_apply] using chiralTransportOp_comm_left
    (xxzRMatrix_isUnitaryR hu) (xxzRMatrix_satisfiesDiffYBE hu) κ wBar w hj hk hjk

/-- Discrete zero-curvature relation in the trigonometric crossover sector. -/
theorem thirring_zero_curvature_trig {N N_L : ℕ} {uBar : ℝ} (hu : uBar ≠ 0)
    (κ : ℝ) (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ) {j k : Fin N} (hjk : j ≠ k) :
    thirringTrigTransport N N_L uBar κ
          (if hk : k.1 < N_L then Function.update wBar ⟨k.1, hk⟩ (wBar ⟨k.1, hk⟩ - κ) else wBar)
          (if hk : N_L ≤ k.1 then
            Function.update w ⟨k.1 - N_L, by omega⟩ (w ⟨k.1 - N_L, by omega⟩ - κ) else w) j *
        thirringTrigTransport N N_L uBar κ wBar w k =
      thirringTrigTransport N N_L uBar κ
          (if hj : j.1 < N_L then Function.update wBar ⟨j.1, hj⟩ (wBar ⟨j.1, hj⟩ - κ) else wBar)
          (if hj : N_L ≤ j.1 then
            Function.update w ⟨j.1 - N_L, by omega⟩ (w ⟨j.1 - N_L, by omega⟩ - κ) else w) k *
        thirringTrigTransport N N_L uBar κ wBar w j := by
  simpa only [thirringTrigTransport_apply] using chiralTransportOp_comm
    (xxzTrigRMatrix_isUnitaryR hu) (xxzTrigRMatrix_satisfiesDiffYBE hu) κ wBar w hjk

/-- Right-mover discrete zero-curvature relation in the trigonometric sector. -/
theorem thirring_zero_curvature_trig_right {N N_L : ℕ} {uBar : ℝ} (hu : uBar ≠ 0)
    (κ : ℝ) (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ)
    {j k : Fin N} (hj : N_L ≤ j.1) (hk : N_L ≤ k.1) (hjk : j ≠ k) :
    thirringTrigTransport N N_L uBar κ wBar
          (Function.update w ⟨k.1 - N_L, by omega⟩ (w ⟨k.1 - N_L, by omega⟩ - κ)) j *
        thirringTrigTransport N N_L uBar κ wBar w k =
      thirringTrigTransport N N_L uBar κ wBar
          (Function.update w ⟨j.1 - N_L, by omega⟩ (w ⟨j.1 - N_L, by omega⟩ - κ)) k *
        thirringTrigTransport N N_L uBar κ wBar w j := by
  simpa only [thirringTrigTransport_apply] using chiralTransportOp_comm_right
    (xxzTrigRMatrix_isUnitaryR hu) (xxzTrigRMatrix_satisfiesDiffYBE hu) κ wBar w hj hk hjk

/-- Left-mover discrete zero-curvature relation in the trigonometric sector. -/
theorem thirring_zero_curvature_trig_left {N N_L : ℕ} {uBar : ℝ} (hu : uBar ≠ 0)
    (κ : ℝ) (wBar : Fin N_L → ℝ) (w : Fin (N - N_L) → ℝ)
    {j k : Fin N} (hj : j.1 < N_L) (hk : k.1 < N_L) (hjk : j ≠ k) :
    thirringTrigTransport N N_L uBar (-κ)
          (Function.update wBar ⟨k.1, hk⟩ (wBar ⟨k.1, hk⟩ + κ)) w j *
        thirringTrigTransport N N_L uBar (-κ) wBar w k =
      thirringTrigTransport N N_L uBar (-κ)
          (Function.update wBar ⟨j.1, hj⟩ (wBar ⟨j.1, hj⟩ + κ)) w k *
        thirringTrigTransport N N_L uBar (-κ) wBar w j := by
  simpa only [thirringTrigTransport_apply] using chiralTransportOp_comm_left
    (xxzTrigRMatrix_isUnitaryR hu) (xxzTrigRMatrix_satisfiesDiffYBE hu) κ wBar w hj hk hjk

/-- Two-step qKZ transport composition in the hyperbolic sector. -/
theorem thirring_qkz_twoStep_hyperbolic {N : ℕ} (u κ : ℝ) (w : Fin N → ℝ) {j k : Fin N}
    (hjk : j ≠ k) (amp : (Fin N → ℝ) → (Fin N → Fin 2) → ℂ)
    (hk : amp (Function.update w k (w k - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ w k).mulVec (amp w))
    (hj : amp (Function.update (Function.update w k (w k - κ)) j
        (Function.update w k (w k - κ) j - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ
        (Function.update w k (w k - κ)) j).mulVec (amp (Function.update w k (w k - κ)))) :
    amp (Function.update (Function.update w k (w k - κ)) j (w j - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ
          (Function.update w k (w k - κ)) j *
        transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ w k).mulVec (amp w) :=
  transportOp_qkz_twoStep κ w hjk amp hk hj

/-- Two-step qKZ consistency in the hyperbolic sector. -/
theorem thirring_qkz_consistency_hyperbolic {N : ℕ} {u : ℝ} (hu : Real.sin u ≠ 0)
    (κ : ℝ) (w : Fin N → ℝ) {j k : Fin N} (hjk : j ≠ k)
    (amp : (Fin N → ℝ) → (Fin N → Fin 2) → ℂ)
    (hj : amp (Function.update w j (w j - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ w j).mulVec (amp w))
    (hk : amp (Function.update w k (w k - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ w k).mulVec (amp w)) :
    (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ
        (Function.update w k (w k - κ)) j).mulVec (amp (Function.update w k (w k - κ))) =
      (transportOp 2 N (fun d : ℝ ↦ xxzRMatrix (u : ℂ) (d : ℂ)) κ
        (Function.update w j (w j - κ)) k).mulVec (amp (Function.update w j (w j - κ))) :=
  transportOp_qkz_consistency (xxzRMatrix_isUnitaryR hu) (xxzRMatrix_satisfiesDiffYBE hu)
    κ w hjk amp hj hk

/-- Two-step qKZ consistency in the trigonometric crossover sector. -/
theorem thirring_qkz_consistency_trig {N : ℕ} {uBar : ℝ} (hu : uBar ≠ 0)
    (κ : ℝ) (w : Fin N → ℝ) {j k : Fin N} (hjk : j ≠ k)
    (amp : (Fin N → ℝ) → (Fin N → Fin 2) → ℂ)
    (hj : amp (Function.update w j (w j - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ w j).mulVec (amp w))
    (hk : amp (Function.update w k (w k - κ)) =
      (transportOp 2 N (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ w k).mulVec (amp w)) :
    (transportOp 2 N (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ
        (Function.update w k (w k - κ)) j).mulVec (amp (Function.update w k (w k - κ))) =
      (transportOp 2 N (fun d : ℝ ↦ xxzTrigRMatrix (uBar : ℂ) (d : ℂ)) κ
        (Function.update w j (w j - κ)) k).mulVec (amp (Function.update w j (w j - κ))) :=
  transportOp_qkz_consistency (xxzTrigRMatrix_isUnitaryR hu) (xxzTrigRMatrix_satisfiesDiffYBE hu)
    κ w hjk amp hj hk

/-! ### 3. Weak-coupling limit deriving the BKT RG flow (Eqs. (46)–(52)) -/

/-- Inversion of `gPar = c * cosh f / sinh f` into `arccothReal (gPar / c) = f`. -/
theorem arccothReal_weak_coupling {c f : ℝ} (hc : 0 < c) (hf : 0 < f) :
    arccothReal ((c * Real.cosh f / Real.sinh f) / c) = f := by
  have hsinh : Real.sinh f ≠ 0 := (Real.sinh_pos_iff.mpr hf).ne'
  rw [arccothReal_def, show (c * Real.cosh f / Real.sinh f) / c = Real.cosh f / Real.sinh f by
      field_simp [hc.ne'],
    show Real.cosh f / Real.sinh f + 1 = Real.exp f / Real.sinh f by
      rw [div_add_one hsinh, Real.cosh_add_sinh],
    show Real.cosh f / Real.sinh f - 1 = Real.exp (-f) / Real.sinh f by
      rw [div_sub_one hsinh, Real.cosh_sub_sinh],
    div_div_div_cancel_right₀ hsinh, ← Real.exp_sub, sub_neg_eq_add, ← two_mul, Real.log_exp]
  ring

private lemma weakCoupling_perp_sq {c θ gp gr : ℝ} (hsinh : Real.sinh θ ≠ 0)
    (hgp : gp = c * Real.cosh θ / Real.sinh θ) (hQ : rgInvariant gp gr = c ^ 2) :
    gr ^ 2 = c ^ 2 / Real.sinh θ ^ 2 := by
  rw [rgInvariant_apply, hgp] at hQ
  have h1 : gr ^ 2 = (c * Real.cosh θ / Real.sinh θ) ^ 2 - c ^ 2 := by linarith
  have hC2 : Real.cosh θ ^ 2 = Real.sinh θ ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  rw [h1]; field_simp [hsinh]; rw [hC2]; ring

/-- Weak-coupling longitudinal time-flow ODE (Eq. ). -/
theorem weakCoupling_hasDerivAt_gPar {c α β t : ℝ} (hc : 0 < c) (hf : α * t + β ≠ 0)
    {gPar gPerp : ℝ → ℝ}
    (hgPar : ∀ x : ℝ, gPar x = c * Real.cosh (α * x + β) / Real.sinh (α * x + β))
    (hQ : rgInvariant (gPar t) (gPerp t) = c ^ 2) :
    HasDerivAt gPar (-(α / c) * gPerp t ^ 2) t := by
  have hsinh : Real.sinh (α * t + β) ≠ 0 := Real.sinh_ne_zero.mpr hf
  have hC2 : Real.cosh (α * t + β) ^ 2 = Real.sinh (α * t + β) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (α * t + β)]
  have hu : HasDerivAt (fun x ↦ α * x + β) α t := by
    simpa using ((hasDerivAt_id t).const_mul α).add_const β
  have hd : HasDerivAt gPar _ t :=
    ((((Real.hasDerivAt_cosh _).comp t hu).const_mul c).div
      ((Real.hasDerivAt_sinh _).comp t hu) hsinh).congr_of_eventuallyEq
      (Eventually.of_forall hgPar)
  refine hd.congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [weakCoupling_perp_sq hsinh (hgPar t) hQ]
  field_simp [hc.ne', hsinh]
  rw [hC2]; ring

/-- Weak-coupling transverse time-flow ODE (Eq. ). -/
theorem weakCoupling_hasDerivAt_gPerp {c α β t : ℝ} (hc : 0 < c) (hf : α * t + β ≠ 0)
    {gPar gPerp : ℝ → ℝ}
    (hgPar : ∀ x : ℝ, gPar x = c * Real.cosh (α * x + β) / Real.sinh (α * x + β))
    (hQ : ∀ᶠ x in nhds t, rgInvariant (gPar x) (gPerp x) = c ^ 2)
    (hdiff : DifferentiableAt ℝ gPerp t) :
    HasDerivAt gPerp (-(α / c) * gPar t * gPerp t) t := by
  have hsinh : Real.sinh (α * t + β) ≠ 0 := Real.sinh_ne_zero.mpr hf
  have hQt : rgInvariant (gPar t) (gPerp t) = c ^ 2 := hQ.self_of_nhds
  have hperp_sq := weakCoupling_perp_sq hsinh (hgPar t) hQt
  have hperp_ne : gPerp t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hperp_sq
    have hpos : 0 < c ^ 2 / Real.sinh (α * t + β) ^ 2 := by positivity
    linarith
  have hdPar := weakCoupling_hasDerivAt_gPar hc hf hgPar hQt
  have hdQ : HasDerivAt (fun x ↦ gPar x ^ 2 - gPerp x ^ 2) 0 t :=
    (hasDerivAt_const t (c ^ 2)).congr_of_eventuallyEq <| by
      filter_upwards [hQ] with x hx; simpa [rgInvariant_apply] using hx
  have hdQ' : HasDerivAt (fun x ↦ gPar x ^ 2 - gPerp x ^ 2)
      (2 * gPar t * (-(α / c) * gPerp t ^ 2) - 2 * gPerp t * deriv gPerp t) t :=
    ((hdPar.pow 2).congr_deriv (by ring)).sub ((hdiff.hasDerivAt.pow 2).congr_deriv (by ring))
  have heq0 := hdQ'.unique hdQ
  have hsol : 2 * gPerp t * (deriv gPerp t - -(α / c) * gPar t * gPerp t) = 0 := by
    linear_combination -heq0
  have hdval : deriv gPerp t = -(α / c) * gPar t * gPerp t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsol).resolve_left (mul_ne_zero two_ne_zero hperp_ne))
  exact hdval ▸ hdiff.hasDerivAt

/-- Linear RG scale $\ell(t) = \frac{\alpha}{4c} t + \ell_0$ (Eq. ). -/
noncomputable def rgTimeScale (α c ℓ₀ t : ℝ) : ℝ := (α / (4 * c)) * t + ℓ₀

theorem rgTimeScale_def (α c ℓ₀ t : ℝ) :
    rgTimeScale α c ℓ₀ t = (α / (4 * c)) * t + ℓ₀ := by rfl

@[simp, grind =] theorem rgTimeScale_apply (α c ℓ₀ t : ℝ) :
    rgTimeScale α c ℓ₀ t = (α / (4 * c)) * t + ℓ₀ := by rfl

/-- Physical time $t(\ell) = \frac{4c}{\alpha} (\ell - \ell_0)$ inverse to `rgTimeScale`. -/
noncomputable def physTimeOfRG (α c ℓ₀ ℓ : ℝ) : ℝ := (4 * c / α) * (ℓ - ℓ₀)

theorem physTimeOfRG_def (α c ℓ₀ ℓ : ℝ) :
    physTimeOfRG α c ℓ₀ ℓ = (4 * c / α) * (ℓ - ℓ₀) := by rfl

@[simp, grind =] theorem physTimeOfRG_apply (α c ℓ₀ ℓ : ℝ) :
    physTimeOfRG α c ℓ₀ ℓ = (4 * c / α) * (ℓ - ℓ₀) := by rfl

theorem rgTimeScale_physTimeOfRG {α c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) (ℓ₀ ℓ : ℝ) :
    rgTimeScale α c ℓ₀ (physTimeOfRG α c ℓ₀ ℓ) = ℓ := by
  simp only [rgTimeScale_apply, physTimeOfRG_apply]; field_simp [hα, hc]; ring

theorem physTimeOfRG_rgTimeScale {α c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) (ℓ₀ t : ℝ) :
    physTimeOfRG α c ℓ₀ (rgTimeScale α c ℓ₀ t) = t := by
  simp only [rgTimeScale_apply, physTimeOfRG_apply]; field_simp [hα, hc]; ring

/-- Equivalence between `IsBKTFlowOn` on $\ell$-space and the weak-coupling time-flow ODEs. -/
theorem isBKTFlowOn_iff_timeFlow {α c : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) (ℓ₀ : ℝ)
    (s : Set ℝ) (gPar gPerp : ℝ → ℝ) :
    IsBKTFlowOn s gPar gPerp ↔
      ∀ t : ℝ, rgTimeScale α c ℓ₀ t ∈ s →
        HasDerivAt (fun x ↦ gPar (rgTimeScale α c ℓ₀ x))
            (-(α / c) * gPerp (rgTimeScale α c ℓ₀ t) ^ 2) t ∧
          HasDerivAt (fun x ↦ gPerp (rgTimeScale α c ℓ₀ x))
            (-(α / c) * gPar (rgTimeScale α c ℓ₀ t) * gPerp (rgTimeScale α c ℓ₀ t)) t := by
  have hℓ : ∀ t : ℝ, HasDerivAt (rgTimeScale α c ℓ₀) (α / (4 * c)) t := fun t ↦
    (by simpa using ((hasDerivAt_id t).const_mul (α / (4 * c))).add_const ℓ₀ :
      HasDerivAt (fun x ↦ (α / (4 * c)) * x + ℓ₀) _ t).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (rgTimeScale_apply α c ℓ₀ x).symm)
  have ht : ∀ ℓ : ℝ, HasDerivAt (physTimeOfRG α c ℓ₀) (4 * c / α) ℓ := fun ℓ ↦
    (by simpa using ((hasDerivAt_id ℓ).sub_const ℓ₀).const_mul (4 * c / α) :
      HasDerivAt (fun y ↦ (4 * c / α) * (y - ℓ₀)) _ ℓ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (physTimeOfRG_apply α c ℓ₀ y).symm)
  rw [isBKTFlowOn_iff]
  constructor
  · intro hBKT t ht_mem
    obtain ⟨hpar, hperp⟩ := hBKT (rgTimeScale α c ℓ₀ t) ht_mem
    exact ⟨(hpar.comp t (hℓ t)).congr_deriv (by field_simp [hc]),
      (hperp.comp t (hℓ t)).congr_deriv (by field_simp [hc])⟩
  · intro hTime ℓ hℓ_mem
    have hcomp_eq : rgTimeScale α c ℓ₀ (physTimeOfRG α c ℓ₀ ℓ) = ℓ :=
      rgTimeScale_physTimeOfRG hα hc ℓ₀ ℓ
    obtain ⟨hpar, hperp⟩ := hTime (physTimeOfRG α c ℓ₀ ℓ) (hcomp_eq.symm ▸ hℓ_mem)
    have hp : HasDerivAt gPar (-4 * gPerp ℓ ^ 2) ℓ :=
      ((hpar.comp ℓ (ht ℓ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only [Function.comp_apply]; rw [rgTimeScale_physTimeOfRG hα hc])).congr_deriv
        (by rw [hcomp_eq]; field_simp [hα, hc])
    have hq : HasDerivAt gPerp (-4 * gPerp ℓ * gPar ℓ) ℓ :=
      ((hperp.comp ℓ (ht ℓ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only [Function.comp_apply]; rw [rgTimeScale_physTimeOfRG hα hc])).congr_deriv
        (by rw [hcomp_eq]; field_simp [hα, hc])
    exact ⟨hp, hq⟩

/-- Agreement of weak-coupling time evolution with `afPar`/`afPerp` along
$\ell(t) = \frac{\alpha}{4c} t$. -/
theorem weakCoupling_eq_afTrajectory {c : ℝ} (hc : c ≠ 0) (α β t : ℝ) :
    c * Real.cosh (α * t + β) / Real.sinh (α * t + β) =
        afPar c (-β / (4 * c)) (rgTimeScale α c 0 t) ∧
      c / Real.sinh (α * t + β) = afPerp c (-β / (4 * c)) (rgTimeScale α c 0 t) := by
  have harg : 4 * c * (rgTimeScale α c 0 t - -β / (4 * c)) = α * t + β := by
    simp only [rgTimeScale_apply]; field_simp [hc]; ring
  rw [afPar_apply, afPerp_apply, harg]; exact ⟨rfl, rfl⟩

/-- Agreement of weak-coupling time evolution with `wcPar`/`-wcPerp` along
$\ell(t) = \frac{\alpha}{4c} t$. -/
theorem weakCoupling_eq_wcTrajectory {c : ℝ} (hc : c ≠ 0) (α β t : ℝ) :
    c * Real.cosh (α * t + β) / Real.sinh (α * t + β) =
        wcPar c (-β / (4 * c)) (rgTimeScale α c 0 t) ∧
      c / Real.sinh (α * t + β) = -wcPerp c (-β / (4 * c)) (rgTimeScale α c 0 t) := by
  have harg : 4 * c * (-β / (4 * c) - rgTimeScale α c 0 t) = -(α * t + β) := by
    simp only [rgTimeScale_apply]; field_simp [hc]; ring
  rw [wcPar_apply, wcPerp_apply, harg, Real.cosh_neg, Real.sinh_neg]; exact ⟨by ring, by ring⟩

end Papers.arxiv_2609_34248

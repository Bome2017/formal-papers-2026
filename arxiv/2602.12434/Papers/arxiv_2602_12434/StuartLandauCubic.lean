module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauFrequency

import PaperLib.Analysis.ODE.AutonomousFlow

/-!
# Two-Cell Stuart-Landau Feedforward Network with Cubic Imaginary Term

Formalization of Section 4.3 and Appendix D of Abdullah Ahmed, Maria Cameron, Antonio Palacios,
Hengyuan Qi, and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks*
(`arXiv:2602.12434v1`, 2026-02-12)
under standard Lean axioms.

## Main declarations

* **Section 4.3 & Appendix D (Full system, co-rotating frame, and parameter reduction)**:
  `stuartLandauCubicFullField`, `contDiff_stuartLandauCubicFullField`,
  `stuartLandauCubicCoRotField`, `stuartLandauCubicCoRotPlanarField`,
  `stuartLandauCubicCoRotPlanarField_conj_equivRealProd`,
  `contDiff_stuartLandauCubicCoRotPlanarField`,
  `hasDerivAt_stuartLandauCubic_coRot_iff`,
  `stuartLandauCubicReducedField`, `stuartLandauCubicReducedField_zero_gamma`,
  `stuartLandauCubicPlanarField`, `stuartLandauCubicPlanarField_zero_gamma`,
  `stuartLandauCubicPlanarField_conj_equivRealProd`,
  `contDiff_stuartLandauCubicPlanarField`,
  `locallyLipschitzOn_stuartLandauCubicPlanarField`,
  `existsUnique_globalForwardODESol_stuartLandauCubicPlanarField`,
  `hasDerivAt_stuartLandauCubic_reduction_iff`,
  `isLyapunovStable_stuartLandauCubicCoRot_iff`,
  `isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_iff`.
* **Section 4.3 & Appendix D (Equilibria, slanted ellipses, Jacobians, and stability)**:
  `stuartLandauCubicEqParam`, `stuartLandauCubicPlanarField_eq_zero_iff`,
  `stuartLandauCubicEqParam_is_eq_of_ellipse`,
  `exists_equilibrium_stuartLandauCubicPlanarField`,
  `stuartLandauCubicPlanarField_norm_sq_eq_one_iff`,
  `exists_eq_norm_sq_eq_one_iff_abs_eq_one`,
  `stuartLandauCubicEllipseMatrix`, `stuartLandauCubicEllipseMatrix_det`,
  `stuartLandauCubicEllipseMatrix_quadForm`,
  `stuartLandauCubicEllipseMatrix_posDef`,
  `stuartLandauCubicEllipseMatrix_typo_counterexample`,
  `stuartLandauCubicJacobian`, `hasFDerivAt_stuartLandauCubicPlanarField`,
  `stuartLandauCubicJacobian_det`, `stuartLandauCubicJacobian_trace`,
  `stuartLandauCubicCoRotJacobian`, `hasFDerivAt_stuartLandauCubicCoRotPlanarField`,
  `stuartLandauCubicCoRotJacobian_det`, `stuartLandauCubicCoRotJacobian_trace`,
  `hasDerivAt_stuartLandauCubic_radialPoly`,
  `isLocallyAsymptoticallyStable_stuartLandauCubic_of_det_pos_trace_neg`,
  `not_isLyapunovStable_stuartLandauCubic_of_det_neg`,
  `not_isLyapunovStable_stuartLandauCubic_of_source`,
  `isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_of_det_pos_trace_neg`,
  `stuartLandauCubicTraceZero_ellipse_iff`,
  `stuartLandauCubicTraceZero_ellipse_typo_counterexample`.

## Source correspondence & errata

- `main.tex`: Section 4.3 (`\label{sec:system4}`,
  `\eqref{eq:system4}`--`\eqref{eq:gamma_trace}`) and Appendix D (`\label{appE}`,
  `\eqref{eq:gamma_urui}`, `\eqref{eq:gamma_uJ}`).
- Source discrepancies verified with compiling counterexamples (`arXiv:2602.12434v1`):
  1. Line 944 (`\eqref{eq:gamma_matrix}`): the `(2, 2)` entry printed as
     `(1 - |v|^2)^2 |v|^2 + γ |v|^6` should be `(1 - |v|^2)^2 |v|^2 + γ^2 |v|^6`
     (counterexample `stuartLandauCubicEllipseMatrix_typo_counterexample`).
  2. Line 967 (`\eqref{eq:ellipse_tr0_gamma1}`): the trace-zero ellipse printed as
     `(μ̃^2 / 8) (1 + γ) - (γ / 2) σ̃ μ̃ + σ̃^2 / 2 = 1` should have `1 + γ^2` in place of `1 + γ`
     (counterexample `stuartLandauCubicTraceZero_ellipse_typo_counterexample`).
-/

@[expose] public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Section 4.3 & Appendix D — Full System, Co-Rotating Frame, and Parameter Reduction -/

section StuartLandauCubicReduction

/-- Full two-cell Stuart-Landau feedforward vector field with frequency inhomogeneity `σ`,
excitation inhomogeneity `ε`, and cubic imaginary nonlinearity `γ`. -/
noncomputable def stuartLandauCubicFullField (μ ω σ ε lam γ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
   (((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) * z.2 -
     ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖z.2‖ ^ 2 : ℝ) : ℂ) * z.2 - (lam : ℂ) * z.1)

theorem stuartLandauCubicFullField_def (μ ω σ ε lam γ : ℝ) (z : ℂ × ℂ) :
    stuartLandauCubicFullField μ ω σ ε lam γ z =
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
       (((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) * z.2 -
         ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖z.2‖ ^ 2 : ℝ) : ℂ) * z.2 - (lam : ℂ) * z.1) := rfl

@[simp, grind =]
theorem stuartLandauCubicFullField_apply (μ ω σ ε lam γ : ℝ) (z₁ z₂ : ℂ) :
    stuartLandauCubicFullField μ ω σ ε lam γ (z₁, z₂) =
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z₁‖ ^ 2 : ℝ) : ℂ)) * z₁,
       (((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) * z₂ -
         ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖z₂‖ ^ 2 : ℝ) : ℂ) * z₂ - (lam : ℂ) * z₁) := rfl

private lemma contDiff_complex_normSq_real_cubic :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  rw [show (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ Complex.ofRealCLM ((Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2) by
    ext z; congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]]
  exact Complex.ofRealCLM.contDiff.comp
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))

/-- `stuartLandauCubicFullField μ ω σ ε lam γ` is `C^∞` on `ℂ × ℂ`. -/
theorem contDiff_stuartLandauCubicFullField (μ ω σ ε lam γ : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauCubicFullField μ ω σ ε lam γ) := by
  let h1 : ContDiff ℝ ⊤ (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff
  let h2 : ContDiff ℝ ⊤ (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff
  exact ((contDiff_const.sub (contDiff_complex_normSq_real_cubic.comp h1)).mul h1).prodMk
    (((contDiff_const.mul h2).sub
      ((contDiff_const.mul (contDiff_complex_normSq_real_cubic.comp h2)).mul h2)).sub
      (contDiff_const.mul h1))

/-- Co-rotating complex ODE vector field: `u ↦ ((μ + ε) + i σ) u - (1 + i γ) |u|^2 u - lam √μ`.
-/
noncomputable def stuartLandauCubicCoRotField (μ σ ε lam γ : ℝ) (u : ℂ) : ℂ :=
  (((μ + ε : ℝ) : ℂ) + Complex.I * (σ : ℂ)) * u -
    ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖u‖ ^ 2 : ℝ) : ℂ) * u - ((lam * Real.sqrt μ : ℝ) : ℂ)

theorem stuartLandauCubicCoRotField_def (μ σ ε lam γ : ℝ) (u : ℂ) :
    stuartLandauCubicCoRotField μ σ ε lam γ u =
      (((μ + ε : ℝ) : ℂ) + Complex.I * (σ : ℂ)) * u -
        ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖u‖ ^ 2 : ℝ) : ℂ) * u -
        ((lam * Real.sqrt μ : ℝ) : ℂ) := rfl

@[simp, grind =] theorem stuartLandauCubicCoRotField_apply (μ σ ε lam γ : ℝ) (u : ℂ) :
    stuartLandauCubicCoRotField μ σ ε lam γ u =
      (((μ + ε : ℝ) : ℂ) + Complex.I * (σ : ℂ)) * u -
        ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖u‖ ^ 2 : ℝ) : ℂ) * u -
        ((lam * Real.sqrt μ : ℝ) : ℂ) := rfl

/-- Co-rotating planar real ODE vector field on `ℝ × ℝ`: `(u_R, u_I) ↦ ((μ + ε - |u|^2) u_R - (σ -
γ |u|^2) u_I - lam √μ,` `(μ + ε - |u|^2) u_I + (σ - γ |u|^2) u_R)`. -/
noncomputable def stuartLandauCubicCoRotPlanarField (μ σ ε lam γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((μ + ε - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - (σ - γ * (p.1 ^ 2 + p.2 ^ 2)) * p.2 - lam * Real.sqrt μ,
   (μ + ε - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + (σ - γ * (p.1 ^ 2 + p.2 ^ 2)) * p.1)

theorem stuartLandauCubicCoRotPlanarField_def (μ σ ε lam γ : ℝ) (p : ℝ × ℝ) :
    stuartLandauCubicCoRotPlanarField μ σ ε lam γ p =
      ((μ + ε - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - (σ - γ * (p.1 ^ 2 + p.2 ^ 2)) * p.2 -
         lam * Real.sqrt μ,
       (μ + ε - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + (σ - γ * (p.1 ^ 2 + p.2 ^ 2)) * p.1) := rfl

@[simp, grind =]
theorem stuartLandauCubicCoRotPlanarField_apply (μ σ ε lam γ uR uI : ℝ) :
    stuartLandauCubicCoRotPlanarField μ σ ε lam γ (uR, uI) =
      ((μ + ε - (uR ^ 2 + uI ^ 2)) * uR - (σ - γ * (uR ^ 2 + uI ^ 2)) * uI -
         lam * Real.sqrt μ,
       (μ + ε - (uR ^ 2 + uI ^ 2)) * uI + (σ - γ * (uR ^ 2 + uI ^ 2)) * uR) := rfl

private lemma complex_norm_sq_eq_re_im_sq (v : ℂ) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = ((v.re ^ 2 + v.im ^ 2 : ℝ) : ℂ) := by
  congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- Exact identification of `stuartLandauCubicCoRotField` with `stuartLandauCubicCoRotPlanarField`
via `Complex.equivRealProdCLM`. -/
theorem stuartLandauCubicCoRotPlanarField_conj_equivRealProd (μ σ ε lam γ : ℝ) (u : ℂ) :
    Complex.equivRealProdCLM (stuartLandauCubicCoRotField μ σ ε lam γ u) =
      stuartLandauCubicCoRotPlanarField μ σ ε lam γ (Complex.equivRealProdCLM u) := by
  rw [stuartLandauCubicCoRotField_apply, complex_norm_sq_eq_re_im_sq]
  ext <;> simp only [Complex.equivRealProdCLM_apply, stuartLandauCubicCoRotPlanarField_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im] <;> ring

private lemma contDiff_planarCubicPoly (a b c d : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      ((a - b * (p.1 ^ 2 + p.2 ^ 2)) * p.1 - (c - d * (p.1 ^ 2 + p.2 ^ 2)) * p.2,
       (a - b * (p.1 ^ 2 + p.2 ^ 2)) * p.2 + (c - d * (p.1 ^ 2 + p.2 ^ 2)) * p.1)) := by
  let h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  let h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  let hr : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := (h1.pow 2).add (h2.pow 2)
  exact ((((contDiff_const (c := a)).sub ((contDiff_const (c := b)).mul hr)).mul h1).sub
    (((contDiff_const (c := c)).sub ((contDiff_const (c := d)).mul hr)).mul h2)).prodMk
    ((((contDiff_const (c := a)).sub ((contDiff_const (c := b)).mul hr)).mul h2).add
    (((contDiff_const (c := c)).sub ((contDiff_const (c := d)).mul hr)).mul h1))

/-- `stuartLandauCubicCoRotPlanarField μ σ ε lam γ` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_stuartLandauCubicCoRotPlanarField (μ σ ε lam γ : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauCubicCoRotPlanarField μ σ ε lam γ) := by
  have hbase := contDiff_planarCubicPoly (μ + ε) 1 σ γ
  have hfun : stuartLandauCubicCoRotPlanarField μ σ ε lam γ = fun p : ℝ × ℝ ↦
      ((μ + ε - 1 * (p.1 ^ 2 + p.2 ^ 2)) * p.1 - (σ - γ * (p.1 ^ 2 + p.2 ^ 2)) * p.2,
       (μ + ε - 1 * (p.1 ^ 2 + p.2 ^ 2)) * p.2 + (σ - γ * (p.1 ^ 2 + p.2 ^ 2)) * p.1) -
      (lam * Real.sqrt μ, 0) := by
    funext p; ext <;> simp [stuartLandauCubicCoRotPlanarField_def]
  rw [hfun]; exact hbase.sub (contDiff_const (c := (lam * Real.sqrt μ, (0 : ℝ))))

private lemma norm_mul_exp_I_mul_cubic (u : ℂ) (ω t : ℝ) :
    ‖u * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = ‖u‖ := by
  rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma hasDerivAt_exp_I_mul_cubic (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ)))
  exact hs.cexp.congr_deriv (by ring)

/-- Exact equivalence between the full system on `z₁(t) = √μ e^{iωt}`, `z₂(t) = u(t) e^{iωt}` (`μ
≥ 0`) and the co-rotating ODE for `u`. -/
theorem hasDerivAt_stuartLandauCubic_coRot_iff {μ : ℝ} (hμ : 0 ≤ μ) (ω σ ε lam γ : ℝ)
    {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦
        ((Real.sqrt μ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
         u s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (stuartLandauCubicFullField μ ω σ ε lam γ
        ((Real.sqrt μ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
         u t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ∧
      u' = stuartLandauCubicCoRotField μ σ ε lam γ (u t) ↔
      HasDerivAt u u' t ∧ u' = stuartLandauCubicCoRotField μ σ ε lam γ (u t) := by
  let e : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))
  have he_ne : e t ≠ 0 := Complex.exp_ne_zero _
  have he_d : HasDerivAt e (Complex.I * (ω : ℂ) * e t) t := hasDerivAt_exp_I_mul_cubic ω t
  have hnorm1 : ‖(Real.sqrt μ : ℂ) * e t‖ = Real.sqrt μ := by
    rw [norm_mul_exp_I_mul_cubic, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm_e : ‖u t * e t‖ = ‖u t‖ := norm_mul_exp_I_mul_cubic (u t) ω t
  have hz1_d : HasDerivAt (fun s ↦ (Real.sqrt μ : ℂ) * e s)
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) -
        ((‖(Real.sqrt μ : ℂ) * e t‖ ^ 2 : ℝ) : ℂ)) * ((Real.sqrt μ : ℂ) * e t)) t := by
    refine (he_d.const_mul (Real.sqrt μ : ℂ)).congr_deriv ?_
    rw [hnorm1, Real.sq_sqrt hμ]
    ring
  constructor
  · rintro ⟨hpair, rfl⟩
    refine ⟨?_, rfl⟩
    have hs : HasDerivAt (fun s ↦ u s * e s)
        ((((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) * (u t * e t) -
          ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖u t * e t‖ ^ 2 : ℝ) : ℂ) * (u t * e t) -
          (lam : ℂ) * ((Real.sqrt μ : ℂ) * e t)) t :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hpair
    rw [hnorm_e] at hs
    have hdiv := hs.mul (he_d.inv he_ne)
    have hfun : ((fun s ↦ u s * e s) * e⁻¹) = u := by
      funext s; simp [e, mul_assoc, Complex.exp_ne_zero]
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    rw [stuartLandauCubicCoRotField_apply]; simp only [Pi.inv_apply]
    push_cast; field_simp [he_ne]; ring
  · rintro ⟨hu_d, rfl⟩
    have h2 : HasDerivAt (fun s ↦ u s * e s)
        ((((μ + ε : ℝ) : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) * (u t * e t) -
          ((1 : ℂ) + Complex.I * (γ : ℂ)) * ((‖u t * e t‖ ^ 2 : ℝ) : ℂ) * (u t * e t) -
          (lam : ℂ) * ((Real.sqrt μ : ℂ) * e t)) t := by
      rw [hnorm_e]; refine (hu_d.mul he_d).congr_deriv ?_
      rw [stuartLandauCubicCoRotField_apply]; push_cast; ring
    exact ⟨hz1_d.prodMk h2, rfl⟩

/-- Reduced complex ODE vector field: `v ↦ μ̃ (1 - |v|^2) v + i (σ̃ - μ̃ γ |v|^2) v - 1`. -/
noncomputable def stuartLandauCubicReducedField (muTilde sigmaTilde γ : ℝ) (v : ℂ) : ℂ :=
  (muTilde : ℂ) * (1 - ((‖v‖ ^ 2 : ℝ) : ℂ)) * v +
    Complex.I * ((sigmaTilde : ℂ) - (muTilde : ℂ) * (γ : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) * v - 1

theorem stuartLandauCubicReducedField_def (muTilde sigmaTilde γ : ℝ) (v : ℂ) :
    stuartLandauCubicReducedField muTilde sigmaTilde γ v =
      (muTilde : ℂ) * (1 - ((‖v‖ ^ 2 : ℝ) : ℂ)) * v +
        Complex.I * ((sigmaTilde : ℂ) - (muTilde : ℂ) * (γ : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) * v -
        1 := rfl

@[simp, grind =]
theorem stuartLandauCubicReducedField_apply (muTilde sigmaTilde γ : ℝ) (v : ℂ) :
    stuartLandauCubicReducedField muTilde sigmaTilde γ v =
      (muTilde : ℂ) * (1 - ((‖v‖ ^ 2 : ℝ) : ℂ)) * v +
        Complex.I * ((sigmaTilde : ℂ) - (muTilde : ℂ) * (γ : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) * v - 1 :=
  rfl

/-- At `γ = 0`, `stuartLandauCubicReducedField` coincides with `stuartLandauFreqReducedField`. -/
theorem stuartLandauCubicReducedField_zero_gamma (muTilde sigmaTilde : ℝ) (v : ℂ) :
    stuartLandauCubicReducedField muTilde sigmaTilde 0 v =
      stuartLandauFreqReducedField muTilde sigmaTilde v := by
  rw [stuartLandauCubicReducedField_apply, stuartLandauFreqReducedField_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]; ring

/-- Reduced planar real ODE vector field on `ℝ × ℝ`: `(v_R, v_I) ↦ (μ̃ (1 - |v|^2) v_R - (σ̃ - μ̃
γ |v|^2) v_I - 1,` `μ̃ (1 - |v|^2) v_I + (σ̃ - μ̃ γ |v|^2) v_R)`. -/
def stuartLandauCubicPlanarField (muTilde sigmaTilde γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.1 -
     (sigmaTilde - muTilde * γ * (p.1 ^ 2 + p.2 ^ 2)) * p.2 - 1,
   muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.2 +
     (sigmaTilde - muTilde * γ * (p.1 ^ 2 + p.2 ^ 2)) * p.1)

theorem stuartLandauCubicPlanarField_def (muTilde sigmaTilde γ : ℝ) (p : ℝ × ℝ) :
    stuartLandauCubicPlanarField muTilde sigmaTilde γ p =
      (muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.1 -
         (sigmaTilde - muTilde * γ * (p.1 ^ 2 + p.2 ^ 2)) * p.2 - 1,
       muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.2 +
         (sigmaTilde - muTilde * γ * (p.1 ^ 2 + p.2 ^ 2)) * p.1) := rfl

@[simp, grind =]
theorem stuartLandauCubicPlanarField_apply (muTilde sigmaTilde γ vR vI : ℝ) :
    stuartLandauCubicPlanarField muTilde sigmaTilde γ (vR, vI) =
      (muTilde * (1 - (vR ^ 2 + vI ^ 2)) * vR -
         (sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) * vI - 1,
       muTilde * (1 - (vR ^ 2 + vI ^ 2)) * vI +
         (sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) * vR) := rfl

/-- At `γ = 0`, `stuartLandauCubicPlanarField` coincides with `stuartLandauFreqPlanarField`. -/
@[simp, grind =] theorem stuartLandauCubicPlanarField_zero_gamma (muTilde sigmaTilde : ℝ)
    (p : ℝ × ℝ) :
    stuartLandauCubicPlanarField muTilde sigmaTilde 0 p =
      stuartLandauFreqPlanarField muTilde sigmaTilde p := by
  rw [stuartLandauCubicPlanarField_def, stuartLandauFreqPlanarField_def]
  simp only [mul_zero, zero_mul, sub_zero]

/-- Exact identification of `stuartLandauCubicReducedField` with `stuartLandauCubicPlanarField`
via `Complex.equivRealProdCLM`. -/
theorem stuartLandauCubicPlanarField_conj_equivRealProd (muTilde sigmaTilde γ : ℝ) (v : ℂ) :
    Complex.equivRealProdCLM (stuartLandauCubicReducedField muTilde sigmaTilde γ v) =
      stuartLandauCubicPlanarField muTilde sigmaTilde γ (Complex.equivRealProdCLM v) := by
  rw [stuartLandauCubicReducedField_apply, complex_norm_sq_eq_re_im_sq]
  ext <;> simp only [Complex.equivRealProdCLM_apply, stuartLandauCubicPlanarField_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im] <;> ring

/-- `stuartLandauCubicPlanarField muTilde sigmaTilde γ` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_stuartLandauCubicPlanarField (muTilde sigmaTilde γ : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauCubicPlanarField muTilde sigmaTilde γ) := by
  have hbase := contDiff_planarCubicPoly muTilde muTilde sigmaTilde (muTilde * γ)
  have hfun : stuartLandauCubicPlanarField muTilde sigmaTilde γ = fun p : ℝ × ℝ ↦
      ((muTilde - muTilde * (p.1 ^ 2 + p.2 ^ 2)) * p.1 -
         (sigmaTilde - muTilde * γ * (p.1 ^ 2 + p.2 ^ 2)) * p.2,
       (muTilde - muTilde * (p.1 ^ 2 + p.2 ^ 2)) * p.2 +
         (sigmaTilde - muTilde * γ * (p.1 ^ 2 + p.2 ^ 2)) * p.1) - (1, 0) := by
    funext p; ext <;> simp only [stuartLandauCubicPlanarField_def, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  rw [hfun]; exact hbase.sub (contDiff_const (c := ((1 : ℝ), (0 : ℝ))))

/-- `stuartLandauCubicPlanarField muTilde sigmaTilde γ` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_stuartLandauCubicPlanarField (muTilde sigmaTilde γ : ℝ) :
    LocallyLipschitzOn univ (stuartLandauCubicPlanarField muTilde sigmaTilde γ) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := ((contDiff_stuartLandauCubicPlanarField muTilde sigmaTilde γ).of_le
    le_top).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Global forward ODE existence, uniqueness, and Euclidean disk trapping for
`stuartLandauCubicPlanarField muTilde sigmaTilde γ` when `0 < muTilde`. -/
theorem existsUnique_globalForwardODESol_stuartLandauCubicPlanarField {muTilde : ℝ}
    (hmu : 0 < muTilde) (sigmaTilde γ : ℝ) (p₀ : ℝ × ℝ) :
    let R : ℝ := 1 + 1 / muTilde
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (stuartLandauCubicPlanarField muTilde sigmaTilde γ) univ p₀ p ∧
      (∀ t ≥ 0, (p t).1 ^ 2 + (p t).2 ^ 2 ≤ max (R ^ 2) (p₀.1 ^ 2 + p₀.2 ^ 2)) ∧
      ∀ q : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (stuartLandauCubicPlanarField muTilde sigmaTilde γ) univ p₀ q →
        EqOn q p (Ici 0) := by
  intro R
  refine existsUnique_globalForwardODESol_of_planar_dot_nonpos
    (locallyLipschitzOn_stuartLandauCubicPlanarField muTilde sigmaTilde γ)
    (by dsimp [R]; positivity) (fun p hp ↦ ?_) p₀
  have hdot : p.1 * (stuartLandauCubicPlanarField muTilde sigmaTilde γ p).1 +
      p.2 * (stuartLandauCubicPlanarField muTilde sigmaTilde γ p).2 =
      muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) - p.1 := by
    rw [stuartLandauCubicPlanarField_def]; ring
  rw [hdot]
  have hR_ge1 : (1 : ℝ) ≤ R := by dsimp [R]; linarith [div_pos one_pos hmu]
  have hr2_ge1 : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith
  have hp1_le : -p.1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg (p.1 + 1), sq_nonneg p.2]
  have hdiff : 1 / muTilde ≤ p.1 ^ 2 + p.2 ^ 2 - 1 := by
    have hR2 : 1 + 2 / muTilde ≤ R ^ 2 := by
      have : 0 ≤ (1 / muTilde) ^ 2 := sq_nonneg _
      have hsq : R ^ 2 = 1 + 2 / muTilde + (1 / muTilde) ^ 2 := by dsimp [R]; ring
      linarith
    nlinarith [div_pos one_pos hmu]
  have hmul : 1 ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) := by
    calc (1 : ℝ) = muTilde * (1 / muTilde) := by field_simp [hmu.ne']
      _ ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) := mul_le_mul_of_nonneg_left hdiff hmu.le
  nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2) hmul]

private lemma coRotField_rescaled_eq {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (σ γ : ℝ) (v : ℂ) :
    let c : ℝ := lam * Real.sqrt (μ / (μ + ε))
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    stuartLandauCubicCoRotField μ σ ε lam γ ((Real.sqrt (μ + ε) : ℂ) * v) =
      ((Real.sqrt (μ + ε) * c : ℝ) : ℂ) *
        stuartLandauCubicReducedField muTilde sigmaTilde γ v := by
  intro c muTilde sigmaTilde
  have hnorm : ‖(Real.sqrt (μ + ε) : ℂ) * v‖ ^ 2 = (μ + ε) * ‖v‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hsum.le]
  have hs_ne : Real.sqrt (μ + ε) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
  have hμ_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hdiv : Real.sqrt (μ / (μ + ε)) = Real.sqrt μ / Real.sqrt (μ + ε) := Real.sqrt_div hμ.le _
  have hdiv2 : Real.sqrt ((μ + ε) / μ) = Real.sqrt (μ + ε) / Real.sqrt μ := Real.sqrt_div hsum.le _
  rw [stuartLandauCubicCoRotField_apply, stuartLandauCubicReducedField_apply, hnorm]
  simp only [c, muTilde, sigmaTilde, hdiv, hdiv2]
  have hsq_sum : Real.sqrt (μ + ε) ^ 2 = μ + ε := Real.sq_sqrt hsum.le
  have hsq_mu : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  push_cast; field_simp [hs_ne, hμ_ne, hlam.ne']; ring

/-- Exact equivalence between `stuartLandauCubicCoRotField` and `stuartLandauCubicReducedField`
under `\eqref{eq:gamma_redef}` (`μ > 0`, `μ + ε > 0`, `lam > 0`). -/
theorem hasDerivAt_stuartLandauCubic_reduction_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ γ : ℝ) {v : ℝ → ℂ} {t : ℝ} :
    let c : ℝ := lam * Real.sqrt (μ / (μ + ε))
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt (μ + ε) : ℂ) * v (c * s))
        (stuartLandauCubicCoRotField μ σ ε lam γ ((Real.sqrt (μ + ε) : ℂ) * v (c * t))) t ↔
      HasDerivAt v (stuartLandauCubicReducedField muTilde sigmaTilde γ (v (c * t))) (c * t) := by
  intro c muTilde sigmaTilde
  have hc_pos : 0 < c := mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ hsum))
  have hs_ne : (Real.sqrt (μ + ε) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsum).ne'
  rw [coRotField_rescaled_eq hμ hsum hlam σ γ (v (c * t))]
  have htau : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
  constructor
  · intro h
    have hτ' : HasDerivAt (fun τ : ℝ ↦ τ / c) (1 / c) (c * t) := by
      simpa using (hasDerivAt_id (c * t)).div_const c
    have hcomp := h.scomp_of_eq (c * t) hτ' (mul_div_cancel_left₀ t hc_pos.ne').symm
    have hfun : (fun s : ℝ ↦ (Real.sqrt (μ + ε) : ℂ) * v (c * s)) ∘ (fun τ : ℝ ↦ τ / c) =
        fun τ ↦ (Real.sqrt (μ + ε) : ℂ) * v τ := by ext τ; simp [mul_div_cancel₀ _ hc_pos.ne']
    rw [hfun] at hcomp
    have hd2 := hcomp.const_mul ((Real.sqrt (μ + ε) : ℂ)⁻¹)
    have hclean : (fun τ ↦ (Real.sqrt (μ + ε) : ℂ)⁻¹ * ((Real.sqrt (μ + ε) : ℂ) * v τ)) = v := by
      ext τ; field_simp [hs_ne]
    rw [hclean] at hd2
    refine hd2.congr_deriv ?_
    change ((Real.sqrt (μ + ε) : ℂ)⁻¹ * ((1 / c) • (((Real.sqrt (μ + ε) * c : ℝ) : ℂ) *
      stuartLandauCubicReducedField muTilde sigmaTilde γ (v (c * t))))) = _
    simp only [Complex.real_smul]; rw [← mul_assoc, ← mul_assoc]
    have h1 : (Real.sqrt (μ + ε) : ℂ)⁻¹ * ((1 / c : ℝ) : ℂ) *
        ((Real.sqrt (μ + ε) * c : ℝ) : ℂ) = 1 := by push_cast; field_simp [hs_ne, hc_pos.ne']
    rw [h1, one_mul]
  · intro hv
    refine ((hv.const_mul (Real.sqrt (μ + ε) : ℂ)).scomp t htau).congr_deriv ?_
    change c • ((Real.sqrt (μ + ε) : ℂ) *
        stuartLandauCubicReducedField muTilde sigmaTilde γ (v (c * t))) =
      ((Real.sqrt (μ + ε) * c : ℝ) : ℂ) *
        stuartLandauCubicReducedField muTilde sigmaTilde γ (v (c * t))
    simp only [Complex.real_smul, ← mul_assoc]
    have h1 : (c : ℂ) * (Real.sqrt (μ + ε) : ℂ) = ((Real.sqrt (μ + ε) * c : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1]

private lemma scale_hasDerivWithinAt_cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → E} {d : ℝ} (hd : 0 < d) (hgh : ∀ x, h x = d • g x) {y : ℝ → E} {S T : Set ℝ}
    (hmaps : MapsTo (fun r ↦ r / d) S T) (hy : ∀ t ∈ T, HasDerivWithinAt y (h (y t)) T t)
    {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (fun r ↦ y (r / d)) (g (y (s / d))) S s := by
  have hd' : HasDerivWithinAt (fun r : ℝ ↦ r / d) (1 / d) S s := by
    simpa using (hasDerivWithinAt_id s S).div_const d
  refine ((hy _ (hmaps hs)).scomp s hd' hmaps).congr_deriv ?_
  change (1 / d) • h (y (s / d)) = g (y (s / d))
  rw [hgh _, smul_smul, one_div_mul_cancel hd.ne', one_smul]

private lemma isLyapunovStable_pos_smul_iff_cubic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (f : E → E) (x₀ : E) :
    IsLyapunovStable (fun x ↦ c • f x) x₀ ↔ IsLyapunovStable f x₀ := by
  have hfwd : ∀ (d : ℝ), 0 < d → ∀ g h : E → E, (∀ x, h x = d • g x) →
      IsLyapunovStable g x₀ → IsLyapunovStable h x₀ := fun d hd g h hgh ⟨hg0, hstab⟩ ↦ by
    refine ⟨by simp [hgh, hg0], fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε hε
    refine ⟨δ, hδ, fun T hT y hy h0 t ht ↦ ?_⟩
    let z : ℝ → E := fun s ↦ y (s / d)
    have hmaps : MapsTo (fun r : ℝ ↦ r / d) (Icc 0 (d * T)) (Icc 0 T) := fun r hr ↦
      ⟨div_nonneg hr.1 hd.le, (div_le_iff₀' hd).mpr hr.2⟩
    have hz : IsLocalForwardODESol g univ (z 0) (d * T) z :=
      ⟨mul_nonneg hd.le hT, rfl, fun _ _ ↦ mem_univ _,
        fun s hs ↦ scale_hasDerivWithinAt_cubic hd hgh hmaps (fun _ hr ↦ hy.hasDerivWithinAt hr) hs⟩
    simpa [z, mul_div_cancel_left₀ t hd.ne'] using hδ_stab (d * T) (mul_nonneg hd.le hT) z hz
      (by simpa [z] using h0) (d * t) ⟨mul_nonneg hd.le ht.1, mul_le_mul_of_nonneg_left ht.2 hd.le⟩
  exact ⟨hfwd c⁻¹ (inv_pos.mpr hc) _ f (fun x ↦ by rw [inv_smul_smul₀ hc.ne']),
    hfwd c hc f _ (fun _ ↦ rfl)⟩

private lemma isLocallyAsymptoticallyStable_pos_smul_iff_cubic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (f : E → E) (x₀ : E) :
    IsLocallyAsymptoticallyStable (fun x ↦ c • f x) x₀ ↔ IsLocallyAsymptoticallyStable f x₀ := by
  have hfwd : ∀ (d : ℝ), 0 < d → ∀ g h : E → E, (∀ x, h x = d • g x) →
      IsLocallyAsymptoticallyStable g x₀ → IsLocallyAsymptoticallyStable h x₀ :=
    fun d hd g h hgh ⟨hg_stab, δ, hδ, hattr⟩ ↦ by
      have hh_stab : IsLyapunovStable h x₀ := by
        rw [show h = fun x ↦ d • g x from funext hgh]
        exact (isLyapunovStable_pos_smul_iff_cubic hd g x₀).mpr hg_stab
      refine ⟨hh_stab, δ, hδ, fun y hy h0 ↦ ?_⟩
      let z : ℝ → E := fun s ↦ y (s / d)
      have hmaps : MapsTo (fun r : ℝ ↦ r / d) (Ici 0) (Ici 0) := fun r hr ↦ div_nonneg hr hd.le
      have hz : IsGlobalForwardODESol g univ (z 0) z :=
        ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦
          scale_hasDerivWithinAt_cubic hd hgh hmaps (fun _ hr ↦ hy.hasDerivWithinAt hr) hs⟩
      exact ((hattr z hz (by simpa [z] using h0)).comp (tendsto_id.const_mul_atTop hd)).congr
        fun t ↦ by simp [z, mul_div_cancel_left₀ t hd.ne']
  exact ⟨hfwd c⁻¹ (inv_pos.mpr hc) _ f (fun x ↦ by rw [inv_smul_smul₀ hc.ne']),
    hfwd c hc f _ (fun _ ↦ rfl)⟩

private noncomputable def cubicScaleCLE {s : ℝ} (hs : 0 < s) : ℂ ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun w ↦ (s⁻¹ * w.re, s⁻¹ * w.im)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun r w ↦ by ext <;> simp <;> ring
      cont := by fun_prop }
    { toFun := fun p ↦ (s : ℂ) * Complex.equivRealProdCLM.symm p
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun r p ↦ by simp [Complex.real_smul]; ring
      cont := by fun_prop }
    (fun w ↦ by apply Complex.ext <;> simp [hs.ne']) (fun p ↦ by ext <;> simp [hs.ne'])

private lemma cubicScaleCLE_mul {s : ℝ} (hs : 0 < s) (v : ℂ) :
    cubicScaleCLE hs ((s : ℂ) * v) = (v.re, v.im) := by
  change (s⁻¹ * ((s : ℂ) * v).re, s⁻¹ * ((s : ℂ) * v).im) = (v.re, v.im)
  ext <;> simp [hs.ne']

private lemma coRotField_conj_cubicScaleCLE {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (σ γ : ℝ) :
    let s : ℝ := Real.sqrt (μ + ε)
    let hs : 0 < s := Real.sqrt_pos.mpr hsum
    let c : ℝ := lam * Real.sqrt (μ / (μ + ε))
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    (fun p : ℝ × ℝ ↦
        cubicScaleCLE hs (stuartLandauCubicCoRotField μ σ ε lam γ ((cubicScaleCLE hs).symm p))) =
      fun p : ℝ × ℝ ↦ c • stuartLandauCubicPlanarField muTilde sigmaTilde γ p := by
  intro s hs c muTilde sigmaTilde; ext p
  · change s⁻¹ * (stuartLandauCubicCoRotField μ σ ε lam γ
        ((s : ℂ) * Complex.equivRealProdCLM.symm p)).re =
      c * (stuartLandauCubicPlanarField muTilde sigmaTilde γ p).1
    rw [coRotField_rescaled_eq hμ hsum hlam σ γ (Complex.equivRealProdCLM.symm p),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre := congrArg Prod.fst (stuartLandauCubicPlanarField_conj_equivRealProd
      muTilde sigmaTilde γ (Complex.equivRealProdCLM.symm p))
    simp only [Complex.equivRealProdCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at hre
    rw [hre]; field_simp [hs.ne']; ring
  · change s⁻¹ * (stuartLandauCubicCoRotField μ σ ε lam γ
        ((s : ℂ) * Complex.equivRealProdCLM.symm p)).im =
      c * (stuartLandauCubicPlanarField muTilde sigmaTilde γ p).2
    rw [coRotField_rescaled_eq hμ hsum hlam σ γ (Complex.equivRealProdCLM.symm p),
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have him := congrArg Prod.snd (stuartLandauCubicPlanarField_conj_equivRealProd
      muTilde sigmaTilde γ (Complex.equivRealProdCLM.symm p))
    simp only [Complex.equivRealProdCLM_apply, ContinuousLinearEquiv.apply_symm_apply] at him
    rw [him]; field_simp [hs.ne']; ring

/-- Exact preservation of Lyapunov stability between the co-rotating ODE and the reduced planar
ODE under `\eqref{eq:gamma_redef}` (`μ > 0`, `μ + ε > 0`, `lam > 0`). -/
theorem isLyapunovStable_stuartLandauCubicCoRot_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ γ : ℝ) (v : ℂ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    IsLyapunovStable (stuartLandauCubicCoRotField μ σ ε lam γ)
        ((Real.sqrt (μ + ε) : ℂ) * v) ↔
      IsLyapunovStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) (v.re, v.im) := by
  intro muTilde sigmaTilde
  have hs := Real.sqrt_pos.mpr hsum; have hc := mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ hsum))
  have h1 := isLyapunovStable_conj_iff (cubicScaleCLE hs)
    (stuartLandauCubicCoRotField μ σ ε lam γ) ((Real.sqrt (μ + ε) : ℂ) * v)
  rw [coRotField_conj_cubicScaleCLE hμ hsum hlam σ γ, cubicScaleCLE_mul hs v] at h1
  rw [← h1, isLyapunovStable_pos_smul_iff_cubic hc]

/-- Exact preservation of local asymptotic stability between the co-rotating ODE and the reduced
planar ODE under `\eqref{eq:gamma_redef}` (`μ > 0`, `μ + ε > 0`, `lam > 0`). -/
theorem isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) (σ γ : ℝ) (v : ℂ) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotField μ σ ε lam γ)
        ((Real.sqrt (μ + ε) : ℂ) * v) ↔
      IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ)
        (v.re, v.im) := by
  intro muTilde sigmaTilde
  have hs := Real.sqrt_pos.mpr hsum; have hc := mul_pos hlam (Real.sqrt_pos.mpr (div_pos hμ hsum))
  have h1 := isLocallyAsymptoticallyStable_conj_iff (cubicScaleCLE hs)
    (stuartLandauCubicCoRotField μ σ ε lam γ) ((Real.sqrt (μ + ε) : ℂ) * v)
  rw [coRotField_conj_cubicScaleCLE hμ hsum hlam σ γ, cubicScaleCLE_mul hs v] at h1
  rw [← h1, isLocallyAsymptoticallyStable_pos_smul_iff_cubic hc]

end StuartLandauCubicReduction

/-! ### 2. Section 4.3 & Appendix D — Equilibria, Slanted Ellipses, and Jacobians -/

section StuartLandauCubicEquilibriaAndJacobians

/-- Explicit equilibrium coordinates for `\eqref{eq:gamma_vrvi}` as a function of `x = |v|^2`. -/
noncomputable def stuartLandauCubicEqParam (muTilde sigmaTilde γ x : ℝ) : ℝ × ℝ :=
  (muTilde * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2),
   -(sigmaTilde - muTilde * γ * x) /
     (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2))

theorem stuartLandauCubicEqParam_def (muTilde sigmaTilde γ x : ℝ) :
    stuartLandauCubicEqParam muTilde sigmaTilde γ x =
      (muTilde * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2),
       -(sigmaTilde - muTilde * γ * x) /
         (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2)) := rfl

@[simp, grind =]
theorem stuartLandauCubicEqParam_fst (muTilde sigmaTilde γ x : ℝ) :
    (stuartLandauCubicEqParam muTilde sigmaTilde γ x).1 =
      muTilde * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) := rfl

@[simp, grind =]
theorem stuartLandauCubicEqParam_snd (muTilde sigmaTilde γ x : ℝ) :
    (stuartLandauCubicEqParam muTilde sigmaTilde γ x).2 =
      -(sigmaTilde - muTilde * γ * x) /
        (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) := rfl

/-- Complete algebraic characterization of equilibria of `\eqref{eq:gamma_vrvi}` via
`\eqref{eq:gamma_v2}` and `stuartLandauCubicEqParam`. -/
theorem stuartLandauCubicPlanarField_eq_zero_iff (muTilde sigmaTilde γ : ℝ) (p : ℝ × ℝ) :
    stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ↔
      let x := p.1 ^ 2 + p.2 ^ 2
      x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) = 1 ∧
      p = stuartLandauCubicEqParam muTilde sigmaTilde γ x := by
  rcases p with ⟨vR, vI⟩; dsimp only
  set x := vR ^ 2 + vI ^ 2; set S := sigmaTilde - muTilde * γ * x
  set D := muTilde ^ 2 * (1 - x) ^ 2 + S ^ 2
  rw [stuartLandauCubicPlanarField_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hD_eq : x * D = 1 := by
      have hsq := congrArg (· ^ 2) (by linarith : muTilde * (1 - x) * vR - S * vI = 1)
      have hsq2 := congrArg (· ^ 2) (by linarith : muTilde * (1 - x) * vI + S * vR = 0)
      dsimp only [D, x, S] at *; linear_combination hsq + hsq2
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hD_eq]; exact one_ne_zero)
    have hvR : D * vR = muTilde * (1 - x) := by
      dsimp only [D, S] at *; linear_combination muTilde * (1 - x) * h1 + S * h2
    have hvI : D * vI = -S := by
      dsimp only [D, S] at *; linear_combination muTilde * (1 - x) * h2 - S * h1
    exact ⟨hD_eq, Prod.ext
      (by rw [stuartLandauCubicEqParam_fst, ← hvR, mul_div_cancel_left₀ _ hD_ne])
      (by rw [stuartLandauCubicEqParam_snd, ← hvI, mul_div_cancel_left₀ _ hD_ne])⟩
  · rintro ⟨hD_eq, hp⟩
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hD_eq]; exact one_ne_zero)
    have h1' := congrArg Prod.fst hp; have h2' := congrArg Prod.snd hp
    simp only [stuartLandauCubicEqParam_fst, stuartLandauCubicEqParam_snd] at h1' h2'
    have hsum_sq : (muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2 = x := by
      have hq : (muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2 = 1 / D := by
        calc (muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2
            = ((muTilde * (1 - x)) ^ 2 + (-S) ^ 2) / D ^ 2 := by rw [div_pow, div_pow, add_div]
          _ = D / D ^ 2 := by congr 1; dsimp [D]; ring
          _ = 1 / D := by field_simp [hD_ne]
      rw [hq]; field_simp [hD_ne]; linarith [hD_eq]
    rw [h1', h2']
    change muTilde * (1 - ((muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2)) *
        (muTilde * (1 - x) / D) - (sigmaTilde - muTilde * γ *
        ((muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2)) * (-S / D) - 1 = 0 ∧
      muTilde * (1 - ((muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2)) * (-S / D) +
      (sigmaTilde - muTilde * γ * ((muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2)) *
        (muTilde * (1 - x) / D) = 0
    rw [hsum_sq]; constructor <;> · field_simp [hD_ne]; dsimp [D, S]; ring

/-- Inverse correspondence from positive roots `x` of `\eqref{eq:gamma_v2}` to actual equilibria
`stuartLandauCubicEqParam μ̃ σ̃ γ x` of squared amplitude `x`. -/
theorem stuartLandauCubicEqParam_is_eq_of_ellipse {muTilde sigmaTilde γ x : ℝ}
    (hx_eq : x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) = 1) :
    stuartLandauCubicPlanarField muTilde sigmaTilde γ
        (stuartLandauCubicEqParam muTilde sigmaTilde γ x) = 0 ∧
      (stuartLandauCubicEqParam muTilde sigmaTilde γ x).1 ^ 2 +
        (stuartLandauCubicEqParam muTilde sigmaTilde γ x).2 ^ 2 = x := by
  set S := sigmaTilde - muTilde * γ * x; set D := muTilde ^ 2 * (1 - x) ^ 2 + S ^ 2
  have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hx_eq]; exact one_ne_zero)
  have hnorm : (stuartLandauCubicEqParam muTilde sigmaTilde γ x).1 ^ 2 +
      (stuartLandauCubicEqParam muTilde sigmaTilde γ x).2 ^ 2 = x := by
    simp only [stuartLandauCubicEqParam_fst, stuartLandauCubicEqParam_snd]
    have hq : (muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2 = 1 / D := by
      calc (muTilde * (1 - x) / D) ^ 2 + (-S / D) ^ 2
          = ((muTilde * (1 - x)) ^ 2 + (-S) ^ 2) / D ^ 2 := by rw [div_pow, div_pow, add_div]
        _ = D / D ^ 2 := by congr 1; dsimp [D]; ring
        _ = 1 / D := by field_simp [hD_ne]
    rw [hq]; field_simp [hD_ne]; linarith
  refine ⟨(stuartLandauCubicPlanarField_eq_zero_iff _ _ _ _).mpr ?_, hnorm⟩
  rw [hnorm]; exact ⟨hx_eq, rfl⟩

/-- Existence of at least one equilibrium of `stuartLandauCubicPlanarField muTilde sigmaTilde γ`
for all `0 < muTilde`, `sigmaTilde`, and `γ`, proved via the intermediate value theorem on `x
↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) = 1`. -/
theorem exists_equilibrium_stuartLandauCubicPlanarField {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde γ : ℝ) :
    ∃ p : ℝ × ℝ, stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      0 < p.1 ^ 2 + p.2 ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2)
  let X : ℝ := 2 + 1 / muTilde
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hF_cont : ContinuousOn F (Icc 0 X) :=
    (continuous_id.mul ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).add
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2))).continuousOn
  have hFX : 1 ≤ F X := by
    have hsq : 1 ≤ muTilde ^ 2 * (1 - X) ^ 2 := by
      have : muTilde * (X - 1) = muTilde + 1 := by dsimp [X]; field_simp [hmu.ne']; ring
      nlinarith [show muTilde ^ 2 * (1 - X) ^ 2 = (muTilde * (X - 1)) ^ 2 by ring]
    have hX2 : 2 ≤ X := by dsimp [X]; linarith [div_pos one_pos hmu]
    dsimp [F]; nlinarith [sq_nonneg (sigmaTilde - muTilde * γ * X)]
  obtain ⟨x, _, hx_eq⟩ := intermediate_value_Icc hX hF_cont ⟨by simp [F], hFX⟩
  obtain ⟨hp, hnorm⟩ := stuartLandauCubicEqParam_is_eq_of_ellipse hx_eq
  have hx_pos : 0 < x := by
    by_contra hle; push Not at hle
    exact absurd hx_eq (ne_of_lt (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg hle (by positivity)) zero_lt_one))
  exact ⟨stuartLandauCubicEqParam muTilde sigmaTilde γ x, hp, by rwa [hnorm]⟩

/-- Degenerate `|v|^2 = 1` parallel lines: an equilibrium `p` has `|p|^2 = 1` if and only if `(σ̃
- μ̃ γ = 1 ∧ p = (0, -1)) ∨ (σ̃ - μ̃ γ = -1 ∧ p = (0, 1))`. -/
theorem stuartLandauCubicPlanarField_norm_sq_eq_one_iff (muTilde sigmaTilde γ : ℝ) (p : ℝ × ℝ) :
    (p.1 ^ 2 + p.2 ^ 2 = 1 ∧ stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0) ↔
      (sigmaTilde - muTilde * γ = 1 ∧ p = (0, -1)) ∨
      (sigmaTilde - muTilde * γ = -1 ∧ p = (0, 1)) := by
  constructor
  · rintro ⟨hx, heq⟩
    obtain ⟨hD, hp⟩ := (stuartLandauCubicPlanarField_eq_zero_iff muTilde sigmaTilde γ p).mp heq
    rw [hx] at hD hp
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, one_mul,
      mul_one, sq_eq_one_iff] at hD
    rcases hD with h1 | hneg
    · exact Or.inl ⟨h1, by simpa [stuartLandauCubicEqParam_def, h1] using hp⟩
    · exact Or.inr ⟨hneg, by simpa [stuartLandauCubicEqParam_def, hneg] using hp⟩
  · rintro (⟨h1, rfl⟩ | ⟨hneg, rfl⟩)
    · exact ⟨by norm_num, by rw [stuartLandauCubicPlanarField_apply]; ext <;> simp; nlinarith⟩
    · exact ⟨by norm_num, by rw [stuartLandauCubicPlanarField_apply]; ext <;> simp; nlinarith⟩

/-- Parallel lines characterization `|v|^2 = 1 ↔ |σ̃ - μ̃ γ| = 1`. -/
theorem exists_eq_norm_sq_eq_one_iff_abs_eq_one (muTilde sigmaTilde γ : ℝ) :
    (∃ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
        stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0) ↔
      |sigmaTilde - muTilde * γ| = 1 := by
  constructor
  · rintro ⟨p, hx, heq⟩
    rcases (stuartLandauCubicPlanarField_norm_sq_eq_one_iff muTilde sigmaTilde γ p).mp
        ⟨hx, heq⟩ with ⟨h1, _⟩ | ⟨hneg, _⟩ <;> [rw [h1, abs_one]; rw [hneg, abs_neg, abs_one]]
  · intro habs
    rcases abs_eq zero_le_one |>.mp habs with h1 | hneg
    · exact ⟨(0, -1), (stuartLandauCubicPlanarField_norm_sq_eq_one_iff muTilde sigmaTilde γ
        (0, -1)).mpr (Or.inl ⟨h1, rfl⟩)⟩
    · exact ⟨(0, 1), (stuartLandauCubicPlanarField_norm_sq_eq_one_iff muTilde sigmaTilde γ
        (0, 1)).mpr (Or.inr ⟨hneg, rfl⟩)⟩

/-- Repaired slanted-ellipse symmetric matrix` entry). -/
def stuartLandauCubicEllipseMatrix (x γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then x else -γ * x ^ 2)
    else (if j = 0 then -γ * x ^ 2 else (1 - x) ^ 2 * x + γ ^ 2 * x ^ 3)

theorem stuartLandauCubicEllipseMatrix_def (x γ : ℝ) :
    stuartLandauCubicEllipseMatrix x γ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then x else -γ * x ^ 2)
        else (if j = 0 then -γ * x ^ 2 else (1 - x) ^ 2 * x + γ ^ 2 * x ^ 3) := rfl

@[simp, grind =] theorem stuartLandauCubicEllipseMatrix_apply_00 (x γ : ℝ) :
    stuartLandauCubicEllipseMatrix x γ 0 0 = x := rfl
@[simp, grind =] theorem stuartLandauCubicEllipseMatrix_apply_01 (x γ : ℝ) :
    stuartLandauCubicEllipseMatrix x γ 0 1 = -γ * x ^ 2 := rfl
@[simp, grind =] theorem stuartLandauCubicEllipseMatrix_apply_10 (x γ : ℝ) :
    stuartLandauCubicEllipseMatrix x γ 1 0 = -γ * x ^ 2 := rfl
@[simp, grind =] theorem stuartLandauCubicEllipseMatrix_apply_11 (x γ : ℝ) :
    stuartLandauCubicEllipseMatrix x γ 1 1 = (1 - x) ^ 2 * x + γ ^ 2 * x ^ 3 := rfl

/-- Determinant of `stuartLandauCubicEllipseMatrix x γ`: `x ^ 2 * (1 - x) ^ 2`. -/
@[simp, grind =] theorem stuartLandauCubicEllipseMatrix_det (x γ : ℝ) :
    (stuartLandauCubicEllipseMatrix x γ).det = x ^ 2 * (1 - x) ^ 2 := by
  simp only [Matrix.det_fin_two, stuartLandauCubicEllipseMatrix_apply_00,
    stuartLandauCubicEllipseMatrix_apply_01, stuartLandauCubicEllipseMatrix_apply_10,
    stuartLandauCubicEllipseMatrix_apply_11]; ring

/-- Quadratic form identity for `stuartLandauCubicEllipseMatrix`: `(σ̃, μ̃) M(x, γ) (σ̃, μ̃)ᵀ = x
* (μ̃^2 (1 - x)^2 + (σ̃ - μ̃ γ x)^2)` (hence `= 1` along any equilibrium). -/
theorem stuartLandauCubicEllipseMatrix_quadForm (muTilde sigmaTilde γ x : ℝ) :
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then sigmaTilde else muTilde
    w ⬝ᵥ (stuartLandauCubicEllipseMatrix x γ *ᵥ w) =
      x * (muTilde ^ 2 * (1 - x) ^ 2 + (sigmaTilde - muTilde * γ * x) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
    stuartLandauCubicEllipseMatrix_apply_00, stuartLandauCubicEllipseMatrix_apply_01,
    stuartLandauCubicEllipseMatrix_apply_10, stuartLandauCubicEllipseMatrix_apply_11]; ring

/-- `stuartLandauCubicEllipseMatrix x γ` is positive definite whenever `0 < x` and `x ≠ 1`. -/
theorem stuartLandauCubicEllipseMatrix_posDef {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) (γ : ℝ) :
    (stuartLandauCubicEllipseMatrix x γ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : w ⬝ᵥ (stuartLandauCubicEllipseMatrix x γ *ᵥ w) =
        x * ((w 1) ^ 2 * (1 - x) ^ 2 + (w 0 - w 1 * γ * x) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        stuartLandauCubicEllipseMatrix_apply_00, stuartLandauCubicEllipseMatrix_apply_01,
        stuartLandauCubicEllipseMatrix_apply_10, stuartLandauCubicEllipseMatrix_apply_11]
      ring
    rw [star_trivial, hquad]
    refine mul_pos hx ?_
    have h1x : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx1))
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hw1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Fin.isValue,
        sub_zero, zero_add, gt_iff_lt]
      exact sq_pos_of_ne_zero hw0
    · have hw1_sq : 0 < (w 1) ^ 2 := sq_pos_of_ne_zero hw1
      nlinarith [mul_pos hw1_sq h1x, sq_nonneg (w 0 - w 1 * γ * x)]

/-- Concrete counterexample: with the printed `(2, 2)` entry `(1 - x)^2 x + γ x^3` (instead of `+
γ^2 x^3`), at the equilibrium `(μ̃, σ̃, γ) = (1, 0, -1)`, `p = (0, -1)` (`x = 1`), the
quadratic form evaluates to `-1 ≠ 1`; moreover, at `(x, γ) = (2, -1)` (`0 < x`, `x ≠ 1`), the
printed matrix has determinant `-28 < 0` and fails positive-definiteness. -/
theorem stuartLandauCubicEllipseMatrix_typo_counterexample :
    let M_printed : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x γ ↦ Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then x else -γ * x ^ 2)
      else (if j = 0 then -γ * x ^ 2 else (1 - x) ^ 2 * x + γ * x ^ 3)
    let w₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    (stuartLandauCubicPlanarField 1 0 (-1) (0, -1) = 0 ∧
      w₁ ⬝ᵥ (stuartLandauCubicEllipseMatrix 1 (-1) *ᵥ w₁) = 1 ∧
      w₁ ⬝ᵥ (M_printed 1 (-1) *ᵥ w₁) = -1) ∧
    (0 < (2 : ℝ) ∧ (2 : ℝ) ≠ 1 ∧ (M_printed 2 (-1)).det = -28 ∧
      w₁ ⬝ᵥ (M_printed 2 (-1) *ᵥ w₁) < 0) := by
  intro M_printed w₁
  refine ⟨⟨?_, ?_, ?_⟩, by norm_num, by norm_num, ?_, ?_⟩
  · rw [stuartLandauCubicPlanarField_apply]; ext <;> norm_num
  · rw [stuartLandauCubicEllipseMatrix_quadForm]; norm_num
  · simp [M_printed, w₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · simp [M_printed, Matrix.det_fin_two]; norm_num
  · simp [M_printed, w₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num

/-- Jacobian matrix of `stuartLandauCubicPlanarField μ̃ σ̃ γ` at `(vR, vI)`. -/
def stuartLandauCubicJacobian (muTilde sigmaTilde γ vR vI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vR ^ 2 - γ * vR * vI)
       else -(sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) -
         2 * muTilde * (vR * vI - γ * vI ^ 2))
    else
      (if j = 0 then (sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) -
         2 * muTilde * (vR * vI + γ * vR ^ 2)
       else muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vI ^ 2 + γ * vR * vI))

theorem stuartLandauCubicJacobian_def (muTilde sigmaTilde γ vR vI : ℝ) :
    stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vR ^ 2 - γ * vR * vI)
           else -(sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) -
             2 * muTilde * (vR * vI - γ * vI ^ 2))
        else
          (if j = 0 then (sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) -
             2 * muTilde * (vR * vI + γ * vR ^ 2)
           else muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vI ^ 2 + γ * vR * vI)) := rfl

@[simp, grind =] theorem stuartLandauCubicJacobian_apply_00 (muTilde sigmaTilde γ vR vI : ℝ) :
    stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI 0 0 =
      muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vR ^ 2 - γ * vR * vI) := rfl
@[simp, grind =] theorem stuartLandauCubicJacobian_apply_01 (muTilde sigmaTilde γ vR vI : ℝ) :
    stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI 0 1 =
      -(sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vR * vI - γ * vI ^ 2) := rfl
@[simp, grind =] theorem stuartLandauCubicJacobian_apply_10 (muTilde sigmaTilde γ vR vI : ℝ) :
    stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI 1 0 =
      (sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vR * vI + γ * vR ^ 2) := rfl
@[simp, grind =] theorem stuartLandauCubicJacobian_apply_11 (muTilde sigmaTilde γ vR vI : ℝ) :
    stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI 1 1 =
      muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * (vI ^ 2 + γ * vR * vI) := rfl

private lemma hasFDerivAt_planarCubicPoly (a b c d : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦
      ((a - b * (q.1 ^ 2 + q.2 ^ 2)) * q.1 - (c - d * (q.1 ^ 2 + q.2 ^ 2)) * q.2,
       (a - b * (q.1 ^ 2 + q.2 ^ 2)) * q.2 + (c - d * (q.1 ^ 2 + q.2 ^ 2)) * q.1))
      (prodMatrixCLM (Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then (a - b * (p.1 ^ 2 + p.2 ^ 2)) - 2 * (b * p.1 ^ 2 - d * p.1 * p.2)
           else -(c - d * (p.1 ^ 2 + p.2 ^ 2)) - 2 * (b * p.1 * p.2 - d * p.2 ^ 2))
        else
          (if j = 0 then (c - d * (p.1 ^ 2 + p.2 ^ 2)) - 2 * (b * p.1 * p.2 + d * p.1 ^ 2)
           else (a - b * (p.1 ^ 2 + p.2 ^ 2)) - 2 * (b * p.2 ^ 2 + d * p.1 * p.2)))) p := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (a - b * (q.1 ^ 2 + q.2 ^ 2)) * q.1 - (c - d * (q.1 ^ 2 + q.2 ^ 2)) * q.2)
      (((a - b * (p.1 ^ 2 + p.2 ^ 2)) - 2 * (b * p.1 ^ 2 - d * p.1 * p.2)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + (-(c - d * (p.1 ^ 2 + p.2 ^ 2)) -
        2 * (b * p.1 * p.2 - d * p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [show (fun q : ℝ × ℝ ↦ (a - b * (q.1 ^ 2 + q.2 ^ 2)) * q.1 -
        (c - d * (q.1 ^ 2 + q.2 ^ 2)) * q.2) = fun q : ℝ × ℝ ↦ a * q.1 -
        b * (q.1 * q.1 * q.1) - b * (q.2 * q.2 * q.1) - c * q.2 + d * (q.1 * q.1 * q.2) +
        d * (q.2 * q.2 * q.2) by funext q; ring]
    exact ((((((hf.const_mul a).sub (((hf.fun_mul hf).fun_mul hf).const_mul b)).sub
      (((hs.fun_mul hs).fun_mul hf).const_mul b)).sub (hs.const_mul c)).add
      (((hf.fun_mul hf).fun_mul hs).const_mul d)).add
      (((hs.fun_mul hs).fun_mul hs).const_mul d)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (a - b * (q.1 ^ 2 + q.2 ^ 2)) * q.2 + (c - d * (q.1 ^ 2 + q.2 ^ 2)) * q.1)
      (((c - d * (p.1 ^ 2 + p.2 ^ 2)) - 2 * (b * p.1 * p.2 + d * p.1 ^ 2)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ + ((a - b * (p.1 ^ 2 + p.2 ^ 2)) -
        2 * (b * p.2 ^ 2 + d * p.1 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [show (fun q : ℝ × ℝ ↦ (a - b * (q.1 ^ 2 + q.2 ^ 2)) * q.2 +
        (c - d * (q.1 ^ 2 + q.2 ^ 2)) * q.1) = fun q : ℝ × ℝ ↦ a * q.2 -
        b * (q.1 * q.1 * q.2) - b * (q.2 * q.2 * q.2) + c * q.1 - d * (q.1 * q.1 * q.1) -
        d * (q.2 * q.2 * q.1) by funext q; ring]
    exact ((((((hs.const_mul a).sub (((hf.fun_mul hf).fun_mul hs).const_mul b)).sub
      (((hs.fun_mul hs).fun_mul hs).const_mul b)).add (hf.const_mul c)).sub
      (((hf.fun_mul hf).fun_mul hf).const_mul d)).sub
      (((hs.fun_mul hs).fun_mul hf).const_mul d)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_) <;>
    simp [prodMatrixCLM_apply]

/-- Exact Fréchet derivative of `stuartLandauCubicPlanarField muTilde sigmaTilde γ`. -/
theorem hasFDerivAt_stuartLandauCubicPlanarField (muTilde sigmaTilde γ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (stuartLandauCubicPlanarField muTilde sigmaTilde γ)
      (prodMatrixCLM (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2)) p := by
  have hbase := hasFDerivAt_planarCubicPoly muTilde muTilde sigmaTilde (muTilde * γ) p
  have hfun : stuartLandauCubicPlanarField muTilde sigmaTilde γ = fun q : ℝ × ℝ ↦
      ((muTilde - muTilde * (q.1 ^ 2 + q.2 ^ 2)) * q.1 -
         (sigmaTilde - muTilde * γ * (q.1 ^ 2 + q.2 ^ 2)) * q.2,
       (muTilde - muTilde * (q.1 ^ 2 + q.2 ^ 2)) * q.2 +
         (sigmaTilde - muTilde * γ * (q.1 ^ 2 + q.2 ^ 2)) * q.1) - (1, 0) := by
    funext q; ext <;> simp only [stuartLandauCubicPlanarField_def, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  rw [hfun]
  refine (hbase.sub_const (1, 0)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_)
  · simp [prodMatrixCLM_apply]; ring
  · simp [prodMatrixCLM_apply]; ring

/-- Determinant formula: `det J = μ̃^2 (1 - |v|^2)(1 - 3 |v|^2) + (σ̃ - μ̃ γ |v|^2)(σ̃ - 3 μ̃ γ
|v|^2)`. -/
@[simp, grind =]
theorem stuartLandauCubicJacobian_det (muTilde sigmaTilde γ vR vI : ℝ) :
    (stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI).det =
      muTilde ^ 2 * (1 - (vR ^ 2 + vI ^ 2)) * (1 - 3 * (vR ^ 2 + vI ^ 2)) +
        (sigmaTilde - muTilde * γ * (vR ^ 2 + vI ^ 2)) *
          (sigmaTilde - 3 * muTilde * γ * (vR ^ 2 + vI ^ 2)) := by
  simp only [Matrix.det_fin_two, stuartLandauCubicJacobian_apply_00,
    stuartLandauCubicJacobian_apply_01, stuartLandauCubicJacobian_apply_10,
    stuartLandauCubicJacobian_apply_11]; ring

/-- Trace formula: `tr J = 2 μ̃ (1 - 2 |v|^2)`. -/
@[simp, grind =]
theorem stuartLandauCubicJacobian_trace (muTilde sigmaTilde γ vR vI : ℝ) :
    (stuartLandauCubicJacobian muTilde sigmaTilde γ vR vI).trace =
      2 * muTilde * (1 - 2 * (vR ^ 2 + vI ^ 2)) := by
  simp only [Matrix.trace_fin_two, stuartLandauCubicJacobian_apply_00,
    stuartLandauCubicJacobian_apply_11]; ring

/-- Jacobian matrix of `stuartLandauCubicCoRotPlanarField` at `(uR, uI)`. -/
def stuartLandauCubicCoRotJacobian (μ σ ε γ uR uI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then (μ + ε - (uR ^ 2 + uI ^ 2)) - 2 * uR ^ 2 + 2 * γ * uR * uI
       else -2 * uR * uI - (σ - γ * (uR ^ 2 + uI ^ 2)) + 2 * γ * uI ^ 2)
    else
      (if j = 0 then (σ - γ * (uR ^ 2 + uI ^ 2)) - 2 * γ * uR ^ 2 - 2 * uR * uI
       else (μ + ε - (uR ^ 2 + uI ^ 2)) - 2 * uI ^ 2 - 2 * γ * uI * uR)

theorem stuartLandauCubicCoRotJacobian_def (μ σ ε γ uR uI : ℝ) :
    stuartLandauCubicCoRotJacobian μ σ ε γ uR uI =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then (μ + ε - (uR ^ 2 + uI ^ 2)) - 2 * uR ^ 2 + 2 * γ * uR * uI
           else -2 * uR * uI - (σ - γ * (uR ^ 2 + uI ^ 2)) + 2 * γ * uI ^ 2)
        else
          (if j = 0 then (σ - γ * (uR ^ 2 + uI ^ 2)) - 2 * γ * uR ^ 2 - 2 * uR * uI
           else (μ + ε - (uR ^ 2 + uI ^ 2)) - 2 * uI ^ 2 - 2 * γ * uI * uR) := rfl

@[simp, grind =] theorem stuartLandauCubicCoRotJacobian_apply_00 (μ σ ε γ uR uI : ℝ) :
    stuartLandauCubicCoRotJacobian μ σ ε γ uR uI 0 0 =
      (μ + ε - (uR ^ 2 + uI ^ 2)) - 2 * uR ^ 2 + 2 * γ * uR * uI := rfl
@[simp, grind =] theorem stuartLandauCubicCoRotJacobian_apply_01 (μ σ ε γ uR uI : ℝ) :
    stuartLandauCubicCoRotJacobian μ σ ε γ uR uI 0 1 =
      -2 * uR * uI - (σ - γ * (uR ^ 2 + uI ^ 2)) + 2 * γ * uI ^ 2 := rfl
@[simp, grind =] theorem stuartLandauCubicCoRotJacobian_apply_10 (μ σ ε γ uR uI : ℝ) :
    stuartLandauCubicCoRotJacobian μ σ ε γ uR uI 1 0 =
      (σ - γ * (uR ^ 2 + uI ^ 2)) - 2 * γ * uR ^ 2 - 2 * uR * uI := rfl
@[simp, grind =] theorem stuartLandauCubicCoRotJacobian_apply_11 (μ σ ε γ uR uI : ℝ) :
    stuartLandauCubicCoRotJacobian μ σ ε γ uR uI 1 1 =
      (μ + ε - (uR ^ 2 + uI ^ 2)) - 2 * uI ^ 2 - 2 * γ * uI * uR := rfl

/-- Exact Fréchet derivative of `stuartLandauCubicCoRotPlanarField μ σ ε lam γ`. -/
theorem hasFDerivAt_stuartLandauCubicCoRotPlanarField (μ σ ε lam γ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (stuartLandauCubicCoRotPlanarField μ σ ε lam γ)
      (prodMatrixCLM (stuartLandauCubicCoRotJacobian μ σ ε γ p.1 p.2)) p := by
  have hbase := hasFDerivAt_planarCubicPoly (μ + ε) 1 σ γ p
  have hfun : stuartLandauCubicCoRotPlanarField μ σ ε lam γ = fun q : ℝ × ℝ ↦
      ((μ + ε - 1 * (q.1 ^ 2 + q.2 ^ 2)) * q.1 - (σ - γ * (q.1 ^ 2 + q.2 ^ 2)) * q.2,
       (μ + ε - 1 * (q.1 ^ 2 + q.2 ^ 2)) * q.2 + (σ - γ * (q.1 ^ 2 + q.2 ^ 2)) * q.1) -
      (lam * Real.sqrt μ, 0) := by
    funext q; ext <;> simp only [stuartLandauCubicCoRotPlanarField_def, Prod.fst_sub,
      Prod.snd_sub] <;> ring
  rw [hfun]
  refine (hbase.sub_const (lam * Real.sqrt μ, 0)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_)
  · simp [prodMatrixCLM_apply]; ring
  · simp [prodMatrixCLM_apply]; ring

/-- Determinant formula for `stuartLandauCubicCoRotJacobian`: `det J = (μ + ε - |u|^2)(μ + ε - 3
|u|^2) + (σ - γ |u|^2)(σ - 3 γ |u|^2)`. -/
@[simp, grind =]
theorem stuartLandauCubicCoRotJacobian_det (μ σ ε γ uR uI : ℝ) :
    (stuartLandauCubicCoRotJacobian μ σ ε γ uR uI).det =
      (μ + ε - (uR ^ 2 + uI ^ 2)) * (μ + ε - 3 * (uR ^ 2 + uI ^ 2)) +
        (σ - γ * (uR ^ 2 + uI ^ 2)) * (σ - 3 * γ * (uR ^ 2 + uI ^ 2)) := by
  simp only [Matrix.det_fin_two, stuartLandauCubicCoRotJacobian_apply_00,
    stuartLandauCubicCoRotJacobian_apply_01, stuartLandauCubicCoRotJacobian_apply_10,
    stuartLandauCubicCoRotJacobian_apply_11]
  ring

/-- Trace formula for `stuartLandauCubicCoRotJacobian`: `tr J = 2 (μ + ε - 2 |u|^2)`. -/
@[simp, grind =]
theorem stuartLandauCubicCoRotJacobian_trace (μ σ ε γ uR uI : ℝ) :
    (stuartLandauCubicCoRotJacobian μ σ ε γ uR uI).trace =
      2 * (μ + ε - 2 * (uR ^ 2 + uI ^ 2)) := by
  simp only [Matrix.trace_fin_two, stuartLandauCubicCoRotJacobian_apply_00,
    stuartLandauCubicCoRotJacobian_apply_11]
  ring

/-- Exact derivative identity connecting the radial equilibrium polynomial `x ↦ x * (μ̃^2 (1 -
x)^2 + (σ̃ - μ̃ γ x)^2)` to the determinant formula. -/
theorem hasDerivAt_stuartLandauCubic_radialPoly (muTilde sigmaTilde γ x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ t * (muTilde ^ 2 * (1 - t) ^ 2 + (sigmaTilde - muTilde * γ * t) ^ 2))
      (muTilde ^ 2 * (1 - x) * (1 - 3 * x) +
        (sigmaTilde - muTilde * γ * x) * (sigmaTilde - 3 * muTilde * γ * x)) x := by
  have hid := hasDerivAt_id' x
  have h1a : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hid
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) * (-1)) x := by
    simpa only [sq] using (h1a.fun_mul h1a).congr_deriv (by ring)
  have h2a : HasDerivAt (fun t : ℝ ↦ sigmaTilde - muTilde * γ * t) (-(muTilde * γ)) x := by
    simpa using (hasDerivAt_const x sigmaTilde).fun_sub (hid.const_mul (muTilde * γ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (sigmaTilde - muTilde * γ * t) ^ 2)
      (2 * (sigmaTilde - muTilde * γ * x) * (-(muTilde * γ))) x := by
    simpa only [sq] using (h2a.fun_mul h2a).congr_deriv (by ring)
  exact (hid.fun_mul ((h1.const_mul (muTilde ^ 2)).fun_add h2)).congr_deriv (by ring)

/-- Local asymptotic stability for `stuartLandauCubicPlanarField` when `det J > 0` and `tr J < 0`.
-/
theorem isLocallyAsymptoticallyStable_stuartLandauCubic_of_det_pos_trace_neg
    {muTilde sigmaTilde γ : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0)
    (hdet : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det)
    (htr : (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace < 0) :
    IsLocallyAsymptoticallyStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_stuartLandauCubicPlanarField muTilde sigmaTilde γ p) htr hdet

/-- Saddle instability for `stuartLandauCubicPlanarField` when `det J < 0`. -/
theorem not_isLyapunovStable_stuartLandauCubic_of_det_neg {muTilde sigmaTilde γ : ℝ}
    {p : ℝ × ℝ} (heq : stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0)
    (hdet : (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det < 0) :
    ¬ IsLyapunovStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p :=
  not_isLyapunovStable_of_contDiffAt_det_neg heq
    ((contDiff_stuartLandauCubicPlanarField muTilde sigmaTilde γ).of_le le_top).contDiffAt
    (hasFDerivAt_stuartLandauCubicPlanarField muTilde sigmaTilde γ p) hdet

/-- Source instability for `stuartLandauCubicPlanarField` when `tr J > 0` and `det J > 0`. -/
theorem not_isLyapunovStable_stuartLandauCubic_of_source {muTilde sigmaTilde γ : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0)
    (htr : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace)
    (hdet : 0 < (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det) :
    ¬ IsLyapunovStable (stuartLandauCubicPlanarField muTilde sigmaTilde γ) p :=
  not_isLyapunovStable_of_contDiffAt_source heq
    ((contDiff_stuartLandauCubicPlanarField muTilde sigmaTilde γ).of_le le_top).contDiffAt
    (hasFDerivAt_stuartLandauCubicPlanarField muTilde sigmaTilde γ p) htr hdet

/-- Local asymptotic stability for `stuartLandauCubicCoRotPlanarField` when `det J > 0` and `tr J
< 0`. -/
theorem isLocallyAsymptoticallyStable_stuartLandauCubicCoRot_of_det_pos_trace_neg
    {μ σ ε lam γ : ℝ} {p : ℝ × ℝ} (heq : stuartLandauCubicCoRotPlanarField μ σ ε lam γ p = 0)
    (hdet : 0 < (stuartLandauCubicCoRotJacobian μ σ ε γ p.1 p.2).det)
    (htr : (stuartLandauCubicCoRotJacobian μ σ ε γ p.1 p.2).trace < 0) :
    IsLocallyAsymptoticallyStable (stuartLandauCubicCoRotPlanarField μ σ ε lam γ) p :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_stuartLandauCubicCoRotPlanarField μ σ ε lam γ p) htr hdet

/-- Repaired trace-zero slanted ellipse: for `μ̃ ≠ 0`, an equilibrium `p` has `tr J(p) = 0` iff
`|p|^2 = 1/2`, `(μ̃^2 / 8) * (1 + γ^2) - (γ / 2) * σ̃ * μ̃ + σ̃^2 / 2 = 1`, and `p =
eqParam(1/2)`. -/
theorem stuartLandauCubicTraceZero_ellipse_iff {muTilde : ℝ} (hmu : muTilde ≠ 0)
    (sigmaTilde γ : ℝ) (p : ℝ × ℝ) :
    (stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).trace = 0) ↔
      (p.1 ^ 2 + p.2 ^ 2 = 1 / 2 ∧ (muTilde ^ 2 / 8) * (1 + γ ^ 2) -
        (γ / 2) * sigmaTilde * muTilde + sigmaTilde ^ 2 / 2 = 1 ∧
        p = stuartLandauCubicEqParam muTilde sigmaTilde γ (1 / 2)) := by
  constructor
  · rintro ⟨heq, htr⟩; rw [stuartLandauCubicJacobian_trace] at htr
    have hx : p.1 ^ 2 + p.2 ^ 2 = 1 / 2 := by
      linarith [(mul_eq_zero.mp htr).resolve_left (mul_ne_zero two_ne_zero hmu)]
    obtain ⟨hD, hp⟩ := (stuartLandauCubicPlanarField_eq_zero_iff muTilde sigmaTilde γ p).mp heq
    rw [hx] at hD hp; exact ⟨hx, by linear_combination hD, hp⟩
  · rintro ⟨hx, hell, hp⟩
    have hD : (1 / 2 : ℝ) * (muTilde ^ 2 * (1 - 1 / 2) ^ 2 +
        (sigmaTilde - muTilde * γ * (1 / 2)) ^ 2) = 1 := by linear_combination hell
    refine ⟨(stuartLandauCubicPlanarField_eq_zero_iff muTilde sigmaTilde γ p).mpr ?_,
      by rw [stuartLandauCubicJacobian_trace, hx]; ring⟩
    rw [hx]; exact ⟨hD, hp⟩

/-- Concrete counterexample: at `(μ̃, σ̃, γ) = (2, 3, 2)` and `p = (1 / 2, -1 / 2)`, `p` is an
equilibrium with `tr J(p) = 0` satisfying the repaired ellipse equation, while the printed
formula `(μ̃^2 / 8)(1 + γ) - ...` evaluates to `0 ≠ 1`. -/
theorem stuartLandauCubicTraceZero_ellipse_typo_counterexample :
    let p : ℝ × ℝ := (1 / 2, -1 / 2)
    stuartLandauCubicPlanarField 2 3 2 p = 0 ∧
      (stuartLandauCubicJacobian 2 3 2 p.1 p.2).trace = 0 ∧
      ((2 : ℝ) ^ 2 / 8) * (1 + 2 ^ 2) - (2 / 2) * 3 * 2 + 3 ^ 2 / 2 = 1 ∧
      ((2 : ℝ) ^ 2 / 8) * (1 + 2) - (2 / 2) * 3 * 2 + 3 ^ 2 / 2 ≠ 1 :=
  ⟨by rw [stuartLandauCubicPlanarField_apply]; ext <;> norm_num,
   by rw [stuartLandauCubicJacobian_trace]; norm_num, by norm_num, by norm_num⟩

end StuartLandauCubicEquilibriaAndJacobians

end Papers.arxiv_2602_12434

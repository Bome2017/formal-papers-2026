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

public import PaperLib.Analysis.ODE.PlanarSource
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-Cell Stuart-Landau Feedforward Network with Frequency Inhomogeneity

Formalization of Sections 4.1.1--4.1.2 and Appendix B equilibrium, Witch of Agnesi, Jacobian, and
linear stability foundations of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, and
Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`,
2026-02-12) under standard Lean axioms.

## Main declarations

* **Section 4.1.1 (Full system, co-rotating frame, and parameter reduction)**:
  `stuartLandauFreqFullField`, `contDiff_stuartLandauFreqFullField`,
  `stuartLandauFreqCoRotField`, `hasDerivAt_stuartLandauFreq_coRot_iff`,
  `stuartLandauFreqReducedField`, `stuartLandauFreqPlanarField`,
  `stuartLandauFreqPlanarField_conj_equivRealProd`,
  `stuartLandauFreqCoRotField_neg_lam`,
  `hasDerivAt_stuartLandauFreq_reduction_iff`,
  `contDiff_stuartLandauFreqPlanarField`,
  `locallyLipschitzOn_stuartLandauFreqPlanarField`,
  `existsUnique_globalForwardODESol_stuartLandauFreqPlanarField`,
  `isLocallyAsymptoticallyStable_stuartLandauFreqCoRot_iff`.
* **Section 4.1.2 & Appendix B (Equilibria, Witch of Agnesi, Jacobian, and stability)**:
  `witchOfAgnesi`, `witchOfAgnesi_pos`, `witchOfAgnesi_symmetric`,
  `witchOfAgnesi_le_max`, `witchOfAgnesi_strictAntiOn_Ici_one`,
  `stuartLandauFreqEqParam`, `stuartLandauFreqPlanarField_eq_zero_iff`,
  `stuartLandauFreqEqParam_is_eq_of_ellipse`,
  `stuartLandauFreqPlanarField_norm_sq_eq_one_iff`,
  `stuartLandauFreqEq_semiAxes`, `stuartLandauFreqJacobian`,
  `hasFDerivAt_stuartLandauFreqPlanarField`,
  `stuartLandauFreqJacobian_det`, `stuartLandauFreqJacobian_trace`,
  `stuartLandauFreqJacobian_det_on_eq`,
  `stuartLandauFreqTraceZero_ellipse_iff`,
  `isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg`,
  `not_isLyapunovStable_stuartLandauFreq_of_det_neg`,
  `not_isLyapunovStable_stuartLandauFreq_of_source`.

## Source correspondence & errata

- `main.tex`: Section 4.1.1--4.1.2 (`\label{sec:system2}`,
  `\eqref{eq:system2}`--`\eqref{eq:sys2_trace_main}`) and Appendix B (`\eqref{eq:witch}`,
  `\eqref{eq:vrvisol}`, `\eqref{eq:sys2_det}`, `\eqref{eq:sys2_trace}`).
- `Source erratum` (`main.tex:494`): reversing `λ ↦ -λ` in `\eqref{eq:u_sys2}` corresponds to
  multiplying `u` by `-1 = e^{iπ}`, not `i = e^{iπ/2}` (`stuartLandauFreqCoRotField_neg_lam`).
-/

@[expose] public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Section 4.1.1 — Full System, Co-Rotating Frame, and Parameter Reduction -/

section StuartLandauFreqReduction

/-- Vector field of the two-cell Stuart-Landau feedforward network with natural frequency
inhomogeneity `σ`. -/
noncomputable def stuartLandauFreqFullField (μ ω σ lam : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
   (((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖z.2‖ ^ 2 : ℝ) : ℂ)) * z.2 - (lam : ℂ) * z.1)

theorem stuartLandauFreqFullField_def (μ ω σ lam : ℝ) (z : ℂ × ℂ) :
    stuartLandauFreqFullField μ ω σ lam z =
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
       (((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖z.2‖ ^ 2 : ℝ) : ℂ)) * z.2 -
         (lam : ℂ) * z.1) := rfl

@[simp, grind =]
theorem stuartLandauFreqFullField_apply (μ ω σ lam : ℝ) (z₁ z₂ : ℂ) :
    stuartLandauFreqFullField μ ω σ lam (z₁, z₂) =
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z₁‖ ^ 2 : ℝ) : ℂ)) * z₁,
       (((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖z₂‖ ^ 2 : ℝ) : ℂ)) * z₂ -
         (lam : ℂ) * z₁) := rfl

private lemma contDiff_complex_normSq_real' :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have hsq : (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ Complex.ofRealCLM ((Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2) := by
    ext z; congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hsq]
  exact Complex.ofRealCLM.contDiff.comp
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))

/-- `stuartLandauFreqFullField μ ω σ lam` is `C^∞` on `ℂ × ℂ`. -/
theorem contDiff_stuartLandauFreqFullField (μ ω σ lam : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauFreqFullField μ ω σ lam) := by
  let h1 : ContDiff ℝ ⊤ (fun z : ℂ × ℂ ↦ z.1) := (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff
  let h2 : ContDiff ℝ ⊤ (fun z : ℂ × ℂ ↦ z.2) := (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff
  change ContDiff ℝ ⊤ (fun z : ℂ × ℂ ↦
    ((((μ : ℂ) + Complex.I * (ω : ℂ)) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
     (((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖z.2‖ ^ 2 : ℝ) : ℂ)) * z.2 -
       (lam : ℂ) * z.1))
  exact ((contDiff_const.sub (contDiff_complex_normSq_real'.comp h1)).mul h1).prodMk
    (((contDiff_const.sub (contDiff_complex_normSq_real'.comp h2)).mul h2).sub
      (contDiff_const.mul h1))

/-- Co-rotating complex ODE vector field: `u ↦ (μ + i σ) u - |u|^2 u - lam √μ`. -/
noncomputable def stuartLandauFreqCoRotField (μ σ lam : ℝ) (u : ℂ) : ℂ :=
  ((μ : ℂ) + Complex.I * (σ : ℂ)) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * u -
    ((lam * Real.sqrt μ : ℝ) : ℂ)

theorem stuartLandauFreqCoRotField_def (μ σ lam : ℝ) (u : ℂ) :
    stuartLandauFreqCoRotField μ σ lam u =
      ((μ : ℂ) + Complex.I * (σ : ℂ)) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * u -
        ((lam * Real.sqrt μ : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem stuartLandauFreqCoRotField_apply (μ σ lam : ℝ) (u : ℂ) :
    stuartLandauFreqCoRotField μ σ lam u =
      ((μ : ℂ) + Complex.I * (σ : ℂ)) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * u -
        ((lam * Real.sqrt μ : ℝ) : ℂ) := rfl

private lemma norm_mul_exp_I_mul' (u : ℂ) (ω t : ℝ) :
    ‖u * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = ‖u‖ := by
  rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma hasDerivAt_exp_I_mul' (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ)))
  exact hs.cexp.congr_deriv (by ring)

/-- Exact equivalence between the full system on `z₁(t) = √μ e^{iωt}`, `z₂(t) = u(t) e^{iωt}` (`μ
≥ 0`) and the co-rotating ODE for `u`. -/
theorem hasDerivAt_stuartLandauFreq_coRot_iff {μ : ℝ} (hμ : 0 ≤ μ) (ω σ lam : ℝ)
    {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦
        ((Real.sqrt μ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
         u s * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (stuartLandauFreqFullField μ ω σ lam
        ((Real.sqrt μ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
         u t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ∧
      u' = stuartLandauFreqCoRotField μ σ lam (u t) ↔
      HasDerivAt u u' t ∧ u' = stuartLandauFreqCoRotField μ σ lam (u t) := by
  let e : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))
  have he_ne : e t ≠ 0 := Complex.exp_ne_zero _
  have he_d : HasDerivAt e (Complex.I * (ω : ℂ) * e t) t := hasDerivAt_exp_I_mul' ω t
  have hnorm1 : ‖(Real.sqrt μ : ℂ) * e t‖ = Real.sqrt μ := by
    rw [norm_mul_exp_I_mul', Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm_e : ‖u t * e t‖ = ‖u t‖ := norm_mul_exp_I_mul' (u t) ω t
  have hz1_d : HasDerivAt (fun s ↦ (Real.sqrt μ : ℂ) * e s)
      ((((μ : ℂ) + Complex.I * (ω : ℂ)) -
        ((‖(Real.sqrt μ : ℂ) * e t‖ ^ 2 : ℝ) : ℂ)) * ((Real.sqrt μ : ℂ) * e t)) t := by
    refine (he_d.const_mul (Real.sqrt μ : ℂ)).congr_deriv ?_
    rw [hnorm1, Real.sq_sqrt hμ]
    ring
  constructor
  · rintro ⟨hpair, rfl⟩
    refine ⟨?_, rfl⟩
    have h2 : HasDerivAt (fun s ↦ u s * e s)
        ((((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖u t‖ ^ 2 : ℝ) : ℂ)) * (u t * e t) -
          (lam : ℂ) * ((Real.sqrt μ : ℂ) * e t)) t := by
      have hs : HasDerivAt (fun s ↦ (ContinuousLinearMap.snd ℝ ℂ ℂ)
          ((Real.sqrt μ : ℂ) * e s, u s * e s))
          ((ContinuousLinearMap.snd ℝ ℂ ℂ) (stuartLandauFreqFullField μ ω σ lam
            ((Real.sqrt μ : ℂ) * e t, u t * e t))) t :=
        (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hpair
      change HasDerivAt (fun s ↦ u s * e s)
        ((((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖u t * e t‖ ^ 2 : ℝ) : ℂ)) *
          (u t * e t) - (lam : ℂ) * ((Real.sqrt μ : ℂ) * e t)) t at hs
      rwa [hnorm_e] at hs
    have hdiv : HasDerivAt (fun s ↦ (u s * e s) * (e s)⁻¹)
        (((((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖u t‖ ^ 2 : ℝ) : ℂ)) * (u t * e t) -
          (lam : ℂ) * ((Real.sqrt μ : ℂ) * e t)) * (e t)⁻¹ +
          (u t * e t) * (-(Complex.I * (ω : ℂ) * e t) / (e t) ^ 2)) t :=
      h2.mul (he_d.inv he_ne)
    have hfun : (fun s ↦ (u s * e s) * (e s)⁻¹) = u := by
      ext s; simp [e, mul_assoc, Complex.exp_ne_zero]
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    rw [stuartLandauFreqCoRotField_apply]
    push_cast
    field_simp [he_ne]
    ring
  · rintro ⟨hu_d, rfl⟩
    refine ⟨?_, rfl⟩
    have hmul : HasDerivAt (fun s ↦ u s * e s)
        (stuartLandauFreqCoRotField μ σ lam (u t) * e t + u t * (Complex.I * (ω : ℂ) * e t)) t :=
      hu_d.mul he_d
    have h2 : HasDerivAt (fun s ↦ u s * e s)
        ((((μ : ℂ) + Complex.I * ((ω + σ : ℝ) : ℂ)) - ((‖u t * e t‖ ^ 2 : ℝ) : ℂ)) *
          (u t * e t) - (lam : ℂ) * ((Real.sqrt μ : ℂ) * e t)) t := by
      rw [hnorm_e]
      refine hmul.congr_deriv ?_
      rw [stuartLandauFreqCoRotField_apply]
      push_cast
      ring
    exact hz1_d.prodMk h2

/-- Reduced complex ODE vector field: `v ↦ μ̃ (v - |v|^2 v) + i σ̃ v - 1`. -/
noncomputable def stuartLandauFreqReducedField (muTilde sigmaTilde : ℝ) (v : ℂ) : ℂ :=
  (muTilde : ℂ) * (v - ((‖v‖ ^ 2 : ℝ) : ℂ) * v) + Complex.I * (sigmaTilde : ℂ) * v - 1

theorem stuartLandauFreqReducedField_def (muTilde sigmaTilde : ℝ) (v : ℂ) :
    stuartLandauFreqReducedField muTilde sigmaTilde v =
      (muTilde : ℂ) * (v - ((‖v‖ ^ 2 : ℝ) : ℂ) * v) + Complex.I * (sigmaTilde : ℂ) * v - 1 :=
  rfl

@[simp, grind =]
theorem stuartLandauFreqReducedField_apply (muTilde sigmaTilde : ℝ) (v : ℂ) :
    stuartLandauFreqReducedField muTilde sigmaTilde v =
      (muTilde : ℂ) * (v - ((‖v‖ ^ 2 : ℝ) : ℂ) * v) + Complex.I * (sigmaTilde : ℂ) * v - 1 :=
  rfl

/-- Reduced planar real ODE vector field on `ℝ × ℝ`: `(v_R, v_I) ↦ (μ̃ (1 - (v_R^2 + v_I^2)) v_R -
σ̃ v_I - 1,` `μ̃ (1 - (v_R^2 + v_I^2)) v_I + σ̃ v_R)`. -/
def stuartLandauFreqPlanarField (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - sigmaTilde * p.2 - 1,
   muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + sigmaTilde * p.1)

theorem stuartLandauFreqPlanarField_def (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    stuartLandauFreqPlanarField muTilde sigmaTilde p =
      (muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - sigmaTilde * p.2 - 1,
       muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + sigmaTilde * p.1) := rfl

@[simp, grind =]
theorem stuartLandauFreqPlanarField_apply (muTilde sigmaTilde vR vI : ℝ) :
    stuartLandauFreqPlanarField muTilde sigmaTilde (vR, vI) =
      (muTilde * (1 - (vR ^ 2 + vI ^ 2)) * vR - sigmaTilde * vI - 1,
       muTilde * (1 - (vR ^ 2 + vI ^ 2)) * vI + sigmaTilde * vR) := rfl

/-- Exact identification of `stuartLandauFreqReducedField` with `stuartLandauFreqPlanarField` via
`Complex.equivRealProdCLM`. -/
theorem stuartLandauFreqPlanarField_conj_equivRealProd (muTilde sigmaTilde : ℝ) (v : ℂ) :
    Complex.equivRealProdCLM (stuartLandauFreqReducedField muTilde sigmaTilde v) =
      stuartLandauFreqPlanarField muTilde sigmaTilde (Complex.equivRealProdCLM v) := by
  have hnorm : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((v.re ^ 2 + v.im ^ 2 : ℝ) : ℂ) := by
    congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [stuartLandauFreqReducedField_apply, hnorm]
  ext <;> simp only [Complex.equivRealProdCLM_apply, stuartLandauFreqPlanarField_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im] <;> ring

/-- Coupling sign-reversal symmetry (`main.tex:494`): replacing `lam` by `-lam` in
`stuartLandauFreqCoRotField` is equivalent to multiplying `u` by `-1 = e^{iπ}`, whereas
multiplying `u` by `i = e^{iπ/2}` fails whenever `lam ≠ 0` and `0 < μ`. -/
theorem stuartLandauFreqCoRotField_neg_lam (μ σ lam : ℝ) (u : ℂ) :
    stuartLandauFreqCoRotField μ σ (-lam) (-u) = -(stuartLandauFreqCoRotField μ σ lam u) ∧
      (0 < μ → lam ≠ 0 →
        stuartLandauFreqCoRotField μ σ (-lam) (Complex.I * u) ≠
          Complex.I * stuartLandauFreqCoRotField μ σ lam u) := by
  constructor
  · simp [stuartLandauFreqCoRotField_apply]; ring
  · intro hμ hlam heq
    have hnorm : ‖Complex.I * u‖ = ‖u‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    simp only [stuartLandauFreqCoRotField_apply, hnorm] at heq
    have hdiff : ((lam * Real.sqrt μ : ℝ) : ℂ) * (1 + Complex.I) = 0 := by
      have h1 : (((μ : ℂ) + Complex.I * (σ : ℂ)) * (Complex.I * u) -
          ((‖u‖ ^ 2 : ℝ) : ℂ) * (Complex.I * u) - ((-lam * Real.sqrt μ : ℝ) : ℂ)) -
          Complex.I * (((μ : ℂ) + Complex.I * (σ : ℂ)) * u - ((‖u‖ ^ 2 : ℝ) : ℂ) * u -
            ((lam * Real.sqrt μ : ℝ) : ℂ)) =
          ((lam * Real.sqrt μ : ℝ) : ℂ) * (1 + Complex.I) := by push_cast; ring
      rw [← h1, heq, sub_self]
    have h1I : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; norm_num at this
    rcases mul_eq_zero.mp hdiff with hzero | hzero
    · have hreal : lam * Real.sqrt μ = 0 := Complex.ofReal_eq_zero.mp hzero
      exact (mul_ne_zero hlam (Real.sqrt_pos.mpr hμ).ne') hreal
    · exact h1I hzero

/-- Exact equivalence between `stuartLandauFreqCoRotField` and `stuartLandauFreqReducedField`
under `u(t) = √μ * v(lam * t)`, `μ̃ = μ / lam`, `σ̃ = σ / lam` (`μ > 0`, `lam > 0`). -/
theorem hasDerivAt_stuartLandauFreq_reduction_iff {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (σ : ℝ) {v : ℝ → ℂ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt μ : ℂ) * v (lam * s))
        (stuartLandauFreqCoRotField μ σ lam ((Real.sqrt μ : ℂ) * v (lam * t))) t ↔
      HasDerivAt v (stuartLandauFreqReducedField (μ / lam) (σ / lam) (v (lam * t))) (lam * t) := by
  let c : ℂ := (Real.sqrt μ : ℂ) * (lam : ℂ)
  have hnorm : ‖(Real.sqrt μ : ℂ) * v (lam * t)‖ ^ 2 = μ * ‖v (lam * t)‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hμ.le]
  have hrhs : stuartLandauFreqCoRotField μ σ lam ((Real.sqrt μ : ℂ) * v (lam * t)) =
      c * stuartLandauFreqReducedField (μ / lam) (σ / lam) (v (lam * t)) := by
    rw [stuartLandauFreqCoRotField_apply, stuartLandauFreqReducedField_apply, hnorm]
    simp only [c]
    push_cast
    field_simp [hlam.ne']
    ring
  rw [hrhs]
  have htau : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul lam
  constructor
  · intro h
    have hτ' : HasDerivAt (fun τ : ℝ ↦ τ / lam) (1 / lam) (lam * t) := by
      simpa using (hasDerivAt_id (lam * t)).div_const lam
    have hcomp := h.scomp_of_eq (lam * t) hτ' (mul_div_cancel_left₀ t hlam.ne').symm
    have hfun : (fun s : ℝ ↦ (Real.sqrt μ : ℂ) * v (lam * s)) ∘ (fun τ : ℝ ↦ τ / lam) =
        fun τ ↦ (Real.sqrt μ : ℂ) * v τ := by
      ext τ; simp [mul_div_cancel₀ _ hlam.ne']
    rw [hfun] at hcomp
    have hd2 := hcomp.const_mul ((Real.sqrt μ : ℂ)⁻¹)
    have hs_ne : (Real.sqrt μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hμ).ne'
    have hclean : (fun τ : ℝ ↦ (Real.sqrt μ : ℂ)⁻¹ * ((Real.sqrt μ : ℂ) * v τ)) = v := by
      ext τ; field_simp [hs_ne]
    rw [hclean] at hd2
    refine hd2.congr_deriv ?_
    simp only [c, Complex.real_smul]; push_cast; field_simp [hs_ne, hlam.ne']
  · intro hv
    have hc' : HasDerivAt (fun τ : ℝ ↦ (Real.sqrt μ : ℂ) * v τ)
        ((Real.sqrt μ : ℂ) * stuartLandauFreqReducedField (μ / lam) (σ / lam) (v (lam * t)))
        (lam * t) := hv.const_mul (Real.sqrt μ : ℂ)
    have hcomp := hc'.scomp t htau
    refine hcomp.congr_deriv ?_
    simp only [Complex.real_smul, c]; ring

/-- `stuartLandauFreqPlanarField muTilde sigmaTilde` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_stuartLandauFreqPlanarField (muTilde sigmaTilde : ℝ) :
    ContDiff ℝ ⊤ (stuartLandauFreqPlanarField muTilde sigmaTilde) := by
  let h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  let h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  let hamp : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2))) :=
    contDiff_const.mul (contDiff_const.sub ((h1.pow 2).add (h2.pow 2)))
  change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
    (muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.1 - sigmaTilde * p.2 - 1,
     muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * p.2 + sigmaTilde * p.1))
  exact (((hamp.mul h1).sub (contDiff_const.mul h2)).sub contDiff_const).prodMk
    ((hamp.mul h2).add (contDiff_const.mul h1))

/-- `stuartLandauFreqPlanarField muTilde sigmaTilde` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_stuartLandauFreqPlanarField (muTilde sigmaTilde : ℝ) :
    LocallyLipschitzOn univ (stuartLandauFreqPlanarField muTilde sigmaTilde) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := ((contDiff_stuartLandauFreqPlanarField muTilde sigmaTilde).of_le
    le_top).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Global forward ODE existence, uniqueness, and Euclidean disk trapping for
`stuartLandauFreqPlanarField muTilde sigmaTilde` when `0 < muTilde`. -/
theorem existsUnique_globalForwardODESol_stuartLandauFreqPlanarField {muTilde : ℝ}
    (hmu : 0 < muTilde) (sigmaTilde : ℝ) (p₀ : ℝ × ℝ) :
    let R : ℝ := 1 + 1 / muTilde
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (stuartLandauFreqPlanarField muTilde sigmaTilde) univ p₀ p ∧
      (∀ t ≥ 0, (p t).1 ^ 2 + (p t).2 ^ 2 ≤ max (R ^ 2) (p₀.1 ^ 2 + p₀.2 ^ 2)) ∧
      ∀ q : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (stuartLandauFreqPlanarField muTilde sigmaTilde) univ p₀ q →
        EqOn q p (Ici 0) := by
  intro R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hin : ∀ p : ℝ × ℝ, R ^ 2 < p.1 ^ 2 + p.2 ^ 2 →
      p.1 * (stuartLandauFreqPlanarField muTilde sigmaTilde p).1 +
        p.2 * (stuartLandauFreqPlanarField muTilde sigmaTilde p).2 ≤ 0 := fun p hp ↦ by
    have hdot : p.1 * (stuartLandauFreqPlanarField muTilde sigmaTilde p).1 +
        p.2 * (stuartLandauFreqPlanarField muTilde sigmaTilde p).2 =
        muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) - p.1 := by
      rw [stuartLandauFreqPlanarField_def]; ring
    rw [hdot]
    have hR_ge1 : (1 : ℝ) ≤ R := by dsimp [R]; linarith [div_pos one_pos hmu]
    have hr2_ge1 : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith
    have hp1_le : -p.1 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      nlinarith [sq_nonneg (p.1 + 1), sq_nonneg p.2]
    have hdiff : 1 / muTilde ≤ p.1 ^ 2 + p.2 ^ 2 - 1 := by
      have hR2 : 1 + 2 / muTilde ≤ R ^ 2 := by
        calc 1 + 2 / muTilde ≤ 1 + 2 / muTilde + (1 / muTilde) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ = R ^ 2 := by dsimp [R]; ring
      nlinarith [div_pos one_pos hmu]
    have hmul : 1 ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) := by
      calc (1 : ℝ) = muTilde * (1 / muTilde) := by field_simp [hmu.ne']
        _ ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) := mul_le_mul_of_nonneg_left hdiff hmu.le
    have hmul2 : p.1 ^ 2 + p.2 ^ 2 ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) * (p.1 ^ 2 + p.2 ^ 2) :=
      le_mul_of_one_le_left (by positivity) hmul
    nlinarith
  exact existsUnique_globalForwardODESol_of_planar_dot_nonpos
    (locallyLipschitzOn_stuartLandauFreqPlanarField muTilde sigmaTilde) hR hin p₀

private lemma isLyapunovStable_pos_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (f : E → E) (x₀ : E) :
    IsLyapunovStable (fun x ↦ c • f x) x₀ ↔ IsLyapunovStable f x₀ := by
  have hfwd : ∀ (d : ℝ), 0 < d → ∀ g h : E → E, (∀ x, h x = d • g x) →
      IsLyapunovStable g x₀ → IsLyapunovStable h x₀ := fun d hd g h hgh ⟨hg0, hstab⟩ ↦ by
    refine ⟨by simp [hgh, hg0], fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε hε
    refine ⟨δ, hδ, fun T hT y hy h0 t ht ↦ ?_⟩
    let z : ℝ → E := fun s ↦ y (s / d)
    have hz : IsLocalForwardODESol g univ (z 0) (d * T) z := by
      refine ⟨mul_nonneg hd.le hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
      have hs' : s / d ∈ Icc 0 T := ⟨div_nonneg hs.1 hd.le, (div_le_iff₀' hd).mpr hs.2⟩
      have hd' : HasDerivWithinAt (fun r : ℝ ↦ r / d) (1 / d) (Icc 0 (d * T)) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 (d * T))).div_const d
      have hmaps : MapsTo (fun r : ℝ ↦ r / d) (Icc 0 (d * T)) (Icc 0 T) := fun r hr ↦
        ⟨div_nonneg hr.1 hd.le, (div_le_iff₀' hd).mpr hr.2⟩
      have hcomp := (hy.hasDerivWithinAt hs').scomp s hd' hmaps
      refine hcomp.congr_deriv ?_
      change (1 / d) • h (z s) = g (z s)
      rw [hgh (z s), smul_smul, one_div_mul_cancel hd.ne', one_smul]
    have hz0 : ‖z 0 - x₀‖ < δ := by simpa [z] using h0
    have hdt : d * t ∈ Icc 0 (d * T) :=
      ⟨mul_nonneg hd.le ht.1, mul_le_mul_of_nonneg_left ht.2 hd.le⟩
    have hres := hδ_stab (d * T) (mul_nonneg hd.le hT) z hz hz0 (d * t) hdt
    simpa [z, mul_div_cancel_left₀ t hd.ne'] using hres
  exact ⟨hfwd c⁻¹ (inv_pos.mpr hc) _ f (fun x ↦ by rw [inv_smul_smul₀ hc.ne']),
    hfwd c hc f _ (fun _ ↦ rfl)⟩

private lemma isLocallyAsymptoticallyStable_pos_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (f : E → E) (x₀ : E) :
    IsLocallyAsymptoticallyStable (fun x ↦ c • f x) x₀ ↔ IsLocallyAsymptoticallyStable f x₀ := by
  have hfwd : ∀ (d : ℝ), 0 < d → ∀ g h : E → E, (∀ x, h x = d • g x) →
      IsLocallyAsymptoticallyStable g x₀ → IsLocallyAsymptoticallyStable h x₀ :=
    fun d hd g h hgh ⟨hg_stab, δ, hδ, hattr⟩ ↦ by
      have hh_stab : IsLyapunovStable h x₀ := by
        have heq : h = fun x ↦ d • g x := funext hgh
        rw [heq]
        exact (isLyapunovStable_pos_smul_iff hd g x₀).mpr hg_stab
      refine ⟨hh_stab, δ, hδ, fun y hy h0 ↦ ?_⟩
      let z : ℝ → E := fun s ↦ y (s / d)
      have hz : IsGlobalForwardODESol g univ (z 0) z := by
        refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
        have hs' : s / d ∈ Ici (0 : ℝ) := div_nonneg hs hd.le
        have hd' : HasDerivWithinAt (fun r : ℝ ↦ r / d) (1 / d) (Ici 0) s := by
          simpa using (hasDerivWithinAt_id s (Ici 0)).div_const d
        have hmaps : MapsTo (fun r : ℝ ↦ r / d) (Ici 0) (Ici 0) := fun r hr ↦ div_nonneg hr hd.le
        have hcomp := (hy.hasDerivWithinAt hs').scomp s hd' hmaps
        refine hcomp.congr_deriv ?_
        change (1 / d) • h (z s) = g (z s)
        rw [hgh (z s), smul_smul, one_div_mul_cancel hd.ne', one_smul]
      have hlim := hattr z hz (by simpa [z] using h0)
      have hmul : Tendsto (fun t : ℝ ↦ d * t) atTop atTop :=
        tendsto_id.const_mul_atTop hd
      exact (hlim.comp hmul).congr fun t ↦ by simp [z, mul_div_cancel_left₀ t hd.ne']
  exact ⟨hfwd c⁻¹ (inv_pos.mpr hc) _ f (fun x ↦ by rw [inv_smul_smul₀ hc.ne']),
    hfwd c hc f _ (fun _ ↦ rfl)⟩

/-- Exact preservation of local asymptotic stability between the co-rotating ODE and the reduced
planar ODE (`μ > 0`, `lam > 0`). -/
theorem isLocallyAsymptoticallyStable_stuartLandauFreqCoRot_iff {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) (σ : ℝ) (v : ℂ) :
    IsLocallyAsymptoticallyStable (stuartLandauFreqCoRotField μ σ lam) ((Real.sqrt μ : ℂ) * v) ↔
      IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField (μ / lam) (σ / lam))
        (v.re, v.im) := by
  let s : ℝ := Real.sqrt μ
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  let e : ℂ ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      { toFun := fun w ↦ (s⁻¹ * w.re, s⁻¹ * w.im)
        map_add' := fun _ _ ↦ by ext <;> simp <;> ring
        map_smul' := fun r w ↦ by ext <;> simp <;> ring
        cont := by fun_prop }
      { toFun := fun p ↦ (s : ℂ) * Complex.equivRealProdCLM.symm p
        map_add' := fun _ _ ↦ by simp [mul_add]
        map_smul' := fun r p ↦ by simp [Complex.real_smul]; ring
        cont := by fun_prop }
      (fun w ↦ by apply Complex.ext <;> simp [hs.ne'])
      (fun p ↦ by ext <;> simp [hs.ne'])
  have he_apply : ∀ w : ℂ, e w = (s⁻¹ * w.re, s⁻¹ * w.im) := fun _ ↦ rfl
  have he_symm_apply : ∀ p : ℝ × ℝ, e.symm p = (s : ℂ) * Complex.equivRealProdCLM.symm p :=
    fun _ ↦ rfl
  have hconj : (fun p : ℝ × ℝ ↦
      e (stuartLandauFreqCoRotField μ σ lam (e.symm p))) =
      fun p : ℝ × ℝ ↦ lam • stuartLandauFreqPlanarField (μ / lam) (σ / lam) p := by
    ext p
    · rw [he_apply, he_symm_apply, stuartLandauFreqCoRotField_apply,
        stuartLandauFreqPlanarField_apply]
      have hnorm : ‖(s : ℂ) * Complex.equivRealProdCLM.symm p‖ ^ 2 = μ * (p.1 ^ 2 + p.2 ^ 2) := by
        rw [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
          Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im, s]
        rw [Real.mul_self_sqrt hμ.le]; ring
      rw [hnorm]
      simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul,
        Complex.mul_im, Complex.add_im, Complex.I_im, one_mul, Prod.smul_fst,
        smul_eq_mul, Complex.equivRealProdCLM_symm_apply_re,
        Complex.equivRealProdCLM_symm_apply_im, s]
      field_simp [hs.ne', hlam.ne']
      ring
    · rw [he_apply, he_symm_apply, stuartLandauFreqCoRotField_apply,
        stuartLandauFreqPlanarField_apply]
      have hnorm : ‖(s : ℂ) * Complex.equivRealProdCLM.symm p‖ ^ 2 = μ * (p.1 ^ 2 + p.2 ^ 2) := by
        rw [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
          Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im, s]
        rw [Real.mul_self_sqrt hμ.le]; ring
      rw [hnorm]
      simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_im,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, add_zero, Complex.mul_re,
        Complex.I_re, Complex.add_re, sub_zero, Prod.smul_snd, smul_eq_mul,
        Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im, s]
      field_simp [hs.ne', hlam.ne']
      ring
  have h1 := isLocallyAsymptoticallyStable_conj_iff e (stuartLandauFreqCoRotField μ σ lam)
    ((Real.sqrt μ : ℂ) * v)
  rw [hconj, show e ((Real.sqrt μ : ℂ) * v) = (v.re, v.im) by
    rw [he_apply]; ext <;> simp [s, hs.ne']] at h1
  rw [← h1, isLocallyAsymptoticallyStable_pos_smul_iff hlam]

end StuartLandauFreqReduction

/-! ### 2. Section 4.1.2 & Appendix B — Equilibria, Witch of Agnesi, Jacobian, and Hopf Crossing -/

section StuartLandauFreqEquilibriaAndHopf

/-- Witch of Agnesi curve: `x ↦ 1 / (μ̃ ^ 2 * (1 - x) ^ 2 + σ̃ ^ 2)`. -/
noncomputable def witchOfAgnesi (muTilde sigmaTilde x : ℝ) : ℝ :=
  1 / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2)

theorem witchOfAgnesi_def (muTilde sigmaTilde x : ℝ) :
    witchOfAgnesi muTilde sigmaTilde x =
      1 / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) := rfl

/-- Explicit equilibrium coordinates as a function of `x = |v|^2`. -/
noncomputable def stuartLandauFreqEqParam (muTilde sigmaTilde x : ℝ) : ℝ × ℝ :=
  (muTilde * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2),
   -sigmaTilde / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2))

theorem stuartLandauFreqEqParam_def (muTilde sigmaTilde x : ℝ) :
    stuartLandauFreqEqParam muTilde sigmaTilde x =
      (muTilde * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2),
       -sigmaTilde / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2)) := rfl

@[simp, grind =]
theorem stuartLandauFreqEqParam_fst (muTilde sigmaTilde x : ℝ) :
    (stuartLandauFreqEqParam muTilde sigmaTilde x).1 =
      muTilde * (1 - x) / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) := rfl

@[simp, grind =]
theorem stuartLandauFreqEqParam_snd (muTilde sigmaTilde x : ℝ) :
    (stuartLandauFreqEqParam muTilde sigmaTilde x).2 =
      -sigmaTilde / (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) := rfl

/-- Positivity of `witchOfAgnesi muTilde sigmaTilde x` whenever `σ̃ ≠ 0 ∨ x ≠ 1` (`μ̃ ≠ 0` for `x
≠ 1`). -/
theorem witchOfAgnesi_pos {muTilde sigmaTilde x : ℝ}
    (h : sigmaTilde ≠ 0 ∨ (muTilde ≠ 0 ∧ x ≠ 1)) :
    0 < witchOfAgnesi muTilde sigmaTilde x := by
  rw [witchOfAgnesi_def]
  refine div_pos one_pos ?_
  rcases h with hs | ⟨hm, hx⟩
  · have : 0 < sigmaTilde ^ 2 := sq_pos_of_ne_zero hs
    nlinarith [sq_nonneg (muTilde * (1 - x))]
  · have : 0 < muTilde ^ 2 * (1 - x) ^ 2 := mul_pos (sq_pos_of_ne_zero hm)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hx)))
    nlinarith [sq_nonneg sigmaTilde]

/-- Symmetry of the Witch of Agnesi around `x = 1`. -/
theorem witchOfAgnesi_symmetric (muTilde sigmaTilde h : ℝ) :
    witchOfAgnesi muTilde sigmaTilde (1 + h) = witchOfAgnesi muTilde sigmaTilde (1 - h) := by
  simp only [witchOfAgnesi_def]; congr 2; ring

/-- Global maximum bound `witchOfAgnesi μ̃ σ̃ x ≤ σ̃ ^ (-2)` (attained at `x = 1`) for `σ̃ ≠ 0`.
-/
theorem witchOfAgnesi_le_max {muTilde sigmaTilde : ℝ} (hsigma : sigmaTilde ≠ 0) (x : ℝ) :
    witchOfAgnesi muTilde sigmaTilde x ≤ sigmaTilde ^ (-2 : ℤ) ∧
      witchOfAgnesi muTilde sigmaTilde 1 = sigmaTilde ^ (-2 : ℤ) := by
  have hs2 : 0 < sigmaTilde ^ 2 := sq_pos_of_ne_zero hsigma
  refine ⟨?_, ?_⟩
  · rw [witchOfAgnesi_def, show sigmaTilde ^ (-2 : ℤ) = 1 / sigmaTilde ^ 2 by
      simp [one_div, _root_.zpow_neg]]
    exact one_div_le_one_div_of_le hs2 (by nlinarith [sq_nonneg (muTilde * (1 - x))])
  · simp [witchOfAgnesi_def, _root_.zpow_neg]

/-- Strict antitonicity of the Witch of Agnesi on `[1, ∞)` when `μ̃ ≠ 0` and `σ̃ ≠ 0` (and on `(1,
∞)` for any `μ̃ ≠ 0` and any `σ̃`). -/
theorem witchOfAgnesi_strictAntiOn_Ici_one {muTilde : ℝ} (hmu : muTilde ≠ 0) (sigmaTilde : ℝ) :
    StrictAntiOn (witchOfAgnesi muTilde sigmaTilde) (Ioi 1) ∧
      (sigmaTilde ≠ 0 → StrictAntiOn (witchOfAgnesi muTilde sigmaTilde) (Ici 1)) := by
  have hm2 : 0 < muTilde ^ 2 := sq_pos_of_ne_zero hmu
  have hmono : ∀ a b : ℝ, 1 ≤ a → a < b →
      muTilde ^ 2 * (1 - a) ^ 2 + sigmaTilde ^ 2 < muTilde ^ 2 * (1 - b) ^ 2 + sigmaTilde ^ 2 :=
    fun a b ha hab ↦ by
      have hsq : (a - 1) ^ 2 < (b - 1) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      nlinarith [show (1 - a) ^ 2 = (a - 1) ^ 2 by ring, show (1 - b) ^ 2 = (b - 1) ^ 2 by ring]
  refine ⟨fun a ha b _ hab ↦ ?_, fun hs a ha b _ hab ↦ ?_⟩
  · have hden_a : 0 < muTilde ^ 2 * (1 - a) ^ 2 + sigmaTilde ^ 2 := by
      have hsq : 0 < (1 - a) ^ 2 := sq_pos_of_ne_zero (by linarith [mem_Ioi.mp ha])
      nlinarith [mul_pos hm2 hsq, sq_nonneg sigmaTilde]
    exact one_div_lt_one_div_of_lt hden_a (hmono a b (mem_Ioi.mp ha).le hab)
  · have hden_a : 0 < muTilde ^ 2 * (1 - a) ^ 2 + sigmaTilde ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hs, sq_nonneg (muTilde * (1 - a))]
    exact one_div_lt_one_div_of_lt hden_a (hmono a b (mem_Ici.mp ha) hab)

/-- Complete algebraic characterization of equilibria via `\eqref{eq:ellipse0}` and
`stuartLandauFreqEqParam`. -/
theorem stuartLandauFreqPlanarField_eq_zero_iff (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ↔
      let x := p.1 ^ 2 + p.2 ^ 2
      x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1 ∧
      p = stuartLandauFreqEqParam muTilde sigmaTilde x := by
  rcases p with ⟨vR, vI⟩
  dsimp only
  set x := vR ^ 2 + vI ^ 2
  set D := muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2
  rw [stuartLandauFreqPlanarField_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hD_eq : x * D = 1 := by
      have hsq := congrArg (· ^ 2) (by linarith : muTilde * (1 - x) * vR - sigmaTilde * vI = 1)
      have hsq2 := congrArg (· ^ 2) (by linarith : muTilde * (1 - x) * vI + sigmaTilde * vR = 0)
      dsimp only [D, x] at *
      linear_combination hsq + hsq2
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hD_eq]; exact one_ne_zero)
    have hvR : D * vR = muTilde * (1 - x) := by
      dsimp only [D]
      linear_combination muTilde * (1 - x) * h1 + sigmaTilde * h2
    have hvI : D * vI = -sigmaTilde := by
      dsimp only [D]
      linear_combination muTilde * (1 - x) * h2 - sigmaTilde * h1
    refine ⟨hD_eq, Prod.ext ?_ ?_⟩
    · rw [stuartLandauFreqEqParam_fst, ← hvR, mul_div_cancel_left₀ _ hD_ne]
    · rw [stuartLandauFreqEqParam_snd, ← hvI, mul_div_cancel_left₀ _ hD_ne]
  · rintro ⟨hD_eq, hp⟩
    have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hD_eq]; exact one_ne_zero)
    have h1' := congrArg Prod.fst hp
    have h2' := congrArg Prod.snd hp
    simp only [stuartLandauFreqEqParam_fst, stuartLandauFreqEqParam_snd] at h1' h2'
    have hsum_sq : (muTilde * (1 - x) / D) ^ 2 + (-sigmaTilde / D) ^ 2 = x := by
      calc (muTilde * (1 - x) / D) ^ 2 + (-sigmaTilde / D) ^ 2
          = ((muTilde * (1 - x)) ^ 2 + (-sigmaTilde) ^ 2) / D ^ 2 := by
            rw [div_pow, div_pow, add_div]
        _ = D / D ^ 2 := by congr 1; dsimp [D]; ring
        _ = 1 / D := by field_simp [hD_ne]
        _ = x := by field_simp [hD_ne]; linarith [hD_eq]
    rw [h1', h2']
    change muTilde * (1 - ((muTilde * (1 - x) / D) ^ 2 + (-sigmaTilde / D) ^ 2)) *
        (muTilde * (1 - x) / D) - sigmaTilde * (-sigmaTilde / D) - 1 = 0 ∧
      muTilde * (1 - ((muTilde * (1 - x) / D) ^ 2 + (-sigmaTilde / D) ^ 2)) *
        (-sigmaTilde / D) + sigmaTilde * (muTilde * (1 - x) / D) = 0
    rw [hsum_sq]
    constructor
    · field_simp [hD_ne]; dsimp [D]; ring
    · field_simp [hD_ne]; ring

/-- Inverse correspondence from positive Witch of Agnesi fixed points `x` (`x * D(x) = 1`) to
actual equilibria `stuartLandauFreqEqParam μ̃ σ̃ x` of squared amplitude `x`. -/
theorem stuartLandauFreqEqParam_is_eq_of_ellipse {muTilde sigmaTilde x : ℝ}
    (hx_eq : x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1) :
    stuartLandauFreqPlanarField muTilde sigmaTilde
        (stuartLandauFreqEqParam muTilde sigmaTilde x) = 0 ∧
      (stuartLandauFreqEqParam muTilde sigmaTilde x).1 ^ 2 +
        (stuartLandauFreqEqParam muTilde sigmaTilde x).2 ^ 2 = x := by
  set D := muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2
  have hD_ne : D ≠ 0 := right_ne_zero_of_mul (by rw [hx_eq]; exact one_ne_zero)
  have hnorm : (stuartLandauFreqEqParam muTilde sigmaTilde x).1 ^ 2 +
      (stuartLandauFreqEqParam muTilde sigmaTilde x).2 ^ 2 = x := by
    simp only [stuartLandauFreqEqParam_fst, stuartLandauFreqEqParam_snd]
    calc (muTilde * (1 - x) / D) ^ 2 + (-sigmaTilde / D) ^ 2
        = ((muTilde * (1 - x)) ^ 2 + (-sigmaTilde) ^ 2) / D ^ 2 := by rw [div_pow, div_pow, add_div]
      _ = D / D ^ 2 := by congr 1; dsimp [D]; ring
      _ = 1 / D := by field_simp [hD_ne]
      _ = x := by field_simp [hD_ne]; linarith
  refine ⟨(stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mpr ?_, hnorm⟩
  rw [hnorm]
  exact ⟨hx_eq, rfl⟩

/-- Degenerate `|v|^2 = 1` lines: an equilibrium has `|v|^2 = 1` if and only if `σ̃ = ±1` and
`(v_R, v_I) = (0, -sgn(σ̃))`. -/
theorem stuartLandauFreqPlanarField_norm_sq_eq_one_iff (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    (p.1 ^ 2 + p.2 ^ 2 = 1 ∧ stuartLandauFreqPlanarField muTilde sigmaTilde p = 0) ↔
      (sigmaTilde = 1 ∧ p = (0, -1)) ∨ (sigmaTilde = -1 ∧ p = (0, 1)) := by
  constructor
  · rintro ⟨hx, heq⟩
    obtain ⟨hD, hp⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp heq
    rw [hx] at hD hp
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, one_mul,
      sq_eq_one_iff] at hD
    rcases hD with rfl | rfl
    · left; refine ⟨rfl, ?_⟩; simpa [stuartLandauFreqEqParam_def] using hp
    · right; refine ⟨rfl, ?_⟩; simpa [stuartLandauFreqEqParam_def] using hp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [stuartLandauFreqPlanarField_apply]

/-- Semi-axis relation for the ellipses (`r_σ̃ = 1 / |v|`, `r_μ̃ = 1 / (|v| |1 - |v|^2|)`): `r_μ̃
< r_σ̃` iff `2 < |v|^2` (`0 < |v|^2`, `|v|^2 ≠ 1`). -/
theorem stuartLandauFreqEq_semiAxes {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    let rSigma : ℝ := 1 / Real.sqrt x
    let rMu : ℝ := 1 / (Real.sqrt x * |1 - x|)
    (rMu < rSigma ↔ 2 < x) ∧ (rSigma < rMu ↔ x < 2) := by
  intro rSigma rMu
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hne1 : 0 < |1 - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx1))
  have hden : 0 < Real.sqrt x * |1 - x| := mul_pos hs hne1
  have h1 : rMu < rSigma ↔ 1 < |1 - x| := by
    dsimp [rMu, rSigma]
    rw [one_div_lt_one_div hden hs, lt_mul_iff_one_lt_right hs]
  have h2 : rSigma < rMu ↔ |1 - x| < 1 := by
    dsimp [rMu, rSigma]
    rw [one_div_lt_one_div hs hden, mul_lt_iff_lt_one_right hs]
  constructor
  · rw [h1, lt_abs]; constructor
    · rintro (h | h) <;> linarith
    · intro h; right; linarith
  · rw [h2, abs_lt]; constructor
    · intro h; linarith
    · intro h; constructor <;> linarith

/-- Jacobian matrix of `stuartLandauFreqPlanarField μ̃ σ̃` at `(vR, vI)`. -/
def stuartLandauFreqJacobian (muTilde sigmaTilde vR vI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vR ^ 2
       else -sigmaTilde - 2 * muTilde * vI * vR)
    else
      (if j = 0 then sigmaTilde - 2 * muTilde * vR * vI
       else muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vI ^ 2)

theorem stuartLandauFreqJacobian_def (muTilde sigmaTilde vR vI : ℝ) :
    stuartLandauFreqJacobian muTilde sigmaTilde vR vI =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vR ^ 2
           else -sigmaTilde - 2 * muTilde * vI * vR)
        else
          (if j = 0 then sigmaTilde - 2 * muTilde * vR * vI
           else muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vI ^ 2) := rfl

@[simp, grind =]
theorem stuartLandauFreqJacobian_apply_00 (muTilde sigmaTilde vR vI : ℝ) :
    stuartLandauFreqJacobian muTilde sigmaTilde vR vI 0 0 =
      muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vR ^ 2 := rfl

@[simp, grind =]
theorem stuartLandauFreqJacobian_apply_01 (muTilde sigmaTilde vR vI : ℝ) :
    stuartLandauFreqJacobian muTilde sigmaTilde vR vI 0 1 =
      -sigmaTilde - 2 * muTilde * vI * vR := rfl

@[simp, grind =]
theorem stuartLandauFreqJacobian_apply_10 (muTilde sigmaTilde vR vI : ℝ) :
    stuartLandauFreqJacobian muTilde sigmaTilde vR vI 1 0 =
      sigmaTilde - 2 * muTilde * vR * vI := rfl

@[simp, grind =]
theorem stuartLandauFreqJacobian_apply_11 (muTilde sigmaTilde vR vI : ℝ) :
    stuartLandauFreqJacobian muTilde sigmaTilde vR vI 1 1 =
      muTilde * (1 - (vR ^ 2 + vI ^ 2)) - 2 * muTilde * vI ^ 2 := rfl

/-- Exact Fréchet derivative of `stuartLandauFreqPlanarField muTilde sigmaTilde`. -/
theorem hasFDerivAt_stuartLandauFreqPlanarField (muTilde sigmaTilde : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (stuartLandauFreqPlanarField muTilde sigmaTilde)
      (prodMatrixCLM (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2)) p := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h1 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ muTilde * (1 - (q.1 ^ 2 + q.2 ^ 2)) * q.1 - sigmaTilde * q.2 - 1)
      ((muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) - 2 * muTilde * p.1 ^ 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-sigmaTilde - 2 * muTilde * p.2 * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfun : (fun q : ℝ × ℝ ↦
        muTilde * (1 - (q.1 ^ 2 + q.2 ^ 2)) * q.1 - sigmaTilde * q.2 - 1) =
        fun q : ℝ × ℝ ↦ muTilde * q.1 - muTilde * (q.1 * q.1 * q.1) -
          muTilde * (q.2 * q.2 * q.1) - sigmaTilde * q.2 - 1 := by
      ext q; ring
    rw [hfun]
    have hd := ((((hf.const_mul muTilde).sub (((hf.fun_mul hf).fun_mul hf).const_mul muTilde)).sub
      (((hs.fun_mul hs).fun_mul hf).const_mul muTilde)).sub (hs.const_mul sigmaTilde)).sub_const 1
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have h2 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ muTilde * (1 - (q.1 ^ 2 + q.2 ^ 2)) * q.2 + sigmaTilde * q.1)
      ((sigmaTilde - 2 * muTilde * p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) - 2 * muTilde * p.2 ^ 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfun : (fun q : ℝ × ℝ ↦
        muTilde * (1 - (q.1 ^ 2 + q.2 ^ 2)) * q.2 + sigmaTilde * q.1) =
        fun q : ℝ × ℝ ↦ muTilde * q.2 - muTilde * (q.1 * q.1 * q.2) -
          muTilde * (q.2 * q.2 * q.2) + sigmaTilde * q.1 := by
      ext q; ring
    rw [hfun]
    have hd := (((hs.const_mul muTilde).sub (((hf.fun_mul hf).fun_mul hs).const_mul muTilde)).sub
      (((hs.fun_mul hs).fun_mul hs).const_mul muTilde)).add (hf.const_mul sigmaTilde)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ Prod.ext ?_ ?_) <;>
    simp [prodMatrixCLM_apply]

/-- Determinant formula: `det J = μ̃^2 (1 - |v|^2)(1 - 3 |v|^2) + σ̃^2`. -/
@[simp, grind =]
theorem stuartLandauFreqJacobian_det (muTilde sigmaTilde vR vI : ℝ) :
    (stuartLandauFreqJacobian muTilde sigmaTilde vR vI).det =
      muTilde ^ 2 * (1 - (vR ^ 2 + vI ^ 2)) * (1 - 3 * (vR ^ 2 + vI ^ 2)) + sigmaTilde ^ 2 := by
  simp only [Matrix.det_fin_two, stuartLandauFreqJacobian_apply_00,
    stuartLandauFreqJacobian_apply_01, stuartLandauFreqJacobian_apply_10,
    stuartLandauFreqJacobian_apply_11]
  ring

/-- Trace formula: `tr J = 2 μ̃ (1 - 2 |v|^2)`. -/
@[simp, grind =]
theorem stuartLandauFreqJacobian_trace (muTilde sigmaTilde vR vI : ℝ) :
    (stuartLandauFreqJacobian muTilde sigmaTilde vR vI).trace =
      2 * muTilde * (1 - 2 * (vR ^ 2 + vI ^ 2)) := by
  simp only [Matrix.trace_fin_two, stuartLandauFreqJacobian_apply_00,
    stuartLandauFreqJacobian_apply_11]
  ring

/-- Simplified determinant along any equilibrium `p` with `x = |p|^2`: `det J(p) = (1 - 2 μ̃^2 x^2
(1 - x)) / x`. -/
theorem stuartLandauFreqJacobian_det_on_eq {muTilde sigmaTilde : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0) :
    let x := p.1 ^ 2 + p.2 ^ 2
    (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det =
      (1 - 2 * muTilde ^ 2 * x ^ 2 * (1 - x)) / x := by
  obtain ⟨hx_eq, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp heq
  set x := p.1 ^ 2 + p.2 ^ 2
  have hx_ne : x ≠ 0 := left_ne_zero_of_mul (by rw [hx_eq]; exact one_ne_zero)
  rw [stuartLandauFreqJacobian_det]
  have hs2 : sigmaTilde ^ 2 = (1 - x * muTilde ^ 2 * (1 - x) ^ 2) / x := by
    field_simp [hx_ne]; linear_combination hx_eq
  rw [hs2]
  field_simp [hx_ne]
  ring

/-- Trace-zero ellipse: for `μ̃ ≠ 0`, an equilibrium `p` satisfies `tr J(p) = 0` if and only if
`|p|^2 = 1/2`, `σ̃^2 / 2 + μ̃^2 / 8 = 1`, and `p = eqParam(1/2)`. -/
theorem stuartLandauFreqTraceZero_ellipse_iff {muTilde : ℝ} (hmu : muTilde ≠ 0) (sigmaTilde : ℝ)
    (p : ℝ × ℝ) :
    (stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
      (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace = 0) ↔
      (p.1 ^ 2 + p.2 ^ 2 = 1 / 2 ∧ sigmaTilde ^ 2 / 2 + muTilde ^ 2 / 8 = 1 ∧
        p = stuartLandauFreqEqParam muTilde sigmaTilde (1 / 2)) := by
  constructor
  · rintro ⟨heq, htr⟩
    rw [stuartLandauFreqJacobian_trace] at htr
    have hx : p.1 ^ 2 + p.2 ^ 2 = 1 / 2 := by
      have h0 : 1 - 2 * (p.1 ^ 2 + p.2 ^ 2) = 0 :=
        (mul_eq_zero.mp htr).resolve_left (mul_ne_zero two_ne_zero hmu)
      linarith
    obtain ⟨hD, hp⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp heq
    rw [hx] at hD hp
    exact ⟨hx, by linarith, hp⟩
  · rintro ⟨hx, hell, hp⟩
    have hD : (1 / 2 : ℝ) * (muTilde ^ 2 * (1 - 1 / 2) ^ 2 + sigmaTilde ^ 2) = 1 := by linarith
    refine ⟨(stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mpr ?_, ?_⟩
    · rw [hx]; exact ⟨hD, hp⟩
    · rw [stuartLandauFreqJacobian_trace, hx]; ring

/-- Local asymptotic stability when `det J > 0` and `tr J < 0`. -/
theorem isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg
    {muTilde sigmaTilde : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0)
    (hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det)
    (htr : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0) :
    IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_stuartLandauFreqPlanarField muTilde sigmaTilde p) htr hdet

/-- Saddle instability when `det J < 0`. -/
theorem not_isLyapunovStable_stuartLandauFreq_of_det_neg
    {muTilde sigmaTilde : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0)
    (hdet : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det < 0) :
    ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p :=
  not_isLyapunovStable_of_contDiffAt_det_neg heq
    ((contDiff_stuartLandauFreqPlanarField muTilde sigmaTilde).of_le le_top).contDiffAt
    (hasFDerivAt_stuartLandauFreqPlanarField muTilde sigmaTilde p) hdet

/-- Source instability when `tr J > 0` and `det J > 0`. -/
theorem not_isLyapunovStable_stuartLandauFreq_of_source
    {muTilde sigmaTilde : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0)
    (htr : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace)
    (hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det) :
    ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p :=
  not_isLyapunovStable_of_contDiffAt_source heq
    ((contDiff_stuartLandauFreqPlanarField muTilde sigmaTilde).of_le le_top).contDiffAt
    (hasFDerivAt_stuartLandauFreqPlanarField muTilde sigmaTilde p) htr hdet

end StuartLandauFreqEquilibriaAndHopf

end Papers.arxiv_2602_12434

end

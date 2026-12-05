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

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Feedforward Signal Amplification, Array Factor Beam Steering, and Two-Cell Pitchfork Network

Formalization of Sections 2 and 3.1--3.2 (with Appendix A root structure and stability details)
of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, and Samir Sahoo,
*Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`, 2026-02-12)
under standard Lean axioms.

## Main declarations

* **Section 2.1**: `threeCellHopfField`, `threeCellHopfFieldNoSelf`,
  `hasDerivAt_threeCellHopfField_rotating_iff`, `hasDerivAt_threeCellHopfFieldNoSelf_rotating_iff`,
  `existsUnique_rotatingSol_threeCellHopfFieldNoSelf`,
  `tendsto_cellTwo_norm_div_rpow_of_threeCellHopfFieldNoSelf`.
* **Section 2.2**: `arrayFactor`, `radiationField`, `arrayFactor_eq_sin_div_sin`,
  `norm_arrayFactor_neg`, `arrayFactor_broadside`, `norm_arrayFactor_le_one`,
  `norm_radiationField_broadside`.
* **Section 3.1**: `pitchforkTwoCellField`, `pitchforkTwoCellField_neg_lam`,
  `pitchforkCellOneSol`, `tendsto_pitchforkCellOneSol`, `pitchforkTrapBox`,
  `existsUnique_globalForwardODESol_pitchforkTwoCellField`,
  `isPositivelyInvariant_pitchforkTrapBox`.
* **Section 3.2 & Appendix A**: `pitchforkZeroCubic`, `pitchforkPosCubic`, `pitchforkNegCubic`,
  `pitchforkCriticalEq`, `pitchforkCriticalEq_div_lam_iff`,
  `pitchforkCriticalEq_typo_counterexample`, `pitchforkPosCubic_unique_root_of_lt_critical`,
  `pitchforkPosCubic_two_roots_of_critical`, `pitchforkPosCubic_three_roots_of_gt_critical`,
  `pitchforkTwoCellJacobian`, `hasFDerivAt_pitchforkTwoCellField`,
  `isLocallyAsymptoticallyStable_pitchforkTwoCellField_nonzero_of_eig_neg`,
  `not_isLyapunovStable_pitchforkTwoCellField_nonzero_of_eig_pos`.

## Source correspondence & errata

- `main.tex`: Sections 2.1 (`\label{sec:Background}`,
  `\eqref{eq:ffwd_v1}`), 2.2 (`\eqref{eq:radiation_field}`, `\eqref{eq:Array_Factor}`,
  `\eqref{eq:Array_Factor_v2}`), 3.1 (`\label{sec:system1}`, `\eqref{eq:system1}`), 3.2 &
  Appendix A (`\label{sec:system1_equilibria}`, `\eqref{eq:p0}`, `\eqref{eq:p1cubic_main}`,
  `\eqref{eq:poly2roots}`, `\eqref{eq:system1_J}`).
- Erratum (Section 3.2, line 278): dividing `2(μ + ε)^{3/2} = 3√3 λ μ^{1/2}` by `λ^{3/2}` gives
  `2(μ̃ + ε̃)^{3/2} = 3√3 μ̃^{1/2}`, not the printed `3(μ̃ + ε̃)^{3/2} = 3√3 μ̃^{1/2}` (see
  `pitchforkCriticalEq_div_lam_iff`, `pitchforkCriticalEq_typo_counterexample`).
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Section 2.1 — Three-Cell Hopf Feedforward Network -/

section ThreeCellHopf
/-- Vector field of the three-cell feedforward Hopf network with self-coupling `-lam * z₁` on cell
1. -/
noncomputable def threeCellHopfField (μ ω lam : ℝ) (z : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (((μ : ℂ) + Complex.I * (ω : ℂ) - (lam : ℂ) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
   ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.1‖ ^ 2 : ℝ) : ℂ)) * z.2.1 - (lam : ℂ) * z.1,
   ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.2‖ ^ 2 : ℝ) : ℂ)) * z.2.2 - (lam : ℂ) * z.2.1)
theorem threeCellHopfField_def (μ ω lam : ℝ) (z : ℂ × ℂ × ℂ) :
    threeCellHopfField μ ω lam z =
      (((μ : ℂ) + Complex.I * (ω : ℂ) - (lam : ℂ) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.1‖ ^ 2 : ℝ) : ℂ)) * z.2.1 - (lam : ℂ) * z.1,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.2‖ ^ 2 : ℝ) : ℂ)) * z.2.2 - (lam : ℂ) * z.2.1) := rfl
@[simp, grind =] theorem threeCellHopfField_apply (μ ω lam : ℝ) (z₁ z₂ z₃ : ℂ) :
    threeCellHopfField μ ω lam (z₁, z₂, z₃) =
      (((μ : ℂ) + Complex.I * (ω : ℂ) - (lam : ℂ) - ((‖z₁‖ ^ 2 : ℝ) : ℂ)) * z₁,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z₂‖ ^ 2 : ℝ) : ℂ)) * z₂ - (lam : ℂ) * z₁,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z₃‖ ^ 2 : ℝ) : ℂ)) * z₃ - (lam : ℂ) * z₂) := rfl
/-- Vector field of the three-cell feedforward Hopf network without self-coupling on cell 1. -/
noncomputable def threeCellHopfFieldNoSelf (μ ω lam : ℝ) (z : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
   ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.1‖ ^ 2 : ℝ) : ℂ)) * z.2.1 - (lam : ℂ) * z.1,
   ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.2‖ ^ 2 : ℝ) : ℂ)) * z.2.2 - (lam : ℂ) * z.2.1)
theorem threeCellHopfFieldNoSelf_def (μ ω lam : ℝ) (z : ℂ × ℂ × ℂ) :
    threeCellHopfFieldNoSelf μ ω lam z =
      (((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.1‖ ^ 2 : ℝ) : ℂ)) * z.2.1 - (lam : ℂ) * z.1,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.2‖ ^ 2 : ℝ) : ℂ)) * z.2.2 - (lam : ℂ) * z.2.1) := rfl
@[simp, grind =] theorem threeCellHopfFieldNoSelf_apply (μ ω lam : ℝ) (z₁ z₂ z₃ : ℂ) :
    threeCellHopfFieldNoSelf μ ω lam (z₁, z₂, z₃) =
      (((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z₁‖ ^ 2 : ℝ) : ℂ)) * z₁,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z₂‖ ^ 2 : ℝ) : ℂ)) * z₂ - (lam : ℂ) * z₁,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z₃‖ ^ 2 : ℝ) : ℂ)) * z₃ - (lam : ℂ) * z₂) := rfl
private lemma contDiff_complex_normSq_real :
    ContDiff ℝ ⊤ (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have hsq : (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ Complex.ofRealCLM ((Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2) := by
    ext z; congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hsq]
  exact Complex.ofRealCLM.contDiff.comp
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
private lemma contDiff_hopfCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂ) {g : E → ℂ} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun z : E ↦ (a - ((‖g z‖ ^ 2 : ℝ) : ℂ)) * g z) :=
  (contDiff_const.sub (contDiff_complex_normSq_real.comp hg)).mul hg
private lemma contDiff_threeCellHopf_aux (c₁ μ ω lam : ℝ) : ContDiff ℝ ⊤ (fun z : ℂ × ℂ × ℂ ↦
    (((c₁ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
     ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.1‖ ^ 2 : ℝ) : ℂ)) * z.2.1 - (lam : ℂ) * z.1,
     ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.2‖ ^ 2 : ℝ) : ℂ)) * z.2.2 - (lam : ℂ) * z.2.1)) :=
  let h1 : ContDiff ℝ ⊤ (fun z : ℂ × ℂ × ℂ ↦ z.1) := (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).contDiff
  let h2 : ContDiff ℝ ⊤ (fun z : ℂ × ℂ × ℂ ↦ z.2.1) :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))).contDiff
  let h3 : ContDiff ℝ ⊤ (fun z : ℂ × ℂ × ℂ ↦ z.2.2) :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))).contDiff
  (contDiff_hopfCell ((c₁ : ℂ) + Complex.I * (ω : ℂ)) h1).prodMk
    (((contDiff_hopfCell ((μ : ℂ) + Complex.I * (ω : ℂ)) h2).sub (contDiff_const.mul h1)).prodMk
      ((contDiff_hopfCell ((μ : ℂ) + Complex.I * (ω : ℂ)) h3).sub (contDiff_const.mul h2)))
/-- The three-cell Hopf vector field with self-coupling is `C^∞` on `ℂ × ℂ × ℂ`. -/
theorem contDiff_threeCellHopfField (μ ω lam : ℝ) : ContDiff ℝ ⊤ (threeCellHopfField μ ω lam) := by
  have hfun : threeCellHopfField μ ω lam = fun z ↦
      ((((μ - lam : ℝ) : ℂ) + Complex.I * (ω : ℂ) - ((‖z.1‖ ^ 2 : ℝ) : ℂ)) * z.1,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.1‖ ^ 2 : ℝ) : ℂ)) * z.2.1 - (lam : ℂ) * z.1,
       ((μ : ℂ) + Complex.I * (ω : ℂ) - ((‖z.2.2‖ ^ 2 : ℝ) : ℂ)) * z.2.2 - (lam : ℂ) * z.2.1) :=
    funext fun z ↦ by simp only [threeCellHopfField_def, Complex.ofReal_sub, sub_add_eq_add_sub]
  rw [hfun]; exact contDiff_threeCellHopf_aux (μ - lam) μ ω lam
/-- The three-cell Hopf vector field without self-coupling is `C^∞` on `ℂ × ℂ × ℂ`. -/
theorem contDiff_threeCellHopfFieldNoSelf (μ ω lam : ℝ) :
    ContDiff ℝ ⊤ (threeCellHopfFieldNoSelf μ ω lam) := contDiff_threeCellHopf_aux μ μ ω lam
private lemma norm_mul_exp_I_mul (u : ℂ) (ω t : ℝ) :
    ‖u * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = ‖u‖ := by
  rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma hasDerivAt_mul_exp_I_mul (u : ℂ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * u * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ Complex.I * (ω : ℂ) * (s : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ)))
  exact (hs.cexp.const_mul u).congr_deriv (by ring)
private lemma hasDerivAt_rotating_threeCell_iff (c₁ c₂ c₃ : ℂ) (ω lam t : ℝ) (u₁ u₂ u₃ : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (((c₁ + Complex.I * (ω : ℂ) - ((‖u₁ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ^ 2 :
            ℝ) : ℂ)) * (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))),
        (c₂ + Complex.I * (ω : ℂ) - ((‖u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ^ 2 :
            ℝ) : ℂ)) * (u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) -
          (lam : ℂ) * (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))),
        (c₃ + Complex.I * (ω : ℂ) - ((‖u₃ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ ^ 2 :
            ℝ) : ℂ)) * (u₃ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) -
          (lam : ℂ) * (u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))))) t ↔
      ((c₁ - ((‖u₁‖ ^ 2 : ℝ) : ℂ)) * u₁ = 0 ∧
       (c₂ - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * u₁ = 0 ∧
       (c₃ - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂ = 0) := by
  let e := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)); have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hd1 := hasDerivAt_mul_exp_I_mul u₁ ω t; have hd2 := hasDerivAt_mul_exp_I_mul u₂ ω t
  have hd3 := hasDerivAt_mul_exp_I_mul u₃ ω t
  constructor
  · intro h
    have h1 := hd1.unique ((ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t h)
    have h23 := (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t h
    have h2 := hd2.unique ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h23)
    have h3 := hd3.unique ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t h23)
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      norm_mul_exp_I_mul] at h1 h2 h3
    exact ⟨(mul_eq_zero.mp (show ((c₁ - ((‖u₁‖ ^ 2 : ℝ) : ℂ)) * u₁) * e = 0 by
        linear_combination -h1)).resolve_right he_ne,
      (mul_eq_zero.mp (show ((c₂ - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * u₁) * e = 0 by
        linear_combination -h2)).resolve_right he_ne,
      (mul_eq_zero.mp (show ((c₃ - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂) * e = 0 by
        linear_combination -h3)).resolve_right he_ne⟩
  · rintro ⟨h1, h2, h3⟩
    exact HasDerivAt.prodMk
      (hd1.congr_deriv (by rw [norm_mul_exp_I_mul]; linear_combination -h1 * e))
      (HasDerivAt.prodMk
        (hd2.congr_deriv (by rw [norm_mul_exp_I_mul]; linear_combination -h2 * e))
        (hd3.congr_deriv (by rw [norm_mul_exp_I_mul]; linear_combination -h3 * e)))
theorem hasDerivAt_threeCellHopfField_rotating_iff (μ ω lam t : ℝ) (u₁ u₂ u₃ : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (threeCellHopfField μ ω lam (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ↔
      (((μ : ℂ) - (lam : ℂ) - ((‖u₁‖ ^ 2 : ℝ) : ℂ)) * u₁ = 0 ∧
       ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * u₁ = 0 ∧
       ((μ : ℂ) - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂ = 0) := by
  simpa only [threeCellHopfField_apply, sub_add_eq_add_sub] using
    hasDerivAt_rotating_threeCell_iff ((μ : ℂ) - (lam : ℂ)) (μ : ℂ) (μ : ℂ) ω lam t u₁ u₂ u₃
theorem hasDerivAt_threeCellHopfField_rotating_real_iff (μ ω lam t r₁ : ℝ) (u₂ u₃ : ℂ) :
    HasDerivAt (fun s : ℝ ↦ ((r₁ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (threeCellHopfField μ ω lam ((r₁ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ↔
      ((μ - lam - r₁ ^ 2) * r₁ = 0 ∧
       ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * (r₁ : ℂ) = 0 ∧
       ((μ : ℂ) - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂ = 0) := by
  rw [hasDerivAt_threeCellHopfField_rotating_iff]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_cast
theorem hasDerivAt_threeCellHopfFieldNoSelf_rotating_iff (μ ω lam t : ℝ) (u₁ u₂ u₃ : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (threeCellHopfFieldNoSelf μ ω lam (u₁ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ↔
      (((μ : ℂ) - ((‖u₁‖ ^ 2 : ℝ) : ℂ)) * u₁ = 0 ∧
       ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * u₁ = 0 ∧
       ((μ : ℂ) - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂ = 0) :=
  hasDerivAt_rotating_threeCell_iff (μ : ℂ) (μ : ℂ) (μ : ℂ) ω lam t u₁ u₂ u₃
theorem hasDerivAt_threeCellHopfFieldNoSelf_rotating_real_iff (μ ω lam t r₁ : ℝ) (u₂ u₃ : ℂ) :
    HasDerivAt (fun s : ℝ ↦ ((r₁ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))))
      (threeCellHopfFieldNoSelf μ ω lam ((r₁ : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₂ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)),
        u₃ * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) t ↔
      ((μ - r₁ ^ 2) * r₁ = 0 ∧
       ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * (r₁ : ℂ) = 0 ∧
       ((μ : ℂ) - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂ = 0) := by
  rw [hasDerivAt_threeCellHopfFieldNoSelf_rotating_iff]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_cast
theorem norm_threeCellHopfFieldNoSelf_cellTwo_eq {μ lam : ℝ} {u₂ : ℂ}
    (h2 : ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * (Real.sqrt μ : ℂ) = 0) :
    |‖u₂‖ ^ 2 - μ| * ‖u₂‖ = |lam| * Real.sqrt μ := by
  have heq : ((μ - ‖u₂‖ ^ 2 : ℝ) : ℂ) * u₂ = ((lam * Real.sqrt μ : ℝ) : ℂ) := by
    push_cast at h2 ⊢; linear_combination h2
  have hnorm := congrArg norm heq
  rwa [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sub_comm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg μ)] at hnorm
theorem norm_threeCellHopfFieldNoSelf_cellThree_eq {μ lam : ℝ} {u₂ u₃ : ℂ}
    (h3 : ((μ : ℂ) - ((‖u₃‖ ^ 2 : ℝ) : ℂ)) * u₃ - (lam : ℂ) * u₂ = 0) :
    |‖u₃‖ ^ 2 - μ| * ‖u₃‖ = |lam| * ‖u₂‖ := by
  have heq : ((μ - ‖u₃‖ ^ 2 : ℝ) : ℂ) * u₃ = (lam : ℂ) * u₂ := by
    push_cast at h3 ⊢; linear_combination h3
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using congrArg norm heq
private lemma real_forced_cubic_of_small_mu {μ rhs : ℝ} {u : ℂ} (hμ : 0 < μ) (hrhs : 0 < rhs)
    (hsmall : 4 * μ ^ 3 < 27 * rhs ^ 2)
    (heq : ((μ : ℂ) - ((‖u‖ ^ 2 : ℝ) : ℂ)) * u - (rhs : ℂ) = 0) :
    u.im = 0 ∧ u.re < 0 ∧ Real.sqrt μ < ‖u‖ ∧ ‖u‖ ^ 3 - μ * ‖u‖ = rhs := by
  have heq' : ((μ - ‖u‖ ^ 2 : ℝ) : ℂ) * u = (rhs : ℂ) := by
    push_cast at heq ⊢; linear_combination heq
  have him : u.im = 0 := by
    have h0 := congrArg Complex.im heq'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left fun h0 ↦
      hrhs.ne' (Complex.ofReal_injective (by simpa [h0] using heq' : (0 : ℂ) = (rhs : ℂ)).symm)
  have hns : ‖u‖ ^ 2 = u.re ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
  have hre_eq : (μ - u.re ^ 2) * u.re = rhs := by
    rw [hns] at heq'
    have h0 := congrArg Complex.re heq'
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
    exact h0
  have hre_neg : u.re < 0 := by
    by_contra hge
    have hpos : 0 < u.re := lt_of_le_of_ne (not_lt.mp hge) fun h0 ↦ by
      rw [← h0, mul_zero] at hre_eq; linarith
    have hle_mu : u.re ^ 2 ≤ μ := by
      by_contra hgt; exact absurd (mul_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp hgt)) hpos)
        (by linarith)
    have hnonneg : 0 ≤ 4 * μ ^ 3 - 27 * u.re ^ 2 * (μ - u.re ^ 2) ^ 2 := by
      rw [show 4 * μ ^ 3 - 27 * u.re ^ 2 * (μ - u.re ^ 2) ^ 2 =
        (μ - 3 * u.re ^ 2) ^ 2 * (4 * μ - 3 * u.re ^ 2) by ring]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    have hsq_eq : u.re ^ 2 * (μ - u.re ^ 2) ^ 2 = rhs ^ 2 := by rw [← hre_eq]; ring
    linarith
  have hnorm_eq : ‖u‖ = -u.re :=
    (sq_eq_sq₀ (norm_nonneg u) (neg_pos.mpr hre_neg).le).mp (by rw [hns]; ring)
  have hgt_sqrt : Real.sqrt μ < ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_lt_sqrt hμ.le (by nlinarith [norm_nonneg u])
  exact ⟨him, hre_neg, hgt_sqrt, by rw [hnorm_eq]; linear_combination hre_eq⟩
/-- When `0 < μ`, `0 < lam`, and `4 * μ ^ 2 < 27 * lam ^ 2`, any rotating-frame solution of cell 2
without self-coupling (`u₁ = √μ`) is real negative with `‖u₂‖ ^ 3 - μ * ‖u₂‖ = lam * √μ`. -/
theorem norm_cube_sub_mul_eq_of_threeCellHopfFieldNoSelf {μ lam : ℝ} {u₂ : ℂ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsmall : 4 * μ ^ 2 < 27 * lam ^ 2)
    (h2 : ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * (Real.sqrt μ : ℂ) = 0) :
    u₂.im = 0 ∧ u₂.re < 0 ∧ Real.sqrt μ < ‖u₂‖ ∧ ‖u₂‖ ^ 3 - μ * ‖u₂‖ = lam * Real.sqrt μ := by
  have hsmall' : 4 * μ ^ 3 < 27 * (lam * Real.sqrt μ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ.le]; nlinarith [mul_lt_mul_of_pos_right hsmall hμ]
  refine real_forced_cubic_of_small_mu hμ (mul_pos hlam (Real.sqrt_pos.mpr hμ)) hsmall' ?_
  push_cast at h2 ⊢; exact h2
private lemma existsUnique_pos_root_cube_sub_mul {μ rhs : ℝ} (hμ : 0 < μ) (hrhs : 0 < rhs)
    (hsmall : 4 * μ ^ 3 < 27 * rhs ^ 2) :
    ∃! u : ℂ, ((μ : ℂ) - ((‖u‖ ^ 2 : ℝ) : ℂ)) * u - (rhs : ℂ) = 0 := by
  let g : ℝ → ℝ := fun r ↦ r ^ 3 - μ * r - rhs
  have hga : g (Real.sqrt μ) ≤ 0 := by
    dsimp [g]; rw [show Real.sqrt μ ^ 3 - μ * Real.sqrt μ - rhs =
      Real.sqrt μ * (Real.sqrt μ ^ 2 - μ) - rhs by ring, Real.sq_sqrt hμ.le]; linarith
  have hgb : 0 ≤ g (Real.sqrt μ + rhs + 1) := by
    dsimp [g]; have := Real.sq_sqrt hμ.le
    nlinarith [Real.sqrt_nonneg μ, sq_nonneg (Real.sqrt μ), sq_nonneg rhs]
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (show Real.sqrt μ ≤ Real.sqrt μ + rhs + 1 by
    linarith) (((continuous_pow 3).sub (continuous_const.mul continuous_id)).sub continuous_const
      |>.continuousOn) ⟨hga, hgb⟩
  have hr_pos : 0 < r := (Real.sqrt_pos.mpr hμ).trans_le hr_mem.1
  have hr_sol : ((μ : ℂ) - ((‖(-r : ℂ)‖ ^ 2 : ℝ) : ℂ)) * (-r : ℂ) - (rhs : ℂ) = 0 := by
    rw [show ‖(-r : ℂ)‖ ^ 2 = r ^ 2 by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]]
    exact_mod_cast (show (μ - r ^ 2) * (-r) - rhs = 0 by dsimp [g] at hr_eq; linarith)
  refine ⟨(-r : ℂ), hr_sol, fun v hv ↦ ?_⟩
  obtain ⟨hvim, _, _, hvcube⟩ := real_forced_cubic_of_small_mu hμ hrhs hsmall hv
  have hnorm_eq : ‖v‖ = r := by
    by_contra hne
    have h1 : μ < ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have h2 : μ ≤ r ^ 2 := by
      rw [← Real.sq_sqrt hμ.le]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg μ, hr_mem.1]) hr_mem.1
    have hpos_fac : 0 < ‖v‖ ^ 2 + ‖v‖ * r + r ^ 2 - μ := by nlinarith [norm_nonneg v]
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp (show (‖v‖ - r) * (‖v‖ ^ 2 + ‖v‖ * r + r ^ 2 - μ)
      = 0 by dsimp [g] at hr_eq; linear_combination hvcube - hr_eq)).resolve_right hpos_fac.ne'))
  have hv_re : v.re = -r := by
    nlinarith [show v.re ^ 2 = r ^ 2 by
      rw [← hnorm_eq, Complex.sq_norm, Complex.normSq_apply, hvim]; ring]
  apply Complex.ext <;> simp [hv_re, hvim]
/-- For `0 < lam` and `0 < μ` with `4 * μ ^ 2 < 27 * lam ^ 2`, cell 1 at `u₁ = √μ` without
self-coupling determines a unique rotating periodic state `(√μ, u₂, u₃)` in cells 2 and 3. -/
theorem existsUnique_rotatingSol_threeCellHopfFieldNoSelf {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsmall : 4 * μ ^ 2 < 27 * lam ^ 2) :
    ∃! p : ℂ × ℂ,
      ((μ : ℂ) - ((‖p.1‖ ^ 2 : ℝ) : ℂ)) * p.1 - (lam : ℂ) * (Real.sqrt μ : ℂ) = 0 ∧
      ((μ : ℂ) - ((‖p.2‖ ^ 2 : ℝ) : ℂ)) * p.2 - (lam : ℂ) * p.1 = 0 := by
  have hsmall2 : 4 * μ ^ 3 < 27 * (lam * Real.sqrt μ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ.le]; nlinarith [mul_lt_mul_of_pos_right hsmall hμ]
  obtain ⟨u₂, hu₂, hu₂_uniq⟩ := existsUnique_pos_root_cube_sub_mul hμ
    (mul_pos hlam (Real.sqrt_pos.mpr hμ)) hsmall2
  have hu₂' : ((μ : ℂ) - ((‖u₂‖ ^ 2 : ℝ) : ℂ)) * u₂ - (lam : ℂ) * (Real.sqrt μ : ℂ) = 0 := by
    push_cast at hu₂ ⊢; exact hu₂
  obtain ⟨hu₂_im, hu₂_re, hu₂_gt, _⟩ :=
    norm_cube_sub_mul_eq_of_threeCellHopfFieldNoSelf hμ hlam hsmall hu₂'
  let rhs3 : ℝ := lam * (-u₂.re)
  have hnorm_u₂ : ‖u₂‖ = -u₂.re := (sq_eq_sq₀ (norm_nonneg u₂) (neg_pos.mpr hu₂_re).le).mp
    (by rw [Complex.sq_norm, Complex.normSq_apply, hu₂_im]; ring)
  have hsmall3 : 4 * μ ^ 3 < 27 * rhs3 ^ 2 := by
    have hle : lam * Real.sqrt μ < rhs3 := mul_lt_mul_of_pos_left (hnorm_u₂ ▸ hu₂_gt) hlam
    have hpos : 0 < lam * Real.sqrt μ := mul_pos hlam (Real.sqrt_pos.mpr hμ)
    nlinarith [hsmall2]
  obtain ⟨v₃, hv₃, hv₃_uniq⟩ :=
    existsUnique_pos_root_cube_sub_mul hμ (mul_pos hlam (neg_pos.mpr hu₂_re)) hsmall3
  have hu₂_coe : u₂ = -((-u₂.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hu₂_im]
  have hv₃_eq : ((μ : ℂ) - ((‖-v₃‖ ^ 2 : ℝ) : ℂ)) * (-v₃) - (lam : ℂ) * u₂ = 0 := by
    rw [norm_neg, hu₂_coe]; push_cast [rhs3] at hv₃ ⊢; linear_combination -hv₃
  refine ⟨(u₂, -v₃), ⟨hu₂', hv₃_eq⟩, fun ⟨w₂, w₃⟩ ⟨hw₂, hw₃⟩ ↦ ?_⟩
  have hw₂_eq : w₂ = u₂ := hu₂_uniq w₂ (by push_cast at hw₂ ⊢; exact hw₂)
  dsimp only at hw₃; rw [hw₂_eq, hu₂_coe] at hw₃
  have hw₃_neg : ((μ : ℂ) - ((‖-w₃‖ ^ 2 : ℝ) : ℂ)) * (-w₃) - (rhs3 : ℂ) = 0 := by
    rw [norm_neg]; push_cast [rhs3] at hw₃ ⊢; linear_combination -hw₃
  simp [hw₂_eq, show w₃ = -v₃ by linear_combination -(hv₃_uniq (-w₃) hw₃_neg)]
/-- As `μ → 0⁺` for fixed `lam > 0`, cell 2 in `threeCellHopfFieldNoSelf` (with `u₁ = √μ`)
satisfies `‖u₂ μ‖ ^ 3 / (lam * √μ) → 1`. -/
theorem tendsto_cellTwo_norm_cube_div_of_threeCellHopfFieldNoSelf {lam : ℝ} (hlam : 0 < lam)
    {u₂ : ℝ → ℂ} (hu₂ : ∀ᶠ (μ : ℝ) in 𝓝[>] (0 : ℝ),
      ((μ : ℂ) - ((‖u₂ μ‖ ^ 2 : ℝ) : ℂ)) * u₂ μ - (lam : ℂ) * (Real.sqrt μ : ℂ) = 0) :
    Tendsto (fun μ : ℝ ↦ ‖u₂ μ‖ ^ 3 / (lam * Real.sqrt μ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hev_eq : ∀ᶠ (μ : ℝ) in 𝓝[>] (0 : ℝ),
      0 < μ ∧ Real.sqrt μ < ‖u₂ μ‖ ∧ ‖u₂ μ‖ ^ 3 - μ * ‖u₂ μ‖ = lam * Real.sqrt μ := by
    have hlt : ∀ᶠ (μ : ℝ) in 𝓝[>] (0 : ℝ), 4 * μ ^ 2 < 27 * lam ^ 2 :=
      ((by fun_prop : ContinuousAt (fun μ : ℝ ↦ 4 * μ ^ 2) 0).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by nlinarith [hlam]))
    filter_upwards [hu₂, self_mem_nhdsWithin, hlt] with μ h2 hμ hsmall
    exact ⟨hμ, (norm_cube_sub_mul_eq_of_threeCellHopfFieldNoSelf hμ hlam hsmall h2).2.2.1,
      (norm_cube_sub_mul_eq_of_threeCellHopfFieldNoSelf hμ hlam hsmall h2).2.2.2⟩
  have hsub_zero : Tendsto (fun μ : ℝ ↦ μ / ‖u₂ μ‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpow : Tendsto (fun μ : ℝ ↦ μ ^ 2 / lam ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : ContinuousAt (fun μ : ℝ ↦ μ ^ 2 / lam ^ 2) 0).tendsto.mono_left
        nhdsWithin_le_nhds)
    filter_upwards [hev_eq, hpow.eventually (Iio_mem_nhds (pow_pos hε 3))] with μ
      ⟨hμ, hgt, hcube⟩ hμ_small
    have hu_pos : 0 < ‖u₂ μ‖ := (Real.sqrt_pos.mpr hμ).trans hgt
    have hrhs_nn : 0 ≤ lam * Real.sqrt μ := by positivity
    have hgt_rhs : lam * Real.sqrt μ < ‖u₂ μ‖ ^ 3 := by nlinarith
    have hsq_lt : lam ^ 2 * μ < (‖u₂ μ‖ ^ 2) ^ 3 := by
      have hsq' : (lam * Real.sqrt μ) ^ 2 < (‖u₂ μ‖ ^ 3) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hμ.le] at hsq'
      linarith [show (‖u₂ μ‖ ^ 3) ^ 2 = (‖u₂ μ‖ ^ 2) ^ 3 by ring]
    have hcube_lt : (μ / ‖u₂ μ‖ ^ 2) ^ 3 < ε ^ 3 := calc
      (μ / ‖u₂ μ‖ ^ 2) ^ 3 = μ ^ 3 / (‖u₂ μ‖ ^ 2) ^ 3 := by ring
      _ ≤ μ ^ 3 / (lam ^ 2 * μ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lt.le
      _ = μ ^ 2 / lam ^ 2 := by field_simp [hμ.ne', hlam.ne']
      _ < ε ^ 3 := hμ_small
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hμ.le (sq_nonneg _))]
    exact lt_of_pow_lt_pow_left₀ 3 hε.le hcube_lt
  have hinv : Tendsto (fun μ : ℝ ↦ (lam * Real.sqrt μ) / ‖u₂ μ‖ ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun μ : ℝ ↦ 1 - μ / ‖u₂ μ‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero
    refine h1.congr' ?_
    filter_upwards [hev_eq] with μ ⟨hμ, hgt, hcube⟩
    rw [← hcube]; field_simp [((Real.sqrt_pos.mpr hμ).trans hgt).ne']
  have hinv_inv := hinv.inv₀ one_ne_zero; rw [inv_one] at hinv_inv
  exact hinv_inv.congr' <| by filter_upwards [hev_eq] with _ _; rw [inv_div]
/-- As `μ → 0⁺` for fixed `lam > 0`, cell 2 in `threeCellHopfFieldNoSelf` (with `u₁ = √μ`)
exhibits the accelerated `μ^{1/6}` amplitude scaling `‖u₂ μ‖ / (lam^{1/3} μ^{1/6}) → 1`. -/
theorem tendsto_cellTwo_norm_div_rpow_of_threeCellHopfFieldNoSelf {lam : ℝ} (hlam : 0 < lam)
    {u₂ : ℝ → ℂ} (hu₂ : ∀ᶠ (μ : ℝ) in 𝓝[>] (0 : ℝ),
      ((μ : ℂ) - ((‖u₂ μ‖ ^ 2 : ℝ) : ℂ)) * u₂ μ - (lam : ℂ) * (Real.sqrt μ : ℂ) = 0) :
    Tendsto (fun μ : ℝ ↦ ‖u₂ μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcbrt : Tendsto (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) (𝓝 1) (𝓝 1) := by
    simpa only [Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 / 3) (Or.inl one_ne_zero)).tendsto
  refine (hcbrt.comp (tendsto_cellTwo_norm_cube_div_of_threeCellHopfFieldNoSelf hlam hu₂)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  have hden : 0 < lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ) := by positivity
  have hden_cube : (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ)) ^ 3 = lam * Real.sqrt μ := by
    rw [mul_pow, ← Real.rpow_natCast (lam ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_natCast (μ ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hlam.le,
      ← Real.rpow_mul hμ.le, Real.sqrt_eq_rpow]; norm_num
  dsimp only [Function.comp_def]
  rw [show ‖u₂ μ‖ ^ 3 / (lam * Real.sqrt μ) =
      (‖u₂ μ‖ / (lam ^ (1 / 3 : ℝ) * μ ^ (1 / 6 : ℝ))) ^ 3 by rw [div_pow, hden_cube],
    ← Real.rpow_natCast (_ / _) 3, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hden.le)]
  norm_num
end ThreeCellHopf

/-! ### 2. Section 2.2 — Beam Steering, Radiation Field, and Array Factor -/

section BeamSteering
/-- Array factor `A(Ψ)` of an `N`-element linear antenna array with constant phase shift `θ`
between consecutive elements. -/
noncomputable def arrayFactor (N : ℕ) (Ψ θ : ℝ) : ℂ :=
  (1 / (N : ℂ)) * ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k : ℂ) * ((Ψ + θ : ℝ) : ℂ))
theorem arrayFactor_def (N : ℕ) (Ψ θ : ℝ) : arrayFactor N Ψ θ =
    (1 / (N : ℂ)) *
      ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k : ℂ) * ((Ψ + θ : ℝ) : ℂ)) := rfl
@[simp, grind =] theorem arrayFactor_zero (Ψ θ : ℝ) : arrayFactor 0 Ψ θ = 0 := by
  simp [arrayFactor_def]
/-- Total far-field pattern `E(P) = A(Ψ) E₀ exp(i k r₀)`. -/
noncomputable def radiationField (N : ℕ) (Ψ θ : ℝ) (E₀ : ℂ) (k r₀ : ℝ) : ℂ :=
  arrayFactor N Ψ θ * E₀ * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ))
theorem radiationField_def (N : ℕ) (Ψ θ : ℝ) (E₀ : ℂ) (k r₀ : ℝ) :
    radiationField N Ψ θ E₀ k r₀ =
      arrayFactor N Ψ θ * E₀ * Complex.exp (Complex.I * (k : ℂ) * (r₀ : ℂ)) := rfl
private lemma exp_sub_one_eq_two_I_sin (α : ℝ) :
    Complex.exp (Complex.I * (α : ℂ)) - 1 =
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Real.sin (α / 2) : ℂ)) := by
  let e : ℂ := Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))
  have h1 : Complex.exp (Complex.I * (α : ℂ)) = e * e := by
    dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : (1 : ℂ) = e * Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) := by
    dsimp [e]; rw [← Complex.exp_add, show Complex.I * ((α / 2 : ℝ) : ℂ) +
      -Complex.I * ((α / 2 : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  have hsin : e - Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (α / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]; dsimp [e]
    rw [show -((α / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((α / 2 : ℝ) : ℂ) by ring,
      show ((α / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((α / 2 : ℝ) : ℂ) by ring,
      show Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) =
        2 * Complex.I * ((Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))) * Complex.I / 2) by
        calc _ = (Complex.exp (-Complex.I * ((α / 2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))) * (-1) := by ring
          _ = _ := by rw [← Complex.I_mul_I]; ring]
  rw [h1, h2, ← mul_sub, hsin]
/-- Equivalence between `arrayFactor` and the closed-form trigonometric formula whenever `N ≥ 1`
and `Real.sin ((Ψ + θ) / 2) ≠ 0`. -/
theorem arrayFactor_eq_sin_div_sin {N : ℕ} (hN : 1 ≤ N) {Ψ θ : ℝ}
    (hsin : Real.sin ((Ψ + θ) / 2) ≠ 0) :
    arrayFactor N Ψ θ =
      ((Real.sin ((N : ℝ) * (Ψ + θ) / 2) / ((N : ℝ) * Real.sin ((Ψ + θ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((N : ℂ) - 1) * ((Ψ + θ : ℝ) : ℂ) / 2) := by
  let α : ℝ := Ψ + θ; let w : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hw_sub := exp_sub_one_eq_two_I_sin α
  have hw_ne1 : w ≠ 1 := sub_ne_zero.mp <| by
    rw [show w - 1 = _ from hw_sub]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin))
  have hsum : ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) =
      (w ^ N - 1) / (w - 1) := by
    have hterm : ∀ k ∈ Finset.range N, Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) = w ^ k :=
      fun k _ ↦ by dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [Finset.sum_congr rfl hterm, geom_sum_eq hw_ne1 N]
  have hwN : w ^ N - 1 = Complex.exp (Complex.I * (((N : ℝ) * α / 2 : ℝ) : ℂ)) *
      (2 * Complex.I * (Real.sin ((N : ℝ) * α / 2) : ℂ)) := by
    rw [show w ^ N = Complex.exp (Complex.I * (((N : ℝ) * α : ℝ) : ℂ)) by
      dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      exp_sub_one_eq_two_I_sin ((N : ℝ) * α)]
  have hexp_ratio : Complex.exp (Complex.I * (((N : ℝ) * α / 2 : ℝ) : ℂ)) /
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((N : ℂ) - 1) * (α : ℂ) / 2) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_c : (Real.sin (α / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [arrayFactor_def, show Ψ + θ = α from rfl, hsum, hwN, show w - 1 = _ from hw_sub]
  have hcancel :
      (1 / (N : ℂ)) * ((Complex.exp (Complex.I * (((N : ℝ) * α / 2 : ℝ) : ℂ)) *
          (2 * Complex.I * (Real.sin ((N : ℝ) * α / 2) : ℂ))) /
        (Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Real.sin (α / 2) : ℂ)))) =
      ((Real.sin ((N : ℝ) * α / 2) / ((N : ℝ) * Real.sin (α / 2)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (((N : ℝ) * α / 2 : ℝ) : ℂ)) /
          Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))) := by
    push_cast; field_simp [hN_ne, hsin_c, Complex.exp_ne_zero _, Complex.I_ne_zero]
  rw [hcancel, hexp_ratio]
/-- Specialization of `arrayFactor_eq_sin_div_sin` at `θ = 0`. -/
theorem arrayFactor_zero_phase_eq_sin_div_sin {N : ℕ} (hN : 1 ≤ N) {Ψ : ℝ}
    (hsin : Real.sin (Ψ / 2) ≠ 0) : arrayFactor N Ψ 0 =
      ((Real.sin ((N : ℝ) * Ψ / 2) / ((N : ℝ) * Real.sin (Ψ / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((N : ℂ) - 1) * (Ψ : ℂ) / 2) := by
  simpa only [add_zero] using arrayFactor_eq_sin_div_sin hN (θ := 0) (by simpa using hsin)
theorem norm_arrayFactor_neg (N : ℕ) (Ψ θ : ℝ) :
    ‖arrayFactor N (-Ψ) (-θ)‖ = ‖arrayFactor N Ψ θ‖ := by
  have hconj : arrayFactor N (-Ψ) (-θ) = starRingEnd ℂ (arrayFactor N Ψ θ) := by
    rw [arrayFactor_def, arrayFactor_def, map_mul, map_div₀, map_one, map_natCast, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal]; push_cast; ring
  rw [hconj, Complex.norm_conj]
theorem norm_arrayFactor_neg_zero (N : ℕ) (Ψ : ℝ) :
    ‖arrayFactor N (-Ψ) 0‖ = ‖arrayFactor N Ψ 0‖ := by
  simpa only [neg_zero] using norm_arrayFactor_neg N Ψ 0
theorem arrayFactor_broadside {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) : arrayFactor N (-θ) θ = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [arrayFactor_def]; simp only [neg_add_cancel, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div]
  exact inv_mul_cancel₀ hN_ne
/-- Universal unit norm bound `‖arrayFactor N Ψ θ‖ ≤ 1` for all `N, Ψ, θ`. -/
theorem norm_arrayFactor_le_one (N : ℕ) (Ψ θ : ℝ) : ‖arrayFactor N Ψ θ‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [arrayFactor_def, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ k ∈ Finset.range N,
        Complex.exp (Complex.I * (k : ℂ) * ((Ψ + θ : ℝ) : ℂ))‖ ≤ (N : ℝ) := calc
      _ ≤ ∑ k ∈ Finset.range N, ‖Complex.exp (Complex.I * (k : ℂ) * ((Ψ + θ : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
          rw [show Complex.I * (k : ℂ) * ((Ψ + θ : ℝ) : ℂ) =
            (((k : ℝ) * (Ψ + θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
          Complex.exp (Complex.I * (k : ℂ) * ((Ψ + θ : ℝ) : ℂ))‖
        ≤ (N : ℝ)⁻¹ * (N : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'
/-- Radiation pattern magnitude is bounded by single-element amplitude: `‖E(P)‖ ≤ ‖E₀‖`. -/
theorem norm_radiationField_le (N : ℕ) (Ψ θ : ℝ) (E₀ : ℂ) (k r₀ : ℝ) :
    ‖radiationField N Ψ θ E₀ k r₀‖ ≤ ‖E₀‖ := by
  rw [radiationField_def, norm_mul, norm_mul,
    show Complex.I * (k : ℂ) * (r₀ : ℂ) = ((k * r₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg E₀) (norm_arrayFactor_le_one N Ψ θ)
/-- At broadside `Ψ = -θ` (`N ≥ 1`), the radiation pattern attains `‖E(P)‖ = ‖E₀‖`. -/
theorem norm_radiationField_broadside {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) (E₀ : ℂ) (k r₀ : ℝ) :
    ‖radiationField N (-θ) θ E₀ k r₀‖ = ‖E₀‖ := by
  rw [radiationField_def, arrayFactor_broadside hN θ, one_mul, norm_mul,
    show Complex.I * (k : ℂ) * (r₀ : ℂ) = ((k * r₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
end BeamSteering

/-! ### 3. Section 3.1 — Two-Cell Pitchfork Feedforward Network and Cell 1 Exact Dynamics -/

section PitchforkSystem
/-- Vector field of the two-cell pitchfork feedforward network: `(x, y) ↦ (μ * x - x ^ 3, (μ + ε)
* y - y ^ 3 - lam * x)`. -/
def pitchforkTwoCellField (μ ε lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (μ * p.1 - p.1 ^ 3, (μ + ε) * p.2 - p.2 ^ 3 - lam * p.1)
theorem pitchforkTwoCellField_def (μ ε lam : ℝ) (p : ℝ × ℝ) :
    pitchforkTwoCellField μ ε lam p =
      (μ * p.1 - p.1 ^ 3, (μ + ε) * p.2 - p.2 ^ 3 - lam * p.1) := rfl
@[simp, grind =] theorem pitchforkTwoCellField_apply (μ ε lam x y : ℝ) :
    pitchforkTwoCellField μ ε lam (x, y) = (μ * x - x ^ 3, (μ + ε) * y - y ^ 3 - lam * x) := rfl
/-- `pitchforkTwoCellField μ ε lam` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_pitchforkTwoCellField (μ ε lam : ℝ) :
    ContDiff ℝ ⊤ (pitchforkTwoCellField μ ε lam) :=
  let h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  let h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  ((contDiff_const.mul h1).sub (h1.pow 3)).prodMk
    (((contDiff_const.mul h2).sub (h2.pow 3)).sub (contDiff_const.mul h1))
/-- `pitchforkTwoCellField μ ε lam` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_pitchforkTwoCellField (μ ε lam : ℝ) :
    LocallyLipschitzOn univ (pitchforkTwoCellField μ ε lam) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := ((contDiff_pitchforkTwoCellField μ ε lam).of_le le_top).contDiffAt
    |>.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
/-- Continuous linear involution `(x, y) ↦ (-x, y)` on `ℝ × ℝ`. -/
def pitchforkFlipXEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun ⟨_, _⟩ ↦ by ext <;> simp) (fun ⟨_, _⟩ ↦ by ext <;> simp)
@[simp, grind =] theorem pitchforkFlipXEquiv_apply (x y : ℝ) :
    pitchforkFlipXEquiv (x, y) = (-x, y) := rfl
@[simp, grind =] theorem pitchforkFlipXEquiv_symm_apply (x y : ℝ) :
    pitchforkFlipXEquiv.symm (x, y) = (-x, y) := rfl
/-- Coupling sign-reversal symmetry: `(x, y) ↦ (-x, y)` conjugates `pitchforkTwoCellField μ ε
(-lam)` to `pitchforkTwoCellField μ ε lam`. -/
theorem pitchforkTwoCellField_neg_lam (μ ε lam : ℝ) (p : ℝ × ℝ) :
    pitchforkFlipXEquiv (pitchforkTwoCellField μ ε (-lam) (pitchforkFlipXEquiv.symm p)) =
      pitchforkTwoCellField μ ε lam p := by
  rcases p with ⟨x, y⟩; simp only [pitchforkFlipXEquiv_symm_apply, pitchforkTwoCellField_apply,
    pitchforkFlipXEquiv_apply, Prod.mk.injEq]; constructor <;> ring
/-- Coupling sign reversal `(lam ↔ -lam)` preserves Lyapunov stability under `(x, y) ↔ (-x, y)`.
-/
theorem isLyapunovStable_pitchforkTwoCellField_neg_lam_iff (μ ε lam x y : ℝ) :
    IsLyapunovStable (pitchforkTwoCellField μ ε (-lam)) (-x, y) ↔
      IsLyapunovStable (pitchforkTwoCellField μ ε lam) (x, y) := by
  have hconj := isLyapunovStable_conj_iff pitchforkFlipXEquiv (pitchforkTwoCellField μ ε (-lam))
    (-x, y)
  rw [show (fun q ↦ pitchforkFlipXEquiv (pitchforkTwoCellField μ ε (-lam)
    (pitchforkFlipXEquiv.symm q))) = pitchforkTwoCellField μ ε lam from
      funext (pitchforkTwoCellField_neg_lam μ ε lam)] at hconj
  simpa using hconj.symm
/-- Coupling sign reversal `(lam ↔ -lam)` preserves local asymptotic stability. -/
theorem isLocallyAsymptoticallyStable_pitchforkTwoCellField_neg_lam_iff (μ ε lam x y : ℝ) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε (-lam)) (-x, y) ↔
      IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (x, y) := by
  have hconj := isLocallyAsymptoticallyStable_conj_iff pitchforkFlipXEquiv
    (pitchforkTwoCellField μ ε (-lam)) (-x, y)
  rw [show (fun q ↦ pitchforkFlipXEquiv (pitchforkTwoCellField μ ε (-lam)
    (pitchforkFlipXEquiv.symm q))) = pitchforkTwoCellField μ ε lam from
      funext (pitchforkTwoCellField_neg_lam μ ε lam)] at hconj
  simpa using hconj.symm
/-- Closed scalar pitchfork ODE vector field `x ↦ μ * x - x ^ 3` of cell 1. -/
def pitchforkCellOneField (μ x : ℝ) : ℝ := μ * x - x ^ 3
theorem pitchforkCellOneField_def (μ x : ℝ) : pitchforkCellOneField μ x = μ * x - x ^ 3 := rfl
@[simp, grind =] theorem pitchforkCellOneField_apply (μ x : ℝ) :
    pitchforkCellOneField μ x = μ * x - x ^ 3 := rfl
theorem contDiff_pitchforkCellOneField (μ : ℝ) : ContDiff ℝ ⊤ (pitchforkCellOneField μ) :=
  (contDiff_const.mul contDiff_id).sub (contDiff_id.pow 3)
theorem locallyLipschitzOn_pitchforkCellOneField (μ : ℝ) :
    LocallyLipschitzOn univ (pitchforkCellOneField μ) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := ((contDiff_pitchforkCellOneField μ).of_le le_top).contDiffAt
    |>.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
/-- Explicit closed-form forward solution of cell 1 (`\dot{x} = μ * x - x ^ 3`, `x(0) = x₀`). -/
noncomputable def pitchforkCellOneSol (μ x₀ t : ℝ) : ℝ :=
  if μ = 0 then x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)
  else x₀ * Real.exp (μ * t) / Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ)
theorem pitchforkCellOneSol_def (μ x₀ t : ℝ) : pitchforkCellOneSol μ x₀ t =
    if μ = 0 then x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)
    else x₀ * Real.exp (μ * t) / Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ) := rfl
theorem pitchforkCellOneSol_of_mu_eq_zero {μ : ℝ} (hμ : μ = 0) (x₀ t : ℝ) :
    pitchforkCellOneSol μ x₀ t = x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t) := by
  simp [pitchforkCellOneSol_def, hμ]
theorem pitchforkCellOneSol_of_mu_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (x₀ t : ℝ) :
    pitchforkCellOneSol μ x₀ t =
      x₀ * Real.exp (μ * t) / Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ) := by
  simp [pitchforkCellOneSol_def, hμ]
@[simp, grind =] theorem pitchforkCellOneSol_zero_time (μ x₀ : ℝ) :
    pitchforkCellOneSol μ x₀ 0 = x₀ := by by_cases hμ : μ = 0 <;> simp [pitchforkCellOneSol_def, hμ]
@[simp, grind =] theorem pitchforkCellOneSol_zero_state (μ t : ℝ) :
    pitchforkCellOneSol μ 0 t = 0 := by by_cases hμ : μ = 0 <;> simp [pitchforkCellOneSol_def, hμ]
private lemma cellOne_denom_pos {μ x₀ t : ℝ} (hμ : μ ≠ 0) (ht : 0 ≤ t) :
    0 < 1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ := by
  have hdiv : 0 ≤ (Real.exp (2 * μ * t) - 1) / μ := by
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)))
        hneg.le
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hpos.le
  rw [mul_div_assoc]; linarith [mul_nonneg (sq_nonneg x₀) hdiv]
/-- For `t ≥ 0`, `pitchforkCellOneSol μ x₀` satisfies `HasDerivAt` for cell 1's ODE. -/
theorem hasDerivAt_pitchforkCellOneSol (μ x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (pitchforkCellOneSol μ x₀)
      (pitchforkCellOneField μ (pitchforkCellOneSol μ x₀ t)) t := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [show pitchforkCellOneSol 0 x₀ = fun s ↦ x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * s) from
      funext (pitchforkCellOneSol_of_mu_eq_zero rfl x₀)]
    let g : ℝ → ℝ := fun s ↦ 1 + 2 * x₀ ^ 2 * s; have hgt : 0 < g t := by dsimp [g]; positivity
    have hg : HasDerivAt g (2 * x₀ ^ 2) t :=
      (((hasDerivAt_id' t).const_mul (2 * x₀ ^ 2)).const_add 1).congr_deriv (by ring)
    have hs := hg.sqrt hgt.ne'
    have hs_pos : 0 < Real.sqrt (g t) := Real.sqrt_pos.mpr hgt
    refine ((hasDerivAt_const t x₀).div hs hs_pos.ne').congr_deriv ?_
    set s := Real.sqrt (g t); have hsq : s ^ 2 = g t := Real.sq_sqrt hgt.le
    dsimp only [pitchforkCellOneField_apply]; rw [show Real.sqrt (1 + 2 * x₀ ^ 2 * t) = s from rfl]
    field_simp [hs_pos.ne']; rw [hsq]; dsimp [g]; ring
  · rw [show pitchforkCellOneSol μ x₀ = fun s ↦
        x₀ * Real.exp (μ * s) / Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * s) - 1) / μ) from
      funext (pitchforkCellOneSol_of_mu_ne_zero hμ x₀)]
    let g : ℝ → ℝ := fun s ↦ 1 + x₀ ^ 2 * (Real.exp (2 * μ * s) - 1) / μ
    have hgt : 0 < g t := cellOne_denom_pos hμ ht
    have hg_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * μ * s)) (2 * μ * Real.exp (2 * μ * t)) t :=
      (((hasDerivAt_id' t).const_mul (2 * μ)).exp).congr_deriv (by ring)
    have hg : HasDerivAt g (2 * x₀ ^ 2 * Real.exp (2 * μ * t)) t := by
      have hadd := ((hg_exp.sub_const 1).const_mul (x₀ ^ 2 / μ)).const_add 1
      rw [show (fun s : ℝ ↦ 1 + (x₀ ^ 2 / μ) * (Real.exp (2 * μ * s) - 1)) = g from
        funext fun s ↦ by dsimp [g]; ring] at hadd
      exact hadd.congr_deriv (by field_simp [hμ])
    have hs_pos : 0 < Real.sqrt (g t) := Real.sqrt_pos.mpr hgt
    have hnum : HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (μ * s)) (x₀ * (μ * Real.exp (μ * t))) t :=
      ((((hasDerivAt_id' t).const_mul μ).exp).congr_deriv (by ring)).const_mul x₀
    refine (hnum.div (hg.sqrt hgt.ne') hs_pos.ne').congr_deriv ?_
    set s := Real.sqrt (g t); have hsq : s ^ 2 = g t := Real.sq_sqrt hgt.le
    have hexp_sq : Real.exp (2 * μ * t) = Real.exp (μ * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_sq' : Real.exp (μ * t * 2) = Real.exp (μ * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only [pitchforkCellOneField_apply]
    rw [show Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ) = s from rfl]
    field_simp [hs_pos.ne']; rw [hsq]; dsimp [g]; rw [hexp_sq, hexp_sq']
theorem isGlobalForwardODESol_pitchforkCellOneSol (μ x₀ : ℝ) :
    IsGlobalForwardODESol (pitchforkCellOneField μ) univ x₀ (pitchforkCellOneSol μ x₀) :=
  ⟨pitchforkCellOneSol_zero_time μ x₀, fun _ _ ↦ mem_univ _,
    fun _ ht ↦ (hasDerivAt_pitchforkCellOneSol μ x₀ ht).hasDerivWithinAt⟩
theorem eq_pitchforkCellOneSol_of_isGlobalForwardODESol {μ x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsGlobalForwardODESol (pitchforkCellOneField μ) univ x₀ x) :
    EqOn x (pitchforkCellOneSol μ x₀) (Ici 0) :=
  eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_pitchforkCellOneField μ)
    hx (isGlobalForwardODESol_pitchforkCellOneSol μ x₀)
theorem fst_eq_pitchforkCellOneSol_of_isGlobalForwardODESol {μ ε lam x₀ y₀ : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (pitchforkTwoCellField μ ε lam) univ (x₀, y₀) z) :
    EqOn (fun t ↦ (z t).1) (pitchforkCellOneSol μ x₀) (Ici 0) :=
  eq_pitchforkCellOneSol_of_isGlobalForwardODESol ⟨congrArg Prod.fst hz.apply_zero,
    fun _ _ ↦ mem_univ _, fun t ht ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)⟩
private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop ha))).congr fun t ↦ congrArg Real.exp (neg_mul a t).symm
/-- Global convergence of cell 1 to `0` when `μ ≤ 0 ∨ x₀ = 0`. -/
theorem tendsto_pitchforkCellOneSol_zero_of_nonpos {μ x₀ : ℝ} (h : μ ≤ 0 ∨ x₀ = 0) :
    Tendsto (pitchforkCellOneSol μ x₀) atTop (𝓝 0) := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [show pitchforkCellOneSol μ 0 = fun _ ↦ 0 from funext (pitchforkCellOneSol_zero_state μ)]
    exact tendsto_const_nhds
  · rcases (h.resolve_right hx₀).eq_or_lt with rfl | hμ_neg
    · rw [show pitchforkCellOneSol 0 x₀ = fun t ↦ x₀ * (Real.sqrt (1 + 2 * x₀ ^ 2 * t))⁻¹ from
        funext fun t ↦ by rw [pitchforkCellOneSol_of_mu_eq_zero rfl, div_eq_mul_inv]]
      have hsqrt := Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
        (tendsto_id.const_mul_atTop (mul_pos two_pos (sq_pos_of_ne_zero hx₀))))
      simpa only [mul_zero, Function.comp_def, id_eq] using
        (tendsto_const_nhds (x := x₀)).mul (tendsto_inv_atTop_zero.comp hsqrt)
    · rw [show pitchforkCellOneSol μ x₀ = fun t ↦
          x₀ * Real.exp (μ * t) / Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ) from
        funext (pitchforkCellOneSol_of_mu_ne_zero hμ_neg.ne x₀)]
      have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (μ * t)) atTop (𝓝 0) :=
        (tendsto_exp_neg_mul_atTop (neg_pos.mpr hμ_neg)).congr fun _ ↦ by ring_nf
      have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * μ * t)) atTop (𝓝 0) :=
        (tendsto_exp_neg_mul_atTop (by linarith : 0 < -(2 * μ))).congr fun _ ↦ by ring_nf
      have hnum : Tendsto (fun t : ℝ ↦ x₀ * Real.exp (μ * t)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := x₀)).mul hexp1
      have hden_lim : 0 < Real.sqrt (1 + x₀ ^ 2 * (0 - 1) / μ) := Real.sqrt_pos.mpr <| by
        rw [show x₀ ^ 2 * (0 - 1) / μ = x₀ ^ 2 / (-μ) by ring]
        linarith [div_pos (sq_pos_of_ne_zero hx₀) (neg_pos.mpr hμ_neg)]
      have hden := (Real.continuous_sqrt.tendsto _).comp <| (tendsto_const_nhds (x := (1 : ℝ))).add
        ((((tendsto_const_nhds (x := x₀ ^ 2)).mul
          (hexp2.sub (tendsto_const_nhds (x := (1 : ℝ)))))).div_const μ)
      have hdiv := hnum.div hden hden_lim.ne'
      rw [zero_div] at hdiv; exact hdiv.congr' (Eventually.of_forall fun _ ↦ rfl)
private lemma tendsto_pitchforkCellOneSol_pos_branch {μ x₀ : ℝ} (hμ : 0 < μ) (hx₀ : x₀ ≠ 0) :
    Tendsto (pitchforkCellOneSol μ x₀) atTop (𝓝 (x₀ / (|x₀| / Real.sqrt μ))) := by
  have heq : ∀ᶠ t in atTop, pitchforkCellOneSol μ x₀ t =
      x₀ / Real.sqrt (Real.exp (-2 * μ * t) + x₀ ^ 2 * (1 - Real.exp (-2 * μ * t)) / μ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [pitchforkCellOneSol_of_mu_ne_zero hμ.ne' x₀ t]
    have hden_pos := cellOne_denom_pos hμ.ne' ht (x₀ := x₀); have hexp_pos := Real.exp_pos (μ * t)
    have hsqrt_div : Real.sqrt (1 + x₀ ^ 2 * (Real.exp (2 * μ * t) - 1) / μ) / Real.exp (μ * t) =
        Real.sqrt (Real.exp (-2 * μ * t) + x₀ ^ 2 * (1 - Real.exp (-2 * μ * t)) / μ) := by
      rw [← Real.sqrt_sq hexp_pos.le, ← Real.sqrt_div hden_pos.le,
        show Real.exp (2 * μ * t) = Real.exp (μ * t) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
        show Real.exp (-2 * μ * t) = (Real.exp (μ * t) ^ 2)⁻¹ by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
      congr 1; field_simp [hexp_pos.ne', hμ.ne']
    rw [← hsqrt_div]; field_simp [hexp_pos.ne']
  have hexp_neg : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t)) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (by linarith : 0 < 2 * μ)).congr fun _ ↦ by ring_nf
  have hinside' : Tendsto (fun t ↦ Real.exp (-2 * μ * t) + x₀ ^ 2 *
      (1 - Real.exp (-2 * μ * t)) / μ) atTop (𝓝 (x₀ ^ 2 / μ)) := by
    simpa only [zero_add, sub_zero, mul_one] using hexp_neg.add ((((tendsto_const_nhds
      (x := x₀ ^ 2)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg))).div_const μ)
  have hden : Tendsto (fun t ↦ Real.sqrt (Real.exp (-2 * μ * t) + x₀ ^ 2 *
      (1 - Real.exp (-2 * μ * t)) / μ)) atTop (𝓝 (|x₀| / Real.sqrt μ)) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_div (sq_nonneg x₀)]
    exact (Real.continuous_sqrt.tendsto _).comp hinside'
  exact ((tendsto_const_nhds (x := x₀)).div hden
    (div_ne_zero (abs_ne_zero.mpr hx₀) (Real.sqrt_pos.mpr hμ).ne')).congr' (EventuallyEq.symm heq)
theorem tendsto_pitchforkCellOneSol_sqrt_of_pos {μ x₀ : ℝ} (hμ : 0 < μ) (hx₀ : 0 < x₀) :
    Tendsto (pitchforkCellOneSol μ x₀) atTop (𝓝 (Real.sqrt μ)) := by
  have h := tendsto_pitchforkCellOneSol_pos_branch hμ hx₀.ne'
  rwa [abs_of_pos hx₀, div_div_eq_mul_div, mul_div_cancel_left₀ _ hx₀.ne'] at h
theorem tendsto_pitchforkCellOneSol_neg_sqrt_of_neg {μ x₀ : ℝ} (hμ : 0 < μ) (hx₀ : x₀ < 0) :
    Tendsto (pitchforkCellOneSol μ x₀) atTop (𝓝 (-Real.sqrt μ)) := by
  have h := tendsto_pitchforkCellOneSol_pos_branch hμ hx₀.ne
  rwa [abs_of_neg hx₀, div_div_eq_mul_div,
    show x₀ * Real.sqrt μ / -x₀ = -Real.sqrt μ by field_simp [hx₀.ne]] at h
theorem tendsto_pitchforkCellOneSol (μ x₀ : ℝ) :
    Tendsto (pitchforkCellOneSol μ x₀) atTop
      (𝓝 (if μ ≤ 0 ∨ x₀ = 0 then 0 else if 0 < x₀ then Real.sqrt μ else -Real.sqrt μ)) := by
  split_ifs with h1 h2
  · exact tendsto_pitchforkCellOneSol_zero_of_nonpos h1
  · push Not at h1; exact tendsto_pitchforkCellOneSol_sqrt_of_pos h1.1 h2
  · push Not at h1 h2
    exact tendsto_pitchforkCellOneSol_neg_sqrt_of_neg h1.1 (lt_of_le_of_ne h2 h1.2)
/-- Explicit half-width `M` of a positively invariant trapping rectangle `[-M, M]²`. -/
def pitchforkTrapBound (μ ε lam x₀ y₀ : ℝ) : ℝ :=
  max |x₀| (max |y₀| (max (|μ| + 1) (|μ + ε| + |lam| + 1)))
theorem pitchforkTrapBound_def (μ ε lam x₀ y₀ : ℝ) : pitchforkTrapBound μ ε lam x₀ y₀ =
    max |x₀| (max |y₀| (max (|μ| + 1) (|μ + ε| + |lam| + 1))) := rfl
/-- Compact symmetric rectangle `[-M, M] × [-M, M]` in `ℝ × ℝ`. -/
def pitchforkTrapBox (M : ℝ) : Set (ℝ × ℝ) := Icc (-M) M ×ˢ Icc (-M) M
theorem pitchforkTrapBox_def (M : ℝ) : pitchforkTrapBox M = Icc (-M) M ×ˢ Icc (-M) M := rfl
@[simp, grind =] theorem mem_pitchforkTrapBox_iff {M : ℝ} {p : ℝ × ℝ} :
    p ∈ pitchforkTrapBox M ↔ |p.1| ≤ M ∧ |p.2| ≤ M := by
  simp only [pitchforkTrapBox_def, mem_prod, mem_Icc, abs_le]
theorem isCompact_pitchforkTrapBox (M : ℝ) : IsCompact (pitchforkTrapBox M) :=
  isCompact_Icc.prod isCompact_Icc
private lemma abs_le_of_sq_barrier {u u' : ℝ → ℝ} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : |u 0| ≤ M)
    (hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun r ↦ u r ^ 2) (u' s) (Ici s) s)
    (hdec : ∀ s ∈ Ico 0 T, M ^ 2 < u s ^ 2 → u' s ≤ 0) :
    ∀ t ∈ Icc 0 T, |u t| ≤ M := by
  have hIco := le_of_hasDerivWithinAt_nonpos_of_gt (hu.pow 2 |>.mono Ico_subset_Icc_self) hd
    (sq_le_sq' (by linarith [abs_le.mp hu0]) (abs_le.mp hu0).2) hdec
  intro t ht
  have hsq : u t ^ 2 ≤ M ^ 2 := by
    rcases ht.2.eq_or_lt with h_eq | hlt
    · rw [h_eq]
      have hne : (𝓝[Ioo (0 : ℝ) T] T).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT hT]; infer_instance
      exact le_of_tendsto (((hu.pow 2) T ⟨hT.le, le_rfl⟩).mono_left
        (nhdsWithin_mono T Ioo_subset_Icc_self))
        (eventually_nhdsWithin_of_forall fun s hs ↦ hIco s ⟨hs.1.le, hs.2⟩)
    · exact hIco t ⟨ht.1, hlt⟩
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hM] using Real.sqrt_le_sqrt hsq
/-- Every local forward ODE solution of `pitchforkTwoCellField μ ε lam` starting at `(x₀, y₀)`
remains in `pitchforkTrapBox M` whenever `pitchforkTrapBound μ ε lam x₀ y₀ ≤ M`. -/
theorem pitchforkTwoCell_trapped_in_box {μ ε lam x₀ y₀ M : ℝ}
    (hM : pitchforkTrapBound μ ε lam x₀ y₀ ≤ M) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ × ℝ}
    (hz : IsLocalForwardODESol (pitchforkTwoCellField μ ε lam) univ (x₀, y₀) T z) :
    ∀ t ∈ Icc 0 T, z t ∈ pitchforkTrapBox M := by
  have hB : max |x₀| (max |y₀| (max (|μ| + 1) (|μ + ε| + |lam| + 1))) ≤ M := hM
  have hx₀_le : |x₀| ≤ M := (le_max_left _ _).trans hB
  have hy₀_le : |y₀| ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hμ_le : |μ| + 1 ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hε_le : |μ + ε| + |lam| + 1 ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hM1 : 1 ≤ M := by linarith [abs_nonneg μ]
  have hM0 : 0 ≤ M := by linarith
  rcases hT.eq_or_lt with h0 | hT_pos
  · intro t ht; obtain rfl : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
    rw [hz.apply_zero, mem_pitchforkTrapBox_iff]; exact ⟨hx₀_le, hy₀_le⟩
  · have h1_Icc : ∀ t ∈ Icc 0 T, |(z t).1| ≤ M := by
      refine abs_le_of_sq_barrier (u' := fun s ↦ 2 * (z s).1 * (μ * (z s).1 - (z s).1 ^ 3))
        hT_pos hM0 (continuous_fst.comp_continuousOn hz.continuousOn)
        (by rw [hz.apply_zero]; exact hx₀_le) (fun s hs ↦ by
          have h1 : HasDerivWithinAt (fun r ↦ (z r).1) (μ * (z s).1 - (z s).1 ^ 3) (Ici s) s :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
              (hz.hasDerivWithinAt_Ici hs)
          simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)) fun s _ hgt ↦ by
        have hMsq : μ < M ^ 2 := by
          linarith [le_abs_self μ, le_self_pow₀ hM1 (two_ne_zero : (2 : ℕ) ≠ 0)]
        nlinarith [sq_nonneg (z s).1]
    have h2_Icc : ∀ t ∈ Icc 0 T, |(z t).2| ≤ M := by
      refine abs_le_of_sq_barrier
        (u' := fun s ↦ 2 * (z s).2 * ((μ + ε) * (z s).2 - (z s).2 ^ 3 - lam * (z s).1))
        hT_pos hM0 (continuous_snd.comp_continuousOn hz.continuousOn)
        (by rw [hz.apply_zero]; exact hy₀_le) (fun s hs ↦ by
          have h2 : HasDerivWithinAt (fun r ↦ (z r).2)
              ((μ + ε) * (z s).2 - (z s).2 ^ 3 - lam * (z s).1) (Ici s) s :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
              (hz.hasDerivWithinAt_Ici hs)
          simpa only [sq] using (h2.fun_mul h2).congr_deriv (by ring)) fun s hs hgt ↦ by
        have hy_gt : M < |(z s).2| := by
          simpa [Real.sqrt_sq hM0, Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg M) hgt
        have hterm1 := mul_le_mul_of_nonneg_right (le_abs_self (μ + ε)) (sq_nonneg (z s).2)
        have hterm2 : -(lam * (z s).1 * (z s).2) ≤ |lam| * (z s).2 ^ 2 :=
          (neg_le_abs _).trans <| by
            rw [abs_mul, abs_mul]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((h1_Icc s (Ico_subset_Icc_self hs)).trans hy_gt.le) (abs_nonneg lam))
              (abs_nonneg _)).trans_eq (by rw [mul_assoc, ← sq, sq_abs])
        have hpow4 : M * (z s).2 ^ 2 ≤ (z s).2 ^ 4 := by
          have hM_sq := (le_self_pow₀ hM1 (two_ne_zero : (2 : ℕ) ≠ 0)).trans hgt.le
          exact (mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _)).trans_eq (by ring)
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : |μ + ε| + |lam| ≤ M)
          (sq_nonneg (z s).2)]
    intro t ht; rw [mem_pitchforkTrapBox_iff]; exact ⟨h1_Icc t ht, h2_Icc t ht⟩
/-- **Global forward ODE existence and uniqueness** for `pitchforkTwoCellField μ ε lam`. -/
theorem existsUnique_globalForwardODESol_pitchforkTwoCellField (μ ε lam x₀ y₀ : ℝ) :
    ∃ z : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (pitchforkTwoCellField μ ε lam) univ (x₀, y₀) z ∧
      (∀ t ∈ Ici 0, z t ∈ pitchforkTrapBox (pitchforkTrapBound μ ε lam x₀ y₀)) ∧
      ∀ w : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (pitchforkTwoCellField μ ε lam) univ (x₀, y₀) w → EqOn w z (Ici 0) :=
  existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_pitchforkTwoCellField μ ε lam) (isCompact_pitchforkTrapBox _)
    (subset_univ _) (by rw [mem_pitchforkTrapBox_iff]
                        exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩)
    (fun _ hT _ hz t ht ↦ pitchforkTwoCell_trapped_in_box le_rfl hT hz t ht)
/-- Any symmetric rectangle `pitchforkTrapBox M` with `M ≥ max (|μ| + 1) (|μ + ε| + |lam| + 1)` is
positively invariant for `pitchforkTwoCellField μ ε lam`. -/
theorem isPositivelyInvariant_pitchforkTrapBox {μ ε lam M : ℝ}
    (hM : max (|μ| + 1) (|μ + ε| + |lam| + 1) ≤ M) :
    IsPositivelyInvariant (pitchforkTwoCellField μ ε lam) (pitchforkTrapBox M) := by
  rw [isPositivelyInvariant_iff]; intro z hz hz0 t ht; rw [mem_pitchforkTrapBox_iff] at hz0
  have hB : pitchforkTrapBound μ ε lam (z 0).1 (z 0).2 ≤ M := by
    rw [pitchforkTrapBound_def]; exact max_le hz0.1 (max_le hz0.2 hM)
  exact pitchforkTwoCell_trapped_in_box hB ht (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩
end PitchforkSystem

/-! ### 4. Section 3.2 & Appendix A — Equilibria Polynomials, Critical Curve, and Jacobian -/

section PitchforkEquilibria
/-- Cubic polynomial `p₀(y) = (μ + ε) y - y ^ 3` governing `x = 0` equilibria. -/
noncomputable def pitchforkZeroCubic (μ ε : ℝ) : ℝ[X] := C (μ + ε) * X - X ^ 3
theorem pitchforkZeroCubic_def (μ ε : ℝ) : pitchforkZeroCubic μ ε = C (μ + ε) * X - X ^ 3 := rfl
@[simp, grind =] theorem pitchforkZeroCubic_eval (μ ε y : ℝ) :
    (pitchforkZeroCubic μ ε).eval y = (μ + ε) * y - y ^ 3 := by simp [pitchforkZeroCubic_def]
theorem pitchforkZeroCubic_eval_eq_zero_of_nonpos {μ ε : ℝ} (hsum : μ + ε ≤ 0) (y : ℝ) :
    (pitchforkZeroCubic μ ε).eval y = 0 ↔ y = 0 := by
  rw [pitchforkZeroCubic_eval, show (μ + ε) * y - y ^ 3 = y * ((μ + ε) - y ^ 2) by ring,
    mul_eq_zero]
  exact ⟨fun h ↦ h.elim id fun _ ↦ sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg y)),
    Or.inl⟩
theorem pitchforkZeroCubic_eval_eq_zero_of_pos {μ ε : ℝ} (hsum : 0 < μ + ε) (y : ℝ) :
    (pitchforkZeroCubic μ ε).eval y = 0 ↔
      y = 0 ∨ y = Real.sqrt (μ + ε) ∨ y = -Real.sqrt (μ + ε) := by
  rw [pitchforkZeroCubic_eval, show (μ + ε) * y - y ^ 3 = y * ((μ + ε) - y ^ 2) by ring,
    mul_eq_zero, sub_eq_zero]
  conv_lhs => rw [eq_comm (a := μ + ε), ← Real.sq_sqrt hsum.le, sq_eq_sq_iff_eq_or_eq_neg]
/-- Cubic polynomial `p₊(y) = (μ + ε) y - y ^ 3 - lam √μ`. -/
noncomputable def pitchforkPosCubic (μ ε lam : ℝ) : ℝ[X] :=
  C (μ + ε) * X - X ^ 3 - C (lam * Real.sqrt μ)
theorem pitchforkPosCubic_def (μ ε lam : ℝ) :
    pitchforkPosCubic μ ε lam = C (μ + ε) * X - X ^ 3 - C (lam * Real.sqrt μ) := rfl
@[simp, grind =] theorem pitchforkPosCubic_eval (μ ε lam y : ℝ) :
    (pitchforkPosCubic μ ε lam).eval y = (μ + ε) * y - y ^ 3 - lam * Real.sqrt μ := by
  simp [pitchforkPosCubic_def]
/-- Cubic polynomial `p₋(y) = (μ + ε) y - y ^ 3 + lam √μ`. -/
noncomputable def pitchforkNegCubic (μ ε lam : ℝ) : ℝ[X] :=
  C (μ + ε) * X - X ^ 3 + C (lam * Real.sqrt μ)
theorem pitchforkNegCubic_def (μ ε lam : ℝ) :
    pitchforkNegCubic μ ε lam = C (μ + ε) * X - X ^ 3 + C (lam * Real.sqrt μ) := rfl
@[simp, grind =] theorem pitchforkNegCubic_eval (μ ε lam y : ℝ) :
    (pitchforkNegCubic μ ε lam).eval y = (μ + ε) * y - y ^ 3 + lam * Real.sqrt μ := by
  simp [pitchforkNegCubic_def]
theorem pitchforkNegCubic_eval_neg (μ ε lam y : ℝ) :
    (pitchforkNegCubic μ ε lam).eval (-y) = -(pitchforkPosCubic μ ε lam).eval y := by
  simp only [pitchforkNegCubic_eval, pitchforkPosCubic_eval]; ring
/-- Complete classification of all equilibria of `pitchforkTwoCellField μ ε lam`. -/
theorem pitchforkTwoCellField_eq_zero_iff (μ ε lam x y : ℝ) :
    pitchforkTwoCellField μ ε lam (x, y) = 0 ↔
      (x = 0 ∧ (pitchforkZeroCubic μ ε).eval y = 0) ∨
      (0 < μ ∧ ((x = Real.sqrt μ ∧ (pitchforkPosCubic μ ε lam).eval y = 0) ∨
                (x = -Real.sqrt μ ∧ (pitchforkNegCubic μ ε lam).eval y = 0))) := by
  rw [pitchforkTwoCellField_apply, Prod.mk_eq_zero]; constructor
  · rintro ⟨hx, hy⟩
    rcases mul_eq_zero.mp (show x * (μ - x ^ 2) = 0 by linear_combination hx) with rfl | hx2
    · exact Or.inl ⟨rfl, by simpa using hy⟩
    · rcases (sq_nonneg x).eq_or_lt with h0 | hpos
      · obtain rfl : x = 0 := sq_eq_zero_iff.mp h0.symm; exact Or.inl ⟨rfl, by simpa using hy⟩
      · have hmu_pos : 0 < μ := by linarith
        refine Or.inr ⟨hmu_pos, ?_⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (show x ^ 2 = Real.sqrt μ ^ 2 by rw [Real.sq_sqrt hmu_pos.le]; linarith) with rfl | rfl
        · exact Or.inl ⟨rfl, by simpa using hy⟩
        · exact Or.inr ⟨rfl, by simp only [pitchforkNegCubic_eval]; linear_combination hy⟩
  · rintro (⟨rfl, hy⟩ | ⟨hmu, (⟨rfl, hy⟩ | ⟨rfl, hy⟩)⟩)
    · exact ⟨by ring, by simpa using hy⟩
    · exact ⟨by rw [show μ * Real.sqrt μ - Real.sqrt μ ^ 3 = Real.sqrt μ * (μ - Real.sqrt μ ^ 2)
        by ring, Real.sq_sqrt hmu.le, sub_self, mul_zero], by simpa using hy⟩
    · exact ⟨by rw [show μ * -Real.sqrt μ - (-Real.sqrt μ) ^ 3 =
        -Real.sqrt μ * (μ - Real.sqrt μ ^ 2) by ring, Real.sq_sqrt hmu.le, sub_self, mul_zero],
        by simp only [pitchforkNegCubic_eval] at hy; linear_combination hy⟩
theorem pitchforkTwoCellField_eq_zero_of_mu_nonpos {μ : ℝ} (hμ : μ ≤ 0) (ε lam x y : ℝ) :
    pitchforkTwoCellField μ ε lam (x, y) = 0 ↔ x = 0 ∧ (pitchforkZeroCubic μ ε).eval y = 0 := by
  rw [pitchforkTwoCellField_eq_zero_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨hpos, _⟩ ↦ absurd hpos (not_lt.mpr hμ), Or.inl⟩
/-- Critical saddle-node locus: `2 (μ + ε)^{3/2} = 3 √3 lam μ^{1/2}`. -/
def pitchforkCriticalEq (μ ε lam : ℝ) : Prop :=
  2 * (μ + ε) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)
theorem pitchforkCriticalEq_def (μ ε lam : ℝ) : pitchforkCriticalEq μ ε lam =
    (2 * (μ + ε) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) := rfl
@[simp, grind =] theorem pitchforkCriticalEq_iff {μ ε lam : ℝ} : pitchforkCriticalEq μ ε lam ↔
    2 * (μ + ε) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) := Iff.rfl
private lemma div_rpow_of_pos_right (a : ℝ) {b : ℝ} (hb : 0 < b) (p : ℝ) :
    (a / b) ^ p = a ^ p / b ^ p := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.rpow_def_of_neg ha p, Real.rpow_def_of_neg (div_neg_of_neg_of_pos ha hb) p,
      Real.rpow_def_of_pos hb p, show Real.log (a / b) = Real.log a - Real.log b by
        rw [← Real.log_neg_eq_log a, ← Real.log_neg_eq_log (a / b),
          show -(a / b) = (-a) / b by ring, Real.log_div (neg_pos.mpr ha).ne' hb.ne'],
      sub_mul, Real.exp_sub]; ring
  · by_cases hp : p = 0 <;> simp [hp, Real.zero_rpow]
  · exact Real.div_rpow ha.le hb.le p
/-- Scaling invariance of for `lam > 0`. -/
theorem pitchforkCriticalEq_div_lam_iff {μ ε lam : ℝ} (hlam : 0 < lam) :
    pitchforkCriticalEq (μ / lam) (ε / lam) 1 ↔ pitchforkCriticalEq μ ε lam := by
  rw [pitchforkCriticalEq_iff, pitchforkCriticalEq_iff, mul_one,
    show μ / lam + ε / lam = (μ + ε) / lam by ring,
    div_rpow_of_pos_right (μ + ε) hlam (3 / 2 : ℝ), div_rpow_of_pos_right μ hlam (1 / 2 : ℝ),
    show lam ^ (3 / 2 : ℝ) = lam * lam ^ (1 / 2 : ℝ) by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hlam, Real.rpow_one]]
  have h12_pos : 0 < lam ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam _
  constructor <;> intro h
  · have hmul := congrArg (· * (lam * lam ^ (1 / 2 : ℝ))) h
    field_simp [hlam.ne', h12_pos.ne'] at hmul ⊢; linarith
  · field_simp [hlam.ne', h12_pos.ne']; linarith
/-- Witness for the source erratum at line 278: `(μ, ε, lam) = (1 / 2, 1, 1)` satisfies
`pitchforkCriticalEq`, whereas the line-278 printed formula with `3` instead of `2` fails. -/
theorem pitchforkCriticalEq_typo_counterexample :
    pitchforkCriticalEq (1 / 2) 1 1 ∧
      3 * ((1 / 2 : ℝ) / 1 + 1 / 1) ^ (3 / 2 : ℝ) ≠
        3 * Real.sqrt 3 * ((1 / 2 : ℝ) / 1) ^ (1 / 2 : ℝ) := by
  have h1 : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = (3 / 2 : ℝ) * Real.sqrt (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (3 / 2 : ℝ) = Real.sqrt 3 * Real.sqrt (1 / 2 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
  refine ⟨by rw [pitchforkCriticalEq_iff, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, h1, h2, hsq];
              ring, fun hbad ↦ ?_⟩
  rw [show (1 / 2 : ℝ) / 1 + 1 / 1 = 3 / 2 by norm_num, h1, hsq, div_one, h2] at hbad
  have hpos : 0 < 3 * Real.sqrt 3 * Real.sqrt (1 / 2 : ℝ) := by positivity
  have h32 : (3 / 2 : ℝ) = 1 := mul_right_cancel₀ hpos.ne' (by linarith); norm_num at h32
private lemma strictAnti_cubic_of_nonpos {A c : ℝ} (hA : A ≤ 0) :
    StrictAnti (fun y : ℝ ↦ A * y - y ^ 3 + c) := fun a b hab ↦ by
  have hsum_pos : 0 < a ^ 2 + a * b + b ^ 2 := by
    have hid : a ^ 2 + a * b + b ^ 2 = (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 := by ring
    by_contra hle
    have h0 : (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 = 0 :=
      hid ▸ le_antisymm (not_lt.mp hle) (by rw [hid]; positivity)
    rcases eq_or_ne b 0 with rfl | hb
    · linarith [sq_eq_zero_iff.mp (by nlinarith : a ^ 2 = 0)]
    · nlinarith [sq_nonneg (a + b / 2), sq_pos_of_ne_zero hb]
  have hid : (A * b - b ^ 3 + c) - (A * a - a ^ 3 + c) = (b - a) * (A - (a ^ 2 + a * b + b ^ 2)) :=
    by ring
  linarith [hid ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by linarith)]
private lemma pitchforkPosCubic_trichotomy {μ ε lam : ℝ} (hsum : 0 < μ + ε) :
    let ymax := Real.sqrt ((μ + ε) / 3)
    StrictAntiOn (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) (Iic (-ymax)) ∧
    StrictMonoOn (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) (Icc (-ymax) ymax) ∧
    StrictAntiOn (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) (Ici ymax) := by
  intro ymax
  have hy_sq : ymax ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
  have hy_nn : 0 ≤ ymax := Real.sqrt_nonneg _
  have hsub : ∀ a b : ℝ, (pitchforkPosCubic μ ε lam).eval b - (pitchforkPosCubic μ ε lam).eval a =
      (b - a) * ((μ + ε) - (a ^ 2 + a * b + b ^ 2)) := fun a b ↦ by
    simp only [pitchforkPosCubic_eval]; ring
  refine ⟨fun a _ b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_, fun a ha b _ hab ↦ ?_⟩
  · have hb_le := mem_Iic.mp hb
    have h1 := sq_lt_sq' (by linarith) (by linarith : ymax < -a)
    have h2 := sq_le_sq' (by linarith) (by linarith : ymax ≤ -b)
    have h3 : (μ + ε) / 3 < a * b := by nlinarith
    linarith [hsub a b ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by nlinarith)]
  · have ha_sq : a ^ 2 ≤ (μ + ε) / 3 := by
      have := sq_le_sq' (by linarith [abs_nonneg a]) (abs_le.mpr ⟨ha.1, ha.2⟩)
      nlinarith [sq_abs a]
    have hb_sq : b ^ 2 ≤ (μ + ε) / 3 := by
      have := sq_le_sq' (by linarith [abs_nonneg b]) (abs_le.mpr ⟨hb.1, hb.2⟩)
      nlinarith [sq_abs b]
    have hlt : a ^ 2 + a * b + b ^ 2 < μ + ε := by
      by_contra hge
      have : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      linarith [sq_eq_zero_iff.mp (by linarith : (a - b) ^ 2 = 0)]
    linarith [hsub a b ▸ mul_pos (sub_pos.mpr hab) (by linarith)]
  · have ha_ge := mem_Ici.mp ha
    have h1 := sq_le_sq' (by linarith) ha_ge
    have h2 := sq_lt_sq' (by linarith) (ha_ge.trans_lt hab)
    have h3 : (μ + ε) / 3 < a * b := by nlinarith
    linarith [hsub a b ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by nlinarith)]
private lemma cubic_pos_neg_of_ge {A c R : ℝ} (hR : |A| + |c| + 2 ≤ R) :
    0 < A * (-R) - (-R) ^ 3 + c ∧ A * R - R ^ 3 + c < 0 := by
  have hR_pos : 0 < R := by linarith [abs_nonneg A, abs_nonneg c]
  have hR_sq := hR.trans (le_self_pow₀ (by linarith [abs_nonneg A, abs_nonneg c])
    (two_ne_zero : (2 : ℕ) ≠ 0))
  have h1 : A * R ≤ |A| * R := mul_le_mul_of_nonneg_right (le_abs_self A) hR_pos.le
  have h2 : -(A * R) ≤ |A| * R := (neg_le_abs _).trans (by rw [abs_mul, abs_of_pos hR_pos])
  have hc1 := le_abs_self c; have hc2 := neg_le_abs c
  have hR3 : (|A| + |c| + 2) * R ≤ R ^ 3 := by nlinarith
  have hc_le : |c| ≤ |c| * R :=
    le_mul_of_one_le_right (abs_nonneg c) (by linarith [abs_nonneg A, abs_nonneg c])
  constructor <;> nlinarith
private lemma pitchforkPosCubic_at_extrema {μ ε lam : ℝ} (hsum : 0 < μ + ε) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    (pitchforkPosCubic μ ε lam).eval (-ymax) =
      -(2 / (3 * Real.sqrt 3)) * (μ + ε) ^ (3 / 2 : ℝ) - lam * Real.sqrt μ ∧
    (pitchforkPosCubic μ ε lam).eval ymax =
      (2 / (3 * Real.sqrt 3)) * (μ + ε) ^ (3 / 2 : ℝ) - lam * Real.sqrt μ := by
  intro ymax
  have hmain : (μ + ε) * ymax - ymax ^ 3 = (2 / (3 * Real.sqrt 3)) * (μ + ε) ^ (3 / 2 : ℝ) := by
    rw [show (μ + ε) * ymax - ymax ^ 3 = ymax * ((μ + ε) - ymax ^ 2) by ring,
      Real.sq_sqrt (by positivity), show ymax = Real.sqrt (μ + ε) / Real.sqrt 3 from
        Real.sqrt_div hsum.le 3,
      show (μ + ε) ^ (3 / 2 : ℝ) = (μ + ε) * Real.sqrt (μ + ε) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hsum, Real.rpow_one,
          ← Real.sqrt_eq_rpow]]
    ring
  simp only [pitchforkPosCubic_eval]
  exact ⟨by rw [show (μ + ε) * -ymax - (-ymax) ^ 3 - lam * Real.sqrt μ =
      -((μ + ε) * ymax - ymax ^ 3) - lam * Real.sqrt μ by ring, hmain]; ring, by linarith⟩
private lemma pitchforkPosCubic_eval_neg_of_pos {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε) : (pitchforkPosCubic μ ε lam).eval (-Real.sqrt ((μ + ε) / 3)) < 0 := by
  rw [(pitchforkPosCubic_at_extrema (ε := ε) (lam := lam) hsum).1,
    show -(2 / (3 * Real.sqrt 3)) * (μ + ε) ^ (3 / 2 : ℝ) - lam * Real.sqrt μ =
      -((2 / (3 * Real.sqrt 3)) * (μ + ε) ^ (3 / 2 : ℝ) + lam * Real.sqrt μ) by ring]
  exact neg_lt_zero.mpr (add_pos (by positivity) (mul_pos hlam (Real.sqrt_pos.mpr hμ)))
private lemma pitchforkPosCubic_cont (μ ε lam : ℝ) :
    Continuous (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) := by
  simp only [pitchforkPosCubic_eval]; fun_prop
/-- When `0 < μ`, `0 < lam`, and `μ + ε ≤ 0`, `p₊(y)` has a unique real root `y < 0`. -/
theorem pitchforkPosCubic_unique_root_of_sum_nonpos {μ ε lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsum : μ + ε ≤ 0) :
    ∃! y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ∧
      (∀ r : ℝ, (pitchforkPosCubic μ ε lam).eval r = 0 → r < 0 ∧ μ + ε - 3 * r ^ 2 < 0) := by
  let R : ℝ := |μ + ε| + |-(lam * Real.sqrt μ)| + 2
  have hnegR : 0 < (pitchforkPosCubic μ ε lam).eval (-R) := by
    simpa only [pitchforkPosCubic_eval, sub_eq_add_neg] using
      (cubic_pos_neg_of_ge (A := μ + ε) (c := -(lam * Real.sqrt μ)) le_rfl).1
  have h0 : (pitchforkPosCubic μ ε lam).eval 0 < 0 := by
    simp only [pitchforkPosCubic_eval]; nlinarith [mul_pos hlam (Real.sqrt_pos.mpr hμ)]
  obtain ⟨y₀, _, hy₀_eq⟩ := intermediate_value_Icc'
    (by dsimp [R]; linarith [abs_nonneg (μ + ε), abs_nonneg (-(lam * Real.sqrt μ))])
    (pitchforkPosCubic_cont μ ε lam).continuousOn ⟨h0.le, hnegR.le⟩
  have hanti : StrictAnti (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) := by
    simpa only [pitchforkPosCubic_eval, sub_eq_add_neg] using
      strictAnti_cubic_of_nonpos (c := -(lam * Real.sqrt μ)) hsum
  have hall : ∀ r : ℝ, (pitchforkPosCubic μ ε lam).eval r = 0 →
      r < 0 ∧ μ + ε - 3 * r ^ 2 < 0 := fun r hr ↦ by
    have hr_neg : r < 0 := by by_contra hge; linarith [hanti.antitone (not_lt.mp hge)]
    exact ⟨hr_neg, by nlinarith [sq_pos_of_neg hr_neg]⟩
  exact ⟨y₀, ⟨hy₀_eq, hall⟩, fun r ⟨hr, _⟩ ↦ hanti.injective (hr.trans hy₀_eq.symm)⟩
/-- When `0 < μ`, `0 < lam`, `0 < μ + ε`, and `2(μ + ε)^{3/2} < 3√3 lam μ^{1/2}`, `p₊(y)` has a
unique real root `y < -√((μ + ε)/3)` with `μ + ε - 3 * y ^ 2 < 0`. -/
theorem pitchforkPosCubic_unique_root_of_lt_critical {μ ε lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsum : 0 < μ + ε)
    (hlt : 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) :
    ∃! y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ∧
      (∀ r : ℝ, (pitchforkPosCubic μ ε lam).eval r = 0 →
        r < -Real.sqrt ((μ + ε) / 3) ∧ μ + ε - 3 * r ^ 2 < 0) := by
  let ymax : ℝ := Real.sqrt ((μ + ε) / 3)
  have hy_nn : 0 ≤ ymax := Real.sqrt_nonneg _
  have hy_sq : ymax ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
  have hmax_neg : (pitchforkPosCubic μ ε lam).eval ymax < 0 := by
    rw [(pitchforkPosCubic_at_extrema (ε := ε) (lam := lam) hsum).2, Real.sqrt_eq_rpow μ]
    have hden : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
    exact sub_neg.mpr (by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith)
  let R : ℝ := |μ + ε| + |-(lam * Real.sqrt μ)| + ymax + 2
  have hnegR : 0 < (pitchforkPosCubic μ ε lam).eval (-R) := by
    simpa only [pitchforkPosCubic_eval, sub_eq_add_neg] using
      (cubic_pos_neg_of_ge (A := μ + ε) (c := -(lam * Real.sqrt μ)) (by dsimp [R]; linarith)).1
  obtain ⟨hanti_L, hmono_M, hanti_R⟩ := pitchforkPosCubic_trichotomy (lam := lam) hsum
  have hall : ∀ r : ℝ, (pitchforkPosCubic μ ε lam).eval r = 0 →
      r < -ymax ∧ μ + ε - 3 * r ^ 2 < 0 := fun r hr ↦ by
    have hr_lt : r < -ymax := by
      by_contra hge; rcases le_or_gt r ymax with hmid | hright
      · linarith [hmono_M.monotoneOn ⟨not_lt.mp hge, hmid⟩ ⟨by linarith, le_rfl⟩ hmid]
      · linarith [hanti_R.antitoneOn le_rfl hright.le hright.le]
    have hsq := sq_lt_sq' (by linarith : -(-r) < ymax) (by linarith : ymax < -r)
    exact ⟨hr_lt, by nlinarith [hsq, hy_sq]⟩
  obtain ⟨y₀, _, hy₀_eq⟩ := intermediate_value_Icc'
    (by dsimp [R]; linarith [abs_nonneg (μ + ε), abs_nonneg (-(lam * Real.sqrt μ))])
    (pitchforkPosCubic_cont μ ε lam).continuousOn
    ⟨(pitchforkPosCubic_eval_neg_of_pos (lam := lam) hμ hlam hsum).le, hnegR.le⟩
  exact ⟨y₀, ⟨hy₀_eq, hall⟩, fun r ⟨hr, _⟩ ↦
    hanti_L.injOn (hall r hr).1.le (hall y₀ hy₀_eq).1.le (hr.trans hy₀_eq.symm)⟩
/-- On the critical curve (`pitchforkCriticalEq μ ε lam`) with `0 < μ + ε`, `p₊(y)` has exactly
two distinct real roots: `-2 √((μ + ε)/3)` and `√((μ + ε)/3)`. -/
theorem pitchforkPosCubic_two_roots_of_critical {μ ε lam : ℝ}
    (hsum : 0 < μ + ε) (hcrit : pitchforkCriticalEq μ ε lam) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    -2 * ymax < ymax ∧
      (∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = -2 * ymax ∨ y = ymax) ∧
      μ + ε - 3 * (-2 * ymax) ^ 2 < 0 ∧ μ + ε - 3 * ymax ^ 2 = 0 := by
  intro ymax
  have hy_pos : 0 < ymax := Real.sqrt_pos.mpr (by positivity)
  have hy_sq : ymax ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
  have hmax_zero : (pitchforkPosCubic μ ε lam).eval ymax = 0 := by
    rw [(pitchforkPosCubic_at_extrema (ε := ε) (lam := lam) hsum).2, Real.sqrt_eq_rpow μ]
    have hden : (3 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    calc (2 / (3 * Real.sqrt 3)) * (μ + ε) ^ (3 / 2 : ℝ) - lam * μ ^ (1 / 2 : ℝ)
        = (2 * (μ + ε) ^ (3 / 2 : ℝ) - 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) /
            (3 * Real.sqrt 3) := by field_simp [hden]
      _ = 0 := by rw [pitchforkCriticalEq_iff.mp hcrit, sub_self, zero_div]
  have hrhs_eq : lam * Real.sqrt μ = 2 * ymax ^ 3 := by
    simp only [pitchforkPosCubic_eval] at hmax_zero
    rw [show μ + ε = 3 * ymax ^ 2 by linarith] at hmax_zero; linarith
  refine ⟨by linarith, fun y ↦ ?_, by nlinarith [hy_sq], by linarith⟩
  rw [pitchforkPosCubic_eval, hrhs_eq, show μ + ε = 3 * ymax ^ 2 by linarith,
    show 3 * ymax ^ 2 * y - y ^ 3 - 2 * ymax ^ 3 = -(y - ymax) ^ 2 * (y + 2 * ymax) by ring,
    mul_eq_zero, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact ⟨fun h ↦ h.elim Or.inr (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) Or.inl⟩
/-- When `0 < μ`, `0 < lam`, `0 < μ + ε`, and `3√3 lam μ^{1/2} < 2(μ + ε)^{3/2}`, `p₊(y)` has
three distinct real roots `y₁ < -√((μ+ε)/3) < 0 < y₂ < √((μ+ε)/3) < y₃`. -/
theorem pitchforkPosCubic_three_roots_of_gt_critical {μ ε lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsum : 0 < μ + ε)
    (hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    ∃ y₁ y₂ y₃ : ℝ,
      y₁ < -ymax ∧ 0 < y₂ ∧ y₂ < ymax ∧ ymax < y₃ ∧
      (∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ ∨ y = y₂ ∨ y = y₃) ∧
      μ + ε - 3 * y₁ ^ 2 < 0 ∧ 0 < μ + ε - 3 * y₂ ^ 2 ∧ μ + ε - 3 * y₃ ^ 2 < 0 := by
  intro ymax
  have hy_pos : 0 < ymax := Real.sqrt_pos.mpr (by positivity)
  have hy_sq : ymax ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
  have hmax_pos : 0 < (pitchforkPosCubic μ ε lam).eval ymax := by
    rw [(pitchforkPosCubic_at_extrema (ε := ε) (lam := lam) hsum).2, Real.sqrt_eq_rpow μ]
    have hden : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
    exact sub_pos.mpr (by rw [div_mul_eq_mul_div, lt_div_iff₀ hden]; linarith)
  have hmin_neg := pitchforkPosCubic_eval_neg_of_pos (lam := lam) hμ hlam hsum
  have h0_neg : (pitchforkPosCubic μ ε lam).eval 0 < 0 := by
    simp only [pitchforkPosCubic_eval]; nlinarith [mul_pos hlam (Real.sqrt_pos.mpr hμ)]
  let R₀ : ℝ := |μ + ε| + |-(lam * Real.sqrt μ)| + ymax + 2
  have hR₀ := cubic_pos_neg_of_ge (A := μ + ε) (c := -(lam * Real.sqrt μ)) (R := R₀)
    (by dsimp [R₀]; linarith)
  have hc : Continuous (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) :=
    pitchforkPosCubic_cont μ ε lam
  have hR₀_gt : ymax < R₀ := by
    dsimp [R₀]; linarith [abs_nonneg (μ + ε), abs_nonneg (-(lam * Real.sqrt μ))]
  have hR₀_neg : -R₀ ≤ -ymax := by linarith
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Icc' hR₀_neg hc.continuousOn
    ⟨hmin_neg.le, by simpa only [pitchforkPosCubic_eval, sub_eq_add_neg] using hR₀.1.le⟩
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := intermediate_value_Icc hy_pos.le hc.continuousOn
    ⟨h0_neg.le, hmax_pos.le⟩
  obtain ⟨y₃, hy₃_mem, hy₃_eq⟩ := intermediate_value_Icc' hR₀_gt.le hc.continuousOn
    ⟨by simpa only [pitchforkPosCubic_eval, sub_eq_add_neg] using hR₀.2.le, hmax_pos.le⟩
  have end_lt {a b : ℝ} (hle : a ≤ b) (ha : (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) a = 0)
      (hb : (pitchforkPosCubic μ ε lam).eval b ≠ 0) : a < b :=
    lt_of_le_of_ne hle fun h ↦ hb (h ▸ ha)
  have lt_end {a b : ℝ} (hle : a ≤ b) (hb : (fun y ↦ (pitchforkPosCubic μ ε lam).eval y) b = 0)
      (ha : (pitchforkPosCubic μ ε lam).eval a ≠ 0) : a < b :=
    lt_of_le_of_ne hle fun h ↦ ha (by rw [h]; exact hb)
  have hy₁_lt := end_lt hy₁_mem.2 hy₁_eq hmin_neg.ne
  have hy₂_pos := lt_end hy₂_mem.1 hy₂_eq h0_neg.ne
  have hy₂_lt := end_lt hy₂_mem.2 hy₂_eq hmax_pos.ne'
  have hy₃_gt := lt_end hy₃_mem.1 hy₃_eq hmax_pos.ne'
  obtain ⟨hanti_L, hmono_M, hanti_R⟩ := pitchforkPosCubic_trichotomy (lam := lam) hsum
  refine ⟨y₁, y₂, y₃, hy₁_lt, hy₂_pos, hy₂_lt, hy₃_gt, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · rcases le_total y (-ymax) with hL | hM
    · exact Or.inl (hanti_L.injOn hL hy₁_lt.le (hy.trans hy₁_eq.symm))
    · rcases le_total y ymax with hM' | hR
      · exact Or.inr (Or.inl (hmono_M.injOn ⟨hM, hM'⟩ ⟨by linarith, hy₂_lt.le⟩
          (hy.trans hy₂_eq.symm)))
      · exact Or.inr (Or.inr (hanti_R.injOn hR hy₃_gt.le (hy.trans hy₃_eq.symm)))
  · rintro (rfl | rfl | rfl) <;> assumption
  · nlinarith [sq_lt_sq' (by linarith : -(-y₁) < ymax) (by linarith : ymax < -y₁), hy_sq]
  · nlinarith [sq_lt_sq' (by linarith) hy₂_lt, hy_sq]
  · nlinarith [sq_lt_sq' (by linarith : -y₃ < ymax) hy₃_gt, hy_sq]
private lemma pitchforkNegCubic_eval_zero_iff (μ ε lam y : ℝ) :
    (pitchforkNegCubic μ ε lam).eval y = 0 ↔ (pitchforkPosCubic μ ε lam).eval (-y) = 0 := by
  have h := pitchforkNegCubic_eval_neg μ ε lam (-y); rw [neg_neg] at h; rw [h, neg_eq_zero]
theorem pitchforkNegCubic_unique_root_of_sum_nonpos {μ ε lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsum : μ + ε ≤ 0) :
    ∃! y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ∧
      (∀ r : ℝ, (pitchforkNegCubic μ ε lam).eval r = 0 → 0 < r ∧ μ + ε - 3 * r ^ 2 < 0) := by
  obtain ⟨y₀, ⟨hy₀, hall⟩, huniq⟩ := pitchforkPosCubic_unique_root_of_sum_nonpos hμ hlam hsum
  refine ⟨-y₀, ⟨(pitchforkNegCubic_eval_zero_iff _ _ _ _).mpr (by simpa only [neg_neg] using hy₀),
    fun r hr ↦ by
      obtain ⟨hlt, _⟩ := hall (-r) ((pitchforkNegCubic_eval_zero_iff _ _ _ _).mp hr)
      exact ⟨by linarith, by nlinarith⟩⟩, fun r ⟨hr, _⟩ ↦ by
    linarith [huniq (-r) ⟨(pitchforkNegCubic_eval_zero_iff _ _ _ _).mp hr, hall⟩]⟩
theorem pitchforkNegCubic_unique_root_of_lt_critical {μ ε lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsum : 0 < μ + ε)
    (hlt : 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) :
    ∃! y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ∧
      (∀ r : ℝ, (pitchforkNegCubic μ ε lam).eval r = 0 →
        Real.sqrt ((μ + ε) / 3) < r ∧ μ + ε - 3 * r ^ 2 < 0) := by
  obtain ⟨y₀, ⟨hy₀, hall⟩, huniq⟩ := pitchforkPosCubic_unique_root_of_lt_critical hμ hlam hsum hlt
  refine ⟨-y₀, ⟨(pitchforkNegCubic_eval_zero_iff _ _ _ _).mpr (by simpa only [neg_neg] using hy₀),
    fun r hr ↦ by
      obtain ⟨hlt', _⟩ := hall (-r) ((pitchforkNegCubic_eval_zero_iff _ _ _ _).mp hr)
      exact ⟨by linarith, by nlinarith⟩⟩, fun r ⟨hr, _⟩ ↦ by
    linarith [huniq (-r) ⟨(pitchforkNegCubic_eval_zero_iff _ _ _ _).mp hr, hall⟩]⟩
theorem pitchforkNegCubic_two_roots_of_critical {μ ε lam : ℝ}
    (hsum : 0 < μ + ε) (hcrit : pitchforkCriticalEq μ ε lam) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    -ymax < 2 * ymax ∧
      (∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = -ymax ∨ y = 2 * ymax) ∧
      μ + ε - 3 * (2 * ymax) ^ 2 < 0 ∧ μ + ε - 3 * (-ymax) ^ 2 = 0 := by
  obtain ⟨_, hroots, _, _⟩ := pitchforkPosCubic_two_roots_of_critical hsum hcrit
  refine ⟨by linarith, fun y ↦ ?_, by nlinarith, by nlinarith⟩
  rw [pitchforkNegCubic_eval_zero_iff, hroots (-y)]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))⟩
theorem pitchforkNegCubic_three_roots_of_gt_critical {μ ε lam : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hsum : 0 < μ + ε)
    (hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    ∃ z₁ z₂ z₃ : ℝ,
      z₁ < -ymax ∧ -ymax < z₂ ∧ z₂ < 0 ∧ ymax < z₃ ∧
      (∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = z₁ ∨ y = z₂ ∨ y = z₃) ∧
      μ + ε - 3 * z₁ ^ 2 < 0 ∧ 0 < μ + ε - 3 * z₂ ^ 2 ∧ μ + ε - 3 * z₃ ^ 2 < 0 := by
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂0, hy₂, hy₃, hroots, _, _, _⟩ :=
    pitchforkPosCubic_three_roots_of_gt_critical hμ hlam hsum hgt
  refine ⟨-y₃, -y₂, -y₁, by linarith, by linarith, by linarith, by linarith, fun y ↦ ?_,
    by nlinarith, by nlinarith, by nlinarith⟩
  rw [pitchforkNegCubic_eval_zero_iff, hroots (-y)]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (by linarith)))
      (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (by linarith))) (fun h ↦ Or.inl (by linarith))),
    fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (by linarith)))
      (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (by linarith))) (fun h ↦ Or.inl (by linarith)))⟩
/-- Jacobian matrix of `pitchforkTwoCellField μ ε lam` at `(x, y)`. -/
def pitchforkTwoCellJacobian (μ ε lam x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then μ - 3 * x ^ 2 else 0)
    else (if j = 0 then -lam else μ + ε - 3 * y ^ 2)
theorem pitchforkTwoCellJacobian_def (μ ε lam x y : ℝ) : pitchforkTwoCellJacobian μ ε lam x y =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then μ - 3 * x ^ 2 else 0)
      else (if j = 0 then -lam else μ + ε - 3 * y ^ 2) := rfl
@[simp, grind =] theorem pitchforkTwoCellJacobian_apply_zero_zero (μ ε lam x y : ℝ) :
    pitchforkTwoCellJacobian μ ε lam x y 0 0 = μ - 3 * x ^ 2 := rfl
@[simp, grind =] theorem pitchforkTwoCellJacobian_apply_zero_one (μ ε lam x y : ℝ) :
    pitchforkTwoCellJacobian μ ε lam x y 0 1 = 0 := rfl
@[simp, grind =] theorem pitchforkTwoCellJacobian_apply_one_zero (μ ε lam x y : ℝ) :
    pitchforkTwoCellJacobian μ ε lam x y 1 0 = -lam := rfl
@[simp, grind =] theorem pitchforkTwoCellJacobian_apply_one_one (μ ε lam x y : ℝ) :
    pitchforkTwoCellJacobian μ ε lam x y 1 1 = μ + ε - 3 * y ^ 2 := rfl
@[simp, grind =] theorem pitchforkTwoCellJacobian_trace (μ ε lam x y : ℝ) :
    (pitchforkTwoCellJacobian μ ε lam x y).trace = (μ - 3 * x ^ 2) + (μ + ε - 3 * y ^ 2) := by
  simp [Matrix.trace_fin_two]
@[simp, grind =] theorem pitchforkTwoCellJacobian_det (μ ε lam x y : ℝ) :
    (pitchforkTwoCellJacobian μ ε lam x y).det = (μ - 3 * x ^ 2) * (μ + ε - 3 * y ^ 2) := by
  simp [Matrix.det_fin_two]
theorem pitchforkTwoCellJacobian_charpoly_eval_eq_zero_iff (μ ε lam x y : ℝ) (z : ℂ) :
    ((pitchforkTwoCellJacobian μ ε lam x y).map Complex.ofReal).charpoly.eval z = 0 ↔
      z = ((μ - 3 * x ^ 2 : ℝ) : ℂ) ∨ z = ((μ + ε - 3 * y ^ 2 : ℝ) : ℂ) := by
  rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff,
    pitchforkTwoCellJacobian_apply_zero_zero, pitchforkTwoCellJacobian_apply_zero_one,
    pitchforkTwoCellJacobian_apply_one_zero, pitchforkTwoCellJacobian_apply_one_one,
    show z ^ 2 - (((μ - 3 * x ^ 2) + (μ + ε - 3 * y ^ 2) : ℝ) : ℂ) * z +
      (((μ - 3 * x ^ 2) * (μ + ε - 3 * y ^ 2) - 0 * -lam : ℝ) : ℂ) =
      (z - ((μ - 3 * x ^ 2 : ℝ) : ℂ)) * (z - ((μ + ε - 3 * y ^ 2 : ℝ) : ℂ)) by push_cast; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- Exact Fréchet derivative of `pitchforkTwoCellField μ ε lam` at `(x, y)`. -/
theorem hasFDerivAt_pitchforkTwoCellField (μ ε lam x y : ℝ) :
    HasFDerivAt (pitchforkTwoCellField μ ε lam)
      (prodMatrixCLM (pitchforkTwoCellJacobian μ ε lam x y)) (x, y) := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x, y))
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, y))
  rw [show pitchforkTwoCellField μ ε lam = fun p : ℝ × ℝ ↦
      (μ * p.1 - p.1 * p.1 * p.1, (μ + ε) * p.2 - p.2 * p.2 * p.2 - lam * p.1) from
    funext fun p ↦ by simp only [pitchforkTwoCellField_def]; ext <;> ring]
  exact (((hf.const_mul μ).sub ((hf.fun_mul hf).fun_mul hf)).prodMk
    (((hs.const_mul (μ + ε)).sub ((hs.fun_mul hs).fun_mul hs)).sub (hf.const_mul lam))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp <;> ring)
theorem isLocallyAsymptoticallyStable_pitchforkTwoCellField_of_neg_eigs {μ ε lam x y : ℝ}
    (heq : pitchforkTwoCellField μ ε lam (x, y) = 0)
    (heig₁ : μ - 3 * x ^ 2 < 0) (heig₂ : μ + ε - 3 * y ^ 2 < 0) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (x, y) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_pitchforkTwoCellField μ ε lam x y)
    (by simp only [pitchforkTwoCellJacobian_trace]; linarith)
    (by simp only [pitchforkTwoCellJacobian_det]; exact mul_pos_of_neg_of_neg heig₁ heig₂)
theorem not_isLyapunovStable_pitchforkTwoCellField_of_opposite_eigs {μ ε lam x y : ℝ}
    (heq : pitchforkTwoCellField μ ε lam (x, y) = 0)
    (hdet : (μ - 3 * x ^ 2) * (μ + ε - 3 * y ^ 2) < 0) :
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (x, y) :=
  not_isLyapunovStable_of_contDiffAt_det_neg heq
    ((contDiff_pitchforkTwoCellField μ ε lam).of_le le_top).contDiffAt
    (hasFDerivAt_pitchforkTwoCellField μ ε lam x y)
    (by simp only [pitchforkTwoCellJacobian_det]; exact hdet)
/-- When `μ > 0`, every `(0, y)` fails Lyapunov stability since cell 1 escapes to `√μ`. -/
theorem not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos {μ : ℝ} (hμ : 0 < μ)
    (ε lam y : ℝ) : ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, y) := by
  intro hstab; have hε0 : 0 < Real.sqrt μ / 2 := half_pos (Real.sqrt_pos.mpr hμ)
  obtain ⟨δ, hδ, hglobal⟩ := hstab.norm_lt_of_global hε0
  let x₀ : ℝ := min (δ / 2) (Real.sqrt μ / 2); have hx₀ : 0 < x₀ := lt_min (half_pos hδ) hε0
  obtain ⟨z, hz_sol, _, _⟩ := existsUnique_globalForwardODESol_pitchforkTwoCellField μ ε lam x₀ y
  have hinit_norm : ‖z 0 - (0, y)‖ < δ := by
    rw [hz_sol.apply_zero]
    have hx_abs : |x₀| < δ := by
      rw [abs_of_pos hx₀]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    simpa [Prod.norm_def] using hx_abs
  have hfsts := fst_eq_pitchforkCellOneSol_of_isGlobalForwardODESol hz_sol
  have htend : Tendsto (fun t ↦ (z t).1) atTop (𝓝 (Real.sqrt μ)) :=
    (tendsto_pitchforkCellOneSol_sqrt_of_pos hμ hx₀).congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hfsts ht).symm
  obtain ⟨T, hT0, hTgt⟩ := ((htend.eventually (Ioi_mem_nhds (half_lt_self
    (Real.sqrt_pos.mpr hμ)))).and (eventually_ge_atTop (0 : ℝ))).exists
  have hlt := hglobal z (by rw [hz_sol.apply_zero]; exact hz_sol) hinit_norm T hTgt
  have hge : Real.sqrt μ / 2 ≤ ‖z T - (0, y)‖ :=
    (show Real.sqrt μ / 2 < |(z T).1 - 0| by rw [sub_zero]; exact hT0.trans_le (le_abs_self _)).le
      |>.trans (le_max_left _ _)
  linarith
/-- Stability classification for `μ < 0` and `μ + ε < 0`: `(0, 0)` is unique and LAS. -/
theorem pitchforkTwoCell_x_zero_stability_of_mu_neg_sum_neg {μ ε : ℝ} (hμ : μ < 0)
    (hsum : μ + ε < 0) (lam : ℝ) :
    (∀ x y : ℝ, pitchforkTwoCellField μ ε lam (x, y) = 0 ↔ x = 0 ∧ y = 0) ∧
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (0, 0) :=
  ⟨fun x y ↦ by rw [pitchforkTwoCellField_eq_zero_of_mu_nonpos hμ.le,
    pitchforkZeroCubic_eval_eq_zero_of_nonpos hsum.le],
   isLocallyAsymptoticallyStable_pitchforkTwoCellField_of_neg_eigs (by simp) (by linarith)
    (by linarith)⟩
/-- Stability classification for `μ < 0` and `0 < μ + ε`: `(0, 0)` is a saddle and `(0, ±√(μ +
ε))` are locally asymptotically stable. -/
theorem pitchforkTwoCell_x_zero_stability_of_mu_neg_sum_pos {μ ε : ℝ} (hμ : μ < 0)
    (hsum : 0 < μ + ε) (lam : ℝ) :
    (∀ x y : ℝ, pitchforkTwoCellField μ ε lam (x, y) = 0 ↔
      x = 0 ∧ (y = 0 ∨ y = Real.sqrt (μ + ε) ∨ y = -Real.sqrt (μ + ε))) ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, 0) ∧
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (0, Real.sqrt (μ + ε)) ∧
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (0, -Real.sqrt (μ + ε)) := by
  have heqp : pitchforkTwoCellField μ ε lam (0, Real.sqrt (μ + ε)) = 0 := by
    rw [pitchforkTwoCellField_eq_zero_of_mu_nonpos hμ.le,
      pitchforkZeroCubic_eval_eq_zero_of_pos hsum]
    exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  have heqn : pitchforkTwoCellField μ ε lam (0, -Real.sqrt (μ + ε)) = 0 := by
    rw [pitchforkTwoCellField_eq_zero_of_mu_nonpos hμ.le,
      pitchforkZeroCubic_eval_eq_zero_of_pos hsum]
    exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  have heig_pm : μ + ε - 3 * Real.sqrt (μ + ε) ^ 2 < 0 := by rw [Real.sq_sqrt hsum.le]; linarith
  refine ⟨fun x y ↦ by rw [pitchforkTwoCellField_eq_zero_of_mu_nonpos hμ.le,
      pitchforkZeroCubic_eval_eq_zero_of_pos hsum],
    not_isLyapunovStable_pitchforkTwoCellField_of_opposite_eigs (by simp)
      (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
          exact mul_neg_of_neg_of_pos hμ hsum),
    isLocallyAsymptoticallyStable_pitchforkTwoCellField_of_neg_eigs heqp (by linarith) heig_pm,
    isLocallyAsymptoticallyStable_pitchforkTwoCellField_of_neg_eigs heqn (by linarith)
      (by simpa [neg_sq] using heig_pm)⟩
/-- Instability classification of all `x = 0` equilibria when `0 < μ` and `0 < μ + ε`. -/
theorem pitchforkTwoCell_x_zero_instability_of_mu_pos_sum_pos {μ ε : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (lam : ℝ) :
    (∀ y : ℝ, pitchforkTwoCellField μ ε lam (0, y) = 0 ↔
      y = 0 ∨ y = Real.sqrt (μ + ε) ∨ y = -Real.sqrt (μ + ε)) ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, 0) ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, Real.sqrt (μ + ε)) ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, -Real.sqrt (μ + ε)) := by
  refine ⟨fun y ↦ ?_,
    not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam 0,
    not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam (Real.sqrt (μ + ε)),
    not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam (-Real.sqrt (μ + ε))⟩
  rw [pitchforkTwoCellField_eq_zero_iff, pitchforkZeroCubic_eval_eq_zero_of_pos hsum]
  exact ⟨fun h ↦ h.elim (·.2) fun ⟨_, h'⟩ ↦ h'.elim
      (fun ⟨h0, _⟩ ↦ absurd h0 (Real.sqrt_pos.mpr hμ).ne)
      (fun ⟨h0, _⟩ ↦ absurd h0 (by linarith [Real.sqrt_pos.mpr hμ])),
    fun hy ↦ Or.inl ⟨rfl, hy⟩⟩
private lemma pitchforkTwoCellField_fst_sq_eq {μ ε lam x y : ℝ}
    (heq : pitchforkTwoCellField μ ε lam (x, y) = 0) (hx : x ≠ 0) : x ^ 2 = μ := by
  have h := congrArg Prod.fst heq; simp only [pitchforkTwoCellField_apply, Prod.fst_zero] at h
  linarith [(mul_eq_zero.mp (show x * (μ - x ^ 2) = 0 by linear_combination h)).resolve_left hx]
theorem isLocallyAsymptoticallyStable_pitchforkTwoCellField_nonzero_of_eig_neg {μ ε lam x y : ℝ}
    (hμ : 0 < μ) (heq : pitchforkTwoCellField μ ε lam (x, y) = 0) (hx : x ≠ 0)
    (heig₂ : μ + ε - 3 * y ^ 2 < 0) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (x, y) :=
  isLocallyAsymptoticallyStable_pitchforkTwoCellField_of_neg_eigs heq
    (by rw [pitchforkTwoCellField_fst_sq_eq heq hx]; linarith) heig₂
theorem not_isLyapunovStable_pitchforkTwoCellField_nonzero_of_eig_pos {μ ε lam x y : ℝ}
    (hμ : 0 < μ) (heq : pitchforkTwoCellField μ ε lam (x, y) = 0) (hx : x ≠ 0)
    (heig₂ : 0 < μ + ε - 3 * y ^ 2) :
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (x, y) :=
  not_isLyapunovStable_pitchforkTwoCellField_of_opposite_eigs heq
    (by rw [pitchforkTwoCellField_fst_sq_eq heq hx]
        exact mul_neg_of_neg_of_pos (by linarith) heig₂)
end PitchforkEquilibria
end Papers.arxiv_2602_12434

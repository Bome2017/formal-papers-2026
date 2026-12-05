module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_14136.MarketACOPF

/-!
# Jabr's Second-Order Cone Relaxation, Spanning-Tree Exactness, and Meshed Cycle Witness

This module formalizes under standard Lean axioms Jabr's second-order cone programming (SOCP)
relaxation of AC optimal power flow (ACOPF), its equivalences with rotated quadratic cones and
`2 × 2` Hermitian positive-semidefinite blocks from Shor's semidefinite relaxation, convexity and
relaxation validity for market-based ACOPF, spanning-tree voltage reconstruction, exactness on
radial (tree) networks, and cycle-angle inconsistency on meshed networks, following Ata Keskin,
*Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC
Optimal Power Flow* (`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.jabrPolarC`, `Papers.arxiv_2602_14136.jabrPolarS`,
  `Papers.arxiv_2602_14136.jabrComplexC`, `Papers.arxiv_2602_14136.jabrComplexS`:
  polar and complex-phasor pairwise voltage-product variables, symmetry/skew-symmetry identities,
  quadratic magnitude identity, and repaired rectangular coordinate formulas.
- `Papers.arxiv_2602_14136.jabrActiveFlow`, `Papers.arxiv_2602_14136.jabrReactiveFlow`,
  `Papers.arxiv_2602_14136.jabrActiveFlow_jabrComplex`,
  `Papers.arxiv_2602_14136.jabrReactiveFlow_jabrComplex`: linear real and reactive line power
  flow expressions in Jabr variables and exact equivalence with `acComplexPowerFlow`.
- `Papers.arxiv_2602_14136.IsJabrStandardSOC`, `Papers.arxiv_2602_14136.IsJabrRotatedQuad`,
  `Papers.arxiv_2602_14136.jabrHermitianBlock`, `Papers.arxiv_2602_14136.jabrShorBlock`,
  `Papers.arxiv_2602_14136.isJabrStandardSOC_iff_isJabrRotatedQuad`,
  `Papers.arxiv_2602_14136.isJabrStandardSOC_iff_mem_rotatedSecondOrderCone`,
  `Papers.arxiv_2602_14136.isJabrRotatedQuad_iff_posSemidef_jabrHermitianBlock`,
  `Papers.arxiv_2602_14136.isJabrRotatedQuad_iff_posSemidef_jabrShorBlock`: unconditional
  four-way equivalence between standard Euclidean SOC norm form, rotated quadratic inequality,
  `ProperCone.rotatedSecondOrderCone`, and `2 × 2` Hermitian positive semidefiniteness.
- `Papers.arxiv_2602_14136.JabrVariables`, `Papers.arxiv_2602_14136.IsJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.IsJabrExactQuadFeasible`,
  `Papers.arxiv_2602_14136.convex_isJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.convex_marketJabrSOCP`,
  `Papers.arxiv_2602_14136.IsConservativeACOPFFeasible.isJabrExactQuadFeasible`,
  `Papers.arxiv_2602_14136.IsConservativeACOPFFeasible.isJabrSOCPFeasible`: full Jabr SOCP
  constraint system, real vector space structure, convexity, and ACOPF relaxation validity.
- `Papers.arxiv_2602_14136.atan2Real`, `Papers.arxiv_2602_14136.jabrStepMag`,
  `Papers.arxiv_2602_14136.jabrStepAngle`, `Papers.arxiv_2602_14136.jabrStep_polar_exact`,
  `Papers.arxiv_2602_14136.jabrTreeReconstructMag`,
  `Papers.arxiv_2602_14136.jabrTreeReconstructAngle`,
  `Papers.arxiv_2602_14136.jabrTreeReconstructVoltage`,
  `Papers.arxiv_2602_14136.IsJabrExactQuadFeasible.radial_conservativeACOPFFeasible`,
  `Papers.arxiv_2602_14136.IsJabrExactQuadFeasible.radial_classicalACOPFFeasible`:
  two-argument arctangent edge propagation, unique-path spanning-tree voltage reconstruction, and
  exact ACOPF recovery on radial (`SimpleGraph.IsTree`) networks.
- `Papers.arxiv_2602_14136.jabrCycleWitness`,
  `Papers.arxiv_2602_14136.jabrCycleWitness_strict_meshed_relaxation`,
  `Papers.arxiv_2602_14136.exists_isJabrSOCPFeasible_not_exactQuad`: explicit 3-bus triangle
  witness demonstrating cycle-angle inconsistency on meshed networks even under exact quadratic
  equality, alongside strict interiority of the SOCP relaxation over the non-convex equality set.

## Source correspondence

- Section 4.5 (`Jabr's Relaxation (SOCP)`, lines 571–662):
  - Pairwise variables and linear power flow (`\label{c_vwt_def}`, lines 575–585): `jabrPolarC`,
    `jabrPolarS`,
    `jabrActiveFlow`, `jabrReactiveFlow`, `jabrActiveFlow_jabrPolar`, `jabrReactiveFlow_jabrPolar`.
  - Symmetry, skew-symmetry, non-convex quadratic identity, radial exactness, and meshed cycle
    relaxation (`\label{jabr_nonconvexity}`, lines 587–596): `jabrComplexC_symm`,
    `jabrComplexS_skew`, `jabrComplexC_sq_add_jabrComplexS_sq`, `IsJabrExactQuadFeasible`,
    `IsJabrExactQuadFeasible.radial_conservativeACOPFFeasible`,
    `jabrCycleWitness_strict_meshed_relaxation`.
  - Rotated SOCP inequality, rectangular characterization, and `2 × 2` Hermitian Shor block
    (`\label{jabr_rotated_socp}`,
    lines 597–621): `jabrComplexC`, `jabrComplexS`, `IsJabrRotatedQuad`, `jabrHermitianBlock`,
    `jabrShorBlock`, `isJabrRotatedQuad_iff_posSemidef_jabrHermitianBlock`,
    `isJabrRotatedQuad_iff_posSemidef_jabrShorBlock`.
  - Complete Jabr SOCP constraint system (`\label{jabr_c_vwt_symmetric}`–`\label{jabr_ref}`,
    lines 623–647): `IsJabrStandardSOC`, `isJabrStandardSOC_iff_isJabrRotatedQuad`,
    `isJabrStandardSOC_iff_mem_rotatedSecondOrderCone`, `JabrVariables`, `IsJabrSOCPFeasible`,
    `convex_isJabrSOCPFeasible`, `IsConservativeACOPFFeasible.isJabrSOCPFeasible`.
  - Spanning-tree voltage reconstruction (lines 648–662): `atan2Real`, `jabrStepMag`,
    `jabrStepAngle`, `jabrStep_polar_exact`, `jabrTreeReconstructMag`, `jabrTreeReconstructAngle`,
    `jabrTreeReconstructVoltage`.

## Formalization Notes

1. **Rectangular coordinate sign in `\label{s_vwt_rectangular}` (Section 4.5, line 607)**:
   Equation `\label{s_vwt_rectangular}` writes
   `s_{vwt} = \Im(V_{vt}\overline{V_{wt}}) = V^d_{vt} V^q_{wt} - V^q_{vt} V^d_{wt}`. For
   `V_{vt} = V^d_{vt} + j V^q_{vt}`, the first expression
   `\Im(V_{vt}\overline{V_{wt}}) = V^q_{vt} V^d_{wt} - V^d_{vt} V^q_{wt}` agrees with the polar
   definition `|V_{vt}||V_{wt}|\sin(\theta_{vt} - \theta_{wt})` (`\label{s_vwt_def}`, line 578),
   the linear flow equations (`\label{p_vwt_jabr}`–`\label{q_vwt_jabr}`, lines 582–583), and the
   `2 × 2` Shor block (`W_{vwt} = c_{vwt} + j s_{vwt}`, lines 611–620), whereas the second
   expression `V^d_{vt} V^q_{wt} - V^q_{vt} V^d_{wt}` has the opposite sign (`-s_{vwt}`).
   `jabrComplexS` uses `\Im(V_{vt}\overline{V_{wt}})`, with the rectangular expansion recorded in
   `jabrComplexS_eq_rect` and the discrepancy verified on an ACOPF-feasible meshed 3-bus network in
   `erratum_jabr_s_rectangular_sign`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2602_14136

/-! ### 1. Pairwise Jabr Variables, Linear Power Flow, and Rectangular/Polar Lifting -/

section JabrAlgebra

/-- Polar cosine-product auxiliary variable `c_{vwt} = |V_v| |V_w| cos(θ_v - θ_w)`. -/
noncomputable def jabrPolarC (mag_v mag_w θ_v θ_w : ℝ) : ℝ :=
  mag_v * mag_w * Real.cos (θ_v - θ_w)
/-- Definitional expansion of `jabrPolarC`. -/
lemma jabrPolarC_def (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarC mag_v mag_w θ_v θ_w = mag_v * mag_w * Real.cos (θ_v - θ_w) := rfl
/-- Pointwise evaluation of `jabrPolarC`. -/
@[simp, grind =] lemma jabrPolarC_apply (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarC mag_v mag_w θ_v θ_w = mag_v * mag_w * Real.cos (θ_v - θ_w) := rfl

/-- Polar sine-product auxiliary variable `s_{vwt} = |V_v| |V_w| sin(θ_v - θ_w)`. -/
noncomputable def jabrPolarS (mag_v mag_w θ_v θ_w : ℝ) : ℝ :=
  mag_v * mag_w * Real.sin (θ_v - θ_w)
/-- Definitional expansion of `jabrPolarS`. -/
lemma jabrPolarS_def (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarS mag_v mag_w θ_v θ_w = mag_v * mag_w * Real.sin (θ_v - θ_w) := rfl
/-- Pointwise evaluation of `jabrPolarS`. -/
@[simp, grind =] lemma jabrPolarS_apply (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarS mag_v mag_w θ_v θ_w = mag_v * mag_w * Real.sin (θ_v - θ_w) := rfl

/-- Diagonal evaluation `c_{vvt} = |V_v|^2` of `jabrPolarC`. -/
@[grind =] theorem jabrPolarC_self (mag θ : ℝ) : jabrPolarC mag mag θ θ = mag ^ 2 := by
  simp [jabrPolarC, sq]

/-- Diagonal evaluation `s_{vvt} = 0` of `jabrPolarS`. -/
@[grind =] theorem jabrPolarS_self (mag θ : ℝ) : jabrPolarS mag mag θ θ = 0 := by
  simp [jabrPolarS]

/-- Symmetry `c_{vwt} = c_{wvt}` of `jabrPolarC`. -/
theorem jabrPolarC_symm (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarC mag_v mag_w θ_v θ_w = jabrPolarC mag_w mag_v θ_w θ_v := by
  rw [jabrPolarC, jabrPolarC, ← Real.cos_neg (θ_w - θ_v), neg_sub]; ring

/-- Skew-symmetry `s_{vwt} = -s_{wvt}` of `jabrPolarS`. -/
theorem jabrPolarS_skew (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarS mag_v mag_w θ_v θ_w = -jabrPolarS mag_w mag_v θ_w θ_v := by
  rw [jabrPolarS, jabrPolarS, ← neg_sub θ_v θ_w, Real.sin_neg]; ring

/-- Exact trigonometric quadratic identity `c_{vwt}^2 + s_{vwt}^2 = c_{vvt} c_{wwt}` for
`jabrPolarC` and `jabrPolarS`. -/
theorem jabrPolarC_sq_add_jabrPolarS_sq (mag_v mag_w θ_v θ_w : ℝ) :
    jabrPolarC mag_v mag_w θ_v θ_w ^ 2 + jabrPolarS mag_v mag_w θ_v θ_w ^ 2 =
      jabrPolarC mag_v mag_v θ_v θ_v * jabrPolarC mag_w mag_w θ_w θ_w := by
  rw [jabrPolarC_self, jabrPolarC_self, jabrPolarC, jabrPolarS]
  linear_combination (mag_v * mag_w) ^ 2 * Real.cos_sq_add_sin_sq (θ_v - θ_w)

/-- Complex-phasor lift `c_{vwt} = \mathrm{Re}(V_{vt} \overline{V_{wt}})` of Jabr's cosine-like
auxiliary variable. -/
def jabrComplexC {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) : ℝ :=
  (Vphasor v t * star (Vphasor w t)).re
/-- Definitional expansion of `jabrComplexC`. -/
lemma jabrComplexC_def {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexC Vphasor v w t = (Vphasor v t * star (Vphasor w t)).re := rfl
/-- Pointwise evaluation of `jabrComplexC`. -/
@[simp, grind =] lemma jabrComplexC_apply {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexC Vphasor v w t = (Vphasor v t * star (Vphasor w t)).re := rfl

/-- Complex-phasor lift `s_{vwt} = \mathrm{Im}(V_{vt} \overline{V_{wt}})` of Jabr's sine-like
auxiliary variable. -/
def jabrComplexS {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) : ℝ :=
  (Vphasor v t * star (Vphasor w t)).im
/-- Definitional expansion of `jabrComplexS`. -/
lemma jabrComplexS_def {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexS Vphasor v w t = (Vphasor v t * star (Vphasor w t)).im := rfl
/-- Pointwise evaluation of `jabrComplexS`. -/
@[simp, grind =] lemma jabrComplexS_apply {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexS Vphasor v w t = (Vphasor v t * star (Vphasor w t)).im := rfl

/-- Rectangular coordinate expansion `c_{vwt} = V_v^d V_w^d + V_v^q V_w^q`. -/
theorem jabrComplexC_eq_rect {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexC Vphasor v w t =
      (Vphasor v t).re * (Vphasor w t).re + (Vphasor v t).im * (Vphasor w t).im :=
  mul_conj_re (Vphasor v t) (Vphasor w t)

/-- Repaired rectangular coordinate expansion `s_{vwt} = V_v^q V_w^d - V_v^d V_w^q`. -/
theorem jabrComplexS_eq_rect {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexS Vphasor v w t =
      (Vphasor v t).im * (Vphasor w t).re - (Vphasor v t).re * (Vphasor w t).im :=
  mul_conj_im (Vphasor v t) (Vphasor w t)

/-- Complex-phasor lift `jabrComplexC` agrees identically with `jabrPolarC` on `polarVoltage`. -/
theorem jabrComplexC_polarVoltage {V T : Type*} (mag θ : V → T → ℝ) (v w : V) (t : T) :
    jabrComplexC (fun u s ↦ polarVoltage (mag u s) (θ u s)) v w t =
      jabrPolarC (mag v t) (mag w t) (θ v t) (θ w t) := by
  rw [jabrComplexC_eq_rect, polarVoltage_re, polarVoltage_re, polarVoltage_im, polarVoltage_im,
    jabrPolarC, Real.cos_sub]
  ring

/-- Complex-phasor lift `jabrComplexS` agrees identically with `jabrPolarS` on `polarVoltage`. -/
theorem jabrComplexS_polarVoltage {V T : Type*} (mag θ : V → T → ℝ) (v w : V) (t : T) :
    jabrComplexS (fun u s ↦ polarVoltage (mag u s) (θ u s)) v w t =
      jabrPolarS (mag v t) (mag w t) (θ v t) (θ w t) := by
  rw [jabrComplexS_eq_rect, polarVoltage_re, polarVoltage_re, polarVoltage_im, polarVoltage_im,
    jabrPolarS, Real.sin_sub]
  ring

/-- Diagonal identity `c_{vvt} = ‖V_{vt}‖^2` for `jabrComplexC`. -/
@[grind =]
theorem jabrComplexC_self {V T : Type*} (Vphasor : V → T → ℂ) (v : V) (t : T) :
    jabrComplexC Vphasor v v t = ‖Vphasor v t‖ ^ 2 := by
  rw [jabrComplexC_eq_rect, Complex.sq_norm, Complex.normSq_apply]

/-- Diagonal identity `s_{vvt} = 0` for `jabrComplexS`. -/
@[grind =]
theorem jabrComplexS_self {V T : Type*} (Vphasor : V → T → ℂ) (v : V) (t : T) :
    jabrComplexS Vphasor v v t = 0 := by
  rw [jabrComplexS_eq_rect]; ring

/-- Symmetry `c_{vwt} = c_{wvt}` of `jabrComplexC`. -/
theorem jabrComplexC_symm {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexC Vphasor v w t = jabrComplexC Vphasor w v t := by
  rw [jabrComplexC_eq_rect, jabrComplexC_eq_rect]; ring

/-- Skew-symmetry `s_{vwt} = -s_{wvt}` of `jabrComplexS`. -/
theorem jabrComplexS_skew {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrComplexS Vphasor v w t = -jabrComplexS Vphasor w v t := by
  rw [jabrComplexS_eq_rect, jabrComplexS_eq_rect]; ring

/-- Reassembling `jabrComplexC` and `jabrComplexS` recovers `V_{vt} * conj(V_{wt})`. -/
theorem mk_jabrComplexC_jabrComplexS {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    (⟨jabrComplexC Vphasor v w t, jabrComplexS Vphasor v w t⟩ : ℂ) =
      Vphasor v t * star (Vphasor w t) :=
  Complex.ext rfl rfl

/-- Exact non-convex quadratic identity `c_{vwt}^2 + s_{vwt}^2 = c_{vvt} c_{wwt}` for complex
lifted Jabr variables. -/
theorem jabrComplexC_sq_add_jabrComplexS_sq {V T : Type*} (Vphasor : V → T → ℂ)
    (v w : V) (t : T) :
    jabrComplexC Vphasor v w t ^ 2 + jabrComplexS Vphasor v w t ^ 2 =
      jabrComplexC Vphasor v v t * jabrComplexC Vphasor w w t := by
  rw [jabrComplexC_eq_rect, jabrComplexS_eq_rect, jabrComplexC_eq_rect, jabrComplexC_eq_rect]
  ring

/-- Linearized active power flow `p_{vwt} = c_{vvt} G_{vw} - c_{vwt} G_{vw} - s_{vwt} B_{vw}` in
Jabr's pairwise variables. -/
def jabrActiveFlow (G B cvv cvw svw : ℝ) : ℝ := cvv * G - cvw * G - svw * B
/-- Definitional expansion of `jabrActiveFlow`. -/
lemma jabrActiveFlow_def (G B cvv cvw svw : ℝ) :
    jabrActiveFlow G B cvv cvw svw = cvv * G - cvw * G - svw * B := rfl
/-- Pointwise evaluation of `jabrActiveFlow`. -/
@[simp, grind =] lemma jabrActiveFlow_apply (G B cvv cvw svw : ℝ) :
    jabrActiveFlow G B cvv cvw svw = cvv * G - cvw * G - svw * B := rfl

/-- Linearized reactive power flow `q_{vwt} = -c_{vvt} B_{vw} - s_{vwt} G_{vw} + c_{vwt} B_{vw}` in
Jabr's pairwise variables. -/
def jabrReactiveFlow (G B cvv cvw svw : ℝ) : ℝ := -cvv * B - svw * G + cvw * B
/-- Definitional expansion of `jabrReactiveFlow`. -/
lemma jabrReactiveFlow_def (G B cvv cvw svw : ℝ) :
    jabrReactiveFlow G B cvv cvw svw = -cvv * B - svw * G + cvw * B := rfl
/-- Pointwise evaluation of `jabrReactiveFlow`. -/
@[simp, grind =] lemma jabrReactiveFlow_apply (G B cvv cvw svw : ℝ) :
    jabrReactiveFlow G B cvv cvw svw = -cvv * B - svw * G + cvw * B := rfl

/-- `jabrActiveFlow` evaluated on complex-lifted Jabr variables matches the real part of
`acComplexPowerFlow`. -/
theorem jabrActiveFlow_jabrComplex {V T : Type*} (G B : ℝ) (Vphasor : V → T → ℂ)
    (v w : V) (t : T) :
    jabrActiveFlow G B (jabrComplexC Vphasor v v t) (jabrComplexC Vphasor v w t)
        (jabrComplexS Vphasor v w t) =
      (acComplexPowerFlow ⟨G, B⟩ (Vphasor v t) (Vphasor w t)).re := by
  rw [acComplexPowerFlow_rect_re, jabrComplexC_self, jabrActiveFlow, jabrComplexC, jabrComplexS]
  ring

/-- `jabrReactiveFlow` evaluated on complex-lifted Jabr variables matches the imaginary part of
`acComplexPowerFlow`. -/
theorem jabrReactiveFlow_jabrComplex {V T : Type*} (G B : ℝ) (Vphasor : V → T → ℂ)
    (v w : V) (t : T) :
    jabrReactiveFlow G B (jabrComplexC Vphasor v v t) (jabrComplexC Vphasor v w t)
        (jabrComplexS Vphasor v w t) =
      (acComplexPowerFlow ⟨G, B⟩ (Vphasor v t) (Vphasor w t)).im := by
  rw [acComplexPowerFlow_rect_im, jabrComplexC_self, jabrReactiveFlow, jabrComplexC, jabrComplexS]
  ring

/-- `complexFlow` assembled from `jabrActiveFlow` and `jabrReactiveFlow` on lifted complex voltages
equals `acComplexPowerFlow`. -/
theorem complexFlow_jabrFlow_eq_acComplexPowerFlow {V T : Type*} (net : PowerNetwork V)
    (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    complexFlow
        (jabrActiveFlow (net.gLine v w) (net.bLine v w) (jabrComplexC Vphasor v v t)
          (jabrComplexC Vphasor v w t) (jabrComplexS Vphasor v w t))
        (jabrReactiveFlow (net.gLine v w) (net.bLine v w) (jabrComplexC Vphasor v v t)
          (jabrComplexC Vphasor v w t) (jabrComplexS Vphasor v w t)) =
      acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t) :=
  Complex.ext (jabrActiveFlow_jabrComplex _ _ Vphasor v w t)
    (jabrReactiveFlow_jabrComplex _ _ Vphasor v w t)

/-- `jabrActiveFlow` evaluated on polar Jabr variables matches the polar real power flow. -/
theorem jabrActiveFlow_jabrPolar (G B mag_v mag_w θ_v θ_w : ℝ) :
    jabrActiveFlow G B (jabrPolarC mag_v mag_v θ_v θ_v) (jabrPolarC mag_v mag_w θ_v θ_w)
        (jabrPolarS mag_v mag_w θ_v θ_w) =
      (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).re := by
  rw [acComplexPowerFlow_polar_re, jabrPolarC_self, jabrActiveFlow, jabrPolarC, jabrPolarS]; ring

/-- `jabrReactiveFlow` evaluated on polar Jabr variables matches the polar reactive power flow. -/
theorem jabrReactiveFlow_jabrPolar (G B mag_v mag_w θ_v θ_w : ℝ) :
    jabrReactiveFlow G B (jabrPolarC mag_v mag_v θ_v θ_v) (jabrPolarC mag_v mag_w θ_v θ_w)
        (jabrPolarS mag_v mag_w θ_v θ_w) =
      (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).im := by
  rw [acComplexPowerFlow_polar_im, jabrPolarC_self, jabrReactiveFlow, jabrPolarC, jabrPolarS]; ring

/-- Verification on an ACOPF-feasible meshed 3-bus network that `jabrComplexS` agrees with
`jabrPolarS`, whereas the sign-flipped rectangular formula `V_v^d V_w^q - V_v^q V_w^d` equals
`-jabrComplexS` and disagrees whenever `s_{vwt} ≠ 0`. -/
theorem erratum_jabr_s_rectangular_sign :
    let net := meshedTriangleNet 1 (-1)
    let mag : Fin 3 → Unit → ℝ := fun _ _ ↦ 1
    let θ : Fin 3 → Unit → ℝ := ![fun _ ↦ 0, fun _ ↦ Real.pi / 6, fun _ ↦ 0]
    let Vphasor : Fin 3 → Unit → ℂ := fun v t ↦ polarVoltage (mag v t) (θ v t)
    let pFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).re
    let qFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).im
    net.IsMeshed ∧ IsClassicalACOPFFeasible net Vphasor pFlow qFlow ∧ net.graph.Adj 0 1 ∧
      jabrComplexS Vphasor 0 1 () = jabrPolarS (mag 0 ()) (mag 1 ()) (θ 0 ()) (θ 1 ()) ∧
      jabrComplexS Vphasor 0 1 () ≠
        (Vphasor 0 ()).re * (Vphasor 1 ()).im - (Vphasor 0 ()).im * (Vphasor 1 ()).re := by
  intro net mag θ Vphasor pFlow qFlow
  refine ⟨meshedTriangleNet_isMeshed 1 (-1), ?_,
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1),
    jabrComplexS_polarVoltage mag θ 0 1 (), ?_⟩
  · refine ⟨fun _ _ _ _ ↦ Complex.ext rfl rfl, ?_, ?_, ?_⟩
    · intro v _
      change (9 / 10 : ℝ) ≤ ‖polarVoltage 1 (θ v ())‖ ∧ ‖polarVoltage 1 (θ v ())‖ ≤ 11 / 10
      rw [norm_polarVoltage]; norm_num
    · intro v w _ _
      have hY : ‖net.seriesAdmittance v w‖ ≤ 2 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
        change (1 : ℝ) * 1 + (-1) * (-1) ≤ 2 ^ 2; norm_num
      calc ‖lineCurrent (net.seriesAdmittance v w) (Vphasor v ()) (Vphasor w ())‖
          = ‖net.seriesAdmittance v w‖ * ‖Vphasor v () - Vphasor w ()‖ := norm_mul _ _
        _ ≤ 2 * (‖Vphasor v ()‖ + ‖Vphasor w ()‖) :=
          mul_le_mul hY (norm_sub_le _ _) (norm_nonneg _) (by positivity)
        _ = 4 := by simp [Vphasor, mag]; norm_num
        _ ≤ net.iMax v w := by change (4 : ℝ) ≤ 10; norm_num
    · intro _
      change polarVoltage 1 (θ 0 ()) = 1
      simp [θ, polarVoltage_def]
  · rw [jabrComplexS_polarVoltage]
    simp [Vphasor, mag, θ, jabrPolarS, Real.sin_pi_div_six]
    norm_num

end JabrAlgebra

/-! ### 2. Four-Way Equivalence of Rotated SOCP and `2 × 2` Hermitian PSD -/

section RotatedSOCPEquivalence

/-- Standard Euclidean norm form `‖[(c_{vvt} - c_{wwt}) / 2, c_{vwt}, s_{vwt}]‖_2 ≤
(c_{vvt} + c_{wwt}) / 2` of Jabr's rotated second-order cone constraint. -/
def IsJabrStandardSOC (cvv cww cvw svw : ℝ) : Prop :=
  ‖(!₂[(cvv - cww) / 2, cvw, svw] : EuclideanSpace ℝ (Fin 3))‖ ≤ (cvv + cww) / 2
/-- Definitional expansion of `IsJabrStandardSOC`. -/
lemma isJabrStandardSOC_def (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔
      ‖(!₂[(cvv - cww) / 2, cvw, svw] : EuclideanSpace ℝ (Fin 3))‖ ≤ (cvv + cww) / 2 := Iff.rfl

/-- Rotated quadratic cone form
`0 ≤ c_{vvt} ∧ 0 ≤ c_{wwt} ∧ c_{vwt}^2 + s_{vwt}^2 ≤ c_{vvt} c_{wwt}` of Jabr's relaxation. -/
def IsJabrRotatedQuad (cvv cww cvw svw : ℝ) : Prop :=
  0 ≤ cvv ∧ 0 ≤ cww ∧ cvw ^ 2 + svw ^ 2 ≤ cvv * cww
/-- Definitional expansion of `IsJabrRotatedQuad`. -/
lemma isJabrRotatedQuad_def (cvv cww cvw svw : ℝ) :
    IsJabrRotatedQuad cvv cww cvw svw ↔
      0 ≤ cvv ∧ 0 ≤ cww ∧ cvw ^ 2 + svw ^ 2 ≤ cvv * cww := Iff.rfl

/-- `2 × 2` Hermitian matrix block
`[[c_{vvt}, c_{vwt} - j s_{vwt}], [c_{vwt} + j s_{vwt}, c_{wwt}]]` on edge `(v, w)`. -/
def jabrHermitianBlock (cvv cww cvw svw : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(cvv : ℂ), ⟨cvw, -svw⟩], ![⟨cvw, svw⟩, (cww : ℂ)]]
/-- Definitional expansion of `jabrHermitianBlock`. -/
lemma jabrHermitianBlock_def (cvv cww cvw svw : ℝ) :
    jabrHermitianBlock cvv cww cvw svw =
      Matrix.of ![![(cvv : ℂ), ⟨cvw, -svw⟩], ![⟨cvw, svw⟩, (cww : ℂ)]] := rfl

/-- `2 × 2` principal submatrix `[[c_{vvt}, c_{vwt} + j s_{vwt}], [c_{vwt} - j s_{vwt}, c_{wwt}]]`
matching Shor's lifted matrix `W_t = V_t V_t^H` on `(v, w)`. -/
def jabrShorBlock (cvv cww cvw svw : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(cvv : ℂ), ⟨cvw, svw⟩], ![⟨cvw, -svw⟩, (cww : ℂ)]]
/-- Definitional expansion of `jabrShorBlock`. -/
lemma jabrShorBlock_def (cvv cww cvw svw : ℝ) :
    jabrShorBlock cvv cww cvw svw =
      Matrix.of ![![(cvv : ℂ), ⟨cvw, svw⟩], ![⟨cvw, -svw⟩, (cww : ℂ)]] := rfl

/-- `jabrShorBlock` is the matrix transpose of `jabrHermitianBlock`. -/
@[simp, grind =]
theorem jabrShorBlock_eq_transpose (cvv cww cvw svw : ℝ) :
    jabrShorBlock cvv cww cvw svw = (jabrHermitianBlock cvv cww cvw svw)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `jabrShorBlock` evaluated on lifted complex voltages agrees entrywise with the `2 × 2`
principal submatrix of Shor's rank-one outer product `V_t V_t^H`. -/
theorem jabrShorBlock_jabrComplex {V T : Type*} (Vphasor : V → T → ℂ) (v w : V) (t : T) :
    jabrShorBlock (jabrComplexC Vphasor v v t) (jabrComplexC Vphasor w w t)
        (jabrComplexC Vphasor v w t) (jabrComplexS Vphasor v w t) =
      Matrix.of ![![Vphasor v t * star (Vphasor v t), Vphasor v t * star (Vphasor w t)],
        ![Vphasor w t * star (Vphasor v t), Vphasor w t * star (Vphasor w t)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [jabrShorBlock, jabrComplexC, jabrComplexS] <;> ring

/-- `jabrHermitianBlock` is Hermitian for all real arguments `cvv, cww, cvw, svw`. -/
theorem isHermitian_jabrHermitianBlock (cvv cww cvw svw : ℝ) :
    (jabrHermitianBlock cvv cww cvw svw).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [jabrHermitianBlock]

/-- `jabrShorBlock` is Hermitian for all real arguments `cvv, cww, cvw, svw`. -/
theorem isHermitian_jabrShorBlock (cvv cww cvw svw : ℝ) :
    (jabrShorBlock cvv cww cvw svw).IsHermitian := by
  rw [jabrShorBlock_eq_transpose]
  exact (isHermitian_jabrHermitianBlock cvv cww cvw svw).transpose

private lemma norm_sq_jabr_vec (cvv cww cvw svw : ℝ) :
    ‖(!₂[(cvv - cww) / 2, cvw, svw] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      ((cvv - cww) / 2) ^ 2 + cvw ^ 2 + svw ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  dsimp

/-- Unconditional equivalence between Jabr's standard Euclidean norm SOC constraint and the rotated
quadratic inequality `0 ≤ cvv ∧ 0 ≤ cww ∧ cvw^2 + svw^2 ≤ cvv * cww`. -/
theorem isJabrStandardSOC_iff_isJabrRotatedQuad (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔ IsJabrRotatedQuad cvv cww cvw svw := by
  rw [isJabrStandardSOC_def, isJabrRotatedQuad_def]
  set u : EuclideanSpace ℝ (Fin 3) := !₂[(cvv - cww) / 2, cvw, svw]
  refine ⟨fun hle ↦ ?_, fun ⟨hvv, hww, hquad⟩ ↦ ?_⟩
  · have hsum_nn : 0 ≤ (cvv + cww) / 2 := (norm_nonneg u).trans hle
    have hsq : ((cvv - cww) / 2) ^ 2 + cvw ^ 2 + svw ^ 2 ≤ ((cvv + cww) / 2) ^ 2 := by
      rw [← norm_sq_jabr_vec]
      exact pow_le_pow_left₀ (norm_nonneg u) hle 2
    have hprod_le : cvw ^ 2 + svw ^ 2 ≤ cvv * cww := by linarith
    have hprod_nn : 0 ≤ cvv * cww := (by positivity : 0 ≤ cvw ^ 2 + svw ^ 2).trans hprod_le
    refine ⟨by by_contra h; nlinarith, by by_contra h; nlinarith, hprod_le⟩
  · rw [← sq_le_sq₀ (norm_nonneg u) (by linarith), norm_sq_jabr_vec]
    linarith

/-- Equivalence between `IsJabrStandardSOC` and membership in the Lorentz second-order cone
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem isJabrStandardSOC_iff_mem_secondOrderCone (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔
      WithLp.toLp 2 ((cvv + cww) / 2,
        (!₂[(cvv - cww) / 2, cvw, svw] : EuclideanSpace ℝ (Fin 3))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := by
  simp [IsJabrStandardSOC, ProperCone.mem_secondOrderCone_iff]

/-- Unconditional equivalence between `IsJabrStandardSOC` and membership of
`((cvv / 2, cww), [cvw, svw])` in `ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem isJabrStandardSOC_iff_mem_rotatedSecondOrderCone (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔
      WithLp.toLp 2 (WithLp.toLp 2 (cvv / 2, cww),
        (!₂[cvw, svw] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [isJabrStandardSOC_iff_isJabrRotatedQuad, isJabrRotatedQuad_def,
    ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖(!₂[cvw, svw] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = cvw ^ 2 + svw ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact ⟨fun ⟨hvv, hww, hq⟩ ↦ ⟨by linarith, hww, by linarith⟩,
    fun ⟨hvv, hww, hq⟩ ↦ ⟨by linarith, hww, by linarith⟩⟩

/-- Symmetric `√2`-normalized equivalence between `IsJabrStandardSOC` and membership of
`((cvv / √2, cww / √2), [cvw, svw])` in
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem isJabrStandardSOC_iff_mem_rotatedSecondOrderCone_sqrt (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔
      WithLp.toLp 2 (WithLp.toLp 2 (cvv / √2, cww / √2),
        (!₂[cvw, svw] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [isJabrStandardSOC_iff_isJabrRotatedQuad, isJabrRotatedQuad_def,
    ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm : ‖(!₂[cvw, svw] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = cvw ^ 2 + svw ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
  have hprod : 2 * (cvv / √2) * (cww / √2) = cvv * cww := by
    have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 2 * (cvv / √2) * (cww / √2) = 2 * (cvv * cww) / (√2 * √2) := by ring
      _ = 2 * (cvv * cww) / 2 := by rw [h2]
      _ = cvv * cww := by ring
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  rw [hnorm, hprod]
  refine ⟨fun ⟨hvv, hww, hq⟩ ↦ ⟨div_nonneg hvv hs2.le, div_nonneg hww hs2.le, hq⟩,
    fun ⟨hvv, hww, hq⟩ ↦ ⟨?_, ?_, hq⟩⟩
  · have hm := mul_nonneg hvv hs2.le; rwa [div_mul_cancel₀ _ hs2.ne'] at hm
  · have hm := mul_nonneg hww hs2.le; rwa [div_mul_cancel₀ _ hs2.ne'] at hm

private lemma jabrHermitianBlock_quadForm (cvv cww cvw svw : ℝ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (jabrHermitianBlock cvv cww cvw svw *ᵥ x) =
      ((cvv * ((x 0).re ^ 2 + (x 0).im ^ 2) + cww * ((x 1).re ^ 2 + (x 1).im ^ 2) +
        2 * (((x 0).re * (x 1).re + (x 0).im * (x 1).im) * cvw +
          ((x 0).re * (x 1).im - (x 0).im * (x 1).re) * svw) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, jabrHermitianBlock, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, Pi.star_apply, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

/-- Unconditional equivalence between Jabr's rotated quadratic inequality and positive
semidefiniteness of the `2 × 2` Hermitian matrix `jabrHermitianBlock`. -/
theorem isJabrRotatedQuad_iff_posSemidef_jabrHermitianBlock (cvv cww cvw svw : ℝ) :
    IsJabrRotatedQuad cvv cww cvw svw ↔ (jabrHermitianBlock cvv cww cvw svw).PosSemidef := by
  rw [isJabrRotatedQuad_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hvv, hww, hquad⟩ ↦ ⟨isHermitian_jabrHermitianBlock cvv cww cvw svw, fun x ↦ ?_⟩,
    fun ⟨_, hpsd⟩ ↦ ?_⟩
  · rw [jabrHermitianBlock_quadForm, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    set r₀ : ℝ := (x 0).re ^ 2 + (x 0).im ^ 2
    set r₁ : ℝ := (x 1).re ^ 2 + (x 1).im ^ 2
    set p : ℝ := (x 0).re * (x 1).re + (x 0).im * (x 1).im
    set q : ℝ := (x 0).re * (x 1).im - (x 0).im * (x 1).re
    set W : ℝ := p * cvw + q * svw
    set Wperp : ℝ := p * svw - q * cvw
    have hr₀ : 0 ≤ r₀ := by positivity
    have hr₁ : 0 ≤ r₁ := by positivity
    have hU : 0 ≤ cvv * r₀ := mul_nonneg hvv hr₀
    have hV : 0 ≤ cww * r₁ := mul_nonneg hww hr₁
    have hLagrange : W ^ 2 + Wperp ^ 2 = r₀ * r₁ * (cvw ^ 2 + svw ^ 2) := by
      simp only [W, Wperp, p, q, r₀, r₁]; ring
    have hW_sq : W ^ 2 ≤ (cvv * r₀) * (cww * r₁) := by
      have hmul : r₀ * r₁ * (cvw ^ 2 + svw ^ 2) ≤ r₀ * r₁ * (cvv * cww) :=
        mul_le_mul_of_nonneg_left hquad (mul_nonneg hr₀ hr₁)
      nlinarith [sq_nonneg Wperp]
    have hsq_le : (2 * |W|) ^ 2 ≤ (cvv * r₀ + cww * r₁) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (cvv * r₀ - cww * r₁)]
    have habs : 2 * |W| ≤ cvv * r₀ + cww * r₁ :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
    change 0 ≤ cvv * r₀ + cww * r₁ + 2 * W
    linarith [neg_le_abs W]
  · have h0 : 0 ≤ cvv := by
      have h := hpsd ![1, 0]
      rw [jabrHermitianBlock_quadForm, Complex.nonneg_iff, Complex.ofReal_re] at h
      simpa using h.1
    have h1 : 0 ≤ cww := by
      have h := hpsd ![0, 1]
      rw [jabrHermitianBlock_quadForm, Complex.nonneg_iff, Complex.ofReal_re] at h
      simpa using h.1
    refine ⟨h0, h1, ?_⟩
    rcases eq_or_lt_of_le h1 with rfl | hcww_pos
    · by_contra hgt
      push Not at hgt
      let s := cvw ^ 2 + svw ^ 2
      have hs_pos : 0 < s := by linarith
      let t := (cvv + 1) / (2 * s)
      have h := hpsd ![1, ⟨-t * cvw, -t * svw⟩]
      rw [jabrHermitianBlock_quadForm, Complex.nonneg_iff, Complex.ofReal_re] at h
      have hre : 0 ≤ cvv - 2 * t * s := by
        convert h.1 using 1; dsimp [s]; ring
      have hts : 2 * t * s = cvv + 1 := by
        dsimp [t]; field_simp [hs_pos.ne']
      linarith
    · have h := hpsd ![(cww : ℂ), ⟨-cvw, -svw⟩]
      rw [jabrHermitianBlock_quadForm, Complex.nonneg_iff, Complex.ofReal_re] at h
      have hre : 0 ≤ cww * (cvv * cww - (cvw ^ 2 + svw ^ 2)) := by
        convert h.1 using 1; dsimp; ring
      have hsub : 0 ≤ cvv * cww - (cvw ^ 2 + svw ^ 2) :=
        nonneg_of_mul_nonneg_right hre hcww_pos
      linarith

/-- Unconditional equivalence between Jabr's rotated quadratic inequality and positive
semidefiniteness of Shor's `2 × 2` block `jabrShorBlock`. -/
theorem isJabrRotatedQuad_iff_posSemidef_jabrShorBlock (cvv cww cvw svw : ℝ) :
    IsJabrRotatedQuad cvv cww cvw svw ↔ (jabrShorBlock cvv cww cvw svw).PosSemidef := by
  rw [jabrShorBlock_eq_transpose, Matrix.posSemidef_transpose_iff,
    isJabrRotatedQuad_iff_posSemidef_jabrHermitianBlock]

/-- Unconditional equivalence between Jabr's standard Euclidean norm SOC constraint and positive
semidefiniteness of `jabrHermitianBlock`. -/
theorem isJabrStandardSOC_iff_posSemidef_jabrHermitianBlock (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔ (jabrHermitianBlock cvv cww cvw svw).PosSemidef :=
  (isJabrStandardSOC_iff_isJabrRotatedQuad cvv cww cvw svw).trans
    (isJabrRotatedQuad_iff_posSemidef_jabrHermitianBlock cvv cww cvw svw)

/-- Unconditional equivalence between Jabr's standard Euclidean norm SOC constraint and positive
semidefiniteness of `jabrShorBlock`. -/
theorem isJabrStandardSOC_iff_posSemidef_jabrShorBlock (cvv cww cvw svw : ℝ) :
    IsJabrStandardSOC cvv cww cvw svw ↔ (jabrShorBlock cvv cww cvw svw).PosSemidef :=
  (isJabrStandardSOC_iff_isJabrRotatedQuad cvv cww cvw svw).trans
    (isJabrRotatedQuad_iff_posSemidef_jabrShorBlock cvv cww cvw svw)

end RotatedSOCPEquivalence

/-! ### 3. Full Jabr SOCP Constraint System, Convexity, and Valid ACOPF Relaxation -/

/-- Optimization variable bundle `(c, s, pFlow, qFlow)` for Jabr's pairwise SOCP relaxation over
bus set `V` and time horizon `T`. -/
@[ext]
structure JabrVariables (V T : Type*) where
  /-- Pairwise cosine-product and squared-magnitude auxiliary variable `c_{vwt}`. -/
  c : V → V → T → ℝ
  /-- Pairwise sine-product auxiliary variable `s_{vwt}`. -/
  s : V → V → T → ℝ
  /-- Directed active power flow `p_{vwt}` on line `(v, w)` at period `t`. -/
  pFlow : V → V → T → ℝ
  /-- Directed reactive power flow `q_{vwt}` on line `(v, w)` at period `t`. -/
  qFlow : V → V → T → ℝ

section JabrLinear

variable {V T : Type*}

/-- Pointwise zero `JabrVariables`. -/
instance : Zero (JabrVariables V T) := ⟨0, 0, 0, 0⟩
/-- Pointwise addition on `JabrVariables`. -/
instance : Add (JabrVariables V T) :=
  ⟨fun j₁ j₂ ↦ ⟨j₁.c + j₂.c, j₁.s + j₂.s, j₁.pFlow + j₂.pFlow, j₁.qFlow + j₂.qFlow⟩⟩
/-- Pointwise negation on `JabrVariables`. -/
instance : Neg (JabrVariables V T) := ⟨fun j ↦ ⟨-j.c, -j.s, -j.pFlow, -j.qFlow⟩⟩
/-- Pointwise subtraction on `JabrVariables`. -/
instance : Sub (JabrVariables V T) :=
  ⟨fun j₁ j₂ ↦ ⟨j₁.c - j₂.c, j₁.s - j₂.s, j₁.pFlow - j₂.pFlow, j₁.qFlow - j₂.qFlow⟩⟩
/-- Pointwise real scalar multiplication on `JabrVariables`. -/
instance : SMul ℝ (JabrVariables V T) :=
  ⟨fun a j ↦ ⟨a • j.c, a • j.s, a • j.pFlow, a • j.qFlow⟩⟩

@[simp] private lemma jabr_zero_c : (0 : JabrVariables V T).c = 0 := rfl
@[simp] private lemma jabr_zero_s : (0 : JabrVariables V T).s = 0 := rfl
@[simp] private lemma jabr_zero_pFlow : (0 : JabrVariables V T).pFlow = 0 := rfl
@[simp] private lemma jabr_zero_qFlow : (0 : JabrVariables V T).qFlow = 0 := rfl
@[simp] private lemma jabr_add_c (j₁ j₂ : JabrVariables V T) : (j₁ + j₂).c = j₁.c + j₂.c := rfl
@[simp] private lemma jabr_add_s (j₁ j₂ : JabrVariables V T) : (j₁ + j₂).s = j₁.s + j₂.s := rfl
@[simp] private lemma jabr_add_pFlow (j₁ j₂ : JabrVariables V T) :
    (j₁ + j₂).pFlow = j₁.pFlow + j₂.pFlow := rfl
@[simp] private lemma jabr_add_qFlow (j₁ j₂ : JabrVariables V T) :
    (j₁ + j₂).qFlow = j₁.qFlow + j₂.qFlow := rfl
@[simp] private lemma jabr_smul_c (a : ℝ) (j : JabrVariables V T) : (a • j).c = a • j.c := rfl
@[simp] private lemma jabr_smul_s (a : ℝ) (j : JabrVariables V T) : (a • j).s = a • j.s := rfl
@[simp] private lemma jabr_smul_pFlow (a : ℝ) (j : JabrVariables V T) :
    (a • j).pFlow = a • j.pFlow := rfl
@[simp] private lemma jabr_smul_qFlow (a : ℝ) (j : JabrVariables V T) :
    (a • j).qFlow = a • j.qFlow := rfl

/-- Pointwise additive commutative group structure on `JabrVariables`. -/
instance : AddCommGroup (JabrVariables V T) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Pointwise real vector space structure on `JabrVariables`. -/
instance : Module ℝ (JabrVariables V T) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

end JabrLinear

section JabrFeasibility

variable {V B S LB LS T : Type*}

/-- Canonical lift of a complex bus voltage profile `Vphasor` and directed line flows `(pFlow,
qFlow)` into `JabrVariables`. -/
def jabrLiftComplex (Vphasor : V → T → ℂ) (pFlow qFlow : V → V → T → ℝ) : JabrVariables V T where
  c := jabrComplexC Vphasor
  s := jabrComplexS Vphasor
  pFlow := pFlow
  qFlow := qFlow

/-- Definitional expansion of `jabrLiftComplex`. -/
lemma jabrLiftComplex_def (Vphasor : V → T → ℂ) (pFlow qFlow : V → V → T → ℝ) :
    jabrLiftComplex Vphasor pFlow qFlow =
      ⟨jabrComplexC Vphasor, jabrComplexS Vphasor, pFlow, qFlow⟩ := rfl
/-- `c`-component of `jabrLiftComplex`. -/
@[simp, grind =] lemma jabrLiftComplex_c (Vphasor : V → T → ℂ) (pFlow qFlow : V → V → T → ℝ) :
    (jabrLiftComplex Vphasor pFlow qFlow).c = jabrComplexC Vphasor := rfl
/-- `s`-component of `jabrLiftComplex`. -/
@[simp, grind =] lemma jabrLiftComplex_s (Vphasor : V → T → ℂ) (pFlow qFlow : V → V → T → ℝ) :
    (jabrLiftComplex Vphasor pFlow qFlow).s = jabrComplexS Vphasor := rfl
/-- `pFlow`-component of `jabrLiftComplex`. -/
@[simp, grind =] lemma jabrLiftComplex_pFlow (Vphasor : V → T → ℂ) (pFlow qFlow : V → V → T → ℝ) :
    (jabrLiftComplex Vphasor pFlow qFlow).pFlow = pFlow := rfl
/-- `qFlow`-component of `jabrLiftComplex`. -/
@[simp, grind =] lemma jabrLiftComplex_qFlow (Vphasor : V → T → ℂ) (pFlow qFlow : V → V → T → ℝ) :
    (jabrLiftComplex Vphasor pFlow qFlow).qFlow = qFlow := rfl

/-- Complete power-flow constraint system for Jabr's convex SOCP relaxation: edge symmetry of `c`,
edge skew-symmetry of `s`, standard rotated SOC norm constraints on edges, linear active and
reactive power flow equations on edges, conservative SOCP thermal limits, squared bus voltage
magnitude bounds, and reference-bus unit normalization. -/
def IsJabrSOCPFeasible (net : PowerNetwork V) (j : JabrVariables V T) : Prop :=
  (∀ (v w : V) (t : T), net.graph.Adj v w → j.c v w t = j.c w v t) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w → j.s v w t = -j.s w v t) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    IsJabrStandardSOC (j.c v v t) (j.c w w t) (j.c v w t) (j.s v w t)) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    j.pFlow v w t =
      jabrActiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    j.qFlow v w t =
      jabrReactiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
  IsSOCPThermalBounded net j.pFlow j.qFlow ∧
  (∀ (v : V) (t : T), net.vMin v ^ 2 ≤ j.c v v t ∧ j.c v v t ≤ net.vMax v ^ 2) ∧
  (∀ t : T, j.c net.refBus net.refBus t = 1)

/-- Definitional expansion of `IsJabrSOCPFeasible`. -/
lemma isJabrSOCPFeasible_def (net : PowerNetwork V) (j : JabrVariables V T) :
    IsJabrSOCPFeasible net j ↔
      (∀ (v w : V) (t : T), net.graph.Adj v w → j.c v w t = j.c w v t) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w → j.s v w t = -j.s w v t) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        IsJabrStandardSOC (j.c v v t) (j.c w w t) (j.c v w t) (j.s v w t)) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        j.pFlow v w t =
          jabrActiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        j.qFlow v w t =
          jabrReactiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
      IsSOCPThermalBounded net j.pFlow j.qFlow ∧
      (∀ (v : V) (t : T), net.vMin v ^ 2 ≤ j.c v v t ∧ j.c v v t ≤ net.vMax v ^ 2) ∧
      (∀ t : T, j.c net.refBus net.refBus t = 1) := Iff.rfl

/-- Unrelaxed non-convex Jabr equality formulation replacing the rotated SOCP inequality on edges
with the exact quadratic identity `c_{vwt}^2 + s_{vwt}^2 = c_{vvt} c_{wwt}`. -/
def IsJabrExactQuadFeasible (net : PowerNetwork V) (j : JabrVariables V T) : Prop :=
  (∀ (v w : V) (t : T), net.graph.Adj v w → j.c v w t = j.c w v t) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w → j.s v w t = -j.s w v t) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    j.c v w t ^ 2 + j.s v w t ^ 2 = j.c v v t * j.c w w t) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    j.pFlow v w t =
      jabrActiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    j.qFlow v w t =
      jabrReactiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
  IsSOCPThermalBounded net j.pFlow j.qFlow ∧
  (∀ (v : V) (t : T), net.vMin v ^ 2 ≤ j.c v v t ∧ j.c v v t ≤ net.vMax v ^ 2) ∧
  (∀ t : T, j.c net.refBus net.refBus t = 1)

/-- Definitional expansion of `IsJabrExactQuadFeasible`. -/
lemma isJabrExactQuadFeasible_def (net : PowerNetwork V) (j : JabrVariables V T) :
    IsJabrExactQuadFeasible net j ↔
      (∀ (v w : V) (t : T), net.graph.Adj v w → j.c v w t = j.c w v t) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w → j.s v w t = -j.s w v t) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        j.c v w t ^ 2 + j.s v w t ^ 2 = j.c v v t * j.c w w t) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        j.pFlow v w t =
          jabrActiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        j.qFlow v w t =
          jabrReactiveFlow (net.gLine v w) (net.bLine v w) (j.c v v t) (j.c v w t) (j.s v w t)) ∧
      IsSOCPThermalBounded net j.pFlow j.qFlow ∧
      (∀ (v : V) (t : T), net.vMin v ^ 2 ≤ j.c v v t ∧ j.c v v t ≤ net.vMax v ^ 2) ∧
      (∀ t : T, j.c net.refBus net.refBus t = 1) := Iff.rfl

/-- Every tuple satisfying `IsJabrExactQuadFeasible` automatically satisfies `IsJabrSOCPFeasible`
(since `0 ≤ net.vMin v ^ 2 ≤ j.c v v t` ensures nonnegativity of all diagonal entries). -/
theorem IsJabrExactQuadFeasible.isJabrSOCPFeasible {net : PowerNetwork V} {j : JabrVariables V T}
    (h : IsJabrExactQuadFeasible net j) : IsJabrSOCPFeasible net j := by
  rcases h with ⟨hc, hs, hquad, hp, hq, hth, hv, href⟩
  refine ⟨hc, hs, fun v w t hadj ↦ ?_, hp, hq, hth, hv, href⟩
  rw [isJabrStandardSOC_iff_isJabrRotatedQuad]
  exact ⟨(sq_nonneg _).trans (hv v t).1, (sq_nonneg _).trans (hv w t).1,
    le_of_eq (hquad v w t hadj)⟩

/-- Convexity of the Jabr SOCP feasible set `{j : JabrVariables V T | IsJabrSOCPFeasible net j}`. -/
theorem convex_isJabrSOCPFeasible (net : PowerNetwork V) :
    Convex ℝ {j : JabrVariables V T | IsJabrSOCPFeasible net j} := by
  rintro j₁ ⟨hc₁, hs₁, hsoc₁, hp₁, hq₁, hth₁, hv₁, href₁⟩
    j₂ ⟨hc₂, hs₂, hsoc₂, hp₂, hq₂, hth₂, hv₂, href₂⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w t hadj
    change a * j₁.c v w t + b * j₂.c v w t = a * j₁.c w v t + b * j₂.c w v t
    rw [hc₁ v w t hadj, hc₂ v w t hadj]
  · intro v w t hadj
    change a * j₁.s v w t + b * j₂.s v w t = -(a * j₁.s w v t + b * j₂.s w v t)
    rw [hs₁ v w t hadj, hs₂ v w t hadj]; ring
  · intro v w t hadj
    rw [isJabrStandardSOC_def]
    let u₁ : EuclideanSpace ℝ (Fin 3) :=
      !₂[(j₁.c v v t - j₁.c w w t) / 2, j₁.c v w t, j₁.s v w t]
    let u₂ : EuclideanSpace ℝ (Fin 3) :=
      !₂[(j₂.c v v t - j₂.c w w t) / 2, j₂.c v w t, j₂.s v w t]
    have hu_eq : (!₂[((a * j₁.c v v t + b * j₂.c v v t) -
          (a * j₁.c w w t + b * j₂.c w w t)) / 2,
          a * j₁.c v w t + b * j₂.c v w t,
          a * j₁.s v w t + b * j₂.s v w t] : EuclideanSpace ℝ (Fin 3)) =
        a • u₁ + b • u₂ := by
      ext i; fin_cases i <;> simp [u₁, u₂]; ring
    change ‖(!₂[((a * j₁.c v v t + b * j₂.c v v t) -
        (a * j₁.c w w t + b * j₂.c w w t)) / 2,
        a * j₁.c v w t + b * j₂.c v w t,
        a * j₁.s v w t + b * j₂.s v w t] : EuclideanSpace ℝ (Fin 3))‖ ≤
      ((a * j₁.c v v t + b * j₂.c v v t) + (a * j₁.c w w t + b * j₂.c w w t)) / 2
    rw [hu_eq]
    calc ‖a • u₁ + b • u₂‖
        ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
      _ = a * ‖u₁‖ + b * ‖u₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ((j₁.c v v t + j₁.c w w t) / 2) + b * ((j₂.c v v t + j₂.c w w t) / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsoc₁ v w t hadj) ha)
            (mul_le_mul_of_nonneg_left (hsoc₂ v w t hadj) hb)
      _ = ((a * j₁.c v v t + b * j₂.c v v t) + (a * j₁.c w w t + b * j₂.c w w t)) / 2 := by ring
  · intro v w t hadj
    change a * j₁.pFlow v w t + b * j₂.pFlow v w t =
      jabrActiveFlow (net.gLine v w) (net.bLine v w)
        (a * j₁.c v v t + b * j₂.c v v t) (a * j₁.c v w t + b * j₂.c v w t)
        (a * j₁.s v w t + b * j₂.s v w t)
    rw [hp₁ v w t hadj, hp₂ v w t hadj, jabrActiveFlow, jabrActiveFlow, jabrActiveFlow]; ring
  · intro v w t hadj
    change a * j₁.qFlow v w t + b * j₂.qFlow v w t =
      jabrReactiveFlow (net.gLine v w) (net.bLine v w)
        (a * j₁.c v v t + b * j₂.c v v t) (a * j₁.c v w t + b * j₂.c v w t)
        (a * j₁.s v w t + b * j₂.s v w t)
    rw [hq₁ v w t hadj, hq₂ v w t hadj, jabrReactiveFlow, jabrReactiveFlow, jabrReactiveFlow]; ring
  · intro v w t hadj
    let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[j₁.pFlow v w t, j₁.qFlow v w t]
    let w₂ : EuclideanSpace ℝ (Fin 2) := !₂[j₂.pFlow v w t, j₂.qFlow v w t]
    have hw_eq : (!₂[a * j₁.pFlow v w t + b * j₂.pFlow v w t,
        a * j₁.qFlow v w t + b * j₂.qFlow v w t] : EuclideanSpace ℝ (Fin 2)) =
        a • w₁ + b • w₂ := by
      ext i; fin_cases i <;> simp [w₁, w₂]
    change ‖(!₂[a * j₁.pFlow v w t + b * j₂.pFlow v w t,
        a * j₁.qFlow v w t + b * j₂.qFlow v w t] : EuclideanSpace ℝ (Fin 2))‖ ≤
      net.iMax v w * net.vMin v
    rw [hw_eq]
    calc ‖a • w₁ + b • w₂‖
        ≤ ‖a • w₁‖ + ‖b • w₂‖ := norm_add_le _ _
      _ = a * ‖w₁‖ + b * ‖w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (net.iMax v w * net.vMin v) + b * (net.iMax v w * net.vMin v) :=
          add_le_add (mul_le_mul_of_nonneg_left (hth₁ v w t hadj) ha)
            (mul_le_mul_of_nonneg_left (hth₂ v w t hadj) hb)
      _ = net.iMax v w * net.vMin v := by linear_combination (net.iMax v w * net.vMin v) * hab
  · intro v t
    change net.vMin v ^ 2 ≤ a * j₁.c v v t + b * j₂.c v v t ∧
      a * j₁.c v v t + b * j₂.c v v t ≤ net.vMax v ^ 2
    have hmin : a * net.vMin v ^ 2 + b * net.vMin v ^ 2 = net.vMin v ^ 2 := by
      linear_combination net.vMin v ^ 2 * hab
    have hmax : a * net.vMax v ^ 2 + b * net.vMax v ^ 2 = net.vMax v ^ 2 := by
      linear_combination net.vMax v ^ 2 * hab
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hv₁ v t).1 ha,
        mul_le_mul_of_nonneg_left (hv₂ v t).1 hb],
      by linarith [mul_le_mul_of_nonneg_left (hv₁ v t).2 ha,
        mul_le_mul_of_nonneg_left (hv₂ v t).2 hb]⟩
  · intro t
    change a * j₁.c net.refBus net.refBus t + b * j₂.c net.refBus net.refBus t = 1
    rw [href₁ t, href₂ t, mul_one, mul_one, hab]

/-- Convexity of the joint continuous market-clearing Jabr SOCP feasible set coupling
`MarketDispatch` and `JabrVariables`. -/
theorem convex_marketJabrSOCP [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {x : MarketDispatch V B S LB LS T × JabrVariables V T |
      IsMarketBidFeasible mkt x.1 ∧ IsContinuousCommitment x.1 ∧ IsNodalBalanced net mkt x.1 ∧
        x.1.pFlow = x.2.pFlow ∧ x.1.qFlow = x.2.qFlow ∧ IsJabrSOCPFeasible net x.2} := by
  rintro ⟨d₁, j₁⟩ ⟨hbid₁, hu₁, hbal₁, hp₁, hq₁, hj₁⟩
    ⟨d₂, j₂⟩ ⟨hbid₂, hu₂, hbal₂, hp₂, hq₂, hj₂⟩ a b ha hb hab
  have hm := convex_marketContinuousBase net mkt ⟨hbid₁, hu₁, hbal₁⟩ ⟨hbid₂, hu₂, hbal₂⟩ ha hb hab
  have hj := convex_isJabrSOCPFeasible net hj₁ hj₂ ha hb hab
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_, ?_, hj⟩
  · ext v w t
    change a * d₁.pFlow v w t + b * d₂.pFlow v w t = a * j₁.pFlow v w t + b * j₂.pFlow v w t
    rw [hp₁, hp₂]
  · ext v w t
    change a * d₁.qFlow v w t + b * d₂.qFlow v w t = a * j₁.qFlow v w t + b * j₂.qFlow v w t
    rw [hq₁, hq₂]

/-- Under nonnegative minimum voltage bounds `0 ≤ net.vMin v`, every conservative ACOPF-feasible
voltage profile `(Vphasor, pFlow, qFlow)` lifts via `jabrLiftComplex` to a solution of the exact
quadratic Jabr system `IsJabrExactQuadFeasible`. -/
theorem IsConservativeACOPFFeasible.isJabrExactQuadFeasible {net : PowerNetwork V}
    {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (h : IsConservativeACOPFFeasible net Vphasor pFlow qFlow) :
    IsJabrExactQuadFeasible net (jabrLiftComplex Vphasor pFlow qFlow) := by
  rcases h with ⟨hPF, hV, hSOCP, href⟩
  refine ⟨fun v w t _ ↦ jabrComplexC_symm Vphasor v w t,
    fun v w t _ ↦ jabrComplexS_skew Vphasor v w t,
    fun v w t _ ↦ jabrComplexC_sq_add_jabrComplexS_sq Vphasor v w t,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ ?_, fun t ↦ ?_⟩
  · rw [jabrLiftComplex_pFlow, jabrLiftComplex_c, jabrLiftComplex_s, jabrActiveFlow_jabrComplex]
    exact congrArg Complex.re (hPF v w t hadj)
  · rw [jabrLiftComplex_qFlow, jabrLiftComplex_c, jabrLiftComplex_s, jabrReactiveFlow_jabrComplex]
    exact congrArg Complex.im (hPF v w t hadj)
  · simp only [jabrLiftComplex_c, jabrComplexC_self]
    exact ⟨pow_le_pow_left₀ (hvMin v) (hV v t).1 2,
      pow_le_pow_left₀ (norm_nonneg _) (hV v t).2 2⟩
  · simp [jabrLiftComplex_c, href t]

/-- **ACOPF Relaxation Validity**: under nonnegative minimum voltage bounds `0 ≤ net.vMin v`, every
conservative ACOPF-feasible solution `(Vphasor, pFlow, qFlow)` lifts via `jabrLiftComplex` into the
convex Jabr SOCP feasible set `IsJabrSOCPFeasible` with identical line flows `(pFlow, qFlow)`. -/
theorem IsConservativeACOPFFeasible.isJabrSOCPFeasible {net : PowerNetwork V}
    {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (h : IsConservativeACOPFFeasible net Vphasor pFlow qFlow) :
    IsJabrSOCPFeasible net (jabrLiftComplex Vphasor pFlow qFlow) :=
  (h.isJabrExactQuadFeasible hvMin).isJabrSOCPFeasible

end JabrFeasibility

/-! ### 4. Spanning-Tree Voltage Reconstruction, Radial Exactness, and Meshed Cycle Witness -/

section TreeReconstruction

/-- Two-argument arctangent `atan2(y, x) = arg(x + j y) ∈ (-π, π]` returning the quadrant-aware
polar angle of `(x, y)`. -/
noncomputable def atan2Real (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩
/-- Definitional expansion of `atan2Real`. -/
lemma atan2Real_def (y x : ℝ) : atan2Real y x = Complex.arg ⟨x, y⟩ := rfl
/-- Pointwise evaluation of `atan2Real`. -/
@[simp, grind =] lemma atan2Real_apply (y x : ℝ) : atan2Real y x = Complex.arg ⟨x, y⟩ := rfl

/-- `atan2Real y x` always lies in `(-π, π]`. -/
theorem atan2Real_mem_Ioc (y x : ℝ) : atan2Real y x ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc ⟨x, y⟩

private lemma norm_complex_mk_eq_sqrt (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    Real.sq_sqrt (by positivity)]
  ring

/-- Polar cosine recovery identity `√(x^2 + y^2) cos(atan2(y, x)) = x` for all `x, y : ℝ`. -/
theorem sqrt_mul_cos_atan2Real (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (atan2Real y x) = x := by
  rw [atan2Real, ← norm_complex_mk_eq_sqrt x y]
  exact Complex.norm_mul_cos_arg ⟨x, y⟩

/-- Polar sine recovery identity `√(x^2 + y^2) sin(atan2(y, x)) = y` for all `x, y : ℝ`. -/
theorem sqrt_mul_sin_atan2Real (y x : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) * Real.sin (atan2Real y x) = y := by
  rw [atan2Real, ← norm_complex_mk_eq_sqrt x y]
  exact Complex.norm_mul_sin_arg ⟨x, y⟩

/-- Single-edge voltage magnitude propagation step `|V_w| := √(c_{vw}^2 + s_{vw}^2) / |V_v|`. -/
noncomputable def jabrStepMag (mag_v cvw svw : ℝ) : ℝ := Real.sqrt (cvw ^ 2 + svw ^ 2) / mag_v
/-- Definitional expansion of `jabrStepMag`. -/
lemma jabrStepMag_def (mag_v cvw svw : ℝ) :
    jabrStepMag mag_v cvw svw = Real.sqrt (cvw ^ 2 + svw ^ 2) / mag_v := rfl
/-- Pointwise evaluation of `jabrStepMag`. -/
@[simp, grind =] lemma jabrStepMag_apply (mag_v cvw svw : ℝ) :
    jabrStepMag mag_v cvw svw = Real.sqrt (cvw ^ 2 + svw ^ 2) / mag_v := rfl

/-- Single-edge voltage angle propagation step `θ_w := θ_v - atan2(s_{vw}, c_{vw})`. -/
noncomputable def jabrStepAngle (θ_v cvw svw : ℝ) : ℝ := θ_v - atan2Real svw cvw
/-- Definitional expansion of `jabrStepAngle`. -/
lemma jabrStepAngle_def (θ_v cvw svw : ℝ) :
    jabrStepAngle θ_v cvw svw = θ_v - atan2Real svw cvw := rfl
/-- Pointwise evaluation of `jabrStepAngle`. -/
@[simp, grind =] lemma jabrStepAngle_apply (θ_v cvw svw : ℝ) :
    jabrStepAngle θ_v cvw svw = θ_v - atan2Real svw cvw := rfl

/-- Whenever `mag_v ≠ 0`, `jabrStepMag` and `jabrStepAngle` recover `jabrPolarC = cvw` and
`jabrPolarS = svw`. -/
theorem jabrStep_polar_eq_of_ne_zero {mag_v : ℝ} (hmag : mag_v ≠ 0) (θ_v cvw svw : ℝ) :
    jabrPolarC mag_v (jabrStepMag mag_v cvw svw) θ_v (jabrStepAngle θ_v cvw svw) = cvw ∧
      jabrPolarS mag_v (jabrStepMag mag_v cvw svw) θ_v (jabrStepAngle θ_v cvw svw) = svw := by
  have hmul : mag_v * jabrStepMag mag_v cvw svw = Real.sqrt (cvw ^ 2 + svw ^ 2) :=
    mul_div_cancel₀ _ hmag
  have hsub : θ_v - jabrStepAngle θ_v cvw svw = atan2Real svw cvw := by
    rw [jabrStepAngle]; ring
  exact ⟨by rw [jabrPolarC, hmul, hsub, sqrt_mul_cos_atan2Real],
    by rw [jabrPolarS, hmul, hsub, sqrt_mul_sin_atan2Real]⟩

/-- **Single-edge polar propagation lemma**: if `0 < mag_v`, `0 < cww`, and
`cvw^2 + svw^2 = mag_v^2 * cww`, then `mag_w := jabrStepMag mag_v cvw svw` and
`θ_w := jabrStepAngle θ_v cvw svw` satisfy `mag_w = √cww > 0`, `jabrPolarC mag_v mag_w θ_v θ_w =
cvw`, and `jabrPolarS mag_v mag_w θ_v θ_w = svw`. -/
theorem jabrStep_polar_exact {mag_v cww cvw svw : ℝ} (θ_v : ℝ)
    (hmag : 0 < mag_v) (hcww : 0 < cww) (hquad : cvw ^ 2 + svw ^ 2 = mag_v ^ 2 * cww) :
    jabrStepMag mag_v cvw svw = Real.sqrt cww ∧
      0 < jabrStepMag mag_v cvw svw ∧
      jabrPolarC mag_v (jabrStepMag mag_v cvw svw) θ_v (jabrStepAngle θ_v cvw svw) = cvw ∧
      jabrPolarS mag_v (jabrStepMag mag_v cvw svw) θ_v (jabrStepAngle θ_v cvw svw) = svw := by
  have hstep : jabrStepMag mag_v cvw svw = Real.sqrt cww := by
    rw [jabrStepMag, hquad, Real.sqrt_mul (sq_nonneg mag_v), Real.sqrt_sq hmag.le,
      mul_div_cancel_left₀ _ hmag.ne']
  have hpol := jabrStep_polar_eq_of_ne_zero hmag.ne' θ_v cvw svw
  exact ⟨hstep, hstep ▸ Real.sqrt_pos.mpr hcww, hpol.1, hpol.2⟩

/-- Walk-wise forward propagation of voltage magnitudes along a walk in `G`. -/
noncomputable def jabrWalkMag {V T : Type*} {G : SimpleGraph V} (j : JabrVariables V T)
    (t : T) : ∀ {u w : V}, G.Walk u w → ℝ → ℝ
  | _, _, .nil, mag => mag
  | u, _, .cons (v := v) _ p, mag => jabrWalkMag j t p (jabrStepMag mag (j.c u v t) (j.s u v t))

/-- Walk-wise forward propagation of voltage phase angles along a walk in `G`. -/
noncomputable def jabrWalkAngle {V T : Type*} {G : SimpleGraph V} (j : JabrVariables V T)
    (t : T) : ∀ {u w : V}, G.Walk u w → ℝ → ℝ
  | _, _, .nil, θ => θ
  | u, _, .cons (v := v) _ p, θ => jabrWalkAngle j t p (jabrStepAngle θ (j.c u v t) (j.s u v t))

private lemma jabrWalkMag_concat {V T : Type*} {G : SimpleGraph V} (j : JabrVariables V T) (t : T)
    {u v w : V} (p : G.Walk u v) (hadj : G.Adj v w) (mag : ℝ) :
    jabrWalkMag j t (p.concat hadj) mag =
      jabrStepMag (jabrWalkMag j t p mag) (j.c v w t) (j.s v w t) := by
  induction p generalizing mag with
  | nil => rfl
  | cons h q ih => exact ih hadj _

private lemma jabrWalkAngle_concat {V T : Type*} {G : SimpleGraph V} (j : JabrVariables V T)
    (t : T) {u v w : V} (p : G.Walk u v) (hadj : G.Adj v w) (θ : ℝ) :
    jabrWalkAngle j t (p.concat hadj) θ =
      jabrStepAngle (jabrWalkAngle j t p θ) (j.c v w t) (j.s v w t) := by
  induction p generalizing θ with
  | nil => rfl
  | cons h q ih => exact ih hadj _

/-- Unique simple path from `root` to `v` in a tree `tree : SimpleGraph V`. -/
noncomputable def jabrTreeUniquePath {V : Type*} {tree : SimpleGraph V} (htree : tree.IsTree)
    (root v : V) : tree.Walk root v :=
  (htree.existsUnique_path root v).choose

/-- The canonically chosen walk `jabrTreeUniquePath htree root v` is always a simple path. -/
theorem isPath_jabrTreeUniquePath {V : Type*} {tree : SimpleGraph V} (htree : tree.IsTree)
    (root v : V) : (jabrTreeUniquePath htree root v).IsPath :=
  (htree.existsUnique_path root v).choose_spec.1

/-- Uniqueness of `jabrTreeUniquePath`: any simple path from `root` to `v` in `tree` equals
`jabrTreeUniquePath htree root v`. -/
theorem eq_jabrTreeUniquePath_of_isPath {V : Type*} {tree : SimpleGraph V} (htree : tree.IsTree)
    {root v : V} {p : tree.Walk root v} (hp : p.IsPath) :
    p = jabrTreeUniquePath htree root v :=
  (htree.existsUnique_path root v).choose_spec.2 p hp

/-- At `root`, the unique tree path is `.nil`. -/
@[simp, grind =]
theorem jabrTreeUniquePath_self {V : Type*} {tree : SimpleGraph V} (htree : tree.IsTree)
    (root : V) : jabrTreeUniquePath htree root root = .nil :=
  (eq_jabrTreeUniquePath_of_isPath htree SimpleGraph.Walk.IsPath.nil).symm

/-- Global spanning-tree bus voltage magnitude reconstruction propagating `|V_{r^* t}| := 1` along
the unique tree path from `net.refBus` to each bus `v`. -/
noncomputable def jabrTreeReconstructMag {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (v : V) (t : T) : ℝ :=
  jabrWalkMag j t (jabrTreeUniquePath htree net.refBus v) 1
/-- Definitional expansion of `jabrTreeReconstructMag`. -/
lemma jabrTreeReconstructMag_def {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (v : V) (t : T) :
    jabrTreeReconstructMag net htree j v t =
      jabrWalkMag j t (jabrTreeUniquePath htree net.refBus v) 1 := rfl

/-- Global spanning-tree bus voltage phase angle reconstruction propagating `θ_{r^* t} := 0` along
the unique tree path from `net.refBus` to each bus `v`. -/
noncomputable def jabrTreeReconstructAngle {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (v : V) (t : T) : ℝ :=
  jabrWalkAngle j t (jabrTreeUniquePath htree net.refBus v) 0
/-- Definitional expansion of `jabrTreeReconstructAngle`. -/
lemma jabrTreeReconstructAngle_def {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (v : V) (t : T) :
    jabrTreeReconstructAngle net htree j v t =
      jabrWalkAngle j t (jabrTreeUniquePath htree net.refBus v) 0 := rfl

/-- Global spanning-tree complex bus voltage phasor reconstruction combining
`jabrTreeReconstructMag` and `jabrTreeReconstructAngle` via `polarVoltage`. -/
noncomputable def jabrTreeReconstructVoltage {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (v : V) (t : T) : ℂ :=
  polarVoltage (jabrTreeReconstructMag net htree j v t)
    (jabrTreeReconstructAngle net htree j v t)
/-- Definitional expansion of `jabrTreeReconstructVoltage`. -/
lemma jabrTreeReconstructVoltage_def {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (v : V) (t : T) :
    jabrTreeReconstructVoltage net htree j v t =
      polarVoltage (jabrTreeReconstructMag net htree j v t)
        (jabrTreeReconstructAngle net htree j v t) := rfl

/-- Spanning-tree reconstruction sets `|V_{r^* t}| = 1` at the reference bus. -/
@[simp, grind =]
theorem jabrTreeReconstructMag_refBus {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (t : T) :
    jabrTreeReconstructMag net htree j net.refBus t = 1 := by
  simp [jabrTreeReconstructMag, jabrWalkMag]

/-- Spanning-tree reconstruction sets `θ_{r^* t} = 0` at the reference bus. -/
@[simp, grind =]
theorem jabrTreeReconstructAngle_refBus {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) (t : T) :
    jabrTreeReconstructAngle net htree j net.refBus t = 0 := by
  simp [jabrTreeReconstructAngle, jabrWalkAngle]

/-- Spanning-tree complex voltage reconstruction always satisfies `IsRefBusNormalized`. -/
theorem isRefBusNormalized_jabrTreeReconstructVoltage {V T : Type*} (net : PowerNetwork V)
    {tree : SimpleGraph V} (htree : tree.IsTree) (j : JabrVariables V T) :
    IsRefBusNormalized net (jabrTreeReconstructVoltage net htree j) := fun t ↦ by
  simp [jabrTreeReconstructVoltage, polarVoltage_def]

private lemma jabrWalkMag_eq_sqrt_of_exactQuad {V T : Type*} {net : PowerNetwork V}
    {tree : SimpleGraph V} (hle : tree ≤ net.graph) {j : JabrVariables V T}
    (hvMin : ∀ v : V, 0 < net.vMin v) (hj : IsJabrExactQuadFeasible net j)
    (t : T) {u w : V} (p : tree.Walk u w) :
    jabrWalkMag j t p (Real.sqrt (j.c u u t)) = Real.sqrt (j.c w w t) := by
  rcases hj with ⟨_, _, hquad, _, _, _, hv, _⟩
  induction p with
  | nil => rfl
  | @cons u v w hadj q ih =>
    have hadj' : net.graph.Adj u v := hle hadj
    have hcu : 0 < j.c u u t := (pow_pos (hvMin u) 2).trans_le (hv u t).1
    have hcv : 0 < j.c v v t := (pow_pos (hvMin v) 2).trans_le (hv v t).1
    have hmag_u : 0 < Real.sqrt (j.c u u t) := Real.sqrt_pos.mpr hcu
    have hq_step : j.c u v t ^ 2 + j.s u v t ^ 2 =
        Real.sqrt (j.c u u t) ^ 2 * j.c v v t := by
      rw [Real.sq_sqrt hcu.le]; exact hquad u v t hadj'
    have hstep := (jabrStep_polar_exact 0 hmag_u hcv hq_step).1
    change jabrWalkMag j t q (jabrStepMag (Real.sqrt (j.c u u t)) (j.c u v t) (j.s u v t)) =
      Real.sqrt (j.c w w t)
    rw [hstep]
    exact ih

/-- Along any spanning tree `tree ≤ net.graph`, when `0 < net.vMin v` and `j` satisfies
`IsJabrExactQuadFeasible`, the reconstructed voltage magnitude at every bus `v` equals
`√(j.c v v t) > 0`. -/
theorem jabrTreeReconstructMag_eq_sqrt {V T : Type*} {net : PowerNetwork V}
    {tree : SimpleGraph V} (hle : tree ≤ net.graph) (htree : tree.IsTree)
    {j : JabrVariables V T} (hvMin : ∀ v : V, 0 < net.vMin v)
    (hj : IsJabrExactQuadFeasible net j) (v : V) (t : T) :
    jabrTreeReconstructMag net htree j v t = Real.sqrt (j.c v v t) := by
  have href1 : (1 : ℝ) = Real.sqrt (j.c net.refBus net.refBus t) := by
    rw [hj.2.2.2.2.2.2.2 t, Real.sqrt_one]
  rw [jabrTreeReconstructMag, href1]
  exact jabrWalkMag_eq_sqrt_of_exactQuad hle hvMin hj t _

/-- Along any spanning tree `tree ≤ net.graph`, when `0 < net.vMin v` and `j` satisfies
`IsJabrExactQuadFeasible`, the reconstructed complex voltages reproduce `j.c` and `j.s` on every
edge of `tree` and reproduce `j.c` on every bus diagonal. -/
theorem jabrTreeReconstructVoltage_tree_edges_exact {V T : Type*} {net : PowerNetwork V}
    {tree : SimpleGraph V} (hle : tree ≤ net.graph) (htree : tree.IsTree)
    {j : JabrVariables V T} (hvMin : ∀ v : V, 0 < net.vMin v)
    (hj : IsJabrExactQuadFeasible net j) :
    (∀ (v : V) (t : T),
      jabrComplexC (jabrTreeReconstructVoltage net htree j) v v t = j.c v v t ∧
      jabrComplexS (jabrTreeReconstructVoltage net htree j) v v t = 0) ∧
    (∀ (v w : V) (t : T), tree.Adj v w →
      jabrComplexC (jabrTreeReconstructVoltage net htree j) v w t = j.c v w t ∧
      jabrComplexS (jabrTreeReconstructVoltage net htree j) v w t = j.s v w t) := by
  refine ⟨fun v t ↦ ?_, fun v w t hadj ↦ ?_⟩
  · have hcv : 0 ≤ j.c v v t := (sq_nonneg _).trans (hj.2.2.2.2.2.2.1 v t).1
    rw [jabrComplexC_self, jabrComplexS_self, jabrTreeReconstructVoltage, norm_polarVoltage,
      sq_abs, jabrTreeReconstructMag_eq_sqrt hle htree hvMin hj v t, Real.sq_sqrt hcv]
    exact ⟨rfl, rfl⟩
  · change jabrComplexC (fun u s ↦ polarVoltage (jabrTreeReconstructMag net htree j u s)
        (jabrTreeReconstructAngle net htree j u s)) v w t = j.c v w t ∧
      jabrComplexS (fun u s ↦ polarVoltage (jabrTreeReconstructMag net htree j u s)
        (jabrTreeReconstructAngle net htree j u s)) v w t = j.s v w t
    rw [jabrComplexC_polarVoltage, jabrComplexS_polarVoltage]
    let pv := jabrTreeUniquePath htree net.refBus v
    let pw := jabrTreeUniquePath htree net.refBus w
    have hpv : pv.IsPath := isPath_jabrTreeUniquePath htree net.refBus v
    have hpw : pw.IsPath := isPath_jabrTreeUniquePath htree net.refBus w
    have hpos : ∀ u : V, 0 < jabrTreeReconstructMag net htree j u t := fun u ↦ by
      rw [jabrTreeReconstructMag_eq_sqrt hle htree hvMin hj u t]
      exact Real.sqrt_pos.mpr ((pow_pos (hvMin u) 2).trans_le (hj.2.2.2.2.2.2.1 u t).1)
    by_cases hv_in_pw : v ∈ pw.support
    · have hconcat : pw = pv.concat hadj :=
        htree.isAcyclic.path_concat hpv hpw hadj hv_in_pw
      have hm_step : jabrTreeReconstructMag net htree j w t =
          jabrStepMag (jabrTreeReconstructMag net htree j v t) (j.c v w t) (j.s v w t) := by
        simpa [jabrTreeReconstructMag, pv, pw, jabrWalkMag_concat] using
          congrArg (fun p ↦ jabrWalkMag j t p 1) hconcat
      have ha_step : jabrTreeReconstructAngle net htree j w t =
          jabrStepAngle (jabrTreeReconstructAngle net htree j v t) (j.c v w t) (j.s v w t) := by
        simpa [jabrTreeReconstructAngle, pv, pw, jabrWalkAngle_concat] using
          congrArg (fun p ↦ jabrWalkAngle j t p 0) hconcat
      rw [hm_step, ha_step]
      exact jabrStep_polar_eq_of_ne_zero (hpos v).ne' _ _ _
    · have hw_in_pv : w ∈ pv.support :=
        htree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpv hpw hadj hv_in_pw
      have hconcat : pv = pw.concat hadj.symm :=
        htree.isAcyclic.path_concat hpw hpv hadj.symm hw_in_pv
      have hm_step : jabrTreeReconstructMag net htree j v t =
          jabrStepMag (jabrTreeReconstructMag net htree j w t) (j.c w v t) (j.s w v t) := by
        simpa [jabrTreeReconstructMag, pv, pw, jabrWalkMag_concat] using
          congrArg (fun p ↦ jabrWalkMag j t p 1) hconcat
      have ha_step : jabrTreeReconstructAngle net htree j v t =
          jabrStepAngle (jabrTreeReconstructAngle net htree j w t) (j.c w v t) (j.s w v t) := by
        simpa [jabrTreeReconstructAngle, pv, pw, jabrWalkAngle_concat] using
          congrArg (fun p ↦ jabrWalkAngle j t p 0) hconcat
      have hrev := jabrStep_polar_eq_of_ne_zero (hpos w).ne'
        (jabrTreeReconstructAngle net htree j w t) (j.c w v t) (j.s w v t)
      rw [← hm_step, ← ha_step] at hrev
      have hadj_net : net.graph.Adj v w := hle hadj
      rw [jabrPolarC_symm, hrev.1, ← hj.1 v w t hadj_net,
        jabrPolarS_skew, hrev.2, hj.2.1 v w t hadj_net]
      exact ⟨rfl, rfl⟩

/-- **Radial Network Exactness (Conservative ACOPF)**: on any radial power network
(`htree : net.graph.IsTree`) with positive voltage bounds (`0 < net.vMin v` and `0 ≤ net.vMax v`),
every solution `j` of `IsJabrExactQuadFeasible net j` is recovered exactly by
`jabrTreeReconstructVoltage net htree j`, yielding a conservative ACOPF-feasible voltage profile
whose lifted Jabr variables agree with `j.c` and `j.s` on all edges and diagonals. -/
theorem IsJabrExactQuadFeasible.radial_conservativeACOPFFeasible {V T : Type*}
    {net : PowerNetwork V} (htree : net.graph.IsTree)
    (hvMin : ∀ v : V, 0 < net.vMin v) (hvMax : ∀ v : V, 0 ≤ net.vMax v)
    {j : JabrVariables V T} (hj : IsJabrExactQuadFeasible net j) :
    let Vphasor := jabrTreeReconstructVoltage net htree j
    IsConservativeACOPFFeasible net Vphasor j.pFlow j.qFlow ∧
      (∀ (v : V) (t : T), jabrComplexC Vphasor v v t = j.c v v t ∧
        jabrComplexS Vphasor v v t = 0) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        jabrComplexC Vphasor v w t = j.c v w t ∧ jabrComplexS Vphasor v w t = j.s v w t) := by
  intro Vphasor
  obtain ⟨hdiag, hedge⟩ :=
    jabrTreeReconstructVoltage_tree_edges_exact le_rfl htree hvMin hj
  refine ⟨⟨?_, ?_, hj.2.2.2.2.2.1, isRefBusNormalized_jabrTreeReconstructVoltage net htree j⟩,
    hdiag, hedge⟩
  · intro v w t hadj
    rw [hj.2.2.2.1 v w t hadj, hj.2.2.2.2.1 v w t hadj, ← (hdiag v t).1,
      ← (hedge v w t hadj).1, ← (hedge v w t hadj).2]
    exact complexFlow_jabrFlow_eq_acComplexPowerFlow net Vphasor v w t
  · intro v t
    have hnorm : ‖Vphasor v t‖ = Real.sqrt (j.c v v t) := by
      dsimp only [Vphasor]
      rw [jabrTreeReconstructVoltage, norm_polarVoltage,
        jabrTreeReconstructMag_eq_sqrt le_rfl htree hvMin hj v t,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hnorm]
    have hbnd := hj.2.2.2.2.2.2.1 v t
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (hvMin v).le]
      exact Real.sqrt_le_sqrt hbnd.1
    · rw [← Real.sqrt_sq (hvMax v)]
      exact Real.sqrt_le_sqrt hbnd.2

/-- **Radial Network Exactness (Classical ACOPF)**: on any radial power network
(`htree : net.graph.IsTree`) with `0 < net.vMin v` and `0 ≤ net.vMax v`, every solution `j` of
`IsJabrExactQuadFeasible net j` reconstructs via `jabrTreeReconstructVoltage net htree j` to a
classical non-convex ACOPF-feasible solution (`IsClassicalACOPFFeasible`). -/
theorem IsJabrExactQuadFeasible.radial_classicalACOPFFeasible {V T : Type*}
    {net : PowerNetwork V} (htree : net.graph.IsTree)
    (hvMin : ∀ v : V, 0 < net.vMin v) (hvMax : ∀ v : V, 0 ≤ net.vMax v)
    {j : JabrVariables V T} (hj : IsJabrExactQuadFeasible net j) :
    IsClassicalACOPFFeasible net (jabrTreeReconstructVoltage net htree j) j.pFlow j.qFlow :=
  (hj.radial_conservativeACOPFFeasible htree hvMin hvMax).1.isClassicalACOPFFeasible hvMin

end TreeReconstruction

/-! ### 5. Radial Benchmark and Meshed Network Cycle-Inconsistency / Strictness Witnesses -/

section BenchmarksAndWitnesses

/-- Canonical 3-bus radial line network `0 — 1 — 2` over `Fin 3` with lossy inductive lines
(`G = 1`, `B = -1`), voltage limits `[9/10, 11/10]`, and thermal limit `10`. -/
noncomputable def radialThreeBusNet : PowerNetwork (Fin 3) where
  graph := SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
  refBus := 0
  gLine := fun _ _ ↦ 1
  bLine := fun _ _ ↦ -1
  vMin := fun _ ↦ 9 / 10
  vMax := fun _ ↦ 11 / 10
  iMax := fun _ _ ↦ 10

private lemma radialThreeBusNet_adj_iff (u v : Fin 3) :
    radialThreeBusNet.graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;> simp [radialThreeBusNet, SimpleGraph.fromRel_adj]

/-- `radialThreeBusNet.graph` is a genuine 3-bus tree (`SimpleGraph.IsTree`). -/
theorem isTree_radialThreeBusNet : radialThreeBusNet.graph.IsTree := by
  have hadj01 : radialThreeBusNet.graph.Adj 0 1 := (radialThreeBusNet_adj_iff 0 1).mpr (by simp)
  have hadj12 : radialThreeBusNet.graph.Adj 1 2 := (radialThreeBusNet_adj_iff 1 2).mpr (by simp)
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
  · fin_cases u <;> fin_cases v
    · exact .refl _
    · exact hadj01.reachable
    · exact hadj01.reachable.trans hadj12.reachable
    · exact hadj01.symm.reachable
    · exact .refl _
    · exact hadj12.reachable
    · exact hadj12.symm.reachable.trans hadj01.symm.reachable
    · exact hadj12.symm.reachable
    · exact .refl _
  · intro u c hc
    have hlen := hc.three_le_length
    have hnodup := hc.support_nodup
    have hcard : c.support.tail.length ≤ Fintype.card (Fin 3) := hnodup.length_le_card
    rw [List.length_tail, c.length_support, Fintype.card_fin] at hcard
    have heq3 : c.length = 3 := by omega
    rcases c with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | _⟩⟩⟩
    · simp at heq3
    · simp at heq3
    · simp at heq3
    · rename_i v₁ v₂
      rw [radialThreeBusNet_adj_iff] at h₁ h₂ h₃
      fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp at h₁ h₂ h₃
    · simp at heq3

/-- Strict SOCP interiority witness on `radialThreeBusNet`: there exists a convex Jabr SOCP
solution `j` (`IsJabrSOCPFeasible`) that strictly violates the non-convex quadratic equality
`IsJabrExactQuadFeasible` (`c_{01}^2 + s_{01}^2 < c_{00} c_{11}`). -/
theorem exists_isJabrSOCPFeasible_not_exactQuad :
    ∃ j : JabrVariables (Fin 3) Unit,
      IsJabrSOCPFeasible radialThreeBusNet j ∧ ¬ IsJabrExactQuadFeasible radialThreeBusNet j := by
  let V₁ : Fin 3 → Unit → ℂ := fun _ _ ↦ 1
  let V₂ : Fin 3 → Unit → ℂ := ![fun _ ↦ 1, fun _ ↦ Complex.I, fun _ ↦ 1]
  let p₁ : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
    (acComplexPowerFlow (radialThreeBusNet.seriesAdmittance v w) (V₁ v t) (V₁ w t)).re
  let q₁ : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
    (acComplexPowerFlow (radialThreeBusNet.seriesAdmittance v w) (V₁ v t) (V₁ w t)).im
  let p₂ : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
    (acComplexPowerFlow (radialThreeBusNet.seriesAdmittance v w) (V₂ v t) (V₂ w t)).re
  let q₂ : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
    (acComplexPowerFlow (radialThreeBusNet.seriesAdmittance v w) (V₂ v t) (V₂ w t)).im
  have hvMin : ∀ v : Fin 3, 0 ≤ radialThreeBusNet.vMin v := fun _ ↦ by
    simp [radialThreeBusNet]; norm_num
  have hfeas₁ : IsConservativeACOPFFeasible radialThreeBusNet V₁ p₁ q₁ := by
    refine ⟨fun _ _ _ _ ↦ Complex.ext rfl rfl, fun v _ ↦ ?_, fun v w _ _ ↦ ?_, fun _ ↦ rfl⟩
    · simp [V₁, radialThreeBusNet]; norm_num
    · have hp0 : p₁ v w () = 0 := by simp [p₁, V₁, acComplexPowerFlow_def]
      have hq0 : q₁ v w () = 0 := by simp [q₁, V₁, acComplexPowerFlow_def]
      rw [hp0, hq0]
      have hzero : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
      rw [hzero, norm_zero]
      simp [radialThreeBusNet]; norm_num
  have hfeas₂ : IsConservativeACOPFFeasible radialThreeBusNet V₂ p₂ q₂ := by
    refine ⟨fun _ _ _ _ ↦ Complex.ext rfl rfl, fun v _ ↦ ?_, fun v w _ _ ↦ ?_, fun _ ↦ rfl⟩
    · fin_cases v <;> simp [V₂, radialThreeBusNet] <;> norm_num
    · rw [← sq_le_sq₀ (norm_nonneg _) (by simp [radialThreeBusNet]; norm_num),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases v <;> fin_cases w <;>
        simp [p₂, q₂, V₂, radialThreeBusNet, acComplexPowerFlow_rect_re,
          acComplexPowerFlow_rect_im, Real.norm_eq_abs, sq_abs] <;>
        norm_num
  let j₁ := jabrLiftComplex V₁ p₁ q₁
  let j₂ := jabrLiftComplex V₂ p₂ q₂
  refine ⟨(1 / 2 : ℝ) • j₁ + (1 / 2 : ℝ) • j₂,
    convex_isJabrSOCPFeasible radialThreeBusNet (hfeas₁.isJabrSOCPFeasible hvMin)
      (hfeas₂.isJabrSOCPFeasible hvMin) (by positivity) (by positivity) (by norm_num),
    fun hexact ↦ ?_⟩
  have hadj01 : radialThreeBusNet.graph.Adj 0 1 := (radialThreeBusNet_adj_iff 0 1).mpr (by simp)
  have hq := hexact.2.2.1 0 1 () hadj01
  simp only [jabr_add_c, jabr_add_s, jabr_smul_c, jabr_smul_s, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, j₁, j₂, jabrLiftComplex_c, jabrLiftComplex_s, jabrComplexC_eq_rect,
    jabrComplexS_eq_rect, V₁, V₂] at hq
  simp at hq
  norm_num at hq

/-- Pairwise cosine-like matrix `c` for the 3-bus cycle-inconsistent Jabr witness (`1` on the
diagonal and `1 / 2` on all off-diagonal pairs). -/
noncomputable def jabrCycleWitnessC (v w : Fin 3) (_ : Unit) : ℝ :=
  if v = w then 1 else 1 / 2

/-- Pairwise sine-like matrix `s` for the 3-bus cycle-inconsistent Jabr witness (`√3 / 2` along
the directed cycle `0 → 1 → 2 → 0`, `-√3 / 2` on reverse edges, and `0` on the diagonal). -/
noncomputable def jabrCycleWitnessS (v w : Fin 3) (_ : Unit) : ℝ :=
  if w = v + 1 then √3 / 2 else if v = w + 1 then -(√3 / 2) else 0

/-- Explicit Jabr variable tuple on the meshed 3-bus triangle network `meshedTriangleNet 1 (-1)`
with `60°` (`π / 3`) local phase differences around each directed edge of `0 → 1 → 2 → 0`
(summing to `π ≢ 0 (mod 2π)` around the 3-cycle). -/
noncomputable def jabrCycleWitness : JabrVariables (Fin 3) Unit where
  c := jabrCycleWitnessC
  s := jabrCycleWitnessS
  pFlow := fun v w t ↦
    jabrActiveFlow 1 (-1) (jabrCycleWitnessC v v t) (jabrCycleWitnessC v w t)
      (jabrCycleWitnessS v w t)
  qFlow := fun v w t ↦
    jabrReactiveFlow 1 (-1) (jabrCycleWitnessC v v t) (jabrCycleWitnessC v w t)
      (jabrCycleWitnessS v w t)

/-- **Meshed Network Cycle-Inconsistency / Strict Relaxation Theorem**: on the meshed 3-bus
triangle network `meshedTriangleNet 1 (-1)`, `jabrCycleWitness` satisfies both
`IsJabrExactQuadFeasible` and `IsJabrSOCPFeasible`, yet admits **no** complex bus voltage profile
`Vphasor : Fin 3 → Unit → ℂ` whose Hermitian products match `jabrCycleWitness.c` and
`jabrCycleWitness.s` on the three edges of the triangle. -/
theorem jabrCycleWitness_strict_meshed_relaxation :
    let net := meshedTriangleNet 1 (-1)
    net.IsMeshed ∧
      IsJabrExactQuadFeasible net jabrCycleWitness ∧
      IsJabrSOCPFeasible net jabrCycleWitness ∧
      ¬ ∃ Vphasor : Fin 3 → Unit → ℂ,
        ∀ v w : Fin 3, net.graph.Adj v w →
          jabrComplexC Vphasor v w () = jabrCycleWitness.c v w () ∧
          jabrComplexS Vphasor v w () = jabrCycleWitness.s v w () := by
  intro net
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hexact : IsJabrExactQuadFeasible net jabrCycleWitness := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v w _ _; fin_cases v <;> fin_cases w <;> simp [jabrCycleWitness, jabrCycleWitnessC]
    · intro v w _ _; fin_cases v <;> fin_cases w <;> simp [jabrCycleWitness, jabrCycleWitnessS]
    · intro v w _ hadj
      have hne : v ≠ w := hadj.ne
      fin_cases v <;> fin_cases w <;> simp at hne <;>
        simp [jabrCycleWitness, jabrCycleWitnessC, jabrCycleWitnessS] <;> nlinarith [hs3]
    · intro _ _ _ _; rfl
    · intro _ _ _ _; rfl
    · intro v w _ hadj
      have hne : v ≠ w := hadj.ne
      have hi : net.iMax v w * net.vMin v = 9 := by change (10 : ℝ) * (9 / 10) = 9; norm_num
      rw [hi, ← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases v <;> fin_cases w <;> simp at hne <;>
        simp [jabrCycleWitness, jabrCycleWitnessC, jabrCycleWitnessS,
          jabrActiveFlow, jabrReactiveFlow, Real.norm_eq_abs, sq_abs] <;> nlinarith [hs3]
    · intro v _
      change (9 / 10 : ℝ) ^ 2 ≤ jabrCycleWitnessC v v () ∧ jabrCycleWitnessC v v () ≤ (11 / 10) ^ 2
      simp [jabrCycleWitnessC]; norm_num
    · intro _; rfl
  refine ⟨meshedTriangleNet_isMeshed 1 (-1), hexact, hexact.isJabrSOCPFeasible, ?_⟩
  rintro ⟨Vphasor, hV⟩
  let z₀ : ℂ := Vphasor 0 ()
  let z₁ : ℂ := Vphasor 1 ()
  let z₂ : ℂ := Vphasor 2 ()
  let ω : ℂ := ⟨1 / 2, √3 / 2⟩
  have he01 : z₀ * star z₁ = ω := by
    have h := hV 0 1 (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    rw [← mk_jabrComplexC_jabrComplexS, h.1, h.2]
    apply Complex.ext <;> simp [ω, jabrCycleWitness, jabrCycleWitnessC, jabrCycleWitnessS]
  have he12 : z₁ * star z₂ = ω := by
    have h := hV 1 2 (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
    rw [← mk_jabrComplexC_jabrComplexS, h.1, h.2]
    apply Complex.ext <;> simp [ω, jabrCycleWitness, jabrCycleWitnessC, jabrCycleWitnessS]
  have he20 : z₂ * star z₀ = ω := by
    have h := hV 2 0 (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)
    rw [← mk_jabrComplexC_jabrComplexS, h.1, h.2]
    apply Complex.ext <;> simp [ω, jabrCycleWitness, jabrCycleWitnessC, jabrCycleWitnessS]
  have hprod : (z₀ * star z₁) * (z₁ * star z₂) * (z₂ * star z₀) = ω ^ 3 := by
    rw [he01, he12, he20]; ring
  have hlhs_nn : 0 ≤ ((z₀ * star z₁) * (z₁ * star z₂) * (z₂ * star z₀)).re := by
    have hcomm : (z₀ * star z₁) * (z₁ * star z₂) * (z₂ * star z₀) =
        (z₀ * star z₀) * (z₁ * star z₁) * (z₂ * star z₂) := by ring
    have hnorm : (z₀ * star z₀) * (z₁ * star z₁) * (z₂ * star z₂) =
        ((Complex.normSq z₀ * Complex.normSq z₁ * Complex.normSq z₂ : ℝ) : ℂ) := by
      simp only [Complex.star_def, Complex.mul_conj]; norm_cast
    rw [hcomm, hnorm, Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have hrhs : (ω ^ 3).re = -1 := by
    have hpow : ω ^ 3 = ω * (ω * ω) := by ring
    rw [hpow]
    simp only [ω, Complex.mul_re, Complex.mul_im]
    nlinarith [hs3]
  rw [hprod, hrhs] at hlhs_nn
  linarith

end BenchmarksAndWitnesses

end Papers.arxiv_2602_14136

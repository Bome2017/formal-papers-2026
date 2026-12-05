module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Thomas, Sachin Shivakumar, Javad
   Mohammadpour Velni, "Impulse-to-Peak-Output Norm Optimal State-Feedback Control of Linear
   PDEs", arXiv:2604.03399, https://arxiv.org/abs/2604.03399. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03399.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Duality in PIEs and Equivalence in Impulse-to-Peak Norm (Section III of arXiv:2604.03399v1)

This module formalizes Section III of Tristan Thomas, Sachin Shivakumar, and Javad Mohammadpour
Velni, *"Impulse-to-Peak-Output Norm Optimal State-Feedback Control of Linear PDEs"*
(`arXiv:2604.03399v1`):

* **Definition 3 (`revised.tex:270-277`, Eq. (6) `\label{PIEd}`)**: The dual
  PIE system (`PIESystem.dual`) defined by the adjoint 4-PI operators
  $\{\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*, \mathcal{D}^*\}$, its trajectory
  predicate (`SatisfiesDualPIE`), and the Section III primal/dual closed-loop Lyapunov stability
  change of variables $\mathcal{Z} = \mathcal{K}\mathcal{P}$ (`revised.tex:281-288`).
* **Definition 4 (`revised.tex:301-308`, Eq. (7) `\label{PIE2}`)**:
  The impulse-input PIE system $G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})$
  (`ImpulsePIESystem`) and its dual $G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)$
  (`ImpulsePIESystem.dual`).
* **Definition 5 (`revised.tex:309-330`, Eq. (8) `\label{eqn:PIEaux}` and
  Eq. (9) `\label{eqn:PIEdaux}`)**: The primal and dual auxiliary PIEs (`SatisfiesAuxPIE`,
  `SatisfiesDualAuxPIE`), the peak output norm $\|z\|_{L_\infty}$ on $\mathbb{R}_+$ (`peakNorm`),
  and the impulse-to-peak norm $\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip}$
  (`impulseToPeakNorm`, `familyImpulseToPeakNorm`).
* **Theorem 1 (`revised.tex:336-341`, proof `revised.tex:342-430`)**:
  Duality equivalence of the impulse-to-peak norm
  $$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} =
    \|G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)\|_{ip},$$
  including every intermediate step of the paper's proof:
  1. Time-reversal convolution integrals $I_1(t)$ and $I_2(t)$ and their equality $I_1(t) = I_2(t)$
     (`convIntegralI1`, `convIntegralI2`, `convIntegralI1_eq_convIntegralI2`,
     `revised.tex:345-356`).
  2. State-adjoint boundary reciprocity
     $\langle (\mathcal{T}^*\bar{\mathbf{x}})(0), \mathbf{x}(t)\rangle =
     \langle \bar{\mathbf{x}}(t), (\mathcal{T}\mathbf{x})(0)\rangle$ and
     $\langle \mathcal{C}^*\bar{v}, \mathbf{x}(t)\rangle =
     \langle \bar{\mathbf{x}}(t), \mathcal{B}v\rangle$
     (`auxPIE_state_reciprocity`, `auxPIE_initial_reciprocity`, `revised.tex:363-366`).
  3. Output reciprocity $\langle \bar{v}, z(t; v)\rangle = \langle v, \bar{z}(t; \bar{v})\rangle$
     (`auxPIE_output_reciprocity`, `revised.tex:367-372`).
  4. Fixed-time unit-sphere norm duality
     $\sup_{\|\bar{v}\|=1} \|\bar{z}(t; \bar{v})\| = \sup_{\|v\|=1} \|z(t; v)\|$
     (`fixedTime_unitSphere_sup_eq`, `revised.tex:374-378`).
  5. Full impulse-to-peak norm equality (`dualityI2P`, `impulseToPeakNorm_eq_dual`,
     `revised.tex:379-384`).

## Main declarations

* `Papers.arxiv_2604_03399.PIESystem.dual`
* `Papers.arxiv_2604_03399.SatisfiesDualPIE`
* `Papers.arxiv_2604_03399.ImpulsePIESystem`
* `Papers.arxiv_2604_03399.ImpulsePIESystem.dual`
* `Papers.arxiv_2604_03399.SatisfiesAuxPIE`
* `Papers.arxiv_2604_03399.SatisfiesDualAuxPIE`
* `Papers.arxiv_2604_03399.peakNorm`
* `Papers.arxiv_2604_03399.impulseToPeakNorm`
* `Papers.arxiv_2604_03399.WellPosedAuxPIE`
* `Papers.arxiv_2604_03399.familyImpulseToPeakNorm`
* `Papers.arxiv_2604_03399.convIntegralI1`
* `Papers.arxiv_2604_03399.convIntegralI2`
* `Papers.arxiv_2604_03399.convIntegralI1_eq_convIntegralI2`
* `Papers.arxiv_2604_03399.auxPIE_state_reciprocity`
* `Papers.arxiv_2604_03399.auxPIE_output_reciprocity`
* `Papers.arxiv_2604_03399.fixedTime_unitSphere_sup_eq`
* `Papers.arxiv_2604_03399.dualityI2P`
* `Papers.arxiv_2604_03399.impulseToPeakNorm_eq_dual`
-/

public section

namespace Papers.arxiv_2604_03399

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace

/-! ## 1. Dual PIE System (Definition 3, `revised.tex:270-288`) -/

/-- **Definition 3 (`revised.tex:270-277`, Eq. (6) `\label{PIEd}`)**:
The dual of a PIE system $(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D})$ is
the PIE system $(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*, \mathcal{D}^*)$ with
input space $Z$ and output space $W$. -/
noncomputable def PIESystem.dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : PIESystem H Z W where
  T := sys.T.adjoint
  A := sys.A.adjoint
  B := sys.C.adjoint
  C := sys.B.adjoint
  D := sys.D.adjoint

theorem PIESystem.dual_def {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) :
    sys.dual = ⟨sys.T.adjoint, sys.A.adjoint, sys.C.adjoint, sys.B.adjoint, sys.D.adjoint⟩ := by
  rfl

@[simp]
theorem PIESystem.dual_T {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : sys.dual.T = sys.T.adjoint := by rfl

@[simp]
theorem PIESystem.dual_A {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : sys.dual.A = sys.A.adjoint := by rfl

@[simp]
theorem PIESystem.dual_B {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : sys.dual.B = sys.C.adjoint := by rfl

@[simp]
theorem PIESystem.dual_C {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : sys.dual.C = sys.B.adjoint := by rfl

@[simp]
theorem PIESystem.dual_D {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : sys.dual.D = sys.D.adjoint := by rfl

@[simp]
theorem PIESystem.dual_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) : sys.dual.dual = sys := by
  ext <;> simp

/-- **Definition 3 (`revised.tex:270-277`, Eq. (6) `\label{PIEd}`)**: A pair
$(\bar{\mathbf{x}}, \bar{z})$ with input $\bar{w} : \mathbb{R} \to Z$ and initial condition
$\bar{x}_0 \in H$ is governed by the **dual PIE** if for all $t \ge 0$:
$$\partial_t(\mathcal{T}^*\bar{\mathbf{x}})(t) =
  \mathcal{A}^*\bar{\mathbf{x}}(t) + \mathcal{C}^*\bar{w}(t), \quad
(\mathcal{T}^*\bar{\mathbf{x}})(0) = \bar{x}_0, \quad
\bar{z}(t) = \mathcal{B}^*\bar{\mathbf{x}}(t) + \mathcal{D}^*\bar{w}(t).$$ -/
def SatisfiesDualPIE {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) (xb₀ : H) (wb : ℝ → Z) (xb : ℝ → H) (zb : ℝ → W) : Prop :=
  SatisfiesPIE sys.dual xb₀ wb xb zb

@[simp]
theorem satisfiesDualPIE_iff {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : PIESystem H W Z) (xb₀ : H) (wb : ℝ → Z) (xb : ℝ → H) (zb : ℝ → W) :
    SatisfiesDualPIE sys xb₀ wb xb zb ↔
      sys.T.adjoint (xb 0) = xb₀ ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s ↦ sys.T.adjoint (xb s))
            (sys.A.adjoint (xb t) + sys.C.adjoint (wb t)) t) ∧
        (∀ t : ℝ, 0 ≤ t → zb t = sys.B.adjoint (xb t) + sys.D.adjoint (wb t)) := by
  simp [SatisfiesDualPIE]

/-- Section III (`revised.tex:281-283`): The bilinear primal closed-loop Lyapunov stability LPI
$$\mathcal{P} \succ 0, \quad
(\mathcal{A} + \mathcal{B}\mathcal{K})^*\mathcal{P}\mathcal{T} +
\mathcal{T}^*\mathcal{P}(\mathcal{A} + \mathcal{B}\mathcal{K}) \preceq 0.$$ -/
def PrimalClosedLoopLyapunovLPI {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (T A : H →L[ℝ] H) (B : U →L[ℝ] H) (P : H →L[ℝ] H) (K : H →L[ℝ] U) : Prop :=
  IsStrictlyPositive P ∧
    (A + B ∘L K).adjoint ∘L P ∘L T + T.adjoint ∘L P ∘L (A + B ∘L K) ≤ 0

/-- Section III (`revised.tex:284-287`): The convex dual closed-loop Lyapunov stability LPI in
decision variables $(\mathcal{P}, \mathcal{Z})$:
$$\mathcal{P} \succ 0, \quad
(\mathcal{A}\mathcal{P} + \mathcal{B}\mathcal{Z})\mathcal{T}^* +
\mathcal{T}(\mathcal{P}\mathcal{A}^* + \mathcal{Z}^*\mathcal{B}^*) \preceq 0.$$ -/
def DualClosedLoopLyapunovLPI {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (T A : H →L[ℝ] H) (B : U →L[ℝ] H) (P : H →L[ℝ] H) (Z : H →L[ℝ] U) : Prop :=
  IsStrictlyPositive P ∧
    (A ∘L P + B ∘L Z) ∘L T.adjoint + T ∘L (P ∘L A.adjoint + Z.adjoint ∘L B.adjoint) ≤ 0

/-- Section III (`revised.tex:284-288`): Under the change of variable
$\mathcal{Z} = \mathcal{K}\mathcal{P}$ (so $\mathcal{K} = \mathcal{Z}\mathcal{P}^{-1}$ when
$\mathcal{P} \succ 0$), the convex dual closed-loop Lyapunov condition
`DualClosedLoopLyapunovLPI T A B P Z` is equivalent to the Lyapunov stability condition for the
dual of the closed-loop system $(\mathcal{T}^*, (\mathcal{A} + \mathcal{B}\mathcal{K})^*)$. -/
theorem dualClosedLoopLyapunovLPI_iff_satisfiesLyapunovLPI_dual {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (T A : H →L[ℝ] H) (B : U →L[ℝ] H) (P : H →L[ℝ] H) (K Z : H →L[ℝ] U)
    (hZ : Z = K ∘L P) :
    DualClosedLoopLyapunovLPI T A B P Z ↔
      SatisfiesLyapunovLPI T.adjoint (A + B ∘L K).adjoint P := by
  rw [DualClosedLoopLyapunovLPI, satisfiesLyapunovLPI_iff]
  refine and_congr_right fun hP ↦ ?_
  have hPsa : P.adjoint = P :=
    (nonneg_iff_isPositive.mp hP.nonneg).isSelfAdjoint.adjoint_eq
  have hEq :
      (A ∘L P + B ∘L Z) ∘L T.adjoint + T ∘L (P ∘L A.adjoint + Z.adjoint ∘L B.adjoint) =
        T.adjoint.adjoint ∘L P ∘L (A + B ∘L K).adjoint +
          (A + B ∘L K).adjoint.adjoint ∘L P ∘L T.adjoint := by
    subst hZ
    simp only [adjoint_adjoint, map_add, adjoint_comp, hPsa, add_comp, comp_add, comp_assoc]
    abel
  rw [hEq]

/-! ## 2. Impulse-Input PIE Systems and Auxiliary PIEs (Definitions 4 & 5, `revised.tex:301-330`) -/

/-- **Definition 4 (`revised.tex:301-308`, Eq. (7) `\label{PIE2}`)**:
A PIE system $G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})$ with impulse inputs and zero
feedthrough. -/
@[ext]
structure ImpulsePIESystem (H W Z : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  /-- Differential state operator $\mathcal{T} : H \toL[\mathbb{R}] H$. -/
  T : H →L[ℝ] H
  /-- State dynamics operator $\mathcal{A} : H \toL[\mathbb{R}] H$. -/
  A : H →L[ℝ] H
  /-- Impulse input operator $\mathcal{B} : W \toL[\mathbb{R}] H$. -/
  B : W →L[ℝ] H
  /-- Regulated output operator $\mathcal{C} : H \toL[\mathbb{R}] Z$. -/
  C : H →L[ℝ] Z

/-- The dual impulse-input PIE system
$G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)$ (`revised.tex:327`). -/
noncomputable def ImpulsePIESystem.dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) : ImpulsePIESystem H Z W where
  T := sys.T.adjoint
  A := sys.A.adjoint
  B := sys.C.adjoint
  C := sys.B.adjoint

@[simp]
theorem ImpulsePIESystem.dual_T {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) : sys.dual.T = sys.T.adjoint := by rfl

@[simp]
theorem ImpulsePIESystem.dual_A {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) : sys.dual.A = sys.A.adjoint := by rfl

@[simp]
theorem ImpulsePIESystem.dual_B {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) : sys.dual.B = sys.C.adjoint := by rfl

@[simp]
theorem ImpulsePIESystem.dual_C {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) : sys.dual.C = sys.B.adjoint := by rfl

@[simp]
theorem ImpulsePIESystem.dual_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) : sys.dual.dual = sys := by
  ext <;> simp

/-- **Definition 5 (`revised.tex:309-315`, Eq. (8) `\label{eqn:PIEaux}`)**:
A state-output trajectory pair $(\mathbf{x}, z)$ satisfies the **auxiliary PIE** for impulse
direction $v \in W$ if for all $t \ge 0$:
$$\partial_t (\mathcal{T}\mathbf{x})(t) = \mathcal{A}\mathbf{x}(t), \quad
(\mathcal{T}\mathbf{x})(0) = \mathcal{B}v, \quad
z(t) = \mathcal{C}\mathbf{x}(t).$$ -/
def SatisfiesAuxPIE {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ImpulsePIESystem H W Z) (v : W) (x : ℝ → H) (z : ℝ → Z) : Prop :=
  sys.T (x 0) = sys.B v ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t)) t) ∧
    (∀ t : ℝ, 0 ≤ t → z t = sys.C (x t))

@[simp]
theorem satisfiesAuxPIE_iff {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ImpulsePIESystem H W Z) (v : W) (x : ℝ → H) (z : ℝ → Z) :
    SatisfiesAuxPIE sys v x z ↔
      sys.T (x 0) = sys.B v ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t)) t) ∧
        (∀ t : ℝ, 0 ≤ t → z t = sys.C (x t)) := Iff.rfl

theorem SatisfiesAuxPIE.init {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {sys : ImpulsePIESystem H W Z} {v : W} {x : ℝ → H} {z : ℝ → Z}
    (h : SatisfiesAuxPIE sys v x z) :
    sys.T (x 0) = sys.B v := h.1

theorem SatisfiesAuxPIE.dyn {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {sys : ImpulsePIESystem H W Z} {v : W} {x : ℝ → H} {z : ℝ → Z}
    (h : SatisfiesAuxPIE sys v x z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t)) t := h.2.1 t ht

theorem SatisfiesAuxPIE.out {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {sys : ImpulsePIESystem H W Z} {v : W} {x : ℝ → H} {z : ℝ → Z}
    (h : SatisfiesAuxPIE sys v x z) {t : ℝ} (ht : 0 ≤ t) :
    z t = sys.C (x t) := h.2.2 t ht

/-- **Dual Auxiliary PIE (`revised.tex:323-326`, Eq. (9) `\label{eqn:PIEdaux}`)**:
A dual state-output trajectory pair $(\bar{\mathbf{x}}, \bar{z})$ satisfies the dual auxiliary PIE
for dual impulse vector $\bar{v} \in Z$ if it satisfies the auxiliary PIE of
$G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)$:
$$\partial_t (\mathcal{T}^*\bar{\mathbf{x}})(t) = \mathcal{A}^*\bar{\mathbf{x}}(t), \quad
(\mathcal{T}^*\bar{\mathbf{x}})(0) = \mathcal{C}^*\bar{v}, \quad
\bar{z}(t) = \mathcal{B}^*\bar{\mathbf{x}}(t).$$ -/
def SatisfiesDualAuxPIE {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (vb : Z) (xb : ℝ → H) (zb : ℝ → W) : Prop :=
  SatisfiesAuxPIE sys.dual vb xb zb

theorem satisfiesDualAuxPIE_eq {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (vb : Z) (xb : ℝ → H) (zb : ℝ → W) :
    SatisfiesDualAuxPIE sys vb xb zb = SatisfiesAuxPIE sys.dual vb xb zb := by rfl

@[simp]
theorem satisfiesDualAuxPIE_iff {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (vb : Z) (xb : ℝ → H) (zb : ℝ → W) :
    SatisfiesDualAuxPIE sys vb xb zb ↔
      sys.T.adjoint (xb 0) = sys.C.adjoint vb ∧
        (∀ t : ℝ, 0 ≤ t →
          HasDerivAt (fun s ↦ sys.T.adjoint (xb s)) (sys.A.adjoint (xb t)) t) ∧
        (∀ t : ℝ, 0 ≤ t → zb t = sys.B.adjoint (xb t)) := Iff.rfl

/-- Supremum (peak) norm $\|z\|_{L_\infty} = \sup_{t \ge 0} \|z(t)\|$ on $\mathbb{R}_+$
(`revised.tex:153, 317, 381`). -/
noncomputable def peakNorm {Z : Type*} [SeminormedAddCommGroup Z] (z : ℝ → Z) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖z t‖) '' Set.Ici (0 : ℝ))

theorem peakNorm_def {Z : Type*} [SeminormedAddCommGroup Z] (z : ℝ → Z) :
    peakNorm z = sSup ((fun t : ℝ ↦ ‖z t‖) '' Set.Ici (0 : ℝ)) := by rfl

theorem le_peakNorm_of_nonneg {Z : Type*} [SeminormedAddCommGroup Z] {z : ℝ → Z}
    (hbd : BddAbove ((fun t : ℝ ↦ ‖z t‖) '' Set.Ici (0 : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤ peakNorm z :=
  le_csSup hbd ⟨t, ht, rfl⟩

theorem peakNorm_le_of_forall_le {Z : Type*} [SeminormedAddCommGroup Z] {z : ℝ → Z}
    {M : ℝ} (hM : ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ M) :
    peakNorm z ≤ M := by
  refine csSup_le ⟨‖z 0‖, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hM t ht

theorem peakNorm_nonneg {Z : Type*} [SeminormedAddCommGroup Z] (z : ℝ → Z) :
    0 ≤ peakNorm z := by
  by_cases hbd : BddAbove ((fun t : ℝ ↦ ‖z t‖) '' Set.Ici (0 : ℝ))
  · exact (norm_nonneg (z 0)).trans (le_peakNorm_of_nonneg hbd le_rfl)
  · rw [peakNorm, Real.sSup_of_not_bddAbove hbd]

/-- **Definition 5 (`revised.tex:316-318`)**: The impulse-to-peak norm
$$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} :=
  \sup_{\substack{z, \mathbf{x} \text{ satisfy (8)} \\ \|v\| = 1}} \|z\|_{L_\infty}.$$ -/
noncomputable def impulseToPeakNorm {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ImpulsePIESystem H W Z) : ℝ :=
  sSup {r : ℝ | ∃ (v : W) (x : ℝ → H) (z : ℝ → Z),
    ‖v‖ = 1 ∧ SatisfiesAuxPIE sys v x z ∧ r = peakNorm z}

theorem impulseToPeakNorm_def {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ImpulsePIESystem H W Z) :
    impulseToPeakNorm sys =
      sSup {r : ℝ | ∃ (v : W) (x : ℝ → H) (z : ℝ → Z),
        ‖v‖ = 1 ∧ SatisfiesAuxPIE sys v x z ∧ r = peakNorm z} := by rfl

/-- If every trajectory $(\mathbf{x}, z)$ of the auxiliary PIE Eq. (8) with $\|v\| = 1$ satisfies
$\|z(t)\| \le \gamma$ for all $t \ge 0$ (where $\gamma \ge 0$), then
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem impulseToPeakNorm_le_of_forall {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ImpulsePIESystem H W Z) {γ : ℝ} (hγ : 0 ≤ γ)
    (hbound : ∀ (v : W) (x : ℝ → H) (z : ℝ → Z),
      ‖v‖ = 1 → SatisfiesAuxPIE sys v x z → ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ γ) :
    impulseToPeakNorm sys ≤ γ := by
  rw [impulseToPeakNorm]
  by_cases hne : ({r : ℝ | ∃ (v : W) (x : ℝ → H) (z : ℝ → Z),
      ‖v‖ = 1 ∧ SatisfiesAuxPIE sys v x z ∧ r = peakNorm z}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨v, x, z, hv, hsol, rfl⟩
    exact peakNorm_le_of_forall_le (hbound v x z hv hsol)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hγ

/-! ## 3. Duality Proof Steps and Theorem 1 (`\label{thm:dualityI2P}`, `revised.tex:332-430`) -/

/-- The first time-reversal convolution integral $I_1(t)$ in the proof of Theorem 1
(`revised.tex:345`):
$$I_1(t) := \int_0^t \langle \bar{\mathbf{x}}(t - s),
  \partial_s(\mathcal{T}\mathbf{x})(s)\rangle_H\,ds.$$ -/
noncomputable def convIntegralI1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (x xb : ℝ → H) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ⟪xb (t - s), deriv (fun τ ↦ T (x τ)) s⟫

theorem convIntegralI1_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (x xb : ℝ → H) (t : ℝ) :
    convIntegralI1 T x xb t =
      ∫ s in (0 : ℝ)..t, ⟪xb (t - s), deriv (fun τ ↦ T (x τ)) s⟫ := by rfl

/-- The second time-reversal convolution integral $I_2(t)$ in the proof of Theorem 1
(`revised.tex:346`):
$$I_2(t) := -\int_0^t \langle \partial_s[\bar{\mathbf{x}}(t - s)],
  (\mathcal{T}\mathbf{x})(s)\rangle_H\,ds =
  \int_0^t \langle \dot{\bar{\mathbf{x}}}(t - s), (\mathcal{T}\mathbf{x})(s)\rangle_H\,ds.$$ -/
noncomputable def convIntegralI2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (x xb : ℝ → H) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ⟪deriv xb (t - s), T (x s)⟫

theorem convIntegralI2_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (x xb : ℝ → H) (t : ℝ) :
    convIntegralI2 T x xb t =
      ∫ s in (0 : ℝ)..t, ⟪deriv xb (t - s), T (x s)⟫ := by rfl

/-- Pointwise adjoint-dynamics identity (`revised.tex:350-355`): along a primal auxiliary PIE
solution $(\mathbf{x}, z)$ and a differentiable dual auxiliary PIE solution
$(\bar{\mathbf{x}}, \bar{z})$, for every $t \ge 0$ and $s \in [0, t]$,
$$\langle \bar{\mathbf{x}}(t - s), \partial_s(\mathcal{T}\mathbf{x})(s)\rangle_H =
  \langle \dot{\bar{\mathbf{x}}}(t - s), (\mathcal{T}\mathbf{x})(s)\rangle_H.$$ -/
theorem auxPIE_convIntegrand_eq {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {v : W} {vb : Z} {x xb : ℝ → H} {z : ℝ → Z} {zb : ℝ → W}
    (hprimal : SatisfiesAuxPIE sys v x z)
    (hdual : SatisfiesDualAuxPIE sys vb xb zb)
    (hxb : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ xb τ)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ⟪xb (t - s), deriv (fun τ ↦ sys.T (x τ)) s⟫ = ⟪deriv xb (t - s), sys.T (x s)⟫ := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hTx : deriv (fun τ ↦ sys.T (x τ)) s = sys.A (x s) :=
    (hprimal.2.1 s hs).deriv
  have hTstar_one :
      HasDerivAt (fun τ ↦ sys.T.adjoint (xb τ)) (sys.T.adjoint (deriv xb (t - s))) (t - s) :=
    sys.T.adjoint.hasFDerivAt.comp_hasDerivAt (t - s) (hxb (t - s) hts).hasDerivAt
  have hTstar_two :
      HasDerivAt (fun τ ↦ sys.T.adjoint (xb τ)) (sys.A.adjoint (xb (t - s))) (t - s) :=
    hdual.2.1 (t - s) hts
  have hTstar_eq : sys.T.adjoint (deriv xb (t - s)) = sys.A.adjoint (xb (t - s)) :=
    hTstar_one.unique hTstar_two
  rw [hTx, ← adjoint_inner_left sys.T, hTstar_eq, adjoint_inner_left sys.A]

/-- Integral equality $I_1(t) = I_2(t)$ in the proof of Theorem 1 (`revised.tex:350-356`). -/
theorem convIntegralI1_eq_convIntegralI2 {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {v : W} {vb : Z} {x xb : ℝ → H} {z : ℝ → Z} {zb : ℝ → W}
    (hprimal : SatisfiesAuxPIE sys v x z)
    (hdual : SatisfiesDualAuxPIE sys vb xb zb)
    (hxb : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ xb τ)
    {t : ℝ} (ht : 0 ≤ t) :
    convIntegralI1 sys.T x xb t = convIntegralI2 sys.T x xb t := by
  rw [convIntegralI1, convIntegralI2]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  exact auxPIE_convIntegrand_eq sys hprimal hdual hxb hs.1 hs.2

/-- Time derivative of the convolution pairing
$s \mapsto \langle \bar{\mathbf{x}}(t - s), (\mathcal{T}\mathbf{x})(s)\rangle_H$ vanishes
identically on $[0, t]$ (`revised.tex:345-363`). -/
theorem hasDerivAt_convPairing_zero {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {v : W} {vb : Z} {x xb : ℝ → H} {z : ℝ → Z} {zb : ℝ → W}
    (hprimal : SatisfiesAuxPIE sys v x z)
    (hdual : SatisfiesDualAuxPIE sys vb xb zb)
    (hxb : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ xb τ)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasDerivAt (fun τ ↦ ⟪xb (t - τ), sys.T (x τ)⟫) 0 s := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsub : HasDerivAt (fun τ : ℝ ↦ t - τ) (0 - 1) s :=
    (hasDerivAt_const s t).sub (hasDerivAt_id s)
  have hxb_comp : HasDerivAt (fun τ ↦ xb (t - τ)) (-deriv xb (t - s)) s := by
    simpa [Function.comp_def] using HasDerivAt.scomp s (hxb (t - s) hts).hasDerivAt hsub
  have hTx : HasDerivAt (fun τ ↦ sys.T (x τ)) (sys.A (x s)) s :=
    hprimal.2.1 s hs
  have hinner := hxb_comp.inner ℝ hTx
  have heq := auxPIE_convIntegrand_eq sys hprimal hdual hxb hs hst
  rw [hTx.deriv] at heq
  have hzero : ⟪xb (t - s), sys.A (x s)⟫ + ⟪-deriv xb (t - s), sys.T (x s)⟫ = 0 := by
    rw [inner_neg_left, heq, add_neg_cancel]
  rwa [hzero] at hinner

/-- State-adjoint boundary reciprocity in the proof of Theorem 1 (`revised.tex:363`):
$$\langle (\mathcal{T}^*\bar{\mathbf{x}})(0), \mathbf{x}(t)\rangle_H =
  \langle \bar{\mathbf{x}}(t), (\mathcal{T}\mathbf{x})(0)\rangle_H \quad \forall t \ge 0.$$ -/
theorem auxPIE_state_reciprocity {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {v : W} {vb : Z} {x xb : ℝ → H} {z : ℝ → Z} {zb : ℝ → W}
    (hprimal : SatisfiesAuxPIE sys v x z)
    (hdual : SatisfiesDualAuxPIE sys vb xb zb)
    (hxb : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ xb τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪sys.T.adjoint (xb 0), x t⟫ = ⟪xb t, sys.T (x 0)⟫ := by
  let Φ : ℝ → ℝ := fun s ↦ ⟪xb (t - s), sys.T (x s)⟫
  have hΦ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt Φ 0 s :=
    fun s hs ↦ hasDerivAt_convPairing_zero sys hprimal hdual hxb hs.1 hs.2
  have hΦ_cont : ContinuousOn Φ (Set.Icc (0 : ℝ) t) :=
    fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt
  have hΦ_diff : DifferentiableOn ℝ Φ (interior (Set.Icc (0 : ℝ) t)) :=
    fun s hs ↦ (hΦ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn Φ (Set.Icc (0 : ℝ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hΦ_cont hΦ_diff fun s hs ↦ ?_
    rw [(hΦ_deriv s (interior_subset hs)).deriv]
  have hmono : MonotoneOn Φ (Set.Icc (0 : ℝ) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hΦ_cont hΦ_diff fun s hs ↦ ?_
    rw [(hΦ_deriv s (interior_subset hs)).deriv]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := Set.left_mem_Icc.mpr ht
  have ht_mem : t ∈ Set.Icc (0 : ℝ) t := Set.right_mem_Icc.mpr ht
  have hΦ_eq : Φ t = Φ 0 :=
    le_antisymm (hanti h0_mem ht_mem ht) (hmono h0_mem ht_mem ht)
  dsimp [Φ] at hΦ_eq
  rw [sub_self, sub_zero] at hΦ_eq
  rw [adjoint_inner_left, hΦ_eq]

/-- Initial-condition reciprocity in the proof of Theorem 1 (`revised.tex:365`):
$$\langle \mathcal{C}^*\bar{v}, \mathbf{x}(t)\rangle_H =
  \langle \bar{\mathbf{x}}(t), \mathcal{B}v\rangle_H \quad \forall t \ge 0.$$ -/
theorem auxPIE_initial_reciprocity {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {v : W} {vb : Z} {x xb : ℝ → H} {z : ℝ → Z} {zb : ℝ → W}
    (hprimal : SatisfiesAuxPIE sys v x z)
    (hdual : SatisfiesDualAuxPIE sys vb xb zb)
    (hxb : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ xb τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪sys.C.adjoint vb, x t⟫ = ⟪xb t, sys.B v⟫ := by
  have hd1 : sys.T.adjoint (xb 0) = sys.C.adjoint vb := hdual.1
  rw [← hd1, ← hprimal.1]
  exact auxPIE_state_reciprocity sys hprimal hdual hxb ht

/-- Output reciprocity identity in the proof of Theorem 1 (`revised.tex:368-372`):
$$\langle \bar{v}, z(t; v)\rangle_Z = \langle v, \bar{z}(t; \bar{v})\rangle_W \quad
\forall t \ge 0.$$ -/
theorem auxPIE_output_reciprocity {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {v : W} {vb : Z} {x xb : ℝ → H} {z : ℝ → Z} {zb : ℝ → W}
    (hprimal : SatisfiesAuxPIE sys v x z)
    (hdual : SatisfiesDualAuxPIE sys vb xb zb)
    (hxb : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ xb τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪vb, z t⟫ = ⟪v, zb t⟫ := by
  have hzt : z t = sys.C (x t) := hprimal.2.2 t ht
  have hzbt : zb t = sys.B.adjoint (xb t) := hdual.2.2 t ht
  rw [hzt, hzbt, ← adjoint_inner_left sys.C,
    auxPIE_initial_reciprocity sys hprimal hdual hxb ht,
    adjoint_inner_right sys.B, real_inner_comm]

/-- In any nontrivial real inner product space $E$, every vector $y \in E$ admits a unit vector
$u \in E$ ($\|u\| = 1$) attaining the Cauchy–Schwarz bound $\langle u, y\rangle = \|y\|$
(`revised.tex:374-377`). -/
theorem exists_unit_inner_eq_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (y : E) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪u, y⟫ = ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine ⟨‖w‖⁻¹ • w, ?_, by simp⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_mul_norm,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]

/-- Dual norm identity on the unit sphere (`revised.tex:374-377`):
$\|y\| = \sup_{\|u\| = 1} \langle u, y\rangle$. -/
theorem norm_eq_sSup_inner_unitSphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (y : E) :
    ‖y‖ = sSup ((fun u : E ↦ ⟪u, y⟫) '' {u : E | ‖u‖ = 1}) := by
  obtain ⟨u₀, hu₀, hinner₀⟩ := exists_unit_inner_eq_norm y
  refine le_antisymm ?_ ?_
  · rw [← hinner₀]
    refine le_csSup ⟨‖y‖, ?_⟩ ⟨u₀, hu₀, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ‖u‖ = 1 := hu
    calc ⟪u, y⟫ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
      _ = ‖y‖ := by rw [h1, one_mul]
  · refine csSup_le ⟨⟪u₀, y⟫, u₀, hu₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ‖u‖ = 1 := hu
    calc ⟪u, y⟫ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
      _ = ‖y‖ := by rw [h1, one_mul]

/-- Fixed-time unit-sphere norm duality in the proof of Theorem 1 (`revised.tex:374-378`):
if $\langle \bar{v}, z(v)\rangle = \langle v, \bar{z}(\bar{v})\rangle$ for all unit vectors
$\|v\| = 1$ and $\|\bar{v}\| = 1$, then
$$\sup_{\|\bar{v}\| = 1} \|\bar{z}(\bar{v})\| = \sup_{\|v\| = 1} \|z(v)\|.$$ -/
theorem fixedTime_unitSphere_sup_eq {W Z : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [Nontrivial Z]
    (z : W → Z) (zb : Z → W)
    (hrec : ∀ (v : W) (vb : Z), ‖v‖ = 1 → ‖vb‖ = 1 → ⟪vb, z v⟫ = ⟪v, zb vb⟫) :
    sSup ((fun vb : Z ↦ ‖zb vb‖) '' {vb : Z | ‖vb‖ = 1}) =
      sSup ((fun v : W ↦ ‖z v‖) '' {v : W | ‖v‖ = 1}) := by
  have hle₁ :
      ∀ vb : Z, ‖vb‖ = 1 →
        ∃ v : W, ‖v‖ = 1 ∧ ‖zb vb‖ ≤ ‖z v‖ := by
    intro vb hvb
    obtain ⟨v, hv, hnorm⟩ := exists_unit_inner_eq_norm (zb vb)
    refine ⟨v, hv, ?_⟩
    rw [← hnorm, ← hrec v vb hv hvb]
    calc ⟪vb, z v⟫ ≤ ‖vb‖ * ‖z v‖ := real_inner_le_norm vb (z v)
      _ = ‖z v‖ := by rw [hvb, one_mul]
  have hle₂ :
      ∀ v : W, ‖v‖ = 1 →
        ∃ vb : Z, ‖vb‖ = 1 ∧ ‖z v‖ ≤ ‖zb vb‖ := by
    intro v hv
    obtain ⟨vb, hvb, hnorm⟩ := exists_unit_inner_eq_norm (z v)
    refine ⟨vb, hvb, ?_⟩
    rw [← hnorm, hrec v vb hv hvb]
    calc ⟪v, zb vb⟫ ≤ ‖v‖ * ‖zb vb‖ := real_inner_le_norm v (zb vb)
      _ = ‖zb vb‖ := by rw [hv, one_mul]
  have hUpper :
      ∀ M : ℝ,
        M ∈ upperBounds ((fun vb : Z ↦ ‖zb vb‖) '' {vb : Z | ‖vb‖ = 1}) ↔
          M ∈ upperBounds ((fun v : W ↦ ‖z v‖) '' {v : W | ‖v‖ = 1}) := by
    intro M
    constructor
    · intro hM r hr
      rcases hr with ⟨v, hv, rfl⟩
      obtain ⟨vb, hvb, hle⟩ := hle₂ v hv
      exact hle.trans (hM ⟨vb, hvb, rfl⟩)
    · intro hM r hr
      rcases hr with ⟨vb, hvb, rfl⟩
      obtain ⟨v, hv, hle⟩ := hle₁ vb hvb
      exact hle.trans (hM ⟨v, hv, rfl⟩)
  have hBdd :
      BddAbove ((fun vb : Z ↦ ‖zb vb‖) '' {vb : Z | ‖vb‖ = 1}) ↔
        BddAbove ((fun v : W ↦ ‖z v‖) '' {v : W | ‖v‖ = 1}) :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, (hUpper M).mp hM⟩, fun ⟨M, hM⟩ ↦ ⟨M, (hUpper M).mpr hM⟩⟩
  obtain ⟨v₀, hv₀, _⟩ := exists_unit_inner_eq_norm (0 : W)
  obtain ⟨vb₀, hvb₀, _⟩ := exists_unit_inner_eq_norm (0 : Z)
  by_cases hbd : BddAbove ((fun v : W ↦ ‖z v‖) '' {v : W | ‖v‖ = 1})
  · have hbd' : BddAbove ((fun vb : Z ↦ ‖zb vb‖) '' {vb : Z | ‖vb‖ = 1}) := hBdd.mpr hbd
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨‖zb vb₀‖, vb₀, hvb₀, rfl⟩ ?_
      rintro _ ⟨vb, hvb, rfl⟩
      obtain ⟨v, hv, hle⟩ := hle₁ vb hvb
      exact hle.trans (le_csSup hbd ⟨v, hv, rfl⟩)
    · refine csSup_le ⟨‖z v₀‖, v₀, hv₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨vb, hvb, hle⟩ := hle₂ v hv
      exact hle.trans (le_csSup hbd' ⟨vb, hvb, rfl⟩)
  · have hbd' : ¬ BddAbove ((fun vb : Z ↦ ‖zb vb‖) '' {vb : Z | ‖vb‖ = 1}) :=
      fun h ↦ hbd (hBdd.mp h)
    rw [Real.sSup_of_not_bddAbove hbd', Real.sSup_of_not_bddAbove hbd]

/-- Hypothesis structure recording well-posed solution families for the primal auxiliary PIE
Eq. (8) and the dual auxiliary PIE Eq. (9) (`revised.tex:337, 356`). -/
structure WellPosedAuxPIE {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z)
    (x : W → ℝ → H) (z : W → ℝ → Z)
    (xb : Z → ℝ → H) (zb : Z → ℝ → W) : Prop where
  /-- For every initial impulse vector $v \in W$, $(x(v), z(v))$ satisfies the primal auxiliary PIE
  Eq. (8). -/
  primal_sol : ∀ v : W, SatisfiesAuxPIE sys v (x v) (z v)
  /-- For every dual impulse vector $\bar{v} \in Z$, $(\bar{x}(\bar{v}), \bar{z}(\bar{v}))$
  satisfies the dual auxiliary PIE Eq. (9). -/
  dual_sol : ∀ vb : Z, SatisfiesDualAuxPIE sys vb (xb vb) (zb vb)
  /-- Differentiability of the dual state trajectory $\bar{\mathbf{x}}(\bar{v})$ on $\mathbb{R}_+$
  (`revised.tex:356`). -/
  dual_diff : ∀ (vb : Z) (t : ℝ), 0 ≤ t → DifferentiableAt ℝ (xb vb) t
  /-- Every primal output trajectory $z(v)$ with $\|v\| = 1$ is bounded on $\mathbb{R}_+$
  ($z(v) \in L_\infty[\mathbb{R}_+]$, `revised.tex:153, 317`). -/
  primal_bdd : ∀ v : W, ‖v‖ = 1 → BddAbove ((fun t : ℝ ↦ ‖z v t‖) '' Set.Ici (0 : ℝ))
  /-- Every dual output trajectory $\bar{z}(\bar{v})$ with $\|\bar{v}\| = 1$ is bounded on
  $\mathbb{R}_+$ ($\bar{z}(\bar{v}) \in L_\infty[\mathbb{R}_+]$, `revised.tex:153, 329`). -/
  dual_bdd : ∀ vb : Z, ‖vb‖ = 1 → BddAbove ((fun t : ℝ ↦ ‖zb vb t‖) '' Set.Ici (0 : ℝ))

/-- The impulse-to-peak norm $\sup_{\|v\| = 1} \|z(\cdot; v)\|_{L_\infty}$ of a well-posed solution
family $v \mapsto z(\cdot; v)$ (`revised.tex:317, 372, 381`). -/
noncomputable def familyImpulseToPeakNorm {W Z : Type*}
    [SeminormedAddCommGroup W] [SeminormedAddCommGroup Z]
    (z : W → ℝ → Z) : ℝ :=
  sSup ((fun v : W ↦ peakNorm (z v)) '' {v : W | ‖v‖ = 1})

theorem familyImpulseToPeakNorm_def {W Z : Type*}
    [SeminormedAddCommGroup W] [SeminormedAddCommGroup Z]
    (z : W → ℝ → Z) :
    familyImpulseToPeakNorm z =
      sSup ((fun v : W ↦ peakNorm (z v)) '' {v : W | ‖v‖ = 1}) := by rfl

theorem familyImpulseToPeakNorm_le_of_forall_le {W Z : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Nontrivial W]
    [SeminormedAddCommGroup Z]
    {z : W → ℝ → Z} {γ : ℝ}
    (hγ : ∀ (v : W), ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → ‖z v t‖ ≤ γ) :
    familyImpulseToPeakNorm z ≤ γ := by
  rw [familyImpulseToPeakNorm]
  obtain ⟨v₀, hv₀, _⟩ := exists_unit_inner_eq_norm (0 : W)
  refine csSup_le ⟨peakNorm (z v₀), v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact peakNorm_le_of_forall_le (hγ v hv)

/-- Equivalence of upper bounds $\gamma$ between the primal and dual auxiliary PIE responses
(`revised.tex:376-384`): under `WellPosedAuxPIE`, for any threshold $\gamma \in \mathbb{R}$, all
primal unit-impulse trajectories satisfy $\|z(v, t)\| \le \gamma$ for all $t \ge 0$ if and only if
all dual unit-impulse trajectories satisfy $\|\bar{z}(\bar{v}, t)\| \le \gamma$ for all
$t \ge 0$. -/
theorem wellPosedAuxPIE_bound_iff_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z}
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb) (γ : ℝ) :
    (∀ v : W, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → ‖z v t‖ ≤ γ) ↔
      (∀ vb : Z, ‖vb‖ = 1 → ∀ t : ℝ, 0 ≤ t → ‖zb vb t‖ ≤ γ) := by
  constructor
  · intro hprimal vb hvb t ht
    obtain ⟨v, hv, hnorm⟩ := exists_unit_inner_eq_norm (zb vb t)
    rw [← hnorm,
      ← auxPIE_output_reciprocity sys (hwp.primal_sol v) (hwp.dual_sol vb) (hwp.dual_diff vb) ht]
    calc ⟪vb, z v t⟫ ≤ ‖vb‖ * ‖z v t‖ := real_inner_le_norm vb (z v t)
      _ = ‖z v t‖ := by rw [hvb, one_mul]
      _ ≤ γ := hprimal v hv t ht
  · intro hdual v hv t ht
    obtain ⟨vb, hvb, hnorm⟩ := exists_unit_inner_eq_norm (z v t)
    rw [← hnorm,
      auxPIE_output_reciprocity sys (hwp.primal_sol v) (hwp.dual_sol vb) (hwp.dual_diff vb) ht]
    calc ⟪v, zb vb t⟫ ≤ ‖v‖ * ‖zb vb t‖ := real_inner_le_norm v (zb vb t)
      _ = ‖zb vb t‖ := by rw [hv, one_mul]
      _ ≤ γ := hdual vb hvb t ht

/-- **Theorem 1 (`revised.tex:336-341`)**:
If the auxiliary PIE Eq. (8) and its dual Eq. (9) have well-posed solutions $(x, z)$ and
$(\bar{x}, \bar{z})$, then their impulse-to-peak norms are equal:
$$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} =
  \|G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)\|_{ip}.$$ -/
theorem dualityI2P {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z}
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb) :
    familyImpulseToPeakNorm z = familyImpulseToPeakNorm zb := by
  have hUpper :
      ∀ M : ℝ,
        M ∈ upperBounds ((fun v : W ↦ peakNorm (z v)) '' {v : W | ‖v‖ = 1}) ↔
          M ∈ upperBounds ((fun vb : Z ↦ peakNorm (zb vb)) '' {vb : Z | ‖vb‖ = 1}) := by
    intro M
    have h1 :
        M ∈ upperBounds ((fun v : W ↦ peakNorm (z v)) '' {v : W | ‖v‖ = 1}) ↔
          ∀ v : W, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → ‖z v t‖ ≤ M := by
      constructor
      · intro hM v hv t ht
        exact (le_peakNorm_of_nonneg (hwp.primal_bdd v hv) ht).trans (hM ⟨v, hv, rfl⟩)
      · rintro hM _ ⟨v, hv, rfl⟩
        exact peakNorm_le_of_forall_le (hM v hv)
    have h2 :
        M ∈ upperBounds ((fun vb : Z ↦ peakNorm (zb vb)) '' {vb : Z | ‖vb‖ = 1}) ↔
          ∀ vb : Z, ‖vb‖ = 1 → ∀ t : ℝ, 0 ≤ t → ‖zb vb t‖ ≤ M := by
      constructor
      · intro hM vb hvb t ht
        exact (le_peakNorm_of_nonneg (hwp.dual_bdd vb hvb) ht).trans (hM ⟨vb, hvb, rfl⟩)
      · rintro hM _ ⟨vb, hvb, rfl⟩
        exact peakNorm_le_of_forall_le (hM vb hvb)
    rw [h1, h2]
    exact wellPosedAuxPIE_bound_iff_dual hwp M
  have hBdd :
      BddAbove ((fun v : W ↦ peakNorm (z v)) '' {v : W | ‖v‖ = 1}) ↔
        BddAbove ((fun vb : Z ↦ peakNorm (zb vb)) '' {vb : Z | ‖vb‖ = 1}) :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, (hUpper M).mp hM⟩, fun ⟨M, hM⟩ ↦ ⟨M, (hUpper M).mpr hM⟩⟩
  obtain ⟨v₀, hv₀, _⟩ := exists_unit_inner_eq_norm (0 : W)
  obtain ⟨vb₀, hvb₀, _⟩ := exists_unit_inner_eq_norm (0 : Z)
  by_cases hbd : BddAbove ((fun v : W ↦ peakNorm (z v)) '' {v : W | ‖v‖ = 1})
  · have hbd' : BddAbove ((fun vb : Z ↦ peakNorm (zb vb)) '' {vb : Z | ‖vb‖ = 1}) := hBdd.mp hbd
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨peakNorm (z v₀), v₀, hv₀, rfl⟩ ?_
      exact (hUpper _).mpr (fun _ hr ↦ le_csSup hbd' hr)
    · refine csSup_le ⟨peakNorm (zb vb₀), vb₀, hvb₀, rfl⟩ ?_
      exact (hUpper _).mp (fun _ hr ↦ le_csSup hbd hr)
  · have hbd' : ¬ BddAbove ((fun vb : Z ↦ peakNorm (zb vb)) '' {vb : Z | ‖vb‖ = 1}) :=
      fun h ↦ hbd (hBdd.mpr h)
    rw [familyImpulseToPeakNorm, familyImpulseToPeakNorm,
      Real.sSup_of_not_bddAbove hbd, Real.sSup_of_not_bddAbove hbd']

/-- When $(x(v), z(v))$ is the unique solution of the auxiliary PIE Eq. (8) for each unit vector
$v \in W$, the relational impulse-to-peak norm `impulseToPeakNorm sys` agrees with
`familyImpulseToPeakNorm z`. -/
theorem impulseToPeakNorm_eq_familyImpulseToPeakNorm {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ImpulsePIESystem H W Z) (x : W → ℝ → H) (z : W → ℝ → Z)
    (hsol : ∀ v : W, ‖v‖ = 1 → SatisfiesAuxPIE sys v (x v) (z v))
    (huniq : ∀ (v : W) (x' : ℝ → H) (z' : ℝ → Z),
      ‖v‖ = 1 → SatisfiesAuxPIE sys v x' z' → peakNorm z' = peakNorm (z v)) :
    impulseToPeakNorm sys = familyImpulseToPeakNorm z := by
  rw [impulseToPeakNorm, familyImpulseToPeakNorm]
  congr 1
  ext r
  constructor
  · rintro ⟨v, x', z', hv, h, rfl⟩
    exact ⟨v, hv, (huniq v x' z' hv h).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, x v, z v, hv, hsol v hv, rfl⟩

/-- **Theorem 1 (`revised.tex:336-341`)**: Relational form
`impulseToPeakNorm sys = impulseToPeakNorm sys.dual` for uniquely well-posed primal and dual
auxiliary PIEs. -/
theorem impulseToPeakNorm_eq_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z}
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb)
    (huniq : ∀ (v : W) (x' : ℝ → H) (z' : ℝ → Z),
      ‖v‖ = 1 → SatisfiesAuxPIE sys v x' z' → peakNorm z' = peakNorm (z v))
    (huniq_dual : ∀ (vb : Z) (xb' : ℝ → H) (zb' : ℝ → W),
      ‖vb‖ = 1 → SatisfiesAuxPIE sys.dual vb xb' zb' → peakNorm zb' = peakNorm (zb vb)) :
    impulseToPeakNorm sys = impulseToPeakNorm sys.dual := by
  rw [impulseToPeakNorm_eq_familyImpulseToPeakNorm sys x z (fun v _ ↦ hwp.primal_sol v) huniq,
    impulseToPeakNorm_eq_familyImpulseToPeakNorm sys.dual xb zb (fun vb _ ↦ hwp.dual_sol vb)
      huniq_dual,
    dualityI2P hwp]

end Papers.arxiv_2604_03399

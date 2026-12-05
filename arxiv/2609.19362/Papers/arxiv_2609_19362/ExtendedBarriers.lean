module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Leonardo Colombo,
   "Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs",
   arXiv:2609.19362 (v1), https://arxiv.org/abs/2609.19362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19362.ExtendedDynamics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Order.Compact

/-!
# Fourth-Order Recursive HOCBFs and Admissible Extended-Input Sets

Formalizes the true and reference fourth-order recursive HOCBF hierarchy
$\eta_{0,ij}, \eta_{1,ij}, \eta_{2,ij}, \eta_{3,ij}, \eta_{4,ij}$, the fourth-order residual
$\delta_{ij}^{(4)}(z) = \ell_{ij}^{\mathrm{true}}(z) - \ell_{ij}^{\mathrm{ref}}(z)$ depending
only on the pair $(z_i, z_j)$, the auxiliary second-order thrust barriers
$g_{i,\pm}, \vartheta_{1,i}^\pm, \vartheta_{2,i}^\pm$, and the convex compact admissible
extended-input set $\mathcal{W}_a(z)$ from Section III-B and Section IV of Omayra Yago Nieto
and Leonardo Colombo, *"Feasibility and Singularity in High-Order Safety-Critical Control for
Quadrotor UAVs"* (`arXiv:2609.19362v1`).

## Main declarations

- `eta0`, `eta1`, `eta2`, `eta3`, `fourthOrderTrueHOCBFDrift`, `fourthOrderRefHOCBFDrift`,
  `fourthOrderResidual`: recursive fourth-order HOCBFs (Eqs. `\eqref{eq:eta_recursion}`–
  `\eqref{eq:eta4_affine}`) and true/reference drift decomposition.
- `hasDerivWithinAt_eta0`, `hasDerivWithinAt_eta1`, `hasDerivWithinAt_eta2`,
  `hasDerivWithinAt_eta3`: trajectory-level differentiation identities proving
  $\dot{\eta}_{k-1,ij} + \alpha_k(\eta_{k-1,ij}) = \eta_{k,ij}$ and identical input row
  $A_{ij}^{\mathrm{ext}}(z)$ for both true and reference dynamics.
- `fourthOrderResidual_pair_congr`: structural invariance proving $\delta_{ij}^{(4)}$ depends only
  on $(z_i, z_j)$.
- `thrustLowerBarrier`, `thrustUpperBarrier`, `thrustBarrier1Minus`, `thrustBarrier1Plus`,
  `thrustBarrier2Minus`, `thrustBarrier2Plus`, `admissibleExtendedInputSet`: auxiliary thrust
  barriers and $\mathcal{W}_a(z)$, together with convexity, closedness, and compactness.

## Source correspondence

- `paper.tex`:
  - Section III-B recursive HOCBFs, $\ell_{ij}^{\mathrm{ref}}$, $\ell_{ij}^{\mathrm{true}}$, and
    $\delta_{ij}^{(4)}$ (lines 783–839)
  - Section III-B auxiliary thrust barriers and $\mathcal{W}_a(z)$ (lines 842–862)
  - Section IV pairwise dependence $\delta_{ij}^{(4)}(z_{ij})$ (lines 1043–1046)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19362

open scoped InnerProductSpace Matrix BigOperators

/-! ### Recursive Fourth-Order Collision HOCBFs (Section III-B) -/

/-- Zeroth-order barrier $\eta_{0,ij}(z) = h_{ij}(x) = \|p_i - p_j\|^2 - d_{\min}^2$. -/
noncomputable def eta0 {N : ℕ} (dMin : ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : ℝ :=
  pairwiseBarrier dMin (extendedToBase z) i j

theorem eta0_def {N : ℕ} (dMin : ℝ) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    eta0 dMin z i j = pairwiseBarrier dMin (extendedToBase z) i j := by rfl

/-- First-order recursive HOCBF $\eta_{1,ij}(z) = \dot{h}_{ij}(z) + \alpha_1(\eta_{0,ij}(z))$. -/
noncomputable def eta1 {N : ℕ} (dMin : ℝ) (α₁ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : ℝ :=
  hDot z i j + α₁ (eta0 dMin z i j)

theorem eta1_def {N : ℕ} (dMin : ℝ) (α₁ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) :
    eta1 dMin α₁ z i j = hDot z i j + α₁ (eta0 dMin z i j) := by rfl

/-- Second-order recursive HOCBF
$\eta_{2,ij}(z) = \ddot{h}_{ij}^{\mathrm{true}}(z) + \alpha_1'(\eta_{0,ij}) \dot{h}_{ij} +
\alpha_2(\eta_{1,ij})$. -/
noncomputable def eta2 {N : ℕ} (m : Fin N → ℝ) (dMin : ℝ) (α₁ α₂ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  hDDotTrue m Δf z i j + deriv α₁ (eta0 dMin z i j) * hDot z i j + α₂ (eta1 dMin α₁ z i j)

theorem eta2_def {N : ℕ} (m : Fin N → ℝ) (dMin : ℝ) (α₁ α₂ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    eta2 m dMin α₁ α₂ Δf z i j =
      hDDotTrue m Δf z i j + deriv α₁ (eta0 dMin z i j) * hDot z i j +
        α₂ (eta1 dMin α₁ z i j) := by rfl

/-- Third-order recursive HOCBF $\eta_{3,ij}(z) = \dot{\eta}_{2,ij} + \alpha_3(\eta_{2,ij})$. -/
noncomputable def eta3 {N : ℕ} (m : Fin N → ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  let d0 := eta0 dMin z i j
  let d1 := hDot z i j
  let d2 := hDDotTrue m Δf z i j
  let e1 := eta1 dMin α₁ z i j
  let e2 := eta2 m dMin α₁ α₂ Δf z i j
  h3DotTrue m g₀ Δf z i j + deriv (deriv α₁) d0 * d1 ^ 2 + deriv α₁ d0 * d2 +
    deriv α₂ e1 * (d2 + deriv α₁ d0 * d1) + α₃ e2

theorem eta3_def {N : ℕ} (m : Fin N → ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    eta3 m g₀ dMin α₁ α₂ α₃ Δf z i j =
      h3DotTrue m g₀ Δf z i j + deriv (deriv α₁) (eta0 dMin z i j) * (hDot z i j) ^ 2 +
        deriv α₁ (eta0 dMin z i j) * hDDotTrue m Δf z i j +
        deriv α₂ (eta1 dMin α₁ z i j) *
          (hDDotTrue m Δf z i j + deriv α₁ (eta0 dMin z i j) * hDot z i j) +
        α₃ (eta2 m dMin α₁ α₂ Δf z i j) := by rfl

/-- True fourth-order HOCBF drift $\ell_{ij}^{\mathrm{true}}(z)$ such that
$\eta_{4,ij}(z, w_{ij}) = \ell_{ij}^{\mathrm{true}}(z) + \langle A_{ij}^{\mathrm{ext}}(z),
w_{ij} \rangle$. -/
noncomputable def fourthOrderTrueHOCBFDrift {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  let d0 := eta0 dMin z i j
  let d1 := hDot z i j
  let d2 := hDDotTrue m Δf z i j
  let d3 := h3DotTrue m g₀ Δf z i j
  let e1 := eta1 dMin α₁ z i j
  let de1 := d2 + deriv α₁ d0 * d1
  let e2 := eta2 m dMin α₁ α₂ Δf z i j
  let de2 := eta3 m g₀ dMin α₁ α₂ α₃ Δf z i j - α₃ e2
  let e3 := eta3 m g₀ dMin α₁ α₂ α₃ Δf z i j
  h4DotTrueDrift m J g₀ Δf Δτ z i j +
    deriv (deriv (deriv α₁)) d0 * d1 ^ 3 +
    3 * deriv (deriv α₁) d0 * d1 * d2 +
    deriv α₁ d0 * d3 +
    deriv (deriv α₂) e1 * de1 ^ 2 +
    deriv α₂ e1 * (d3 + deriv (deriv α₁) d0 * d1 ^ 2 + deriv α₁ d0 * d2) +
    deriv α₃ e2 * de2 +
    α₄ e3

theorem fourthOrderTrueHOCBFDrift_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    fourthOrderTrueHOCBFDrift m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z i j =
      let d0 := eta0 dMin z i j
      let d1 := hDot z i j
      let d2 := hDDotTrue m Δf z i j
      let d3 := h3DotTrue m g₀ Δf z i j
      let e1 := eta1 dMin α₁ z i j
      let de1 := d2 + deriv α₁ d0 * d1
      let e2 := eta2 m dMin α₁ α₂ Δf z i j
      let de2 := eta3 m g₀ dMin α₁ α₂ α₃ Δf z i j - α₃ e2
      let e3 := eta3 m g₀ dMin α₁ α₂ α₃ Δf z i j
      h4DotTrueDrift m J g₀ Δf Δτ z i j +
        deriv (deriv (deriv α₁)) d0 * d1 ^ 3 +
        3 * deriv (deriv α₁) d0 * d1 * d2 +
        deriv α₁ d0 * d3 +
        deriv (deriv α₂) e1 * de1 ^ 2 +
        deriv α₂ e1 * (d3 + deriv (deriv α₁) d0 * d1 ^ 2 + deriv α₁ d0 * d2) +
        deriv α₃ e2 * de2 +
        α₄ e3 := by rfl

/-- Reference fourth-order HOCBF drift $\ell_{ij}^{\mathrm{ref}}(z)$ obtained by omitting the
unknown perturbations $\Delta_{f,i}, \Delta_{\tau,i}$ (Eq. `\eqref{eq:eta4_affine}`). -/
noncomputable def fourthOrderRefHOCBFDrift {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  fourthOrderTrueHOCBFDrift m J 0 dMin α₁ α₂ α₃ α₄ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) z i j

theorem fourthOrderRefHOCBFDrift_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j =
      fourthOrderTrueHOCBFDrift m J 0 dMin α₁ α₂ α₃ α₄ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) z i j := by
  rfl

/-- Fourth-order HOCBF residual $\delta_{ij}^{(4)}(z) = \ell_{ij}^{\mathrm{true}}(z) -
\ell_{ij}^{\mathrm{ref}}(z)$ (Section III-B). -/
noncomputable def fourthOrderResidual {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : ℝ :=
  fourthOrderTrueHOCBFDrift m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z i j -
    fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j

theorem fourthOrderResidual_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z i j =
      fourthOrderTrueHOCBFDrift m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z i j -
        fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j := by rfl

theorem fourthOrderRefHOCBFDrift_eq_true_zero {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    fourthOrderTrueHOCBFDrift m J g₀ dMin α₁ α₂ α₃ α₄ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) z i j =
      fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j := by
  have hg : ∀ (k : Fin N) (a : ExtendedQuadrotorAgent) (g : ℝ),
      velSecondDerivTrue (m k) g (fun _ _ ↦ (0 : Vec3)) a =
        velSecondDerivTrue (m k) 0 (fun _ _ ↦ (0 : Vec3)) a := fun k a g ↦ by
    simp [velSecondDerivTrue_def, forcePerturbDeriv_def]
  have hdd : ∀ (k : Fin N) (a : ExtendedQuadrotorAgent) (g : ℝ),
      forcePerturbSecondDeriv (m k) g (fun _ _ ↦ (0 : Vec3)) a = 0 := fun k a g ↦ by
    simp [forcePerturbSecondDeriv_def]
  simp only [fourthOrderRefHOCBFDrift, fourthOrderTrueHOCBFDrift, eta3, h3DotTrue_def,
    h4DotTrueDrift_def, relAccelDerivTrue_def, relAccelSecondDerivDriftTrue_def, hg, hdd]

theorem fourthOrderTrueHOCBFDrift_eq_ref_add_residual {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    fourthOrderTrueHOCBFDrift m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z i j =
      fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j +
        fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z i j := by
  rw [fourthOrderResidual_def]; ring

/-- Structural pairwise locality (Section IV): $\delta_{ij}^{(4)}(z)$ depends only on the pair
state $(z_i, z_j)$. -/
theorem fourthOrderResidual_pair_congr {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    {z₁ z₂ : Fin N → ExtendedQuadrotorAgent} {i j : Fin N}
    (hi : z₁ i = z₂ i) (hj : z₁ j = z₂ j) :
    fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z₁ i j =
      fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z₂ i j := by
  have hp : relPos (extendedToBase z₁) i j = relPos (extendedToBase z₂) i j := by
    simp only [relPos_def, extendedToBase_apply, hi, hj]
  have hv : relVel (extendedToBase z₁) i j = relVel (extendedToBase z₂) i j := by
    simp only [relVel_def, extendedToBase_apply, hi, hj]
  have he0 : eta0 dMin z₁ i j = eta0 dMin z₂ i j := by
    simp only [eta0_def, pairwiseBarrier_def, hp]
  have hd1 : hDot z₁ i j = hDot z₂ i j := by
    simp only [hDot_def, hp, hv]
  have he1 : eta1 dMin α₁ z₁ i j = eta1 dMin α₁ z₂ i j := by
    simp only [eta1_def, hd1, he0]
  have ha : ∀ Δ : Fin N → Vec3 → Vec3 → Vec3,
      relAccelTrue m Δ z₁ i j = relAccelTrue m Δ z₂ i j := fun Δ ↦ by
    simp only [relAccelTrue_def, hi, hj]
  have hda : ∀ (g : ℝ) (Δ : Fin N → Vec3 → Vec3 → Vec3),
      relAccelDerivTrue m g Δ z₁ i j = relAccelDerivTrue m g Δ z₂ i j := fun g Δ ↦ by
    simp only [relAccelDerivTrue_def, hi, hj]
  have hdda : ∀ (g : ℝ) (Δ : Fin N → Vec3 → Vec3 → Vec3) (Δt : Fin N → QuadrotorAgent → Vec3),
      relAccelSecondDerivDriftTrue m J g Δ Δt z₁ i j =
        relAccelSecondDerivDriftTrue m J g Δ Δt z₂ i j := fun g Δ Δt ↦ by
    simp only [relAccelSecondDerivDriftTrue_def, hi, hj]
  have hd2 : ∀ Δ : Fin N → Vec3 → Vec3 → Vec3,
      hDDotTrue m Δ z₁ i j = hDDotTrue m Δ z₂ i j := fun Δ ↦ by
    simp only [hDDotTrue_def, hv, hp, ha]
  have he2 : ∀ Δ : Fin N → Vec3 → Vec3 → Vec3,
      eta2 m dMin α₁ α₂ Δ z₁ i j = eta2 m dMin α₁ α₂ Δ z₂ i j := fun Δ ↦ by
    simp only [eta2, hd2, he0, hd1, he1]
  have hd3 : ∀ (g : ℝ) (Δ : Fin N → Vec3 → Vec3 → Vec3),
      h3DotTrue m g Δ z₁ i j = h3DotTrue m g Δ z₂ i j := fun g Δ ↦ by
    simp only [h3DotTrue_def, hv, hp, ha, hda]
  have he3 : ∀ (g : ℝ) (Δ : Fin N → Vec3 → Vec3 → Vec3),
      eta3 m g dMin α₁ α₂ α₃ Δ z₁ i j = eta3 m g dMin α₁ α₂ α₃ Δ z₂ i j := fun g Δ ↦ by
    simp only [eta3, he0, hd1, hd2, he1, he2, hd3]
  have hd4 : ∀ (g : ℝ) (Δ : Fin N → Vec3 → Vec3 → Vec3) (Δt : Fin N → QuadrotorAgent → Vec3),
      h4DotTrueDrift m J g Δ Δt z₁ i j = h4DotTrueDrift m J g Δ Δt z₂ i j := fun g Δ Δt ↦ by
    simp only [h4DotTrueDrift_def, ha, hv, hda, hp, hdda]
  simp only [fourthOrderResidual, fourthOrderRefHOCBFDrift, fourthOrderTrueHOCBFDrift,
    he0, hd1, hd2, hd3, he1, he2, he3, hd4]

/-! ### Trajectory Differentiation Identities for $\eta_0, \eta_1, \eta_2, \eta_3$ -/

theorem hasDerivWithinAt_eta0 {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (α₁ : ℝ → ℝ) (i j : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ eta0 dMin (z s) i j)
      (eta1 dMin α₁ (z t) i j - α₁ (eta0 dMin (z t) i j)) (Set.Ici 0) t := by
  refine (hasDerivWithinAt_h0 htraj i j ht).congr_deriv ?_
  simp only [eta1_def]; ring

theorem hasDerivWithinAt_eta1 {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) {α₁ α₂ : ℝ → ℝ}
    (hα₁ : ContDiff ℝ 1 α₁) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ eta1 dMin α₁ (z s) i j)
      (eta2 m dMin α₁ α₂ Δf (z t) i j - α₂ (eta1 dMin α₁ (z t) i j)) (Set.Ici 0) t := by
  have hd0 := hasDerivWithinAt_h0 (dMin := dMin) htraj i j ht
  have hd1 := hasDerivWithinAt_hDot htraj i j ht
  have hα₁' : HasDerivAt α₁ (deriv α₁ (eta0 dMin (z t) i j)) (eta0 dMin (z t) i j) :=
    (hα₁.differentiable (by norm_num) _).hasDerivAt
  refine (hd1.add (hα₁'.comp_hasDerivWithinAt t hd0)).congr_deriv ?_
  simp only [eta2]; ring

theorem hasDerivWithinAt_eta2 {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) {α₁ α₂ α₃ : ℝ → ℝ}
    (hα₁ : ContDiff ℝ 2 α₁) (hα₂ : ContDiff ℝ 1 α₂) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ eta2 m dMin α₁ α₂ Δf (z s) i j)
      (eta3 m g₀ dMin α₁ α₂ α₃ Δf (z t) i j -
        α₃ (eta2 m dMin α₁ α₂ Δf (z t) i j)) (Set.Ici 0) t := by
  have hd0 := hasDerivWithinAt_h0 (dMin := dMin) htraj i j ht
  have hd1 := hasDerivWithinAt_hDot htraj i j ht
  have hd2 := hasDerivWithinAt_hDDotTrue htraj i j ht
  have he1 := hasDerivWithinAt_eta1 (dMin := dMin) (α₁ := α₁) (α₂ := α₂) htraj
    (hα₁.of_le (by norm_num)) i j ht
  have hc1' : ContDiff ℝ 1 (deriv α₁) := (show ContDiff ℝ (1 + 1) α₁ from hα₁).deriv'
  have hα₁'' : HasDerivAt (deriv α₁) (deriv (deriv α₁) (eta0 dMin (z t) i j))
      (eta0 dMin (z t) i j) := (hc1'.differentiable (by norm_num) _).hasDerivAt
  have hα₂' : HasDerivAt α₂ (deriv α₂ (eta1 dMin α₁ (z t) i j)) (eta1 dMin α₁ (z t) i j) :=
    (hα₂.differentiable (by norm_num) _).hasDerivAt
  have hprod := (hα₁''.comp_hasDerivWithinAt t hd0).mul hd1
  have hcomp2 := hα₂'.comp_hasDerivWithinAt t he1
  refine ((hd2.add hprod).add hcomp2).congr_deriv ?_
  simp only [Function.comp_apply, eta0_def, eta3, eta2]
  ring

theorem hasDerivWithinAt_eta3 {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) {α₁ α₂ α₃ α₄ : ℝ → ℝ}
    (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 2 α₂) (hα₃ : ContDiff ℝ 1 α₃)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ eta3 m g₀ dMin α₁ α₂ α₃ Δf (z s) i j)
      ((fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ (z t) i j +
          ⟪extendedInputRow m J (z t) i j,
            pairExtendedInput (ν t i, τ t i) (ν t j, τ t j)⟫_ℝ +
          fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ (z t) i j) -
        α₄ (eta3 m g₀ dMin α₁ α₂ α₃ Δf (z t) i j))
      (Set.Ici 0) t := by
  have hd0 := hasDerivWithinAt_h0 (dMin := dMin) htraj i j ht
  have hd1 := hasDerivWithinAt_hDot htraj i j ht
  have hd2 := hasDerivWithinAt_hDDotTrue htraj i j ht
  have hd3 := hasDerivWithinAt_h3DotTrue htraj i j ht
  have hc1_2 : ContDiff ℝ 2 (deriv α₁) := (show ContDiff ℝ (2 + 1) α₁ from hα₁).deriv'
  have hc1_1 : ContDiff ℝ 1 (deriv (deriv α₁)) :=
    (show ContDiff ℝ (1 + 1) (deriv α₁) from hc1_2).deriv'
  have hc2_1 : ContDiff ℝ 1 (deriv α₂) := (show ContDiff ℝ (1 + 1) α₂ from hα₂).deriv'
  have hα₁''' : HasDerivAt (deriv (deriv α₁))
      (deriv (deriv (deriv α₁)) (eta0 dMin (z t) i j)) (eta0 dMin (z t) i j) :=
    (hc1_1.differentiable (by norm_num) _).hasDerivAt
  have hα₁'' : HasDerivAt (deriv α₁) (deriv (deriv α₁) (eta0 dMin (z t) i j))
      (eta0 dMin (z t) i j) := (hc1_2.differentiable (by norm_num) _).hasDerivAt
  have hα₂'' : HasDerivAt (deriv α₂) (deriv (deriv α₂) (eta1 dMin α₁ (z t) i j))
      (eta1 dMin α₁ (z t) i j) := (hc2_1.differentiable (by norm_num) _).hasDerivAt
  have hα₃' : HasDerivAt α₃ (deriv α₃ (eta2 m dMin α₁ α₂ Δf (z t) i j))
      (eta2 m dMin α₁ α₂ Δf (z t) i j) := (hα₃.differentiable (by norm_num) _).hasDerivAt
  have he1 : HasDerivWithinAt (fun s ↦ eta1 dMin α₁ (z s) i j)
      (hDDotTrue m Δf (z t) i j + deriv α₁ (eta0 dMin (z t) i j) * hDot (z t) i j)
      (Set.Ici 0) t := by
    refine (hasDerivWithinAt_eta1 (dMin := dMin) (α₁ := α₁) (α₂ := α₂) htraj
      (hα₁.of_le (by norm_num)) i j ht).congr_deriv ?_
    simp only [eta2]; ring
  have hde1 : HasDerivWithinAt
      (fun s ↦ hDDotTrue m Δf (z s) i j + deriv α₁ (eta0 dMin (z s) i j) * hDot (z s) i j)
      (h3DotTrue m g₀ Δf (z t) i j +
        (deriv (deriv α₁) (eta0 dMin (z t) i j) * hDot (z t) i j * hDot (z t) i j +
          deriv α₁ (eta0 dMin (z t) i j) * hDDotTrue m Δf (z t) i j))
      (Set.Ici 0) t := by
    have hd0' : HasDerivWithinAt (fun s ↦ eta0 dMin (z s) i j) (hDot (z t) i j) (Set.Ici 0) t :=
      hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
    convert hd2.add ((hα₁''.comp_hasDerivWithinAt t hd0').mul hd1) using 1 <;> rfl
  have he2 := hasDerivWithinAt_eta2 (dMin := dMin) (α₁ := α₁) (α₂ := α₂) (α₃ := α₃) htraj
    (hα₁.of_le (by norm_num)) (hα₂.of_le (by norm_num)) i j ht
  have ht1 := (hα₁'''.comp_hasDerivWithinAt t hd0).mul (hd1.pow 2)
  have ht2 := (hα₁''.comp_hasDerivWithinAt t hd0).mul hd2
  have ht3 := (hα₂''.comp_hasDerivWithinAt t he1).mul hde1
  have ht4 := hα₃'.comp_hasDerivWithinAt t he2
  have hall := (((hd3.add ht1).add ht2).add ht3).add ht4
  refine hall.congr_deriv ?_
  have hrhs : fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ (z t) i j +
      ⟪extendedInputRow m J (z t) i j,
        pairExtendedInput (ν t i, τ t i) (ν t j, τ t j)⟫_ℝ +
      fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ (z t) i j =
      fourthOrderTrueHOCBFDrift m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ (z t) i j +
      ⟪extendedInputRow m J (z t) i j,
        pairExtendedInput (ν t i, τ t i) (ν t j, τ t j)⟫_ℝ := by
    rw [fourthOrderTrueHOCBFDrift_eq_ref_add_residual]; ring
  rw [hrhs]
  simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
    eta0_def, fourthOrderTrueHOCBFDrift, eta3]
  ring

/-! ### Auxiliary Second-Order Thrust Barriers and $\mathcal{W}_a(z)$ -/

/-- Lower thrust barrier $g_{i,-}(z_i) = f_i - f_i^{\min}$. -/
def thrustLowerBarrier (fMin : ℝ) (z : ExtendedQuadrotorAgent) : ℝ :=
  z.f - fMin

theorem thrustLowerBarrier_def (fMin : ℝ) (z : ExtendedQuadrotorAgent) :
    thrustLowerBarrier fMin z = z.f - fMin := by rfl

/-- Upper thrust barrier $g_{i,+}(z_i) = f_i^{\max} - f_i$. -/
def thrustUpperBarrier (fMax : ℝ) (z : ExtendedQuadrotorAgent) : ℝ :=
  fMax - z.f

theorem thrustUpperBarrier_def (fMax : ℝ) (z : ExtendedQuadrotorAgent) :
    thrustUpperBarrier fMax z = fMax - z.f := by rfl

/-- First-order lower thrust HOCBF $\vartheta_{1,i}^-(z_i) = q_i + \alpha_{f,1}(g_{i,-}(z_i))$. -/
def thrustBarrier1Minus (fMin : ℝ) (αf₁ : ℝ → ℝ) (z : ExtendedQuadrotorAgent) : ℝ :=
  z.q + αf₁ (thrustLowerBarrier fMin z)

theorem thrustBarrier1Minus_def (fMin : ℝ) (αf₁ : ℝ → ℝ) (z : ExtendedQuadrotorAgent) :
    thrustBarrier1Minus fMin αf₁ z = z.q + αf₁ (thrustLowerBarrier fMin z) := by rfl

/-- First-order upper thrust HOCBF $\vartheta_{1,i}^+(z_i) = -q_i + \alpha_{f,1}(g_{i,+}(z_i))$. -/
def thrustBarrier1Plus (fMax : ℝ) (αf₁ : ℝ → ℝ) (z : ExtendedQuadrotorAgent) : ℝ :=
  -z.q + αf₁ (thrustUpperBarrier fMax z)

theorem thrustBarrier1Plus_def (fMax : ℝ) (αf₁ : ℝ → ℝ) (z : ExtendedQuadrotorAgent) :
    thrustBarrier1Plus fMax αf₁ z = -z.q + αf₁ (thrustUpperBarrier fMax z) := by rfl

/-- Second-order lower thrust HOCBF
$\vartheta_{2,i}^-(z_i, w_i) = \nu_i + \alpha_{f,1}'(g_{i,-}(z_i)) q_i +
\alpha_{f,2}(\vartheta_{1,i}^-(z_i))$. -/
noncomputable def thrustBarrier2Minus (fMin : ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : ExtendedQuadrotorAgent) (wi : ExtendedInput) : ℝ :=
  wi.1 + deriv αf₁ (thrustLowerBarrier fMin z) * z.q +
    αf₂ (thrustBarrier1Minus fMin αf₁ z)

theorem thrustBarrier2Minus_def (fMin : ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : ExtendedQuadrotorAgent) (wi : ExtendedInput) :
    thrustBarrier2Minus fMin αf₁ αf₂ z wi =
      wi.1 + deriv αf₁ (thrustLowerBarrier fMin z) * z.q +
        αf₂ (thrustBarrier1Minus fMin αf₁ z) := by rfl

/-- Second-order upper thrust HOCBF
$\vartheta_{2,i}^+(z_i, w_i) = -\nu_i - \alpha_{f,1}'(g_{i,+}(z_i)) q_i +
\alpha_{f,2}(\vartheta_{1,i}^+(z_i))$. -/
noncomputable def thrustBarrier2Plus (fMax : ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : ExtendedQuadrotorAgent) (wi : ExtendedInput) : ℝ :=
  -wi.1 - deriv αf₁ (thrustUpperBarrier fMax z) * z.q +
    αf₂ (thrustBarrier1Plus fMax αf₁ z)

theorem thrustBarrier2Plus_def (fMax : ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : ExtendedQuadrotorAgent) (wi : ExtendedInput) :
    thrustBarrier2Plus fMax αf₁ αf₂ z wi =
      -wi.1 - deriv αf₁ (thrustUpperBarrier fMax z) * z.q +
        αf₂ (thrustBarrier1Plus fMax αf₁ z) := by rfl

theorem hasDerivWithinAt_thrustLowerBarrier {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (fMin : ℝ) (αf₁ : ℝ → ℝ)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ thrustLowerBarrier fMin (z s i))
      (thrustBarrier1Minus fMin αf₁ (z t i) - αf₁ (thrustLowerBarrier fMin (z t i)))
      (Set.Ici 0) t := by
  refine ((htraj.deriv_f i t ht).sub_const fMin).congr_deriv ?_
  simp only [thrustBarrier1Minus]; ring

theorem hasDerivWithinAt_thrustUpperBarrier {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (fMax : ℝ) (αf₁ : ℝ → ℝ)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ thrustUpperBarrier fMax (z s i))
      (thrustBarrier1Plus fMax αf₁ (z t i) - αf₁ (thrustUpperBarrier fMax (z t i)))
      (Set.Ici 0) t := by
  refine ((htraj.deriv_f i t ht).const_sub fMax).congr_deriv ?_
  simp only [thrustBarrier1Plus]; ring

theorem hasDerivWithinAt_thrustBarrier1Minus {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (fMin : ℝ) {αf₁ αf₂ : ℝ → ℝ}
    (hαf₁ : ContDiff ℝ 1 αf₁) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ thrustBarrier1Minus fMin αf₁ (z s i))
      (thrustBarrier2Minus fMin αf₁ αf₂ (z t i) (ν t i, τ t i) -
        αf₂ (thrustBarrier1Minus fMin αf₁ (z t i)))
      (Set.Ici 0) t := by
  have hg := (htraj.deriv_f i t ht).sub_const fMin
  have hα : HasDerivAt αf₁ (deriv αf₁ (thrustLowerBarrier fMin (z t i)))
      (thrustLowerBarrier fMin (z t i)) :=
    (hαf₁.differentiable (by norm_num) _).hasDerivAt
  refine ((htraj.deriv_q i t ht).add (hα.comp_hasDerivWithinAt t hg)).congr_deriv ?_
  simp only [thrustBarrier2Minus]; ring

theorem hasDerivWithinAt_thrustBarrier1Plus {N : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ : ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {ν : ℝ → Fin N → ℝ} {τ : ℝ → Fin N → Vec3} {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ ν τ z) (fMax : ℝ) {αf₁ αf₂ : ℝ → ℝ}
    (hαf₁ : ContDiff ℝ 1 αf₁) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ thrustBarrier1Plus fMax αf₁ (z s i))
      (thrustBarrier2Plus fMax αf₁ αf₂ (z t i) (ν t i, τ t i) -
        αf₂ (thrustBarrier1Plus fMax αf₁ (z t i)))
      (Set.Ici 0) t := by
  have hg := (htraj.deriv_f i t ht).const_sub fMax
  have hα : HasDerivAt αf₁ (deriv αf₁ (thrustUpperBarrier fMax (z t i)))
      (thrustUpperBarrier fMax (z t i)) :=
    (hαf₁.differentiable (by norm_num) _).hasDerivAt
  refine (((htraj.deriv_q i t ht).neg).add (hα.comp_hasDerivWithinAt t hg)).congr_deriv ?_
  simp only [thrustBarrier2Plus]; ring

/-- State-dependent admissible extended-input set
$\mathcal{W}_a(z) = \{w \in \mathcal{W}_0 : \vartheta_{2,i}^-(z_i, w_i) \ge 0,\;
\vartheta_{2,i}^+(z_i, w_i) \ge 0,\; i \in \mathcal{V}\}$ (Section III-B). -/
def admissibleExtendedInputSet {N : ℕ} (W0 : Set (EuclideanSpace ℝ (Fin (4 * N))))
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent) :
    Set (EuclideanSpace ℝ (Fin (4 * N))) :=
  {w ∈ W0 | ∀ i : Fin N,
    0 ≤ thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w i) ∧
    0 ≤ thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w i)}

theorem admissibleExtendedInputSet_def {N : ℕ} (W0 : Set (EuclideanSpace ℝ (Fin (4 * N))))
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent) :
    admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z =
      {w ∈ W0 | ∀ i : Fin N,
        0 ≤ thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w i) ∧
        0 ≤ thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w i)} := by rfl

@[simp]
theorem mem_admissibleExtendedInputSet_iff {N : ℕ} {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    {fMin fMax : Fin N → ℝ} {αf₁ αf₂ : ℝ → ℝ} {z : Fin N → ExtendedQuadrotorAgent}
    {w : EuclideanSpace ℝ (Fin (4 * N))} :
    w ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z ↔
      w ∈ W0 ∧ ∀ i : Fin N,
        0 ≤ thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w i) ∧
        0 ≤ thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w i) := Iff.rfl

theorem convex_admissibleExtendedInputSet {N : ℕ} {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    (hW0 : Convex ℝ W0) (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) :
    Convex ℝ (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z) := by
  rintro w₁ ⟨hw₁, h₁⟩ w₂ ⟨hw₂, h₂⟩ a b ha hb hab
  refine ⟨hW0 hw₁ hw₂ ha hb hab, fun i ↦ ?_⟩
  have hm : thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput (a • w₁ + b • w₂) i) =
      a * thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w₁ i) +
      b * thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w₂ i) := by
    simp only [thrustBarrier2Minus, teamAgentInput_fst, teamNu_add, teamNu_smul]
    set c := deriv αf₁ (thrustLowerBarrier (fMin i) (z i)) * (z i).q +
      αf₂ (thrustBarrier1Minus (fMin i) αf₁ (z i))
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    calc a * teamNu w₁ i + b * teamNu w₂ i +
          deriv αf₁ (thrustLowerBarrier (fMin i) (z i)) * (z i).q +
          αf₂ (thrustBarrier1Minus (fMin i) αf₁ (z i))
        = a * teamNu w₁ i + b * teamNu w₂ i + c := by dsimp only [c]; ring
      _ = a * teamNu w₁ i + b * teamNu w₂ i + (a + b) * c := by rw [hc]
      _ = _ := by dsimp only [c]; ring
  have hp : thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput (a • w₁ + b • w₂) i) =
      a * thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w₁ i) +
      b * thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w₂ i) := by
    simp only [thrustBarrier2Plus, teamAgentInput_fst, teamNu_add, teamNu_smul]
    set c := -deriv αf₁ (thrustUpperBarrier (fMax i) (z i)) * (z i).q +
      αf₂ (thrustBarrier1Plus (fMax i) αf₁ (z i))
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    calc -(a * teamNu w₁ i + b * teamNu w₂ i) -
          deriv αf₁ (thrustUpperBarrier (fMax i) (z i)) * (z i).q +
          αf₂ (thrustBarrier1Plus (fMax i) αf₁ (z i))
        = -(a * teamNu w₁ i + b * teamNu w₂ i) + c := by dsimp only [c]; ring
      _ = -(a * teamNu w₁ i + b * teamNu w₂ i) + (a + b) * c := by rw [hc]
      _ = _ := by dsimp only [c]; ring
  exact ⟨by rw [hm]; exact add_nonneg (mul_nonneg ha (h₁ i).1) (mul_nonneg hb (h₂ i).1),
    by rw [hp]; exact add_nonneg (mul_nonneg ha (h₁ i).2) (mul_nonneg hb (h₂ i).2)⟩

theorem isClosed_admissibleExtendedInputSet {N : ℕ} {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    (hW0 : IsClosed W0) (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) :
    IsClosed (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z) := by
  have heq : admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z =
      W0 ∩ ⋂ i : Fin N,
        ({w : EuclideanSpace ℝ (Fin (4 * N)) |
            0 ≤ thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w i)} ∩
         {w : EuclideanSpace ℝ (Fin (4 * N)) |
            0 ≤ thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w i)}) := by
    ext w; simp [admissibleExtendedInputSet]
  rw [heq]
  refine hW0.inter (isClosed_iInter fun i ↦ ?_)
  have hcont_nu : Continuous (fun w : EuclideanSpace ℝ (Fin (4 * N)) ↦ teamNu w i) :=
    continuous_teamNu i
  have hm : IsClosed {w : EuclideanSpace ℝ (Fin (4 * N)) |
      0 ≤ thrustBarrier2Minus (fMin i) αf₁ αf₂ (z i) (teamAgentInput w i)} := by
    simp only [thrustBarrier2Minus, teamAgentInput_fst]
    exact isClosed_le continuous_const ((hcont_nu.add continuous_const).add continuous_const)
  have hp : IsClosed {w : EuclideanSpace ℝ (Fin (4 * N)) |
      0 ≤ thrustBarrier2Plus (fMax i) αf₁ αf₂ (z i) (teamAgentInput w i)} := by
    simp only [thrustBarrier2Plus, teamAgentInput_fst]
    exact isClosed_le continuous_const (((hcont_nu.neg).sub continuous_const).add continuous_const)
  exact hm.inter hp

theorem isCompact_admissibleExtendedInputSet {N : ℕ} {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    (hW0 : IsCompact W0) (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) :
    IsCompact (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z) :=
  IsCompact.of_isClosed_subset hW0
    (isClosed_admissibleExtendedInputSet hW0.isClosed fMin fMax αf₁ αf₂ z)
    fun _ hw ↦ hw.1

end Papers.arxiv_2609_19362

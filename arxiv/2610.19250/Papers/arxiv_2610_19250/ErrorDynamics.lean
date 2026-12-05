module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Papers.arxiv_2610_19250.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Exact Tangential and Transverse Reduction-Error Dynamics

Formalizes Section III-A of Luis Pabon, Johannes Köhler, Revant
Kasichainula, and Marco Pavone, *Full-Order Safety for Nonlinear Reduced-Order MPC*
(`arXiv:2610.19250v1`):

1. **Tangential, Transverse, and Prediction Errors** (`\eqref{eq:error_definitions}`,
   `\eqref{eq:exact_state_decomposition}`): `tangentialError`, `transverseError`,
   `predictionError`, annihilation $P e_\perp = 0$
   (`IsLeftInverseLifting.proj_transverseError_eq_zero`), and exact state decomposition
   $x = \Phi(z + e_\parallel) + e_\perp$ (`exact_state_decomposition`).
2. **Oblique Projection $Q(\zeta)$** (`\eqref{eq:Q_def}`): `obliqueProj`, differential
   left-inverse identity $P D\Phi(\zeta) = I$ (`IsLeftInverseLifting.comp_fderiv_eq_id`),
   idempotence $Q(\zeta)^2 = Q(\zeta)$ (`IsLeftInverseLifting.obliqueProj_idem`), range and kernel
   identities $\mathrm{range}\, Q(\zeta) = \ker P$ and
   $\ker Q(\zeta) = \mathrm{range}\, D\Phi(\zeta)$, linear lifting constancy
   (`obliqueProj_of_linear`), and chain-rule transverse derivative
   (`hasDerivWithinAt_transverseError`).
3. **Exact Coupled Error Dynamics and Residuals** (`\eqref{eq:exact_eparallel}`,
   `\eqref{eq:exact_eperp}`): `tangentialDrift`, `transverseDrift`, `tangentialResidual`,
   `transverseResidual`, `tangentialResidual_eq_zero_of_projected`,
   `hasDerivWithinAt_tangentialError_exact`, and `hasDerivWithinAt_transverseError_exact`.

## Main declarations

* `Papers.arxiv_2610_19250.tangentialError`, `Papers.arxiv_2610_19250.transverseError`,
  `Papers.arxiv_2610_19250.predictionError`,
  `Papers.arxiv_2610_19250.exact_state_decomposition`.
* `Papers.arxiv_2610_19250.obliqueProj`,
  `Papers.arxiv_2610_19250.IsLeftInverseLifting.comp_fderiv_eq_id`,
  `Papers.arxiv_2610_19250.IsLeftInverseLifting.obliqueProj_idem`,
  `Papers.arxiv_2610_19250.IsLeftInverseLifting.range_obliqueProj_eq_ker`,
  `Papers.arxiv_2610_19250.IsLeftInverseLifting.ker_obliqueProj_eq_range_fderiv`,
  `Papers.arxiv_2610_19250.obliqueProj_of_linear`,
  `Papers.arxiv_2610_19250.hasDerivWithinAt_transverseError`.
* `Papers.arxiv_2610_19250.tangentialDrift`, `Papers.arxiv_2610_19250.transverseDrift`,
  `Papers.arxiv_2610_19250.tangentialResidual`, `Papers.arxiv_2610_19250.transverseResidual`,
  `Papers.arxiv_2610_19250.tangentialResidual_eq_zero_of_projected`,
  `Papers.arxiv_2610_19250.hasDerivWithinAt_tangentialError_exact`,
  `Papers.arxiv_2610_19250.hasDerivWithinAt_transverseError_exact`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section III-A
  `\label{sec:exact_dynamics}` (`\eqref{eq:error_definitions}`,
  `\eqref{eq:exact_state_decomposition}`, `\eqref{eq:Q_def}`, `\eqref{eq:exact_eparallel}`,
  `\eqref{eq:exact_eperp}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_19250

open Set

/-! ### 3. Tangential, Transverse, and Prediction Errors and Exact State Decomposition -/

section ErrorDecomposition

/-- The **tangential error** $e_\parallel := P x - z \in Z$ measuring prediction error in the
reduced coordinates. -/
def tangentialError {X Z : Type*} [Sub Z] (P : X → Z) (x : X) (z : Z) : Z :=
  P x - z

/-- Definitional unfolding of `tangentialError`. -/
theorem tangentialError_def {X Z : Type*} [Sub Z] (P : X → Z) (x : X) (z : Z) :
    tangentialError P x z = P x - z := rfl

@[simp, grind =]
theorem tangentialError_apply {X Z : Type*} [Sub Z] (P : X → Z) (x : X) (z : Z) :
    tangentialError P x z = P x - z := rfl

/-- The **transverse error** $e_\perp := x - \Phi(P x) \in X$ measuring departure of the full state
$x$ from the approximation manifold $\Phi(Z)$. -/
def transverseError {X Z : Type*} [Sub X] (P : X → Z) (Φ : Z → X) (x : X) : X :=
  x - Φ (P x)

/-- Definitional unfolding of `transverseError`. -/
theorem transverseError_def {X Z : Type*} [Sub X] (P : X → Z) (Φ : Z → X) (x : X) :
    transverseError P Φ x = x - Φ (P x) := rfl

@[simp, grind =]
theorem transverseError_apply {X Z : Type*} [Sub X] (P : X → Z) (Φ : Z → X) (x : X) :
    transverseError P Φ x = x - Φ (P x) := rfl

/-- The **prediction error** $x - \widehat{x} = x - \Phi(z) \in X$ between the full state $x$ and
the ROM reconstruction $\Phi(z)$. -/
def predictionError {X Z : Type*} [Sub X] (Φ : Z → X) (x : X) (z : Z) : X :=
  x - Φ z

/-- Definitional unfolding of `predictionError`. -/
theorem predictionError_def {X Z : Type*} [Sub X] (Φ : Z → X) (x : X) (z : Z) :
    predictionError Φ x z = x - Φ z := rfl

@[simp, grind =]
theorem predictionError_apply {X Z : Type*} [Sub X] (Φ : Z → X) (x : X) (z : Z) :
    predictionError Φ x z = x - Φ z := rfl

/-- Reduced-coordinate reconstruction identity $z + e_\parallel = P x$. -/
theorem add_tangentialError {X Z : Type*} [AddCommGroup Z] (P : X → Z) (x : X) (z : Z) :
    z + tangentialError P x z = P x :=
  add_sub_cancel z (P x)

/-- Under $P \circ \Phi = \mathrm{id}_Z$, any additive projection $P : X \to_+ Z$ annihilates the
transverse error: $P e_\perp = 0$. -/
theorem IsLeftInverseLifting.map_transverseError_eq_zero
    {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    {P : X →+ Z} {Φ : Z → X} (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    P (transverseError P Φ x) = 0 := by
  rw [transverseError_apply, map_sub, hPΦ (P x), sub_self]

/-- Under $P \circ \Phi = \mathrm{id}_Z$, a continuous linear projection $P : X \toL[\mathbb{R}] Z$
annihilates the transverse error: $P e_\perp = 0$. -/
theorem IsLeftInverseLifting.proj_transverseError_eq_zero
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : X →L[ℝ] Z} {Φ : Z → X} (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    P (transverseError P Φ x) = 0 :=
  hPΦ.map_transverseError_eq_zero (P := P.toLinearMap.toAddMonoidHom) x

/-- Under $P \circ \Phi = \mathrm{id}_Z$, the transverse error $e_\perp = x - \Phi(P x)$ lies in
$\ker P$. -/
theorem IsLeftInverseLifting.transverseError_mem_ker
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : X →L[ℝ] Z} {Φ : Z → X} (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    transverseError P Φ x ∈ LinearMap.ker (P : X →ₗ[ℝ] Z) :=
  LinearMap.mem_ker.mpr (hPΦ.proj_transverseError_eq_zero x)

/-- Exact state decomposition $x = \Phi(z + e_\parallel) + e_\perp$. -/
theorem exact_state_decomposition {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (x : X) (z : Z) :
    x = Φ (z + tangentialError P x z) + transverseError P Φ x := by
  rw [add_tangentialError, transverseError_apply, add_sub_cancel]

/-- Decomposition of the full prediction error $x - \Phi(z)$ into the on-manifold lifting
increment $\Phi(z + e_\parallel) - \Phi(z)$ plus the transverse error $e_\perp$. -/
theorem predictionError_eq_sub_add_transverseError
    {X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (x : X) (z : Z) :
    predictionError Φ x z =
      (Φ (z + tangentialError P x z) - Φ z) + transverseError P Φ x := by
  rw [predictionError_apply, add_tangentialError, transverseError_apply]
  abel

/-- Triangle-inequality bound on the full prediction error:
$\|x - \Phi(z)\| \le \|\Phi(z + e_\parallel) - \Phi(z)\| + \|e_\perp\|$. -/
theorem norm_predictionError_le {X Z : Type*} [SeminormedAddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (x : X) (z : Z) :
    ‖predictionError Φ x z‖ ≤
      ‖Φ (z + tangentialError P x z) - Φ z‖ + ‖transverseError P Φ x‖ := by
  rw [predictionError_eq_sub_add_transverseError P Φ x z]
  exact norm_add_le _ _

/-- Under $P \circ \Phi = \mathrm{id}_Z$, the transverse error $e_\perp = x - \Phi(P x)$ vanishes
if and only if $x$ lies on the approximation manifold $\Phi(Z)$. -/
theorem IsLeftInverseLifting.transverseError_eq_zero_iff_mem_approxManifold
    {X Z : Type*} [AddCommGroup X] {P : X → Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) (x : X) :
    transverseError P Φ x = 0 ↔ x ∈ approxManifold Φ := by
  rw [transverseError_apply, sub_eq_zero, eq_comm, ← manifoldProj_apply P Φ x,
    ← hPΦ.mem_approxManifold_iff_manifoldProj_eq_self]

end ErrorDecomposition

/-! ### 4. Oblique Projection $Q(\zeta)$ onto $\ker P$ along $\mathrm{range}\, D\Phi(\zeta)$ -/

section ObliqueProjection

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The **oblique projection** $Q(\zeta) := I - D\Phi(\zeta) P : X \toL[\mathbb{R}] X$ onto
$\ker P$ along the tangent space $\mathrm{range}\, D\Phi(\zeta)$ of the approximation manifold. -/
noncomputable def obliqueProj (P : X →L[ℝ] Z) (Φ : Z → X) (ζ : Z) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (fderiv ℝ Φ ζ).comp P

/-- Definitional unfolding of `obliqueProj`. -/
theorem obliqueProj_def (P : X →L[ℝ] Z) (Φ : Z → X) (ζ : Z) :
    obliqueProj P Φ ζ = ContinuousLinearMap.id ℝ X - (fderiv ℝ Φ ζ).comp P := rfl

@[simp, grind =]
theorem obliqueProj_apply (P : X →L[ℝ] Z) (Φ : Z → X) (ζ : Z) (v : X) :
    obliqueProj P Φ ζ v = v - fderiv ℝ Φ ζ (P v) := rfl

/-- Differentiating the left-inverse relation $P(\Phi(\zeta)) = \zeta$ yields
$P \circ D\Phi(\zeta) = \mathrm{id}_Z$. -/
theorem IsLeftInverseLifting.comp_fderiv_eq_id {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) :
    P.comp (fderiv ℝ Φ ζ) = ContinuousLinearMap.id ℝ Z := by
  have hcomp : HasFDerivAt (P ∘ Φ) (P.comp (fderiv ℝ Φ ζ)) ζ :=
    P.hasFDerivAt.comp ζ hΦ.hasFDerivAt
  have hid : P ∘ Φ = id := funext hPΦ
  rw [hid] at hcomp
  exact hcomp.unique (hasFDerivAt_id ζ)

/-- Pointwise differential left-inverse identity $P(D\Phi(\zeta) w) = w$. -/
theorem IsLeftInverseLifting.proj_fderiv_apply {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) (w : Z) :
    P (fderiv ℝ Φ ζ w) = w := by
  simpa using DFunLike.congr_fun (hPΦ.comp_fderiv_eq_id hΦ) w

/-- Under $P \circ \Phi = \mathrm{id}_Z$, $P \circ Q(\zeta) = 0$. -/
theorem IsLeftInverseLifting.comp_obliqueProj_eq_zero {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) :
    P.comp (obliqueProj P Φ ζ) = 0 := by
  ext v
  simp [hPΦ.proj_fderiv_apply hΦ]

/-- Pointwise annihilation $P(Q(\zeta) v) = 0$ under $P \circ \Phi = \mathrm{id}_Z$. -/
theorem IsLeftInverseLifting.proj_obliqueProj_apply {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) (v : X) :
    P (obliqueProj P Φ ζ v) = 0 := by
  simpa using DFunLike.congr_fun (hPΦ.comp_obliqueProj_eq_zero hΦ) v

/-- Under $P \circ \Phi = \mathrm{id}_Z$, $Q(\zeta) \circ D\Phi(\zeta) = 0$. -/
theorem IsLeftInverseLifting.obliqueProj_comp_fderiv_eq_zero {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) :
    (obliqueProj P Φ ζ).comp (fderiv ℝ Φ ζ) = 0 := by
  ext w
  simp [hPΦ.proj_fderiv_apply hΦ]

/-- Pointwise tangent-space annihilation $Q(\zeta)(D\Phi(\zeta) w) = 0$. -/
theorem IsLeftInverseLifting.obliqueProj_fderiv_apply {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) (w : Z) :
    obliqueProj P Φ ζ (fderiv ℝ Φ ζ w) = 0 := by
  simpa using DFunLike.congr_fun (hPΦ.obliqueProj_comp_fderiv_eq_zero hΦ) w

/-- Under $P \circ \Phi = \mathrm{id}_Z$, $Q(\zeta)$ is idempotent:
$Q(\zeta) \circ Q(\zeta) = Q(\zeta)$. -/
theorem IsLeftInverseLifting.obliqueProj_idem {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) :
    (obliqueProj P Φ ζ).comp (obliqueProj P Φ ζ) = obliqueProj P Φ ζ := by
  ext v
  simp [hPΦ.proj_fderiv_apply hΦ]

/-- Pointwise idempotence $Q(\zeta)(Q(\zeta) v) = Q(\zeta) v$. -/
theorem IsLeftInverseLifting.obliqueProj_obliqueProj_apply {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) (v : X) :
    obliqueProj P Φ ζ (obliqueProj P Φ ζ v) = obliqueProj P Φ ζ v := by
  simpa using DFunLike.congr_fun (hPΦ.obliqueProj_idem hΦ) v

/-- The oblique projection $Q(\zeta)$ fixes every vector $v \in \ker P$ ($P v = 0 \implies
Q(\zeta) v = v$). -/
theorem obliqueProj_eq_self_of_mem_ker (P : X →L[ℝ] Z) (Φ : Z → X) (ζ : Z)
    {v : X} (hv : P v = 0) :
    obliqueProj P Φ ζ v = v := by
  simp [hv]

/-- Under $P \circ \Phi = \mathrm{id}_Z$, $\mathrm{range}\, Q(\zeta) = \ker P$. -/
theorem IsLeftInverseLifting.range_obliqueProj_eq_ker {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) :
    LinearMap.range (obliqueProj P Φ ζ : X →ₗ[ℝ] X) = LinearMap.ker (P : X →ₗ[ℝ] Z) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨u, rfl⟩
    exact hPΦ.proj_obliqueProj_apply hΦ u
  · intro hv
    exact ⟨v, by simp [hv]⟩

/-- Under $P \circ \Phi = \mathrm{id}_Z$, $\ker Q(\zeta) = \mathrm{range}\, D\Phi(\zeta)$. -/
theorem IsLeftInverseLifting.ker_obliqueProj_eq_range_fderiv {P : X →L[ℝ] Z} {Φ : Z → X}
    (hPΦ : IsLeftInverseLifting P Φ) {ζ : Z} (hΦ : DifferentiableAt ℝ Φ ζ) :
    LinearMap.ker (obliqueProj P Φ ζ : X →ₗ[ℝ] X) =
      LinearMap.range (fderiv ℝ Φ ζ : Z →ₗ[ℝ] X) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · intro hv
    rw [obliqueProj_apply, sub_eq_zero] at hv
    exact ⟨P v, hv.symm⟩
  · rintro ⟨w, rfl⟩
    exact hPΦ.obliqueProj_fderiv_apply hΦ w

/-- For a continuous linear lifting $\Phi(z) = V z$, the oblique projection
$Q(\zeta) = I - V P$ is independent of $\zeta$. -/
theorem obliqueProj_of_linear (P : X →L[ℝ] Z) (V : Z →L[ℝ] X) (ζ : Z) :
    obliqueProj P V ζ = ContinuousLinearMap.id ℝ X - V.comp P := by
  rw [obliqueProj_def, V.fderiv]

/-- Chain-rule derivative of the transverse error $e_\perp(\tau) = x(\tau) - \Phi(P x(\tau))$
within a set $s$: $\dot{e}_\perp = \dot{x} - D\Phi(P x) P \dot{x} = Q(P x)\dot{x}$. -/
theorem hasDerivWithinAt_transverseError (P : X →L[ℝ] Z) (Φ : Z → X)
    {x : ℝ → X} {x' : X} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (hΦ : DifferentiableAt ℝ Φ (P (x t))) :
    HasDerivWithinAt (fun τ ↦ transverseError P Φ (x τ))
      (obliqueProj P Φ (P (x t)) x') s t := by
  have hPx : HasDerivWithinAt (fun τ ↦ P (x τ)) (P x') s t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t hx
  have hΦPx : HasDerivWithinAt (fun τ ↦ Φ (P (x τ))) (fderiv ℝ Φ (P (x t)) (P x')) s t :=
    hΦ.hasFDerivAt.comp_hasDerivWithinAt t hPx
  exact hx.sub hΦPx

/-- Two-sided derivative of the transverse error $e_\perp(\tau) = x(\tau) - \Phi(P x(\tau))$:
$\dot{e}_\perp = Q(P x)\dot{x}$. -/
theorem hasDerivAt_transverseError (P : X →L[ℝ] Z) (Φ : Z → X)
    {x : ℝ → X} {x' : X} {t : ℝ}
    (hx : HasDerivAt x x' t) (hΦ : DifferentiableAt ℝ Φ (P (x t))) :
    HasDerivAt (fun τ ↦ transverseError P Φ (x τ))
      (obliqueProj P Φ (P (x t)) x') t := by
  have hPx : HasDerivAt (fun τ ↦ P (x τ)) (P x') t :=
    P.hasFDerivAt.comp_hasDerivAt t hx
  have hΦPx : HasDerivAt (fun τ ↦ Φ (P (x τ))) (fderiv ℝ Φ (P (x t)) (P x')) t :=
    hΦ.hasFDerivAt.comp_hasDerivAt t hPx
  exact hx.sub hΦPx

end ObliqueProjection

/-! ### 5. Exact Coupled Error Dynamics and On-Manifold Residuals -/

section ExactCoupledErrorDynamics

/-- Disturbance-free **tangential error drift**
$g_\parallel(z, u, e_\parallel, e_\perp) := P F(\Phi(z + e_\parallel) + e_\perp, u) - R(z, u)$. -/
def tangentialDrift {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) : Z :=
  P (F (Φ (z + ePar) + ePerp) u) - R z u

/-- Definitional unfolding of `tangentialDrift`. -/
theorem tangentialDrift_def {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) :
    tangentialDrift P Φ F R z u ePar ePerp = P (F (Φ (z + ePar) + ePerp) u) - R z u := rfl

@[simp, grind =]
theorem tangentialDrift_apply {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) :
    tangentialDrift P Φ F R z u ePar ePerp = P (F (Φ (z + ePar) + ePerp) u) - R z u := rfl

/-- Disturbance-free **transverse error drift**
$g_\perp(z, u, e_\parallel, e_\perp) := Q(z + e_\parallel) F(\Phi(z + e_\parallel) + e_\perp,
u)$. -/
noncomputable def transverseDrift {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) : X :=
  obliqueProj P Φ (z + ePar) (F (Φ (z + ePar) + ePerp) u)

/-- Definitional unfolding of `transverseDrift`. -/
theorem transverseDrift_def {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) :
    transverseDrift P Φ F z u ePar ePerp =
      obliqueProj P Φ (z + ePar) (F (Φ (z + ePar) + ePerp) u) := rfl

@[simp, grind =]
theorem transverseDrift_apply {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    (z : Z) (u : U) (ePar : Z) (ePerp : X) :
    transverseDrift P Φ F z u ePar ePerp =
      obliqueProj P Φ (z + ePar) (F (Φ (z + ePar) + ePerp) u) := rfl

/-- The **tangential residual** $g_\parallel(z, u, 0, 0)$ measuring how closely the ROM dynamics
$R(z, u)$ reproduce the projected on-manifold FOM flow $P F(\Phi(z), u)$. -/
def tangentialResidual {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z) (z : Z) (u : U) : Z :=
  tangentialDrift P Φ F R z u 0 0

/-- Definitional unfolding of `tangentialResidual`. -/
theorem tangentialResidual_def {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z) (z : Z) (u : U) :
    tangentialResidual P Φ F R z u = tangentialDrift P Φ F R z u 0 0 := rfl

/-- The **transverse residual** $g_\perp(z, u, 0, 0)$ measuring the rate at which the on-manifold
FOM flow leaves the approximation manifold $\Phi(Z)$. -/
noncomputable def transverseResidual {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (z : Z) (u : U) : X :=
  transverseDrift P Φ F z u 0 0

/-- Definitional unfolding of `transverseResidual`. -/
theorem transverseResidual_def {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (z : Z) (u : U) :
    transverseResidual P Φ F z u = transverseDrift P Φ F z u 0 0 := rfl

/-- Explicit formula $g_\parallel(z, u, 0, 0) = P F(\Phi(z), u) - R(z, u)$ for the tangential
residual. -/
@[simp, grind =]
theorem tangentialResidual_eq {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z) (z : Z) (u : U) :
    tangentialResidual P Φ F R z u = P (F (Φ z) u) - R z u := by
  simp [tangentialResidual_def]

/-- Explicit formula $g_\perp(z, u, 0, 0) = Q(z) F(\Phi(z), u)$ for the transverse residual. -/
@[simp, grind =]
theorem transverseResidual_eq {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (z : Z) (u : U) :
    transverseResidual P Φ F z u = obliqueProj P Φ z (F (Φ z) u) := by
  simp [transverseResidual_def]

/-- When the ROM dynamics are projected directly from the FOM as $R(z, u) = P F(\Phi(z), u)$, the
tangential residual $g_\parallel(z, u, 0, 0)$ vanishes. -/
theorem tangentialResidual_eq_zero_of_projected {X Z U : Type*} [AddCommGroup X] [AddCommGroup Z]
    (P : X → Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z) (z : Z) (u : U)
    (hR : R z u = P (F (Φ z) u)) :
    tangentialResidual P Φ F R z u = 0 := by
  rw [tangentialResidual_eq, hR, sub_self]

/-- **Exact tangential error dynamics**: along any full-order trajectory with derivative
$\dot{x}(t) = F(x(t), u(t)) + d(t)$ and reduced-order trajectory with derivative
$\dot{z}(t) = R(z(t), u(t))$, the tangential error $e_\parallel(\tau) = P x(\tau) - z(\tau)$
satisfies $\dot{e}_\parallel(t) = g_\parallel(z(t), u(t), e_\parallel(t), e_\perp(t)) + P d(t)$. -/
theorem hasDerivWithinAt_tangentialError_exact {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) (R : Z → U → Z)
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (F (x t) (u t) + d t) s t)
    (hz : HasDerivWithinAt z (R (z t) (u t)) s t) :
    HasDerivWithinAt (fun τ ↦ tangentialError P (x τ) (z τ))
      (tangentialDrift P Φ F R (z t) (u t)
        (tangentialError P (x t) (z t)) (transverseError P Φ (x t)) + P (d t)) s t := by
  have hPx : HasDerivWithinAt (fun τ ↦ P (x τ)) (P (F (x t) (u t) + d t)) s t :=
    P.hasFDerivAt.comp_hasDerivWithinAt t hx
  refine (hPx.sub hz).congr_deriv ?_
  rw [map_add, tangentialDrift_apply, ← exact_state_decomposition P Φ (x t) (z t),
    sub_add_eq_add_sub]

/-- **Exact transverse error dynamics**: along any full-order trajectory with derivative
$\dot{x}(t) = F(x(t), u(t)) + d(t)$ and lifting $\Phi$ differentiable at $P(x(t))$, the transverse
error $e_\perp(\tau) = x(\tau) - \Phi(P x(\tau))$ satisfies $\dot{e}_\perp(t) =
g_\perp(z(t), u(t), e_\parallel(t), e_\perp(t)) + Q(z(t) + e_\parallel(t)) d(t)$. -/
theorem hasDerivWithinAt_transverseError_exact {X Z U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X)
    {x : ℝ → X} (z : ℝ → Z) {u : ℝ → U} {d : ℝ → X} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (F (x t) (u t) + d t) s t)
    (hΦ : DifferentiableAt ℝ Φ (P (x t))) :
    HasDerivWithinAt (fun τ ↦ transverseError P Φ (x τ))
      (transverseDrift P Φ F (z t) (u t)
        (tangentialError P (x t) (z t)) (transverseError P Φ (x t)) +
        obliqueProj P Φ (z t + tangentialError P (x t) (z t)) (d t)) s t := by
  refine (hasDerivWithinAt_transverseError P Φ hx hΦ).congr_deriv ?_
  rw [map_add, transverseDrift_apply, ← exact_state_decomposition P Φ (x t) (z t),
    add_tangentialError]

end ExactCoupledErrorDynamics


end Papers.arxiv_2610_19250

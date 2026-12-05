module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Rivas, "Physical properties of
   elementary particles: Inertia and Interaction", arXiv:2603.08456 (v1),
   https://arxiv.org/abs/2603.08456. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Homogeneous
public import Papers.arxiv_2603_08456.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reparametrization-Invariant Interaction Lagrangian and Velocity Homogeneity

Formalizes Section 3 (`\label{inter}`, `inertia2.tex:205-274`) of Martín Rivas, *Physical
properties of elementary particles: Inertia and Interaction* (`arXiv:2603.08456v1`).

## Main declarations
- `Papers.«arxiv-2603.08456».reparamInteractionLagrangian`: reparametrization-invariant
  interaction Lagrangian $\widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}}) =
  \dot{t}\, L_I(t, \mathbf{r}, \dot{\mathbf{r}} / \dot{t})$.
- `Papers.«arxiv-2603.08456».isPositivelyHomogeneous_reparamInteractionLagrangian`: positive
  homogeneity of degree $1$ of $\widetilde{L}_I$ in $(\dot{t}, \dot{\mathbf{r}})$.
- `Papers.«arxiv-2603.08456».euler_relation_reparamInteractionLagrangian` and
  `Papers.«arxiv-2603.08456».interactionLagrangian_euler_decomp`: Euler's homogeneous function
  relation and the four-potential decomposition $L_I = A_0 + \mathbf{u} \cdot \mathbf{A}$.
- `Papers.«arxiv-2603.08456».vectorPotential_eq_partial_vel` and
  `Papers.«arxiv-2603.08456».scalarPotential_eq_sub_dot`: expressions $A_j = \partial L_I /
  \partial u_j$ and $A_0 = L_I - \mathbf{A} \cdot \mathbf{u}$.
- `Papers.«arxiv-2603.08456».partial_scalarPotential_eq_of_decomp`,
  `Papers.«arxiv-2603.08456».partial_scalarPotential_eq_of_mixed`, and
  `Papers.«arxiv-2603.08456».curl_orthogonality_of_potential`: velocity gradient equations and
  curl-orthogonality condition
  $(\partial A_j / \partial u_k - \partial A_k / \partial u_j) u_k = 0$.
- `Papers.«arxiv-2603.08456».radialVectorPotential_curlOrthogonality`,
  `Papers.«arxiv-2603.08456».crossVectorPotential_curlOrthogonality_eq`, and
  `Papers.«arxiv-2603.08456».crossVectorPotential_curlOrthogonality_counterexample`: analysis of
  the linear examples $\mathbf{A} = f\mathbf{u}$ and $\mathbf{A} = \mathbf{g} \times \mathbf{u}$,
  including the counterexample showing that $\mathbf{A} = \mathbf{g} \times \mathbf{u}$ violates
  curl-orthogonality whenever $\mathbf{g} \times \mathbf{u} \neq \mathbf{0}$.
- `Papers.«arxiv-2603.08456».vectorPotential_zeroDegreeHomogeneous` and
  `Papers.«arxiv-2603.08456».vectorPotential_eq_unitDirection`: zero-degree positive homogeneity
  of $\mathbf{A}(\mathbf{u})$ when $A_0$ is velocity-independent, implying dependence solely on
  the unit direction $\mathbf{u} / \|\mathbf{u}\|$.

## Source correspondence
- `inertia2.tex:212-218`: `reparamInteractionLagrangian` and
  `isPositivelyHomogeneous_reparamInteractionLagrangian`.
- `inertia2.tex:220-228` (`\label{LI}`): `euler_relation_reparamInteractionLagrangian` and
  `interactionLagrangian_euler_decomp`.
- `inertia2.tex:231` (`\label{a0ak}`): mixed partial symmetry hypothesis in
  `partial_scalarPotential_eq_of_mixed`.
- `inertia2.tex:238-248` (`\label{deLA3}`): `vectorPotential_eq_partial_vel` and
  `scalarPotential_eq_sub_dot`.
- `inertia2.tex:251-261` (`\label{a0uk1}`, `\label{a0uk2}`):
  `partial_scalarPotential_eq_of_decomp` and `partial_scalarPotential_eq_of_mixed`.
- `inertia2.tex:268` (`\label{ajk}`): `curl_orthogonality_of_potential`.
- `inertia2.tex:271`: `radialVectorPotential_curlOrthogonality`,
  `crossVectorPotential_dot_self_eq_zero`, `crossVectorPotential_curlOrthogonality_eq`, and
  `crossVectorPotential_curlOrthogonality_counterexample`.
- `inertia2.tex:273`: `vectorPotential_zeroDegreeHomogeneous` and
  `vectorPotential_eq_unitDirection`.

## Formalization notes
- In `inertia2.tex:271`, it is stated that both $\mathbf{A} = f(t, \mathbf{r})\mathbf{u}$ and
  $\mathbf{A} = \mathbf{g}(t, \mathbf{r}) \times \mathbf{u}$ satisfy equation `\eqref{ajk}`.
  While $\mathbf{A} = f\mathbf{u}$ indeed has symmetric Jacobian and satisfies `\eqref{ajk}`, for
  $\mathbf{A} = \mathbf{g} \times \mathbf{u}$ the left-hand side of `\eqref{ajk}` evaluates to
  $2(\mathbf{g} \times \mathbf{u})$, which is nonzero whenever $\mathbf{g} \times \mathbf{u} \neq
  \mathbf{0}$ (formalized in `crossVectorPotential_curlOrthogonality_eq` and
  `crossVectorPotential_curlOrthogonality_counterexample`).
-/

public section

namespace Papers.arxiv_2603_08456

open Matrix MeasureTheory

/-! ### 1. Reparametrization-Invariant Interaction Lagrangian and Euler Decomposition -/

/-- Reparametrization-invariant interaction Lagrangian
$\widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}}) =
\dot{t}\, L_I(t, \mathbf{r}, \dot{\mathbf{r}} / \dot{t})$ (`inertia2.tex:212-218`). -/
noncomputable def reparamInteractionLagrangian (L_I : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (r : Vec3)
    (tDot : ℝ) (rDot : Vec3) : ℝ :=
  tDot * L_I t r (tDot⁻¹ • rDot)

theorem reparamInteractionLagrangian_def (L_I : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (r : Vec3)
    (tDot : ℝ) (rDot : Vec3) :
    reparamInteractionLagrangian L_I t r tDot rDot = tDot * L_I t r (tDot⁻¹ • rDot) := by
  unfold reparamInteractionLagrangian; rfl

/-- Positive scaling of $\widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}})$ for
$\lambda > 0$:
$\widetilde{L}_I(t, \mathbf{r}, \lambda \dot{t}, \lambda \dot{\mathbf{r}}) =
\lambda \widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}})$ (`inertia2.tex:218`). -/
theorem reparamInteractionLagrangian_smul (L_I : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (r : Vec3)
    (tDot : ℝ) {lam : ℝ} (hlam : 0 < lam) (rDot : Vec3) :
    reparamInteractionLagrangian L_I t r (lam * tDot) (lam • rDot) =
      lam * reparamInteractionLagrangian L_I t r tDot rDot := by
  rw [reparamInteractionLagrangian_def, reparamInteractionLagrangian_def]
  have hvel : (lam * tDot)⁻¹ • (lam • rDot) = tDot⁻¹ • rDot := by
    rw [smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hlam.ne', mul_one]
  rw [hvel, mul_assoc]

/-- The reparametrization-invariant interaction Lagrangian
$(\dot{t}, \dot{\mathbf{r}}) \mapsto \widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}})$
is positively homogeneous of degree $1$ on $\mathbb{R} \times \mathbb{R}^3$
(`inertia2.tex:218`). -/
theorem isPositivelyHomogeneous_reparamInteractionLagrangian
    (L_I : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (r : Vec3) :
    IsPositivelyHomogeneous 1
      (fun p : ℝ × Vec3 ↦ reparamInteractionLagrangian L_I t r p.1 p.2) := by
  intro lam hlam p
  rcases p with ⟨tDot, rDot⟩
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.rpow_one]
  exact reparamInteractionLagrangian_smul L_I t r tDot hlam rDot

private lemma prod_vec3_decompose (tDot : ℝ) (rDot : Vec3) :
    (tDot, rDot) = tDot • ((1 : ℝ), (0 : Vec3)) +
      ∑ j : Fin 3, rDot j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
  ext
  · simp [Fin.sum_univ_three]
  · rename_i i
    fin_cases i <;> simp [Fin.sum_univ_three]

private lemma vec3_decompose (u : Vec3) :
    u = ∑ j : Fin 3, u j • Pi.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

/-- Euler's homogeneous function relation for $\widetilde{L}_I$ (`inertia2.tex:220`): if
$f' : \mathbb{R} \times \mathbb{R}^3 \to_L \mathbb{R}$ is the Fréchet derivative of
$\widetilde{L}_I(t, \mathbf{r}, \cdot, \cdot)$ at $(\dot{t}, \dot{\mathbf{r}})$ with partial
derivatives $A_0 = f'(1, \mathbf{0})$ and $A_j = f'(0, \mathbf{e}_j)$, then
$A_0 \dot{t} + \mathbf{A} \cdot \dot{\mathbf{r}} =
\widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}})$. -/
theorem euler_relation_reparamInteractionLagrangian
    {L_I : ℝ → Vec3 → Vec3 → ℝ} {t tDot : ℝ} {r rDot A : Vec3} {A₀ : ℝ}
    {f' : (ℝ × Vec3) →L[ℝ] ℝ}
    (hf' : HasFDerivAt
      (fun p : ℝ × Vec3 ↦ reparamInteractionLagrangian L_I t r p.1 p.2) f' (tDot, rDot))
    (hA₀ : A₀ = f' (1, 0))
    (hA : ∀ j : Fin 3, A j = f' (0, Pi.single j 1)) :
    A₀ * tDot + A ⬝ᵥ rDot = reparamInteractionLagrangian L_I t r tDot rDot := by
  have heuler : f' (tDot, rDot) = reparamInteractionLagrangian L_I t r tDot rDot := by
    simpa [one_mul] using
      (isPositivelyHomogeneous_reparamInteractionLagrangian L_I t r).hasFDerivAt_apply_self hf'
  have hlin : f' (tDot, rDot) = A₀ * tDot + A ⬝ᵥ rDot := by
    conv_lhs => rw [prod_vec3_decompose tDot rDot]
    rw [map_add, map_smul, map_sum]
    simp only [smul_eq_mul, map_smul, ← hA₀, ← hA, dotProduct, Fin.sum_univ_three]
    ring
  exact hlin.symm.trans heuler

/-- Decomposition of the temporal interaction Lagrangian (`inertia2.tex:220-228`, equation
`\label{LI}`): from Euler's relation $A_0 \dot{t} + \mathbf{A} \cdot \dot{\mathbf{r}} =
\widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}})$ with $\dot{t} \neq 0$ and
$\mathbf{u} = \dot{t}^{-1} \dot{\mathbf{r}}$, one obtains
$L_I(t, \mathbf{r}, \mathbf{u}) = A_0 + \mathbf{u} \cdot \mathbf{A}$. -/
theorem interactionLagrangian_euler_decomp
    {L_I : ℝ → Vec3 → Vec3 → ℝ} {t tDot : ℝ} {r rDot A : Vec3} {A₀ : ℝ}
    (htDot : tDot ≠ 0)
    (hEuler : A₀ * tDot + A ⬝ᵥ rDot = reparamInteractionLagrangian L_I t r tDot rDot) :
    L_I t r (tDot⁻¹ • rDot) = A₀ + (tDot⁻¹ • rDot) ⬝ᵥ A := by
  rw [reparamInteractionLagrangian_def] at hEuler
  apply mul_left_cancel₀ htDot
  have hdot : tDot * ((tDot⁻¹ • rDot) ⬝ᵥ A) = A ⬝ᵥ rDot := by
    rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ htDot, one_mul,
      dotProduct_comm]
  linarith [hEuler, hdot]

/-! ### 2. Partial Derivatives of $\widetilde{L}_I$ and Potential Relations -/

/-- Expression of the vector potential as the velocity gradient of $L_I$ (`inertia2.tex:238-241`,
equation `\label{deLA3}`): differentiating
$\widetilde{L}_I(t, \mathbf{r}, \dot{t}, \dot{\mathbf{r}}) =
\dot{t}\, L_I(t, \mathbf{r}, \dot{t}^{-1} \dot{\mathbf{r}})$ with respect to $\dot{r}_j$ at
$\dot{t} \neq 0$ yields $A_j = \partial L_I / \partial u_j(t, \mathbf{r}, \mathbf{u})$. -/
theorem vectorPotential_eq_partial_vel
    {L_I : ℝ → Vec3 → Vec3 → ℝ} {t tDot : ℝ} {r rDot : Vec3} {dLdu : Vec3 →L[ℝ] ℝ}
    (htDot : tDot ≠ 0)
    (hL : HasFDerivAt (L_I t r) dLdu (tDot⁻¹ • rDot))
    (j : Fin 3) {Aj : ℝ}
    (hAj : HasDerivAt
      (fun s : ℝ ↦ reparamInteractionLagrangian L_I t r tDot (rDot + s • Pi.single j 1))
      Aj 0) :
    Aj = dLdu (Pi.single j 1) := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ tDot⁻¹ • rDot + s • (tDot⁻¹ • Pi.single j 1))
      (tDot⁻¹ • Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (tDot⁻¹ • Pi.single j 1)).const_add
      (tDot⁻¹ • rDot)
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ L_I t r (tDot⁻¹ • rDot + s • (tDot⁻¹ • Pi.single j 1)))
      (dLdu (tDot⁻¹ • Pi.single j 1)) 0 := by
    have h0 : tDot⁻¹ • rDot + (0 : ℝ) • (tDot⁻¹ • Pi.single j 1) = tDot⁻¹ • rDot := by simp
    exact (h0 ▸ hL).comp_hasDerivAt (0 : ℝ) hcurve
  have hmul : HasDerivAt
      (fun s : ℝ ↦ reparamInteractionLagrangian L_I t r tDot (rDot + s • Pi.single j 1))
      (tDot * dLdu (tDot⁻¹ • Pi.single j 1)) 0 := by
    have hfun : (fun s : ℝ ↦ reparamInteractionLagrangian L_I t r tDot (rDot + s • Pi.single j 1)) =
        fun s : ℝ ↦ tDot * L_I t r (tDot⁻¹ • rDot + s • (tDot⁻¹ • Pi.single j 1)) := by
      ext s
      rw [reparamInteractionLagrangian_def, smul_add, smul_comm]
    rw [hfun]
    exact hcomp.const_mul tDot
  rw [hAj.unique hmul, map_smul, smul_eq_mul, mul_inv_cancel_left₀ htDot]

/-- Expression of the scalar potential $A_0 = \partial \widetilde{L}_I / \partial \dot{t} =
L_I(t, \mathbf{r}, \mathbf{u}) - \mathbf{A} \cdot \mathbf{u}$ (`inertia2.tex:244-248`). -/
theorem scalarPotential_eq_sub_dot
    {L_I : ℝ → Vec3 → Vec3 → ℝ} {t tDot : ℝ} {r rDot A : Vec3} {dLdu : Vec3 →L[ℝ] ℝ}
    (htDot : tDot ≠ 0)
    (hL : HasFDerivAt (L_I t r) dLdu (tDot⁻¹ • rDot))
    (hA : ∀ j : Fin 3, A j = dLdu (Pi.single j 1)) {A₀ : ℝ}
    (hA₀ : HasDerivAt (fun τ : ℝ ↦ reparamInteractionLagrangian L_I t r τ rDot) A₀ tDot) :
    A₀ = L_I t r (tDot⁻¹ • rDot) - A ⬝ᵥ (tDot⁻¹ • rDot) := by
  have hcurve : HasDerivAt (fun τ : ℝ ↦ τ⁻¹ • rDot) (-(tDot ^ 2)⁻¹ • rDot) tDot :=
    (hasDerivAt_inv htDot).smul_const rDot
  have hcomp : HasDerivAt (fun τ : ℝ ↦ L_I t r (τ⁻¹ • rDot))
      (dLdu (-(tDot ^ 2)⁻¹ • rDot)) tDot :=
    hL.comp_hasDerivAt tDot hcurve
  have hprod : HasDerivAt (fun τ : ℝ ↦ reparamInteractionLagrangian L_I t r τ rDot)
      (1 * L_I t r (tDot⁻¹ • rDot) + tDot * dLdu (-(tDot ^ 2)⁻¹ • rDot)) tDot := by
    have hfun : (fun τ : ℝ ↦ reparamInteractionLagrangian L_I t r τ rDot) =
        fun τ : ℝ ↦ τ * L_I t r (τ⁻¹ • rDot) := by
      ext τ; exact reparamInteractionLagrangian_def L_I t r τ rDot
    rw [hfun]
    exact (hasDerivAt_id tDot).mul hcomp
  rw [hA₀.unique hprod]
  have hdL : dLdu rDot = A ⬝ᵥ rDot := by
    conv_lhs => rw [vec3_decompose rDot]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, ← hA, dotProduct, Fin.sum_univ_three]
    ring
  rw [map_smul, smul_eq_mul, hdL, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  field_simp [htDot]
  ring

/-! ### 3. Velocity Gradient Identities and Curl-Orthogonality -/

/-- First velocity-gradient formula for $A_0$ (`inertia2.tex:251`, equation `\label{a0uk1}`):
differentiating $A_0(\mathbf{u}) = L_I(\mathbf{u}) - \sum_k A_k(\mathbf{u}) u_k$ with respect to
$u_j$ using $\partial L_I / \partial u_j = A_j(\mathbf{u})$ yields
$\partial A_0 / \partial u_j = -\sum_{k=0}^2 (\partial A_k / \partial u_j)\, u_k$. -/
theorem partial_scalarPotential_eq_of_decomp
    {L_I : Vec3 → ℝ} {A : Fin 3 → Vec3 → ℝ} {A₀ : Vec3 → ℝ} {u : Vec3}
    {dLdu dA₀ : Vec3 →L[ℝ] ℝ} {dA_fderiv : Fin 3 → Vec3 →L[ℝ] ℝ}
    {dA : Fin 3 → Fin 3 → ℝ}
    (hdecomp : ∀ v : Vec3, A₀ v = L_I v - ∑ k : Fin 3, A k v * v k)
    (hL : HasFDerivAt L_I dLdu u)
    (hA₀ : HasFDerivAt A₀ dA₀ u)
    (hA : ∀ k : Fin 3, HasFDerivAt (A k) (dA_fderiv k) u)
    (hdL : ∀ j : Fin 3, dLdu (Pi.single j 1) = A j u)
    (hdA : ∀ j k : Fin 3, dA j k = dA_fderiv j (Pi.single k 1))
    (j : Fin 3) :
    dA₀ (Pi.single j 1) = -∑ k : Fin 3, dA k j * u k := by
  have hterm : ∀ k : Fin 3, HasFDerivAt (fun v : Vec3 ↦ A k v * v k)
      (u k • dA_fderiv k + A k u • ContinuousLinearMap.proj k) u := by
    intro k
    rw [add_comm]
    exact (hA k).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt
  have hsum : HasFDerivAt (fun v : Vec3 ↦ ∑ k : Fin 3, A k v * v k)
      (∑ k : Fin 3, (u k • dA_fderiv k + A k u • ContinuousLinearMap.proj k)) u :=
    HasFDerivAt.fun_sum fun k _ ↦ hterm k
  have hsub : HasFDerivAt A₀
      (dLdu - ∑ k : Fin 3, (u k • dA_fderiv k + A k u • ContinuousLinearMap.proj k)) u := by
    have hfun : A₀ = fun v : Vec3 ↦ L_I v - ∑ k : Fin 3, A k v * v k := funext hdecomp
    rw [hfun]
    exact hL.sub hsum
  rw [hA₀.unique hsub]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, hdL, ← hdA, Fin.sum_univ_three, Pi.single_apply]
  fin_cases j <;> simp <;> ring

/-- Second velocity-gradient formula for $A_0$ (`inertia2.tex:256-261`, equation `\label{a0uk2}`):
from equality of mixed partial derivatives
$\partial A_0(\dot{t}^{-1} \dot{\mathbf{r}}) / \partial \dot{r}_j =
\partial A_j(\dot{t}^{-1} \dot{\mathbf{r}}) / \partial \dot{t}$ (`\label{a0ak}`) at
$\dot{t} \neq 0$, one obtains
$\partial A_0 / \partial u_j = -\sum_{k=0}^2 (\partial A_j / \partial u_k)\, u_k$. -/
theorem partial_scalarPotential_eq_of_mixed
    {A : Fin 3 → Vec3 → ℝ} {A₀ : Vec3 → ℝ} {tDot : ℝ} {rDot : Vec3}
    {dA₀ : Vec3 →L[ℝ] ℝ} {dA_fderiv : Fin 3 → Vec3 →L[ℝ] ℝ}
    {dA : Fin 3 → Fin 3 → ℝ}
    (htDot : tDot ≠ 0)
    (hA₀ : HasFDerivAt A₀ dA₀ (tDot⁻¹ • rDot))
    (hA : ∀ j : Fin 3, HasFDerivAt (A j) (dA_fderiv j) (tDot⁻¹ • rDot))
    (hdA : ∀ j k : Fin 3, dA j k = dA_fderiv j (Pi.single k 1))
    (j : Fin 3)
    (hmixed :
      deriv (fun s : ℝ ↦ A₀ (tDot⁻¹ • (rDot + s • Pi.single j 1))) 0 =
        deriv (fun τ : ℝ ↦ A j (τ⁻¹ • rDot)) tDot) :
    dA₀ (Pi.single j 1) = -∑ k : Fin 3, dA j k * (tDot⁻¹ • rDot) k := by
  have h1 : HasDerivAt (fun s : ℝ ↦ A₀ (tDot⁻¹ • (rDot + s • Pi.single j 1)))
      (tDot⁻¹ * dA₀ (Pi.single j 1)) 0 := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ tDot⁻¹ • rDot + s • (tDot⁻¹ • Pi.single j 1))
        (tDot⁻¹ • Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (tDot⁻¹ • Pi.single j 1)).const_add
        (tDot⁻¹ • rDot)
    have hcomp : HasDerivAt (fun s : ℝ ↦ A₀ (tDot⁻¹ • rDot + s • (tDot⁻¹ • Pi.single j 1)))
        (dA₀ (tDot⁻¹ • Pi.single j 1)) 0 := by
      have h0 : tDot⁻¹ • rDot + (0 : ℝ) • (tDot⁻¹ • Pi.single j 1) = tDot⁻¹ • rDot := by simp
      exact (h0 ▸ hA₀).comp_hasDerivAt (0 : ℝ) hcurve
    have hfun : (fun s : ℝ ↦ A₀ (tDot⁻¹ • (rDot + s • Pi.single j 1))) =
        fun s : ℝ ↦ A₀ (tDot⁻¹ • rDot + s • (tDot⁻¹ • Pi.single j 1)) := by
      ext s; rw [smul_add, smul_comm]
    rw [hfun]
    simpa [map_smul, smul_eq_mul] using hcomp
  have h2 : HasDerivAt (fun τ : ℝ ↦ A j (τ⁻¹ • rDot))
      (-(tDot ^ 2)⁻¹ * ∑ k : Fin 3, dA j k * rDot k) tDot := by
    have hcomp : HasDerivAt (fun τ : ℝ ↦ A j (τ⁻¹ • rDot))
        (dA_fderiv j (-(tDot ^ 2)⁻¹ • rDot)) tDot :=
      (hA j).comp_hasDerivAt tDot ((hasDerivAt_inv htDot).smul_const rDot)
    have hd : dA_fderiv j (-(tDot ^ 2)⁻¹ • rDot) =
        -(tDot ^ 2)⁻¹ * ∑ k : Fin 3, dA j k * rDot k := by
      rw [map_smul, smul_eq_mul]
      congr 1
      conv_lhs => rw [vec3_decompose rDot]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, ← hdA, Fin.sum_univ_three]
      ring
    rwa [hd] at hcomp
  rw [h1.deriv, h2.deriv] at hmixed
  have hmul := congr_arg (fun z : ℝ ↦ tDot * z) hmixed
  rw [mul_inv_cancel_left₀ htDot] at hmul
  rw [hmul]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  field_simp [htDot]

/-- Curl-orthogonality condition (`inertia2.tex:268`, equation `\label{ajk}`): combining
`\eqref{a0uk1}` and `\eqref{a0uk2}` yields
$\sum_{k=0}^2 (\partial A_j / \partial u_k - \partial A_k / \partial u_j)\, u_k = 0$
for every $j \in \{0, 1, 2\}$. -/
theorem curl_orthogonality_of_potential
    {dA : Fin 3 → Fin 3 → ℝ} {u : Vec3} {dA₀_j : ℝ} {j : Fin 3}
    (h1 : dA₀_j = -∑ k : Fin 3, dA k j * u k)
    (h2 : dA₀_j = -∑ k : Fin 3, dA j k * u k) :
    ∑ k : Fin 3, (dA j k - dA k j) * u k = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

/-! ### 4. Linear Vector-Potential Examples and Counterexample (`inertia2.tex:271`) -/

/-- Curl-orthogonality residual
$u \mapsto \bigl(\sum_{k=0}^2 (\partial A_j / \partial u_k - \partial A_k / \partial u_j)\, u_k
\bigr)_{j=0}^2$ appearing in equation `\label{ajk}` (`inertia2.tex:268`). -/
def curlOrthogonality (dA : Fin 3 → Fin 3 → ℝ) (u : Vec3) : Vec3 :=
  fun j ↦ ∑ k : Fin 3, (dA j k - dA k j) * u k

@[simp]
theorem curlOrthogonality_apply (dA : Fin 3 → Fin 3 → ℝ) (u : Vec3) (j : Fin 3) :
    curlOrthogonality dA u j = ∑ k : Fin 3, (dA j k - dA k j) * u k := by
  unfold curlOrthogonality; rfl

/-- First linear example (`inertia2.tex:271`): for the radial vector potential
$\mathbf{A}(\mathbf{u}) = f\mathbf{u}$ with Jacobian $\partial A_j / \partial u_k = f \delta_{jk}$,
the curl-orthogonality condition holds identically for all $\mathbf{u} \in \mathbb{R}^3$. -/
theorem radialVectorPotential_curlOrthogonality (f : ℝ) (u : Vec3) :
    curlOrthogonality (fun j k : Fin 3 ↦ if j = k then f else 0) u = 0 := by
  ext j
  simp only [curlOrthogonality_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj]

/-- On the constant-speed shell $\mathbf{u} \cdot \mathbf{u} = c^2$, the radial vector potential
$\mathbf{A}(\mathbf{u}) = f\mathbf{u}$ reduces $A_0 + \mathbf{u} \cdot \mathbf{A}$ to the
velocity-independent scalar $A_0 + f c^2$ (`inertia2.tex:271`). -/
theorem radialVectorPotential_lagrangian_on_sphere (A₀ f c : ℝ) {u : Vec3}
    (hu : u ⬝ᵥ u = c ^ 2) :
    A₀ + u ⬝ᵥ (f • u) = A₀ + f * c ^ 2 := by
  rw [dotProduct_smul, smul_eq_mul, hu, mul_comm f (c ^ 2)]

/-- Second linear example (`inertia2.tex:271`): for $\mathbf{A}(\mathbf{u}) = \mathbf{g} \times
\mathbf{u}$, the inner product $\mathbf{u} \cdot (\mathbf{g} \times \mathbf{u})$ vanishes
identically. -/
theorem crossVectorPotential_dot_self_eq_zero (g u : Vec3) :
    u ⬝ᵥ (g ⨯₃ u) = 0 := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Jacobian matrix $dA_{jk} = \partial (\mathbf{g} \times \mathbf{u})_j / \partial u_k$ of the
cross-product vector potential $\mathbf{A}(\mathbf{u}) = \mathbf{g} \times \mathbf{u}$. -/
def crossVectorPotentialJacobian (g : Vec3) : Fin 3 → Fin 3 → ℝ :=
  fun j k ↦ (g ⨯₃ Pi.single k 1) j

@[simp]
theorem crossVectorPotentialJacobian_apply (g : Vec3) (j k : Fin 3) :
    crossVectorPotentialJacobian g j k = (g ⨯₃ Pi.single k 1) j := by
  unfold crossVectorPotentialJacobian; rfl

/-- The linear map `u ↦ (f • u) j` has Fréchet derivative with partial derivatives
`if j = k then f else 0`. -/
theorem hasFDerivAt_radialVectorPotential_coord (f : ℝ) (u : Vec3) (j : Fin 3) :
    HasFDerivAt (fun v : Vec3 ↦ (f • v) j)
      (f • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.const_smul f

/-- The linear map `u ↦ (g ⨯₃ u) j` has Fréchet derivative with partial derivatives given by
`crossVectorPotentialJacobian g j k`. -/
theorem hasFDerivAt_crossVectorPotential_coord (g u : Vec3) (j : Fin 3) :
    HasFDerivAt (fun v : Vec3 ↦ (g ⨯₃ v) j)
      (∑ k : Fin 3, crossVectorPotentialJacobian g j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) u := by
  have hlin : (fun v : Vec3 ↦ (g ⨯₃ v) j) =
      fun v : Vec3 ↦ ∑ k : Fin 3, crossVectorPotentialJacobian g j k * v k := by
    ext v
    fin_cases j <;>
      simp [crossVectorPotentialJacobian_apply, cross_apply, Fin.sum_univ_three,
        Pi.single_apply] <;>
      ring
  rw [hlin]
  exact HasFDerivAt.fun_sum fun k _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.const_mul
      (crossVectorPotentialJacobian g j k)

/-- Exact evaluation of the curl-orthogonality residual for $\mathbf{A}(\mathbf{u}) =
\mathbf{g} \times \mathbf{u}$:
$\sum_k (\partial A_j / \partial u_k - \partial A_k / \partial u_j)\, u_k =
2 (\mathbf{g} \times \mathbf{u})_j$. -/
theorem crossVectorPotential_curlOrthogonality_eq (g u : Vec3) :
    curlOrthogonality (crossVectorPotentialJacobian g) u = (2 : ℝ) • (g ⨯₃ u) := by
  ext j
  fin_cases j <;>
    simp [curlOrthogonality_apply, cross_apply, Fin.sum_univ_three, Pi.single_apply] <;>
    ring

/-- Counterexample to the claim in `inertia2.tex:271` that $\mathbf{A}(\mathbf{u}) =
\mathbf{g} \times \mathbf{u}$ satisfies `\eqref{ajk}`: for $\mathbf{g} = (1, 0, 0)$ and
$\mathbf{u} = (0, c, 0)$ with $c > 0$ (so $\mathbf{u} \cdot \mathbf{u} = c^2$), the third
component of the curl-orthogonality residual equals $2c \neq 0$. -/
theorem crossVectorPotential_curlOrthogonality_counterexample {c : ℝ} (hc : 0 < c) :
    let g : Vec3 := ![1, 0, 0]
    let u : Vec3 := ![0, c, 0]
    u ⬝ᵥ u = c ^ 2 ∧
      curlOrthogonality (crossVectorPotentialJacobian g) u (2 : Fin 3) = 2 * c ∧
      curlOrthogonality (crossVectorPotentialJacobian g) u ≠ 0 := by
  intro g u
  refine ⟨?_, ?_, ?_⟩
  · simp [u, dotProduct, Fin.sum_univ_three]; ring
  · rw [crossVectorPotential_curlOrthogonality_eq]
    simp [g, u, cross_apply]
  · intro h0
    have h2 := congr_fun h0 (2 : Fin 3)
    rw [crossVectorPotential_curlOrthogonality_eq] at h2
    simp [g, u, cross_apply] at h2
    linarith

/-! ### 5. Zero-Degree Homogeneity of the Vector Potential (`inertia2.tex:273`) -/

/-- When $A_0$ is independent of $\mathbf{u}$ ($\sum_k (\partial A_k / \partial u_j) u_k = 0$) and
the curl-orthogonality condition `\eqref{ajk}` holds, Euler's zero-degree differential condition
$\sum_{k=0}^2 (\partial A_j / \partial u_k)\, u_k = 0$ follows (`inertia2.tex:273`). -/
theorem euler_zero_of_curlOrthogonality
    {dA : Fin 3 → Fin 3 → ℝ} {u : Vec3} {j : Fin 3}
    (hA₀ : ∑ k : Fin 3, dA k j * u k = 0)
    (hcurl : curlOrthogonality dA u j = 0) :
    ∑ k : Fin 3, dA j k * u k = 0 := by
  rw [curlOrthogonality_apply] at hcurl
  simp only [sub_mul, Finset.sum_sub_distrib] at hcurl
  linarith

/-- If every component $A_j : \mathbb{R}^3 \to \mathbb{R}$ is everywhere Fréchet differentiable
with vanishing radial directional derivative ($\mathrm{D}A_j(\mathbf{u})(\mathbf{u}) = 0$),
then $A_j$ is positively homogeneous of degree $0$: $A_j(\lambda \mathbf{u}) = A_j(\mathbf{u})$
for all $\lambda > 0$ (`inertia2.tex:273`). -/
theorem vectorPotential_zeroDegreeHomogeneous
    {Aj : Vec3 → ℝ} {f' : Vec3 → Vec3 →L[ℝ] ℝ}
    (hf' : ∀ u : Vec3, HasFDerivAt Aj (f' u) u)
    (hzero : ∀ u : Vec3, f' u u = 0) :
    IsPositivelyHomogeneous 0 Aj := by
  intro lam hlam u
  rw [Real.rpow_zero, one_mul]
  have hray : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun r : ℝ ↦ Aj (r • u)) 0 s := by
    intro s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have hsmul : HasDerivAt (fun r : ℝ ↦ r • u) u s := by
      simpa using (hasDerivAt_id s).smul_const u
    have hcomp : HasDerivAt (fun r : ℝ ↦ Aj (r • u)) (f' (s • u) u) s :=
      (hf' (s • u)).comp_hasDerivAt s hsmul
    have hval : f' (s • u) u = 0 := by
      have hsmul_val : s * f' (s • u) u = 0 := by
        rw [← smul_eq_mul, ← map_smul]
        exact hzero (s • u)
      exact (mul_eq_zero.mp hsmul_val).resolve_left hsne
    rwa [hval] at hcomp
  have hdiff : DifferentiableOn ℝ (fun r : ℝ ↦ Aj (r • u)) (Set.Ioi (0 : ℝ)) :=
    fun s hs ↦ (hray s hs).differentiableAt.differentiableWithinAt
  have hderiv : Set.EqOn (deriv (fun r : ℝ ↦ Aj (r • u))) 0 (Set.Ioi (0 : ℝ)) :=
    fun s hs ↦ (hray s hs).deriv
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hderiv
    hlam (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from zero_lt_one)
  simpa [one_smul] using hconst

/-- A degree-$0$ positively homogeneous component $A_j : \mathbb{R}^3 \to \mathbb{R}$ depends
solely on the unit velocity direction $\mathbf{u} / \sqrt{\mathbf{u} \cdot \mathbf{u}}$ for
$\mathbf{u} \neq \mathbf{0}$ (`inertia2.tex:273`). -/
theorem vectorPotential_eq_unitDirection
    {Aj : Vec3 → ℝ} (hAj : IsPositivelyHomogeneous 0 Aj) {u : Vec3} (hu : u ≠ 0) :
    Aj u = Aj ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) := by
  have hdot_pos : 0 < u ⬝ᵥ u := by
    have hnonneg : 0 ≤ u ⬝ᵥ u := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    apply hu
    ext i
    simp only [dotProduct, Fin.sum_univ_three] at heq
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    fin_cases i <;> simp [h0, h1, h2]
  have hinv_pos : 0 < (Real.sqrt (u ⬝ᵥ u))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hdot_pos)
  have hhom := hAj hinv_pos u
  rw [Real.rpow_zero, one_mul] at hhom
  exact hhom.symm

end Papers.arxiv_2603_08456

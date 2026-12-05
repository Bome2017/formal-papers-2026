module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19992.Lifting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Closed-Loop Cascaded Quadratic Boundary Liftings (Section 4.2)

This module formalizes the cascaded boundary lifting transformations for the reference, decoupled,
auxiliary, and disturbance-observer systems from Section 4.2 of Yongchun
Bi, Jun Zheng, Guchuan Zhu, and Jiye Zhang, *Robust synchronization for multi-agent systems governed
by PDEs with observable and unobservable disturbances* (`arXiv:2605.19992v1`):

1. **Reference system lift (Step 1)**: `refLiftH`, `refLiftedPhi`, `refLiftedF`, `refLiftedInit`,
   bidirectional equivalence `refLiftedPhi_iff`, and compatibility `refLiftedInit_compatibility`.
2. **Decoupled $w^{(i)}$ lift (Step 2)**: `decoupledWLiftH`, `decoupledWLiftedPhi`,
   `decoupledWLiftedF`, `decoupledWLiftedInit`, and bidirectional equivalence
   `decoupledWLiftedPhi_iff`.
3. **Auxiliary $v^{(i)}$ lift (Step 2)**: `auxLiftH`, `auxLiftedPhi`, `auxLiftedF`, `auxLiftedInit`,
   bidirectional equivalence `auxLiftedPhi_iff`, and compatibility `auxLiftedInit_compatibility`.
4. **Disturbance observer $\hat{q}^{(i)}$ lift (Step 3)**: `obsLiftBasis`, `obsLiftH`,
   `obsLiftedPhi`, `obsLiftedF`, `obsLiftedInit`, bidirectional equivalence `obsLiftedPhi_iff`, and
   compatibility `obsLiftedInit_compatibility`.

## Main declarations

* `Papers.arxiv_2605_19992.refLiftH`, `Papers.arxiv_2605_19992.refLiftedPhi`,
  `Papers.arxiv_2605_19992.refLiftedPhi_iff`,
  `Papers.arxiv_2605_19992.refLiftedInit_compatibility`
* `Papers.arxiv_2605_19992.decoupledWLiftH`, `Papers.arxiv_2605_19992.decoupledWLiftedPhi`,
  `Papers.arxiv_2605_19992.decoupledWLiftedPhi_iff`
* `Papers.arxiv_2605_19992.auxLiftH`, `Papers.arxiv_2605_19992.auxLiftedPhi`,
  `Papers.arxiv_2605_19992.auxLiftedPhi_iff`,
  `Papers.arxiv_2605_19992.auxLiftedInit_compatibility`
* `Papers.arxiv_2605_19992.obsLiftBasis`, `Papers.arxiv_2605_19992.obsLiftH`,
  `Papers.arxiv_2605_19992.obsLiftedPhi`, `Papers.arxiv_2605_19992.obsLiftedPhi_iff`,
  `Papers.arxiv_2605_19992.obsLiftedInit_compatibility`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 4.2 (`\label{closed-loop}`,
  lines 815–881) and compatibility conditions (Equations (11c)–(11d), lines 477–481).

## Formalization Notes

None in this module (see `Papers.arxiv_2605_19992.ExamplesAndErrata` and
`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Reference system quadratic lifting (Section 4.2, Step 1) -/

/-- Exact paper reference-system lifting function
$h^{\mathrm{ref}}(x, t) := r(t) - l(x^2 - x) r(t)$ (Section 4.2, Step 1, line 817). -/
def refLiftH {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (x t : ℝ) : ℝ :=
  r t + (x ^ 2 - x) * (-P.l * r t)

/-- Lifted reference state $\phi^{\mathrm{ref}}(x, t) := u^{\mathrm{ref}}(x, t) -
h^{\mathrm{ref}}(x, t)$. -/
def refLiftedPhi {N : ℕ} (P : MASParams N) (uRef : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (x t : ℝ) : ℝ :=
  uRef x t - refLiftH P r x t

/-- Lifted reference source term $f^{\mathrm{ref}}(x, t) :=
\alpha h^{\mathrm{ref}}_{xx}(x, t) - \lambda h^{\mathrm{ref}}(x, t) - h^{\mathrm{ref}}_t(x, t)$. -/
def refLiftedF {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (x t : ℝ) : ℝ :=
  P.α * partialXX (refLiftH P r) x t - P.lam * refLiftH P r x t - partialT (refLiftH P r) x t

/-- Lifted reference initial datum $\phi_0^{\mathrm{ref}}(x) := u_0^{\mathrm{ref}}(x) -
h^{\mathrm{ref}}(x, 0)$. -/
def refLiftedInit {N : ℕ} (P : MASParams N) (uRef₀ r : ℝ → ℝ) (x : ℝ) : ℝ :=
  uRef₀ x - refLiftH P r x 0

theorem refLiftH_def {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (x t : ℝ) :
    refLiftH P r x t = r t + (x ^ 2 - x) * (-P.l * r t) := rfl

theorem refLiftedPhi_def {N : ℕ} (P : MASParams N) (uRef : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (x t : ℝ) :
    refLiftedPhi P uRef r x t = uRef x t - refLiftH P r x t := rfl

theorem refLiftedF_def {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (x t : ℝ) :
    refLiftedF P r x t =
      P.α * partialXX (refLiftH P r) x t - P.lam * refLiftH P r x t -
        partialT (refLiftH P r) x t := rfl

theorem refLiftedInit_def {N : ℕ} (P : MASParams N) (uRef₀ r : ℝ → ℝ) (x : ℝ) :
    refLiftedInit P uRef₀ r x = uRef₀ x - refLiftH P r x 0 := rfl

@[simp] theorem refLiftH_zero {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (t : ℝ) :
    refLiftH P r 0 t = r t := by dsimp [refLiftH]; ring

@[simp] theorem refLiftH_one {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (t : ℝ) :
    refLiftH P r 1 t = r t := by dsimp [refLiftH]; ring

private lemma refLiftH_eq_quadLift {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) :
    refLiftH P r = quadLift r (fun s ↦ -P.l * r s + 0) := by
  ext x t; dsimp [refLiftH]; rw [quadLift_def]; ring

@[simp] theorem partialX_refLiftH_one {N : ℕ} (P : MASParams N) (r : ℝ → ℝ) (t : ℝ) :
    partialX (refLiftH P r) 1 t = -P.l * refLiftH P r 1 t := by
  rw [refLiftH_one, refLiftH_eq_quadLift, partialX_quadLift]; ring

/-- Regularity `IsClassicalParabolicField` of `refLiftH P r` when $r \in C^1([0, \infty))$. -/
theorem refLiftH_regularity {N : ℕ} (P : MASParams N) {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici 0)) (hr_diff : Differentiable ℝ r)
    (hr_dcont : ContinuousOn (deriv r) (Ici 0)) :
    IsClassicalParabolicField (refLiftH P r) := by
  rw [refLiftH_eq_quadLift]
  have hb_eq : (fun s ↦ -P.l * r s + 0) = fun s ↦ -P.l * r s := by ext s; ring
  rw [hb_eq]
  refine isClassicalParabolicField_quadLift hr_cont (hr_cont.const_mul (-P.l)) hr_diff
    (hr_diff.const_mul (-P.l)) hr_dcont ?_
  have hd : deriv (fun s ↦ -P.l * r s) = fun s ↦ -P.l * deriv r s :=
    funext fun s ↦ deriv_const_mul (-P.l) (hr_diff s)
  rw [hd]; exact hr_dcont.const_mul (-P.l)

/-- Equivalence between `IsReferenceSystemSolution` and the lifted Dirichlet–Robin problem
`IsLiftedScalarDRSolution` (Section 4.2, Step 1). -/
theorem refLiftedPhi_iff {N : ℕ} (P : MASParams N) {uRef : ℝ → ℝ → ℝ} {r uRef₀ : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ici 0)) (hr_diff : Differentiable ℝ r)
    (hr_dcont : ContinuousOn (deriv r) (Ici 0)) :
    IsReferenceSystemSolution P uRef r uRef₀ ↔
      IsLiftedScalarDRSolution P (refLiftedPhi P uRef r) (refLiftedF P r)
        (refLiftedInit P uRef₀ r) := by
  have heqv := scalar_dr_quadLift_iff P uRef (fun _ _ ↦ 0) uRef₀ r (fun _ ↦ 0)
    (refLiftH P r) (refLiftedPhi P uRef r) (refLiftedF P r) (refLiftedInit P uRef₀ r)
    (refLiftH_eq_quadLift P r) rfl (by ext x t; dsimp [refLiftedF]; ring) rfl
    hr_cont continuousOn_const hr_diff (differentiable_const 0) hr_dcont
    (by rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
        exact continuousOn_const)
  refine Iff.trans ?_ heqv
  exact
    ⟨fun h ↦ ⟨h.regularity, fun x hx t ht ↦ by rw [h.pde x hx t ht, add_zero], h.bc_left,
        fun t ht ↦ by rw [h.bc_right t ht, add_zero], h.ic⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, hr_cont, fun x hx t ht ↦ by rw [h2 x hx t ht, add_zero],
        h3, fun t ht ↦ by rw [h4 t ht, add_zero], h5⟩⟩

/-- Compatibility condition (Equation (11c)) transfers to homogeneous boundary conditions for
`refLiftedInit`. -/
theorem refLiftedInit_compatibility {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (huRef₀ : Differentiable ℝ uRef₀) :
    refLiftedInit P uRef₀ r 0 = 0 ∧
      deriv (refLiftedInit P uRef₀ r) 1 = -P.l * refLiftedInit P uRef₀ r 1 := by
  refine ⟨?_, ?_⟩
  · dsimp [refLiftedInit]; rw [hcc.cc_ref_left, refLiftH_zero, sub_self]
  · have hd : deriv (refLiftedInit P uRef₀ r) 1 =
        deriv uRef₀ 1 - partialX (refLiftH P r) 1 0 := by
      change deriv (fun x ↦ uRef₀ x - refLiftH P r x 0) 1 = _
      rw [refLiftH_eq_quadLift]
      exact deriv_fun_sub (huRef₀ 1) (hasDerivAt_quadLift_x _ _ 1 0).differentiableAt
    rw [hd, hcc.cc_ref_right, partialX_refLiftH_one]
    dsimp [refLiftedInit]; ring

/-! ### Section 2: Decoupled $w^{(i)}$ and auxiliary $v^{(i)}$ quadratic liftings (Step 2) -/

/-- Decoupled $w^{(i)}$-system lifting function $h_w^{(i)}(x, t) := q^{(i)}(t) - l(x^2 - x)
q^{(i)}(t)$ (Section 4.2, Step 2, line 851). -/
def decoupledWLiftH {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  refLiftH P (q i) x t

/-- Lifted decoupled state $\phi_w^{(i)}(x, t) := w^{(i)}(x, t) - h_w^{(i)}(x, t)$. -/
def decoupledWLiftedPhi {N : ℕ} (P : MASParams N)
    (w : ℝ → ℝ → ℝ) (q : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  w x t - decoupledWLiftH P q i x t

/-- Lifted decoupled source term $f_w^{(i)}(x, t) := f^{(i)}(x, t) + \alpha (h_w^{(i)})_{xx}(x, t)
- \lambda h_w^{(i)}(x, t) - (h_w^{(i)})_t(x, t)$. -/
def decoupledWLiftedF {N : ℕ} (P : MASParams N)
    (f : Fin N → ℝ → ℝ → ℝ) (q : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  f i x t + refLiftedF P (q i) x t

/-- Lifted decoupled initial datum $\phi_{w,0}^{(i)}(x) := w_0^{(i)}(x) - h_w^{(i)}(x, 0)$. -/
def decoupledWLiftedInit {N : ℕ} (P : MASParams N)
    (w₀ : ℝ → ℝ) (q : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  w₀ x - decoupledWLiftH P q i x 0

theorem decoupledWLiftH_def {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ) (i : Fin N)
    (x t : ℝ) : decoupledWLiftH P q i x t = refLiftH P (q i) x t := rfl

theorem decoupledWLiftedPhi_def {N : ℕ} (P : MASParams N)
    (w : ℝ → ℝ → ℝ) (q : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    decoupledWLiftedPhi P w q i x t = w x t - decoupledWLiftH P q i x t := rfl

theorem decoupledWLiftedF_def {N : ℕ} (P : MASParams N)
    (f : Fin N → ℝ → ℝ → ℝ) (q : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    decoupledWLiftedF P f q i x t = f i x t + refLiftedF P (q i) x t := rfl

theorem decoupledWLiftedInit_def {N : ℕ} (P : MASParams N)
    (w₀ : ℝ → ℝ) (q : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    decoupledWLiftedInit P w₀ q i x = w₀ x - decoupledWLiftH P q i x 0 := rfl

@[simp] theorem decoupledWLiftH_zero {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : decoupledWLiftH P q i 0 t = q i t := refLiftH_zero P (q i) t

@[simp] theorem decoupledWLiftH_one {N : ℕ} (P : MASParams N) (q : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : decoupledWLiftH P q i 1 t = q i t := refLiftH_one P (q i) t

/-- Equivalence between `IsDecoupledWSystemSolution` and `IsLiftedScalarDRSolution`
(Section 4.2, Step 2). -/
theorem decoupledWLiftedPhi_iff {N : ℕ} (P : MASParams N)
    {w : ℝ → ℝ → ℝ} {f : Fin N → ℝ → ℝ → ℝ} {q : Fin N → ℝ → ℝ} {w₀ : ℝ → ℝ} (i : Fin N)
    (hq_cont : ContinuousOn (q i) (Ici 0)) (hq_diff : Differentiable ℝ (q i))
    (hq_dcont : ContinuousOn (deriv (q i)) (Ici 0)) :
    IsDecoupledWSystemSolution P w (f i) (q i) w₀ ↔
      IsLiftedScalarDRSolution P (decoupledWLiftedPhi P w q i)
        (decoupledWLiftedF P f q i) (decoupledWLiftedInit P w₀ q i) := by
  have heqv := scalar_dr_quadLift_iff P w (f i) w₀ (q i) (fun _ ↦ 0)
    (decoupledWLiftH P q i) (decoupledWLiftedPhi P w q i) (decoupledWLiftedF P f q i)
    (decoupledWLiftedInit P w₀ q i)
    (refLiftH_eq_quadLift P (q i)) rfl
    (by ext x t; rw [decoupledWLiftedF_def, refLiftedF_def,
          show decoupledWLiftH P q i = refLiftH P (q i) from rfl]; ring) rfl
    hq_cont continuousOn_const hq_diff (differentiable_const 0) hq_dcont
    (by rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0]
        exact continuousOn_const)
  refine Iff.trans ?_ heqv
  exact
    ⟨fun h ↦ ⟨h.regularity, h.pde, h.bc_left, fun t ht ↦ by rw [h.bc_right t ht, add_zero], h.ic⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, fun t ht ↦ by rw [h4 t ht, add_zero], h5⟩⟩

/-- Auxiliary $v^{(i)}$-system boundary lifting function
$h_v^{(i)}(x, t) := U_0^{(i)}(t) + (x^2 - x)\big(-l U_0^{(i)}(t) + U_1^{(i)}(t)\big)$. -/
def auxLiftH {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  U₀ i t + (x ^ 2 - x) * (-P.l * U₀ i t + U₁ i t)

/-- Lifted auxiliary state $\phi_v^{(i)}(x, t) := v^{(i)}(x, t) - h_v^{(i)}(x, t)$. -/
def auxLiftedPhi {N : ℕ} (P : MASParams N) (v : Fin N → ℝ → ℝ → ℝ) (U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) : ℝ :=
  v i x t - auxLiftH P U₀ U₁ i x t

/-- Lifted auxiliary source term $f_v^{(i)}(x, t) := \alpha (h_v^{(i)})_{xx}(x, t) - \lambda
h_v^{(i)}(x, t) - (h_v^{(i)})_t(x, t)$. -/
def auxLiftedF {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  P.α * partialXX (auxLiftH P U₀ U₁ i) x t - P.lam * auxLiftH P U₀ U₁ i x t -
    partialT (auxLiftH P U₀ U₁ i) x t

/-- Lifted auxiliary initial datum $\phi_{v,0}^{(i)}(x) := v_0^{(i)}(x) - h_v^{(i)}(x, 0)$. -/
def auxLiftedInit {N : ℕ} (P : MASParams N) (v₀ U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  v₀ i x - auxLiftH P U₀ U₁ i x 0

theorem auxLiftH_def {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ) (i : Fin N)
    (x t : ℝ) : auxLiftH P U₀ U₁ i x t = U₀ i t + (x ^ 2 - x) * (-P.l * U₀ i t + U₁ i t) := rfl

theorem auxLiftedPhi_def {N : ℕ} (P : MASParams N) (v : Fin N → ℝ → ℝ → ℝ)
    (U₀ U₁ : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    auxLiftedPhi P v U₀ U₁ i x t = v i x t - auxLiftH P U₀ U₁ i x t := rfl

theorem auxLiftedF_def {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ) (i : Fin N)
    (x t : ℝ) :
    auxLiftedF P U₀ U₁ i x t =
      P.α * partialXX (auxLiftH P U₀ U₁ i) x t - P.lam * auxLiftH P U₀ U₁ i x t -
        partialT (auxLiftH P U₀ U₁ i) x t := rfl

theorem auxLiftedInit_def {N : ℕ} (P : MASParams N) (v₀ U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : auxLiftedInit P v₀ U₀ U₁ i x = v₀ i x - auxLiftH P U₀ U₁ i x 0 := rfl

@[simp] theorem auxLiftH_zero {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : auxLiftH P U₀ U₁ i 0 t = U₀ i t := by dsimp [auxLiftH]; ring

@[simp] theorem auxLiftH_one {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) : auxLiftH P U₀ U₁ i 1 t = U₀ i t := by dsimp [auxLiftH]; ring

private lemma auxLiftH_eq_quadLift {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) :
    auxLiftH P U₀ U₁ i = quadLift (U₀ i) (fun s ↦ -P.l * U₀ i s + U₁ i s) := by
  ext x t; dsimp [auxLiftH]; rw [quadLift_def]

@[simp] theorem partialX_auxLiftH_one {N : ℕ} (P : MASParams N) (U₀ U₁ : Fin N → ℝ → ℝ)
    (i : Fin N) (t : ℝ) :
    partialX (auxLiftH P U₀ U₁ i) 1 t = -P.l * auxLiftH P U₀ U₁ i 1 t + U₁ i t := by
  rw [auxLiftH_one, auxLiftH_eq_quadLift, partialX_quadLift]; ring

/-- Regularity `IsClassicalParabolicField` of `auxLiftH P U₀ U₁ i` when $U_0^{(i)}, U_1^{(i)} \in
C^1([0, \infty))$. -/
theorem auxLiftH_regularity {N : ℕ} (P : MASParams N) {U₀ U₁ : Fin N → ℝ → ℝ} (i : Fin N)
    (hU₀_cont : ContinuousOn (U₀ i) (Ici 0)) (hU₁_cont : ContinuousOn (U₁ i) (Ici 0))
    (hU₀_diff : Differentiable ℝ (U₀ i)) (hU₁_diff : Differentiable ℝ (U₁ i))
    (hU₀_dcont : ContinuousOn (deriv (U₀ i)) (Ici 0))
    (hU₁_dcont : ContinuousOn (deriv (U₁ i)) (Ici 0)) :
    IsClassicalParabolicField (auxLiftH P U₀ U₁ i) := by
  rw [auxLiftH_eq_quadLift]
  refine isClassicalParabolicField_quadLift hU₀_cont
    ((hU₀_cont.const_mul (-P.l)).fun_add hU₁_cont) hU₀_diff
    ((hU₀_diff.const_mul (-P.l)).fun_add hU₁_diff) hU₀_dcont ?_
  have hd : deriv (fun s ↦ -P.l * U₀ i s + U₁ i s) =
      fun s ↦ -P.l * deriv (U₀ i) s + deriv (U₁ i) s := funext fun s ↦ by
    rw [deriv_fun_add ((hU₀_diff s).const_mul (-P.l)) (hU₁_diff s),
      deriv_const_mul _ (hU₀_diff s)]
  rw [hd]; exact (hU₀_dcont.const_mul (-P.l)).fun_add hU₁_dcont

/-- Equivalence between `IsAuxVSystemSolution` and `IsLiftedScalarDRSolution`. -/
theorem auxLiftedPhi_iff {N : ℕ} (P : MASParams N)
    {v : Fin N → ℝ → ℝ → ℝ} {U₀ U₁ v₀ : Fin N → ℝ → ℝ} (i : Fin N)
    (hU₀_cont : ContinuousOn (U₀ i) (Ici 0)) (hU₁_cont : ContinuousOn (U₁ i) (Ici 0))
    (hU₀_diff : Differentiable ℝ (U₀ i)) (hU₁_diff : Differentiable ℝ (U₁ i))
    (hU₀_dcont : ContinuousOn (deriv (U₀ i)) (Ici 0))
    (hU₁_dcont : ContinuousOn (deriv (U₁ i)) (Ici 0)) :
    IsAuxVSystemSolution P (v i) (U₀ i) (U₁ i) (v₀ i) ↔
      IsLiftedScalarDRSolution P (auxLiftedPhi P v U₀ U₁ i)
        (auxLiftedF P U₀ U₁ i) (auxLiftedInit P v₀ U₀ U₁ i) := by
  have heqv := scalar_dr_quadLift_iff P (v i) (fun _ _ ↦ 0) (v₀ i) (U₀ i) (U₁ i)
    (auxLiftH P U₀ U₁ i) (auxLiftedPhi P v U₀ U₁ i) (auxLiftedF P U₀ U₁ i)
    (auxLiftedInit P v₀ U₀ U₁ i)
    (auxLiftH_eq_quadLift P U₀ U₁ i) rfl (by ext x t; dsimp [auxLiftedF]; ring) rfl
    hU₀_cont hU₁_cont hU₀_diff hU₁_diff hU₀_dcont hU₁_dcont
  refine Iff.trans ?_ heqv
  exact
    ⟨fun h ↦ ⟨h.regularity, fun x hx t ht ↦ by rw [h.pde x hx t ht, add_zero], h.bc_left,
        h.bc_right, h.ic⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, fun x hx t ht ↦ by rw [h2 x hx t ht, add_zero],
        h3, h4, h5⟩⟩

/-- Under `SatisfiesCompatibilityConditions` (Equation (11d)) and initial boundary agreement at
$t = 0$, the lifted initial auxiliary datum $\phi_{v,0}^{(i)}$ satisfies homogeneous Dirichlet–Robin
boundary conditions. -/
theorem auxLiftedInit_compatibility {N : ℕ} [NeZero N] {P : MASParams N}
    {u₀ v₀ qHat₀ : Fin N → ℝ → ℝ} {uRef₀ : ℝ → ℝ} {q d₀ d₁ : Fin N → ℝ → ℝ} {r : ℝ → ℝ}
    {U₀ U₁ : Fin N → ℝ → ℝ}
    (hcc : SatisfiesCompatibilityConditions P u₀ v₀ qHat₀ uRef₀ q d₀ d₁ r)
    (hU₀0 : ∀ i : Fin N, U₀ i 0 = r 0 - qHat₀ i 0 + d₀ i 0)
    (hU₁0 : ∀ i : Fin N, U₁ i 0 = P.k i * (u₀ (prevAgent i) 1 - uRef₀ 1) + d₁ i 0)
    (hv₀ : ∀ i : Fin N, Differentiable ℝ (v₀ i)) (i : Fin N) :
    auxLiftedInit P v₀ U₀ U₁ i 0 = 0 ∧
      deriv (auxLiftedInit P v₀ U₀ U₁ i) 1 = -P.l * auxLiftedInit P v₀ U₀ U₁ i 1 := by
  refine ⟨?_, ?_⟩
  · dsimp [auxLiftedInit]; rw [hcc.cc_aux_left i, auxLiftH_zero, hU₀0 i, sub_self]
  · have hd : deriv (auxLiftedInit P v₀ U₀ U₁ i) 1 =
        deriv (v₀ i) 1 - partialX (auxLiftH P U₀ U₁ i) 1 0 := by
      change deriv (fun x ↦ v₀ i x - auxLiftH P U₀ U₁ i x 0) 1 = _
      rw [auxLiftH_eq_quadLift]
      exact deriv_fun_sub (hv₀ i 1) (hasDerivAt_quadLift_x _ _ 1 0).differentiableAt
    rw [hd, hcc.cc_aux_right i, partialX_auxLiftH_one, hU₁0 i]
    dsimp [auxLiftedInit]; ring

/-! ### Section 3: Disturbance observer $\hat{q}^{(i)}$ quadratic lifting (Section 4.2, Step 3) -/

/-- Quadratic Neumann–Robin lifting polynomial $\eta_{\mathrm{obs}}(x) := x - \frac{l + 1}{l +
2} x^2$ from Step 3 of Theorem 4.2, satisfying $\eta_{\mathrm{obs}}'(0) = 1$ and
$\eta_{\mathrm{obs}}'(1) = -l \eta_{\mathrm{obs}}(1)$. -/
def obsLiftBasis {N : ℕ} (P : MASParams N) (x : ℝ) : ℝ :=
  x - ((P.l + 1) / (P.l + 2)) * x ^ 2

theorem hasDerivAt_obsLiftBasis {N : ℕ} (P : MASParams N) (x : ℝ) :
    HasDerivAt (obsLiftBasis P) (1 - 2 * ((P.l + 1) / (P.l + 2)) * x) x :=
  ((hasDerivAt_id' x).fun_sub
    ((hasDerivAt_pow 2 x).const_mul ((P.l + 1) / (P.l + 2)))).congr_deriv
    (by push_cast; ring)

theorem deriv_obsLiftBasis {N : ℕ} (P : MASParams N) (x : ℝ) :
    deriv (obsLiftBasis P) x = 1 - 2 * ((P.l + 1) / (P.l + 2)) * x :=
  (hasDerivAt_obsLiftBasis P x).deriv

@[simp] theorem deriv_obsLiftBasis_zero {N : ℕ} (P : MASParams N) :
    deriv (obsLiftBasis P) 0 = 1 := by rw [deriv_obsLiftBasis]; ring

theorem deriv_obsLiftBasis_one {N : ℕ} (P : MASParams N) :
    deriv (obsLiftBasis P) 1 = -P.l * obsLiftBasis P 1 := by
  rw [deriv_obsLiftBasis]; dsimp [obsLiftBasis]
  have hl2 : P.l + 2 ≠ 0 := by linarith [P.l_pos]
  field_simp [hl2]; ring

/-- Disturbance-observer boundary lifting function $\hat{h}^{(i)}(x, t) := \left(x -
\frac{l+1}{l+2} x^2\right)(y^{(i)}(t) - y_v^{(i)}(t))$ from Step 3 of Theorem 4.2. -/
def obsLiftH {N : ℕ} (P : MASParams N) (y yv : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  obsLiftBasis P x * (y i t - yv i t)

/-- Lifted disturbance-observer state $\hat{\Phi}^{(i)}(x, t) := \hat{q}^{(i)}(x, t) -
\hat{h}^{(i)}(x, t)$ from Step 3 of Theorem 4.2. -/
def obsLiftedPhi {N : ℕ} (P : MASParams N) (qHat : Fin N → ℝ → ℝ → ℝ)
    (y yv : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  qHat i x t - obsLiftH P y yv i x t

/-- Lifted disturbance-observer source term $\hat{F}^{(i)}(x, t) := \alpha \hat{h}^{(i)}_{xx}(x, t)
- \lambda \hat{h}^{(i)}(x, t) - \hat{h}^{(i)}_t(x, t)$. -/
def obsLiftedF {N : ℕ} (P : MASParams N) (y yv : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) : ℝ :=
  P.α * partialXX (obsLiftH P y yv i) x t - P.lam * obsLiftH P y yv i x t -
    partialT (obsLiftH P y yv i) x t

/-- Lifted disturbance-observer initial datum $\hat{\Phi}_0^{(i)}(x) := \hat{q}_0^{(i)}(x) -
\hat{h}^{(i)}(x, 0)$. -/
def obsLiftedInit {N : ℕ} (P : MASParams N) (qHat₀ y yv : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  qHat₀ i x - obsLiftH P y yv i x 0

theorem obsLiftH_def {N : ℕ} (P : MASParams N) (y yv : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    obsLiftH P y yv i x t = obsLiftBasis P x * (y i t - yv i t) := rfl

theorem obsLiftedPhi_def {N : ℕ} (P : MASParams N) (qHat : Fin N → ℝ → ℝ → ℝ)
    (y yv : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    obsLiftedPhi P qHat y yv i x t = qHat i x t - obsLiftH P y yv i x t := rfl

theorem obsLiftedF_def {N : ℕ} (P : MASParams N) (y yv : Fin N → ℝ → ℝ) (i : Fin N) (x t : ℝ) :
    obsLiftedF P y yv i x t =
      P.α * partialXX (obsLiftH P y yv i) x t - P.lam * obsLiftH P y yv i x t -
        partialT (obsLiftH P y yv i) x t := rfl

theorem obsLiftedInit_def {N : ℕ} (P : MASParams N) (qHat₀ y yv : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) :
    obsLiftedInit P qHat₀ y yv i x = qHat₀ i x - obsLiftH P y yv i x 0 := rfl

theorem partialX_obsLiftH {N : ℕ} (P : MASParams N) (y yv : Fin N → ℝ → ℝ)
    (i : Fin N) (x t : ℝ) :
    partialX (obsLiftH P y yv i) x t = deriv (obsLiftBasis P) x * (y i t - yv i t) := by
  rw [partialX_def, deriv_obsLiftBasis]
  exact ((hasDerivAt_obsLiftBasis P x).mul_const (y i t - yv i t)).deriv

private lemma continuousOn_comp_snd_qBarInfty {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) qBarInfty :=
  hf.comp continuousOn_snd fun _ hp ↦ hp.2

/-- Regularity `IsClassicalParabolicField` of `obsLiftH P y yv i` when $y^{(i)}, y_v^{(i)} \in
C^1([0, \infty))$. -/
theorem obsLiftH_regularity {N : ℕ} (P : MASParams N)
    {y yv : Fin N → ℝ → ℝ} (i : Fin N)
    (hy_cont : ContinuousOn (y i) (Ici 0)) (hyv_cont : ContinuousOn (yv i) (Ici 0))
    (hy_diff : Differentiable ℝ (y i)) (hyv_diff : Differentiable ℝ (yv i))
    (hy_dcont : ContinuousOn (deriv (y i)) (Ici 0))
    (hyv_dcont : ContinuousOn (deriv (yv i)) (Ici 0)) :
    IsClassicalParabolicField (obsLiftH P y yv i) where
  continuousOn := by
    have hbasis : Continuous (obsLiftBasis P) :=
      continuous_id.sub (continuous_const.mul (continuous_id.pow 2))
    exact (hbasis.comp continuous_fst).continuousOn.fun_mul
      (continuousOn_comp_snd_qBarInfty (hy_cont.fun_sub hyv_cont))
  differentiable_x s x := ((hasDerivAt_obsLiftBasis P x).mul_const _).differentiableAt
  differentiable_xx s := by
    have hd1 : deriv (fun x ↦ obsLiftH P y yv i x s) =
        fun x ↦ (1 - 2 * ((P.l + 1) / (P.l + 2)) * x) * (y i s - yv i s) :=
      funext fun x ↦ by rw [← deriv_obsLiftBasis]; exact partialX_obsLiftH P y yv i x s
    rw [hd1]
    exact (((differentiable_const 1).fun_sub (differentiable_id.const_mul _))).mul_const _
  differentiable_t x := (hy_diff.fun_sub hyv_diff).const_mul (obsLiftBasis P x)
  continuousOn_partialX := by
    rw [show Function.uncurry (partialX (obsLiftH P y yv i)) =
        fun p : ℝ × ℝ ↦ deriv (obsLiftBasis P) p.1 * (y i p.2 - yv i p.2) from
      funext fun ⟨x, t⟩ ↦ partialX_obsLiftH P y yv i x t]
    have hdb : Continuous (deriv (obsLiftBasis P)) := by
      have heq : deriv (obsLiftBasis P) = fun x ↦ 1 - 2 * ((P.l + 1) / (P.l + 2)) * x :=
        funext (deriv_obsLiftBasis P)
      rw [heq]; exact continuous_const.sub (continuous_const.mul continuous_id)
    exact (hdb.comp continuous_fst).continuousOn.fun_mul
      (continuousOn_comp_snd_qBarInfty (hy_cont.fun_sub hyv_cont))
  continuousOn_partialXX := by
    have hd2 : Function.uncurry (partialXX (obsLiftH P y yv i)) =
        fun p : ℝ × ℝ ↦ (-2 * ((P.l + 1) / (P.l + 2))) * (y i p.2 - yv i p.2) := by
      ext ⟨x, t⟩; dsimp only [Function.uncurry]; rw [partialXX_def]
      have hd1 : deriv (fun z ↦ obsLiftH P y yv i z t) =
          fun z ↦ (1 - 2 * ((P.l + 1) / (P.l + 2)) * z) * (y i t - yv i t) :=
        funext fun z ↦ by rw [← deriv_obsLiftBasis]; exact partialX_obsLiftH P y yv i z t
      rw [hd1]
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * ((P.l + 1) / (P.l + 2)) * z)
          (-2 * ((P.l + 1) / (P.l + 2))) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub
          ((hasDerivAt_id x).const_mul (2 * ((P.l + 1) / (P.l + 2))))
      exact (h1.mul_const (y i t - yv i t)).deriv
    rw [hd2]
    exact (continuousOn_comp_snd_qBarInfty (hy_cont.fun_sub hyv_cont)).const_mul _
  continuousOn_partialT := by
    have hdt : Function.uncurry (partialT (obsLiftH P y yv i)) =
        fun p : ℝ × ℝ ↦ obsLiftBasis P p.1 * (deriv (y i) p.2 - deriv (yv i) p.2) := by
      ext ⟨x, t⟩; dsimp only [Function.uncurry]; rw [partialT_def]
      exact (((hy_diff t).hasDerivAt.fun_sub (hyv_diff t).hasDerivAt).const_mul
        (obsLiftBasis P x)).deriv
    rw [hdt]
    have hbasis : Continuous (obsLiftBasis P) :=
      continuous_id.sub (continuous_const.mul (continuous_id.pow 2))
    exact (hbasis.comp continuous_fst).continuousOn.fun_mul
      (continuousOn_comp_snd_qBarInfty (hy_dcont.fun_sub hyv_dcont))

/-- Equivalence between `IsObserverSystemSolution` and the lifted Neumann–Robin problem
`IsLiftedScalarNRSolution` (Section 4.2, Step 3). -/
theorem obsLiftedPhi_iff {N : ℕ} (P : MASParams N)
    {qHat : Fin N → ℝ → ℝ → ℝ} {y yv qHat₀ : Fin N → ℝ → ℝ} (i : Fin N)
    (hy_cont : ContinuousOn (y i) (Ici 0)) (hyv_cont : ContinuousOn (yv i) (Ici 0))
    (hy_diff : Differentiable ℝ (y i)) (hyv_diff : Differentiable ℝ (yv i))
    (hy_dcont : ContinuousOn (deriv (y i)) (Ici 0))
    (hyv_dcont : ContinuousOn (deriv (yv i)) (Ici 0)) :
    IsObserverSystemSolution P (qHat i) (y i) (yv i) (qHat₀ i) ↔
      IsLiftedScalarNRSolution P (obsLiftedPhi P qHat y yv i)
        (obsLiftedF P y yv i) (obsLiftedInit P qHat₀ y yv i) := by
  have hH_reg : IsClassicalParabolicField (obsLiftH P y yv i) :=
    obsLiftH_regularity P i hy_cont hyv_cont hy_diff hyv_diff hy_dcont hyv_dcont
  have hphi_eq : obsLiftedPhi P qHat y yv i = fun x t ↦ qHat i x t - obsLiftH P y yv i x t := rfl
  constructor
  · intro hsol
    refine
      { regularity := by rw [hphi_eq]; exact hsol.regularity.sub hH_reg
        pde := fun x hx t ht ↦ by
          rw [hphi_eq, partialT_sub hsol.regularity hH_reg, partialXX_sub hsol.regularity hH_reg,
            hsol.pde x hx t ht]; dsimp [obsLiftedF]; ring
        bc_left := fun t ht ↦ by
          rw [hphi_eq, partialX_sub hsol.regularity.differentiable_x hH_reg.differentiable_x,
            hsol.bc_left t ht, partialX_obsLiftH, deriv_obsLiftBasis_zero, one_mul, sub_self]
        bc_right := fun t ht ↦ by
          rw [hphi_eq, partialX_sub hsol.regularity.differentiable_x hH_reg.differentiable_x,
            hsol.bc_right t ht, partialX_obsLiftH, deriv_obsLiftBasis_one]
          dsimp [obsLiftH]; ring
        ic := fun x hx ↦ by
          change qHat i x 0 - obsLiftH P y yv i x 0 = qHat₀ i x - obsLiftH P y yv i x 0
          rw [hsol.ic x hx] }
  · intro hlift
    have hq_eq : qHat i = fun x t ↦ obsLiftedPhi P qHat y yv i x t + obsLiftH P y yv i x t := by
      ext x t; change _ = qHat i x t - obsLiftH P y yv i x t + obsLiftH P y yv i x t; ring
    refine
      { regularity := by rw [hq_eq]; exact hlift.regularity.add hH_reg
        pde := fun x hx t ht ↦ by
          rw [hq_eq, partialT_add hlift.regularity hH_reg, partialXX_add hlift.regularity hH_reg,
            hlift.pde x hx t ht]
          dsimp [obsLiftedPhi, obsLiftedF]; ring
        bc_left := fun t ht ↦ by
          have h0 := hlift.bc_left t ht
          have hd : partialX (qHat i) 0 t =
              partialX (fun x s ↦ obsLiftedPhi P qHat y yv i x s +
                obsLiftH P y yv i x s) 0 t := by rw [← hq_eq]
          rw [hd, partialX_add hlift.regularity.differentiable_x hH_reg.differentiable_x, h0,
            partialX_obsLiftH, deriv_obsLiftBasis_zero, one_mul, zero_add]
        bc_right := fun t ht ↦ by
          have h1 := hlift.bc_right t ht
          have hd : partialX (qHat i) 1 t =
              partialX (fun x s ↦ obsLiftedPhi P qHat y yv i x s +
                obsLiftH P y yv i x s) 1 t := by rw [← hq_eq]
          rw [hd, partialX_add hlift.regularity.differentiable_x hH_reg.differentiable_x, h1,
            partialX_obsLiftH, deriv_obsLiftBasis_one]
          dsimp [obsLiftH, obsLiftedPhi]; ring
        ic := fun x hx ↦ by
          have hic := hlift.ic x hx
          change qHat i x 0 - obsLiftH P y yv i x 0 = qHat₀ i x - obsLiftH P y yv i x 0 at hic
          linarith }

/-- Neumann–Robin compatibility for the initial observer datum $\hat{q}_0^{(i)}$ ensures that
the lifted initial datum $\hat{\Phi}_0^{(i)}$ satisfies homogeneous Neumann–Robin boundary
conditions. -/
theorem obsLiftedInit_compatibility {N : ℕ} (P : MASParams N)
    {qHat₀ y yv : Fin N → ℝ → ℝ} (i : Fin N)
    (hqHat₀ : Differentiable ℝ (qHat₀ i))
    (hcc_left : deriv (qHat₀ i) 0 = y i 0 - yv i 0)
    (hcc_right : deriv (qHat₀ i) 1 = -P.l * qHat₀ i 1) :
    deriv (obsLiftedInit P qHat₀ y yv i) 0 = 0 ∧
      deriv (obsLiftedInit P qHat₀ y yv i) 1 = -P.l * obsLiftedInit P qHat₀ y yv i 1 := by
  have hd : ∀ x : ℝ, deriv (obsLiftedInit P qHat₀ y yv i) x =
      deriv (qHat₀ i) x - partialX (obsLiftH P y yv i) x 0 := fun x ↦ by
    change deriv (fun z ↦ qHat₀ i z - obsLiftH P y yv i z 0) x = _
    have hh : DifferentiableAt ℝ (fun z ↦ obsLiftH P y yv i z 0) x :=
      ((hasDerivAt_obsLiftBasis P x).mul_const (y i 0 - yv i 0)).differentiableAt
    exact deriv_fun_sub (hqHat₀ x) hh
  refine ⟨?_, ?_⟩
  · rw [hd 0, hcc_left, partialX_obsLiftH, deriv_obsLiftBasis_zero, one_mul, sub_self]
  · rw [hd 1, hcc_right, partialX_obsLiftH, deriv_obsLiftBasis_one]
    dsimp [obsLiftedInit, obsLiftH]; ring

end Papers.arxiv_2605_19992

end

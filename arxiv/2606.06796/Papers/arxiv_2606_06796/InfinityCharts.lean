module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Poincaré-Type Compactification, Local Charts at Infinity, and Blow-Up Analysis

Standalone formalization of the Poincaré-type compactification, local chart vector fields
($\overline{U}_1$, $\overline{U}_2$, $\overline{V}_2$), directional blow-ups
($\{\bar{\lambda} = 1\}$, $\{\bar{x} = \pm 1\}$), pullback ODE derivations, equilibria on the
infinity boundary, Jacobians, characteristic polynomials, eigenvalues, and nullclines for both
linear ($b = 0$) and nonlinear ($b \neq 0$) parallel-plate electrostatic MEMS actuators.

## Main declarations

* `poincareDelta`, `poincareMapPos`, `poincareMapNeg`, `chartProjPos`, `chartProjNeg`:
  Poincaré-type compactification maps into $\mathbb{S}^2 \subset \mathbb{R}^3$ and central
  chart projections $g_k^{\pm}$.
* `chartU1FieldLinear`, `hasDerivAt_chartU1_linear`, `chartU1EquilMinus`, `chartU1EquilPlus`,
  `chartU1JacLinear`: linear-spring ($b = 0$) $\overline{U}_1$ chart ODE, pullback, repaired
  boundary equilibria, Jacobians, eigenvalues, and nullcline.
* `chartU2FieldLinear`, `hasDerivAt_chartU2_linear`: linear-spring $\overline{U}_2$ chart ODE,
  pullback, double-zero origin Jacobian, and nullclines.
* `chartV2FieldLinear`, `hasDerivAt_chartV2_linear`, `blowupV2Lambda1Linear`,
  `hasDerivAt_blowupV2Lambda1_linear`, `blowupV2Lambda1JacLinear`, `blowupV2XNeg1Linear`,
  `hasDerivAt_blowupV2XNeg1_linear`: linear-spring $\overline{V}_2$ chart, origin blow-ups,
  equilibria, and distinct sink eigenvalues at $E^*$.
* `chartU1FieldNonlinear`, `hasDerivAt_chartU1_nonlinear`, `chartU1JacNonlinear`: nonlinear-spring
  ($b \neq 0$) $\overline{U}_1$ chart ODE (repaired time rescaling $d\tau/ds = \lambda^{-3}$ and
  brackets), equilibria, and repaired Jacobians.
* `chartV2FieldNonlinear`, `hasDerivAt_chartV2_nonlinear`, `chartV2JacNonlinear`,
  `blowupV2Lambda1Nonlinear`, `hasDerivAt_blowupV2Lambda1_nonlinear`,
  `blowupV2Lambda1JacNonlinear`, `blowupV2XSignNonlinear`, `hasDerivAt_blowupV2XSign_nonlinear`,
  `blowupV2XSignJacNonlinear`: nonlinear-spring $\overline{V}_2$ chart, origin blow-ups,
  equilibria, and stability spectra.

## Source correspondence

Corresponds to Sections 4 and 5 of `IchidaKakunoYamane-arxiv.tex`
(`arXiv:2606.06796`): Subsection 4.1 (`sub:IKYsh-d1`), Subsection 4.2 (`sub:IKYsh-d2`,
`eq:IKYsh-d1`), Subsection 4.3 (`sub:IKYsh-d3`, `eq:IKYsh-d2`), Subsection 4.4 (`sub:IKYsh-d4`,
`eq:IKYsh-d3`–`eq:IKYsh-d5`), Subsection 5.1 (`sub:IKYsh-dib1`, `eq:IKYsh-dib1`), and
Subsection 5.2 (`sub:IKYsh-dib2`, `eq:IKYsh-dib2`–`eq:IKYsh-dib3`).

## Formalization Notes

* Subsection 4.2 (`eq:IKYsh-d1` equilibria): the roots $x_{\pm}$ of $m x^2 + c x + k = 0$ were
  printed with $+c$ instead of $-c$, and the $(2, 2)$ Jacobian entries and stability labels
  (`saddle` vs `unstable`) of $(0, x_-)$ and $(0, x_+)$ were interchanged.
* Subsection 4.4.1 (`eq:IKYsh-d4` at $E^*$): the eigenvalues are distinct
  $-(2m)^{-1} \varepsilon_0 S V^2$ and $-m^{-1} \varepsilon_0 S V^2$, not multiple roots.
* Subsection 5.1 (`eq:IKYsh-dib1`): the time rescaling is $d\tau/ds = \lambda^{-3}$ (not
  $\lambda^{-2}$), the signs after $c \lambda x$ inside $-m^{-1}[\cdots]$ in $x_\tau$ were
  inverted, and the Jacobian entries at $(0, \pm\sqrt{-b/(2m)})$ omitted the factor $4$ on the
  $(2, 2)$ entry and the $\mp$ sign on $-m^{-1} c \sqrt{-b/(2m)}$ in the $(2, 1)$ entry.
-/

public section

namespace Papers.arxiv_2606_06796

/-! ### Helper infrastructure for planar chart Jacobians and spectra -/

/-- The bounded linear map $\mathbb{R}^2 \to \mathbb{R}^2$ associated with a $2 \times 2$ real
matrix. -/
noncomputable def chartJacCLM (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2)
      map_add' := fun u v => by ext <;> simp <;> ring
      map_smul' := fun r u => by ext <;> simp <;> ring }

@[simp]
theorem chartJacCLM_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    chartJacCLM J v = (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2) := by rfl

@[simp]
theorem chartJacCLM_zero : chartJacCLM 0 = 0 := by
  apply ContinuousLinearMap.ext; intro v; ext <;> simp

private def fin2ProdEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem chartJacCLM_conj_eq_toLin' (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartJacCLM J).toLinearMap =
      fin2ProdEquiv.toLinearMap.comp (J.toLin'.comp fin2ProdEquiv.symm.toLinearMap) := by
  apply LinearMap.ext; intro v
  apply Prod.ext <;> simp [fin2ProdEquiv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Eigenvalues of `chartJacCLM J` on $\mathbb{R}^2$ coincide with eigenvalues of `J.toLin'`. -/
theorem hasEigenvalue_chartJacCLM_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (chartJacCLM J).toLinearMap μ ↔
      Module.End.HasEigenvalue J.toLin' μ := by
  have hconj := chartJacCLM_conj_eq_toLin' J
  constructor
  · intro hg
    obtain ⟨w, hw⟩ := hg.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun h0 =>
      hw.2 (fin2ProdEquiv.symm.map_eq_zero_iff.mp h0)⟩
    rw [Module.End.mem_eigenspace_iff]
    have h1 : fin2ProdEquiv (J.toLin' (fin2ProdEquiv.symm w)) =
        (chartJacCLM J).toLinearMap w := by rw [hconj]; rfl
    have h2 : fin2ProdEquiv (J.toLin' (fin2ProdEquiv.symm w)) =
        fin2ProdEquiv (μ • fin2ProdEquiv.symm w) := by
      rw [h1, hw.apply_eq_smul, map_smul, fin2ProdEquiv.apply_symm_apply]
    exact fin2ProdEquiv.injective h2
  · intro hf
    obtain ⟨v, hv⟩ := hf.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, fun h0 =>
      hv.2 (fin2ProdEquiv.map_eq_zero_iff.mp h0)⟩
    rw [Module.End.mem_eigenspace_iff, hconj]; simp [hv.apply_eq_smul]

private theorem charpoly_of_lowerTri (J : Matrix (Fin 2) (Fin 2) ℝ) (h01 : J 0 1 = 0) :
    J.charpoly = (Polynomial.X - Polynomial.C (J 0 0)) *
      (Polynomial.X - Polynomial.C (J 1 1)) := by
  have hU : (Matrix.transpose J).IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular (Matrix.transpose J) hU,
    Fin.prod_univ_two]
  simp

private theorem hasEigenvalue_of_lowerTri (J : Matrix (Fin 2) (Fin 2) ℝ) (h01 : J 0 1 = 0)
    (μ : ℝ) : Module.End.HasEigenvalue J.toLin' μ ↔ μ = J 0 0 ∨ μ = J 1 1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_of_lowerTri J h01, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

private theorem hasFDerivAt_fst_sq_mul {x : ℝ} {h : ℝ × ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (0, x)) :
    HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2 * h p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, x) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, x) := by
    refine ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0, x) hfst).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  refine (h1.fun_mul hh.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp

private theorem hasFDerivAt_snd_sq_mul {h : ℝ × ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (0, 0)) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2 * h p) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    refine ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0, 0) hsnd).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  refine (h1.fun_mul hh.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp

private theorem hasFDerivAt_fst_mul {x : ℝ} {h : ℝ × ℝ → ℝ} {h' : ℝ × ℝ →L[ℝ] ℝ}
    (hh : HasFDerivAt h h' (0, x)) :
    HasFDerivAt (fun p : ℝ × ℝ => p.1 * h p)
      (h (0, x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x) :=
    hasFDerivAt_fst
  refine (hfst.fun_mul hh).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp

private theorem hasFDerivAt_fst_pow_snd {x c : ℝ} (k : ℕ) :
    HasFDerivAt (fun p : ℝ × ℝ => c * p.1 * p.2 ^ k)
      ((c * x ^ k) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x) := by
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, x) :=
    hasFDerivAt_snd
  have hpow := (hasDerivAt_pow k x).comp_hasFDerivAt (0, x) hsnd
  refine (hasFDerivAt_fst_mul (hpow.const_mul c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => by dsimp; ring) |>.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp

private theorem hasFDerivAt_snd_pow_at (x : ℝ) (k : ℕ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ k)
      ((k * x ^ (k - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, x) := by
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, x) :=
    hasFDerivAt_snd
  refine ((hasDerivAt_pow k x).comp_hasFDerivAt (0, x) hsnd).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp

private theorem hasFDerivAt_eq_of_add_zero_rem (F : ℝ × ℝ → ℝ) {G H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {g' h' : ℝ × ℝ →L[ℝ] ℝ} (hG : HasFDerivAt G g' p) (hH : HasFDerivAt H h' p)
    (hEq : ∀ q, G q + H q = F q) (hh' : h' = 0 := by simp) : HasFDerivAt F g' p :=
  ((hG.fun_add hH).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q =>
    (hEq q).symm)).congr_fderiv (by simp [hh'])

private theorem hasFDerivAt_zero_origin {F₁ F₂ : ℝ × ℝ → ℝ}
    (h1 : HasFDerivAt F₁ (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0))
    (h2 : HasFDerivAt F₂ (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0)) :
    HasFDerivAt (fun q => (F₁ q, F₂ q)) (chartJacCLM (0 : Matrix (Fin 2) (Fin 2) ℝ)) (0, 0) := by
  refine (h1.prodMk h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; ext <;> simp

private theorem hasFDerivAt_lowerTri_chart {F₁ F₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a c d : ℝ}
    {f₁' f₂' : ℝ × ℝ →L[ℝ] ℝ} (h1 : HasFDerivAt F₁ f₁' p) (h2 : HasFDerivAt F₂ f₂' p)
    (hf1 : ∀ v : ℝ × ℝ, f₁' v = a * v.1) (hf2 : ∀ v : ℝ × ℝ, f₂' v = c * v.1 + d * v.2) :
    HasFDerivAt (fun q => (F₁ q, F₂ q))
      (chartJacCLM (Matrix.of fun i j : Fin 2 =>
        match i, j with | 0, 0 => a | 0, 1 => 0 | 1, 0 => c | 1, 1 => d)) p := by
  refine (h1.prodMk h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  apply Prod.ext <;> simp [hf1 v, hf2 v, chartJacCLM_apply]

/-! ### Subsection 4.1: Poincaré-type compactifications (`sub:IKYsh-d1`) -/

/-- Scaling factor $\Delta(\phi, \psi) = \sqrt{\phi^2 + \psi^2 + 1}$ of the Poincaré-type
compactification. -/
noncomputable def poincareDelta (φ ψ : ℝ) : ℝ := Real.sqrt (φ ^ 2 + ψ ^ 2 + 1)

theorem poincareDelta_def (φ ψ : ℝ) : poincareDelta φ ψ = Real.sqrt (φ ^ 2 + ψ ^ 2 + 1) := by rfl

theorem one_le_poincareDelta (φ ψ : ℝ) : 1 ≤ poincareDelta φ ψ := by
  rw [poincareDelta_def]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (φ ^ 2 + ψ ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg φ, sq_nonneg ψ])

theorem poincareDelta_pos (φ ψ : ℝ) : 0 < poincareDelta φ ψ :=
  lt_of_lt_of_le zero_lt_one (one_le_poincareDelta φ ψ)

theorem poincareDelta_ne_zero (φ ψ : ℝ) : poincareDelta φ ψ ≠ 0 := (poincareDelta_pos φ ψ).ne'

theorem poincareDelta_sq (φ ψ : ℝ) : poincareDelta φ ψ ^ 2 = φ ^ 2 + ψ ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- Upper-hemisphere Poincaré embedding $f^+(\phi, \psi) = \Delta^{-1}(\phi, \psi, 1)$. -/
noncomputable def poincareMapPos (p : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => match i with
    | 0 => p.1 / poincareDelta p.1 p.2
    | 1 => p.2 / poincareDelta p.1 p.2
    | 2 => 1 / poincareDelta p.1 p.2

/-- Lower-hemisphere Poincaré embedding $f^-(\phi, \psi) = -f^+(\phi, \psi)$. -/
noncomputable def poincareMapNeg (p : ℝ × ℝ) : Fin 3 → ℝ := -poincareMapPos p

@[simp] theorem poincareMapPos_zero (p : ℝ × ℝ) :
    poincareMapPos p 0 = p.1 / poincareDelta p.1 p.2 := by rfl
@[simp] theorem poincareMapPos_one (p : ℝ × ℝ) :
    poincareMapPos p 1 = p.2 / poincareDelta p.1 p.2 := by rfl
@[simp] theorem poincareMapPos_two (p : ℝ × ℝ) :
    poincareMapPos p 2 = 1 / poincareDelta p.1 p.2 := by rfl
@[simp] theorem poincareMapNeg_apply (p : ℝ × ℝ) (i : Fin 3) :
    poincareMapNeg p i = -poincareMapPos p i := by rfl

/-- The unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
def unitSphereS2 : Set (Fin 3 → ℝ) := {y | ∑ i : Fin 3, y i ^ 2 = 1}
/-- The equator $\mathbb{S}^1 = \{y \in \mathbb{S}^2 \mid y_3 = 0\}$ representing infinity. -/
def equatorS1 : Set (Fin 3 → ℝ) := {y ∈ unitSphereS2 | y 2 = 0}
/-- The open upper hemisphere $H_+ = \{y \in \mathbb{S}^2 \mid y_3 > 0\}$. -/
def hemispherePos : Set (Fin 3 → ℝ) := {y ∈ unitSphereS2 | 0 < y 2}
/-- The open lower hemisphere $H_- = \{y \in \mathbb{S}^2 \mid y_3 < 0\}$. -/
def hemisphereNeg : Set (Fin 3 → ℝ) := {y ∈ unitSphereS2 | y 2 < 0}
/-- The chart domain $U_k = \{y \in \mathbb{S}^2 \mid y_k > 0\}$. -/
def chartDomU (k : Fin 3) : Set (Fin 3 → ℝ) := {y ∈ unitSphereS2 | 0 < y k}
/-- The chart domain $V_k = \{y \in \mathbb{S}^2 \mid y_k < 0\}$. -/
def chartDomV (k : Fin 3) : Set (Fin 3 → ℝ) := {y ∈ unitSphereS2 | y k < 0}
/-- The tangent projection plane $\overline{U}_k = \{y \in \mathbb{R}^3 \mid y_k = 1\}$. -/
def chartPlaneU (k : Fin 3) : Set (Fin 3 → ℝ) := {y | y k = 1}
/-- The tangent projection plane $\overline{V}_k = \{y \in \mathbb{R}^3 \mid y_k = -1\}$. -/
def chartPlaneV (k : Fin 3) : Set (Fin 3 → ℝ) := {y | y k = -1}

theorem poincareMapPos_sum_sq_eq_one (p : ℝ × ℝ) : ∑ i : Fin 3, poincareMapPos p i ^ 2 = 1 := by
  have hΔ := poincareDelta_ne_zero p.1 p.2
  have hsq := poincareDelta_sq p.1 p.2
  rw [Fin.sum_univ_three]; simp only [poincareMapPos_zero, poincareMapPos_one, poincareMapPos_two]
  field_simp; linarith

theorem poincareMapNeg_sum_sq_eq_one (p : ℝ × ℝ) : ∑ i : Fin 3, poincareMapNeg p i ^ 2 = 1 := by
  simpa [poincareMapNeg, neg_sq] using poincareMapPos_sum_sq_eq_one p

theorem poincareMapPos_mem_unitSphereS2 (p : ℝ × ℝ) : poincareMapPos p ∈ unitSphereS2 :=
  poincareMapPos_sum_sq_eq_one p

theorem poincareMapNeg_mem_unitSphereS2 (p : ℝ × ℝ) : poincareMapNeg p ∈ unitSphereS2 :=
  poincareMapNeg_sum_sq_eq_one p

theorem poincareMapPos_mem_euclideanSphere (p : ℝ × ℝ) :
    WithLp.toLp 2 (poincareMapPos p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [poincareMapPos_sum_sq_eq_one p, Real.sqrt_one]

theorem poincareMapNeg_mem_euclideanSphere (p : ℝ × ℝ) :
    WithLp.toLp 2 (poincareMapNeg p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [poincareMapNeg_sum_sq_eq_one p, Real.sqrt_one]

theorem poincareMapPos_mem_hemispherePos (p : ℝ × ℝ) : poincareMapPos p ∈ hemispherePos :=
  ⟨poincareMapPos_mem_unitSphereS2 p, by
    rw [poincareMapPos_two]; exact one_div_pos.mpr (poincareDelta_pos p.1 p.2)⟩

theorem poincareMapNeg_mem_hemisphereNeg (p : ℝ × ℝ) : poincareMapNeg p ∈ hemisphereNeg :=
  ⟨poincareMapNeg_mem_unitSphereS2 p, by
    rw [poincareMapNeg_apply, poincareMapPos_two, neg_lt_zero]
    exact one_div_pos.mpr (poincareDelta_pos p.1 p.2)⟩

/-- Central projection $g_k^+(y) = (y_m / y_k, y_n / y_k)$ for $m < n$ and $m, n \neq k$. -/
noncomputable def chartProjPos (k : Fin 3) (y : Fin 3 → ℝ) : ℝ × ℝ := match k with
  | 0 => (y 1 / y 0, y 2 / y 0) | 1 => (y 0 / y 1, y 2 / y 1) | 2 => (y 0 / y 2, y 1 / y 2)

/-- Opposite central projection $g_k^-(y) = -g_k^+(y)$ on $V_k$. -/
noncomputable def chartProjNeg (k : Fin 3) (y : Fin 3 → ℝ) : ℝ × ℝ := -chartProjPos k y

theorem chartProjPos_zero_poincareMapPos {φ ψ : ℝ} (hφ : φ ≠ 0) :
    chartProjPos 0 (poincareMapPos (φ, ψ)) = (ψ / φ, 1 / φ) := by
  have hΔ := poincareDelta_ne_zero φ ψ
  simp only [chartProjPos, poincareMapPos_zero, poincareMapPos_one, poincareMapPos_two]
  ext <;> field_simp
theorem chartProjNeg_zero_poincareMapPos {φ ψ : ℝ} (hφ : φ ≠ 0) :
    chartProjNeg 0 (poincareMapPos (φ, ψ)) = (-(ψ / φ), -(1 / φ)) := by
  rw [chartProjNeg, chartProjPos_zero_poincareMapPos hφ]; rfl
theorem chartProjPos_one_poincareMapPos {φ ψ : ℝ} (hψ : ψ ≠ 0) :
    chartProjPos 1 (poincareMapPos (φ, ψ)) = (φ / ψ, 1 / ψ) := by
  have hΔ := poincareDelta_ne_zero φ ψ
  simp only [chartProjPos, poincareMapPos_zero, poincareMapPos_one, poincareMapPos_two]
  ext <;> field_simp
theorem chartProjNeg_one_poincareMapPos {φ ψ : ℝ} (hψ : ψ ≠ 0) :
    chartProjNeg 1 (poincareMapPos (φ, ψ)) = (-(φ / ψ), -(1 / ψ)) := by
  rw [chartProjNeg, chartProjPos_one_poincareMapPos hψ]; rfl
theorem chartProjPos_two_poincareMapPos (φ ψ : ℝ) :
    chartProjPos 2 (poincareMapPos (φ, ψ)) = (φ, ψ) := by
  have hΔ := poincareDelta_ne_zero φ ψ
  simp only [chartProjPos, poincareMapPos_zero, poincareMapPos_one, poincareMapPos_two]
  ext <;> field_simp
theorem chartProjNeg_two_poincareMapPos (φ ψ : ℝ) :
    chartProjNeg 2 (poincareMapPos (φ, ψ)) = (-φ, -ψ) := by
  rw [chartProjNeg, chartProjPos_two_poincareMapPos]; rfl
theorem chartProjPos_poincareMapNeg (k : Fin 3) (p : ℝ × ℝ) :
    chartProjPos k (poincareMapNeg p) = chartProjPos k (poincareMapPos p) := by
  fin_cases k <;> simp [chartProjPos, poincareMapNeg]
theorem chartProjNeg_poincareMapNeg (k : Fin 3) (p : ℝ × ℝ) :
    chartProjNeg k (poincareMapNeg p) = chartProjNeg k (poincareMapPos p) := by
  simp [chartProjNeg, chartProjPos_poincareMapNeg]

theorem poincareMapPos_chartProjPos_two {y : Fin 3 → ℝ} (hy : y ∈ hemispherePos) :
    poincareMapPos (chartProjPos 2 y) = y := by
  rcases hy with ⟨hyS, hy2⟩
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    simpa [unitSphereS2, Fin.sum_univ_three] using hyS
  have hy2ne : y 2 ≠ 0 := hy2.ne'
  have hΔsq : (y 0 / y 2) ^ 2 + (y 1 / y 2) ^ 2 + 1 = (1 / y 2) ^ 2 := by field_simp; linarith
  have hΔ : poincareDelta (y 0 / y 2) (y 1 / y 2) = 1 / y 2 := by
    rw [poincareDelta_def, hΔsq, Real.sqrt_sq (one_div_nonneg.mpr hy2.le)]
  ext i; fin_cases i <;> simp [chartProjPos, hΔ] <;> field_simp

/-! ### Subsection 4.2: Linear spring ($b = 0$) chart $\overline{U}_1$ (`sub:IKYsh-d2`) -/

/-- The $\overline{U}_1$ local chart vector field in coordinates $(\lambda, x)$ for $b = 0$. -/
noncomputable def chartU1FieldLinear (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * p.2,
    -(c / m) * p.2 - k / m + (k * g / m) * p.1 - ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3 - p.2 ^ 2)

theorem chartU1FieldLinear_def (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    chartU1FieldLinear m c k g ε₀ S V p = (-p.1 * p.2,
      -(c / m) * p.2 - k / m + (k * g / m) * p.1 -
        ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3 - p.2 ^ 2) := by rfl

/-- Pullback ODE theorem on $\overline{U}_1$ for $b = 0$: under $\phi = \lambda^{-1}$,
$\psi = x / \lambda$, and time rescaling $d\tau / ds = \lambda^{-2}$ ($ds / d\tau = \lambda^2$),
solutions to the $b = 0$ desingularized $s$-system pull back to `chartU1FieldLinear`. -/
theorem hasDerivAt_chartU1_linear {m c k g ε₀ S V : ℝ} {φ ψ s : ℝ → ℝ} {τ : ℝ}
    (hφ_ne : φ (s τ) ≠ 0)
    (hφ : HasDerivAt φ (φ (s τ) ^ 2 * ψ (s τ)) (s τ))
    (hψ : HasDerivAt ψ (-(c / m) * φ (s τ) ^ 2 * ψ (s τ) - (k / m) * φ (s τ) ^ 3 +
      (k * g / m) * φ (s τ) ^ 2 - ε₀ * S * V ^ 2 / (2 * m)) (s τ))
    (hs : HasDerivAt s ((φ (s τ))⁻¹ ^ 2) τ) :
    HasDerivAt (fun t => ((φ (s t))⁻¹, ψ (s t) / φ (s t)))
      (chartU1FieldLinear m c k g ε₀ S V ((φ (s τ))⁻¹, ψ (s τ) / φ (s τ))) τ := by
  have hφc := hφ.comp τ hs
  have hψc := hψ.comp τ hs
  have hlam : HasDerivAt (fun t => (φ (s t))⁻¹)
      (chartU1FieldLinear m c k g ε₀ S V ((φ (s τ))⁻¹, ψ (s τ) / φ (s τ))).1 τ := by
    refine (hφc.inv hφ_ne).congr_deriv ?_
    dsimp; simp only [chartU1FieldLinear]; field_simp [hφ_ne]
  have hx : HasDerivAt (fun t => ψ (s t) / φ (s t))
      (chartU1FieldLinear m c k g ε₀ S V ((φ (s τ))⁻¹, ψ (s τ) / φ (s τ))).2 τ := by
    refine (hψc.div hφc hφ_ne).congr_deriv ?_
    dsimp; simp only [chartU1FieldLinear]; field_simp [hφ_ne]
  exact hlam.prodMk hx

/-- The smaller root $x_- = (-c - \sqrt{c^2 - 4km})/(2m)$ of $m x^2 + c x + k = 0$. -/
noncomputable def chartU1EquilMinus (m c k : ℝ) : ℝ :=
  (-c - Real.sqrt (c ^ 2 - 4 * k * m)) / (2 * m)

/-- The larger root $x_+ = (-c + \sqrt{c^2 - 4km})/(2m)$ of $m x^2 + c x + k = 0$. -/
noncomputable def chartU1EquilPlus (m c k : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 - 4 * k * m)) / (2 * m)

theorem chartU1FieldLinear_zero_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (c k g ε₀ S V x : ℝ) :
    chartU1FieldLinear m c k g ε₀ S V (0, x) = (0, 0) ↔ m * x ^ 2 + c * x + k = 0 := by
  simp only [chartU1FieldLinear, Prod.mk.injEq, neg_zero, zero_mul, true_and]
  constructor
  · intro h
    have hmul : m * (-(c / m) * x - k / m + k * g / m * 0 -
        ε₀ * S * V ^ 2 / (2 * m) * 0 ^ 3 - x ^ 2) = 0 := by rw [h, mul_zero]
    field_simp [hm] at hmul; linarith
  · intro h; field_simp [hm]; linarith

theorem chartU1FieldLinear_zero_ne_zero_of_disc_lt {m c k : ℝ} (hm : 0 < m)
    (hdisc : c ^ 2 - 4 * k * m < 0) (g ε₀ S V x : ℝ) :
    chartU1FieldLinear m c k g ε₀ S V (0, x) ≠ (0, 0) := by
  rw [ne_eq, chartU1FieldLinear_zero_eq_zero_iff hm.ne']
  have hsq : 4 * m * (m * x ^ 2 + c * x + k) = (2 * m * x + c) ^ 2 - (c ^ 2 - 4 * k * m) := by
    ring
  nlinarith [sq_nonneg (2 * m * x + c)]

theorem chartU1FieldLinear_zero_eq_zero_iff_of_disc_eq {m c k : ℝ} (hm : m ≠ 0)
    (hdisc : c ^ 2 - 4 * k * m = 0) (g ε₀ S V x : ℝ) :
    chartU1FieldLinear m c k g ε₀ S V (0, x) = (0, 0) ↔ x = -c / (2 * m) := by
  rw [chartU1FieldLinear_zero_eq_zero_iff hm]
  have hfac : 4 * m * (m * x ^ 2 + c * x + k) = (2 * m * x + c) ^ 2 - (c ^ 2 - 4 * k * m) := by
    ring
  constructor
  · intro hx
    have h0 : 4 * m * (m * x ^ 2 + c * x + k) = 0 := by rw [hx, mul_zero]
    have hlin : 2 * m * x + c = 0 := sq_eq_zero_iff.mp (by linarith)
    field_simp [hm]; linarith
  · intro hx; subst hx
    exact (mul_eq_zero.mp (by field_simp [hm]; linarith)).resolve_left (by simp [hm])

theorem chartU1FieldLinear_zero_eq_zero_iff_of_disc_gt {m c k : ℝ} (hm : m ≠ 0)
    (hdisc : 0 ≤ c ^ 2 - 4 * k * m) (g ε₀ S V x : ℝ) :
    chartU1FieldLinear m c k g ε₀ S V (0, x) = (0, 0) ↔
      x = chartU1EquilMinus m c k ∨ x = chartU1EquilPlus m c k := by
  rw [chartU1FieldLinear_zero_eq_zero_iff hm]
  have hsq : Real.sqrt (c ^ 2 - 4 * k * m) ^ 2 = c ^ 2 - 4 * k * m := Real.sq_sqrt hdisc
  have hfac : 4 * m * (m * x ^ 2 + c * x + k) =
      (2 * m * x + c + Real.sqrt (c ^ 2 - 4 * k * m)) *
        (2 * m * x + c - Real.sqrt (c ^ 2 - 4 * k * m)) := by nlinarith [hsq]
  constructor
  · intro hx
    have h0 : 4 * m * (m * x ^ 2 + c * x + k) = 0 := by rw [hx, mul_zero]
    rcases mul_eq_zero.mp (by linarith : (2 * m * x + c + Real.sqrt (c ^ 2 - 4 * k * m)) *
        (2 * m * x + c - Real.sqrt (c ^ 2 - 4 * k * m)) = 0) with h | h
    · left; rw [chartU1EquilMinus]; field_simp [hm]; linarith
    · right; rw [chartU1EquilPlus]; field_simp [hm]; linarith
  · rintro (rfl | rfl)
    · have h0 : 2 * m * chartU1EquilMinus m c k + c + Real.sqrt (c ^ 2 - 4 * k * m) = 0 := by
        rw [chartU1EquilMinus]; field_simp [hm]; ring
      exact (mul_eq_zero.mp (by rw [hfac, h0, zero_mul])).resolve_left (by simp [hm])
    · have h0 : 2 * m * chartU1EquilPlus m c k + c - Real.sqrt (c ^ 2 - 4 * k * m) = 0 := by
        rw [chartU1EquilPlus]; field_simp [hm]; ring
      exact (mul_eq_zero.mp (by rw [hfac, h0, mul_zero])).resolve_left (by simp [hm])

theorem chartU1EquilMinus_lt_chartU1EquilPlus_lt_zero {m c k : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) (hdisc : 0 < c ^ 2 - 4 * k * m) :
    chartU1EquilMinus m c k < chartU1EquilPlus m c k ∧ chartU1EquilPlus m c k < 0 := by
  have hsqrt_pos : 0 < Real.sqrt (c ^ 2 - 4 * k * m) := Real.sqrt_pos.mpr hdisc
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4 * k * m) < c := by
    calc Real.sqrt (c ^ 2 - 4 * k * m) < Real.sqrt (c ^ 2) :=
          Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
      _ = c := Real.sqrt_sq hc.le
  refine ⟨?_, ?_⟩
  · rw [chartU1EquilMinus, chartU1EquilPlus]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · rw [chartU1EquilPlus]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Jacobian matrix of `chartU1FieldLinear` at $(0, x)$. -/
noncomputable def chartU1JacLinear (m c k g x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with | 0, 0 => -x | 0, 1 => 0 | 1, 0 => k * g / m | 1, 1 => -(c / m) - 2 * x

theorem hasFDerivAt_chartU1FieldLinear_zero (m c k g ε₀ S V x : ℝ) :
    HasFDerivAt (chartU1FieldLinear m c k g ε₀ S V)
      (chartJacCLM (chartU1JacLinear m c k g x)) (0, x) := by
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ => -p.1 * p.2)
      ((-x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x) := by
    refine (hasFDerivAt_fst_pow_snd (x := x) (c := -1) 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by ring) |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  have hlin := ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, x))).const_mul
    (-(c / m))).fun_sub (hasFDerivAt_const (k / m) (0, x))).fun_add
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, x))).const_mul (k * g / m))).fun_sub
    (hasFDerivAt_snd_pow_at x 2)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartU1FieldLinear m c k g ε₀ S V p).2)
    hlin (hasFDerivAt_fst_sq_mul (x := x)
      (h := fun p : ℝ × ℝ => -(ε₀ * S * V ^ 2 / (2 * m) * p.1)) (by fun_prop))
    (fun p => by simp only [chartU1FieldLinear]; ring)
  refine hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => by simp) (fun v => ?_)
  simp [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', div_eq_mul_inv]; ring

theorem chartU1JacLinear_charpoly (m c k g x : ℝ) :
    (chartU1JacLinear m c k g x).charpoly =
      (Polynomial.X - Polynomial.C (-x)) * (Polynomial.X - Polynomial.C (-(c / m) - 2 * x)) :=
  charpoly_of_lowerTri (chartU1JacLinear m c k g x) rfl

theorem chartU1JacLinear_hasEigenvalue_iff (m c k g x μ : ℝ) :
    Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin' μ ↔
      μ = -x ∨ μ = -(c / m) - 2 * x :=
  hasEigenvalue_of_lowerTri (chartU1JacLinear m c k g x) rfl μ

theorem chartU1JacLinear_at_minus_eigs {m c k g : ℝ} (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (hdisc : 0 < c ^ 2 - 4 * k * m) :
    let x := chartU1EquilMinus m c k
    Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin' (-x) ∧
      Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin'
        (Real.sqrt (c ^ 2 - 4 * k * m) / m) ∧
      0 < -x ∧ -(c / m) - 2 * x = Real.sqrt (c ^ 2 - 4 * k * m) / m ∧
      0 < Real.sqrt (c ^ 2 - 4 * k * m) / m := by
  intro x
  have hxneg : x < 0 := (chartU1EquilMinus_lt_chartU1EquilPlus_lt_zero hm hc hk hdisc).1.trans
    (chartU1EquilMinus_lt_chartU1EquilPlus_lt_zero hm hc hk hdisc).2
  have h22 : -(c / m) - 2 * x = Real.sqrt (c ^ 2 - 4 * k * m) / m := by
    change -(c / m) - 2 * chartU1EquilMinus m c k = Real.sqrt (c ^ 2 - 4 * k * m) / m
    rw [chartU1EquilMinus]; field_simp [hm.ne']; ring
  refine ⟨(chartU1JacLinear_hasEigenvalue_iff m c k g x (-x)).mpr (Or.inl rfl), ?_,
    neg_pos.mpr hxneg, h22, div_pos (Real.sqrt_pos.mpr hdisc) hm⟩
  rw [chartU1JacLinear_hasEigenvalue_iff, h22]; exact Or.inr rfl

theorem chartU1JacLinear_at_plus_eigs {m c k g : ℝ} (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (hdisc : 0 < c ^ 2 - 4 * k * m) :
    let x := chartU1EquilPlus m c k
    Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin' (-x) ∧
      Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin'
        (-Real.sqrt (c ^ 2 - 4 * k * m) / m) ∧
      0 < -x ∧ -(c / m) - 2 * x = -Real.sqrt (c ^ 2 - 4 * k * m) / m ∧
      -Real.sqrt (c ^ 2 - 4 * k * m) / m < 0 := by
  intro x
  have hxneg : x < 0 := (chartU1EquilMinus_lt_chartU1EquilPlus_lt_zero hm hc hk hdisc).2
  have h22 : -(c / m) - 2 * x = -Real.sqrt (c ^ 2 - 4 * k * m) / m := by
    change -(c / m) - 2 * chartU1EquilPlus m c k = -Real.sqrt (c ^ 2 - 4 * k * m) / m
    rw [chartU1EquilPlus]; field_simp [hm.ne']; ring
  refine ⟨(chartU1JacLinear_hasEigenvalue_iff m c k g x (-x)).mpr (Or.inl rfl), ?_,
    neg_pos.mpr hxneg, h22, div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr hdisc)) hm⟩
  rw [chartU1JacLinear_hasEigenvalue_iff, h22]; exact Or.inr rfl

theorem chartU1JacLinear_at_degenerate_eigs {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (k g : ℝ) :
    let x := -c / (2 * m)
    Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin' (c / (2 * m)) ∧
      Module.End.HasEigenvalue (chartU1JacLinear m c k g x).toLin' 0 ∧
      0 < c / (2 * m) := by
  intro x
  have h11 : -x = c / (2 * m) := by change -(-c / (2 * m)) = c / (2 * m); ring
  have h22 : -(c / m) - 2 * x = 0 := by
    change -(c / m) - 2 * (-c / (2 * m)) = 0; field_simp [hm.ne']; ring
  refine ⟨?_, ?_, div_pos hc (by positivity)⟩
  · rw [chartU1JacLinear_hasEigenvalue_iff, h11]; exact Or.inl rfl
  · rw [chartU1JacLinear_hasEigenvalue_iff, h22]; exact Or.inr rfl

theorem chartU1FieldLinear_fst_pos_of_pos_neg {m c k g ε₀ S V lam x : ℝ}
    (hlam : 0 < lam) (hx : x < 0) :
    0 < (chartU1FieldLinear m c k g ε₀ S V (lam, x)).1 := by
  change 0 < -lam * x; nlinarith

/-! ### Subsection 4.3: Linear spring ($b = 0$) chart $\overline{U}_2$ (`sub:IKYsh-d3`) -/

/-- The $\overline{U}_2$ local chart vector field in coordinates $(\lambda, x)$ for $b = 0$. -/
noncomputable def chartU2FieldLinear (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c / m * p.1 * p.2 ^ 2 + k / m * p.1 * p.2 ^ 3 - k * g / m * p.1 ^ 2 * p.2 ^ 2 +
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 4,
    p.2 ^ 2 + c / m * p.2 ^ 3 + k / m * p.2 ^ 4 - k * g / m * p.1 * p.2 ^ 3 +
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3 * p.2)

theorem chartU2FieldLinear_def (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    chartU2FieldLinear m c k g ε₀ S V p = (c / m * p.1 * p.2 ^ 2 + k / m * p.1 * p.2 ^ 3 -
      k * g / m * p.1 ^ 2 * p.2 ^ 2 + ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 4,
      p.2 ^ 2 + c / m * p.2 ^ 3 + k / m * p.2 ^ 4 - k * g / m * p.1 * p.2 ^ 3 +
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3 * p.2) := by rfl

/-- Pullback ODE theorem on $\overline{U}_2$ for $b = 0$: under $\phi = x / \lambda$,
$\psi = \lambda^{-1}$, and $d\tau / ds = \lambda^{-2}$, solutions to the $b = 0$
desingularized $s$-system pull back to `chartU2FieldLinear`. -/
theorem hasDerivAt_chartU2_linear {m c k g ε₀ S V : ℝ} {φ ψ s : ℝ → ℝ} {τ : ℝ}
    (hψ_ne : ψ (s τ) ≠ 0)
    (hφ : HasDerivAt φ (φ (s τ) ^ 2 * ψ (s τ)) (s τ))
    (hψ : HasDerivAt ψ (-(c / m) * φ (s τ) ^ 2 * ψ (s τ) - (k / m) * φ (s τ) ^ 3 +
      (k * g / m) * φ (s τ) ^ 2 - ε₀ * S * V ^ 2 / (2 * m)) (s τ))
    (hs : HasDerivAt s ((ψ (s τ))⁻¹ ^ 2) τ) :
    HasDerivAt (fun t => ((ψ (s t))⁻¹, φ (s t) / ψ (s t)))
      (chartU2FieldLinear m c k g ε₀ S V ((ψ (s τ))⁻¹, φ (s τ) / ψ (s τ))) τ := by
  have hφc := hφ.comp τ hs
  have hψc := hψ.comp τ hs
  have hlam : HasDerivAt (fun t => (ψ (s t))⁻¹)
      (chartU2FieldLinear m c k g ε₀ S V ((ψ (s τ))⁻¹, φ (s τ) / ψ (s τ))).1 τ := by
    refine (hψc.inv hψ_ne).congr_deriv ?_
    dsimp; simp only [chartU2FieldLinear]; field_simp [hψ_ne]; ring
  have hx : HasDerivAt (fun t => φ (s t) / ψ (s t))
      (chartU2FieldLinear m c k g ε₀ S V ((ψ (s τ))⁻¹, φ (s τ) / ψ (s τ))).2 τ := by
    refine (hφc.div hψc hψ_ne).congr_deriv ?_
    dsimp; simp only [chartU2FieldLinear]; field_simp [hψ_ne]; ring
  exact hlam.prodMk hx

@[simp]
theorem chartU2FieldLinear_zero_zero (m c k g ε₀ S V : ℝ) :
    chartU2FieldLinear m c k g ε₀ S V (0, 0) = (0, 0) := by simp [chartU2FieldLinear]

theorem chartU2FieldLinear_zero_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (c k g ε₀ S V x : ℝ) :
    chartU2FieldLinear m c k g ε₀ S V (0, x) = (0, 0) ↔
      x = 0 ∨ k * x ^ 2 + c * x + m = 0 := by
  simp only [chartU2FieldLinear, Prod.mk.injEq, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, add_zero, true_and]
  have hfac : m * (x ^ 2 + c / m * x ^ 3 + k / m * x ^ 4) =
      x ^ 2 * (k * x ^ 2 + c * x + m) := by field_simp [hm]; ring
  constructor
  · intro hx
    rcases mul_eq_zero.mp (by rw [← hfac, hx, mul_zero]) with hx2 | hq
    · exact Or.inl (sq_eq_zero_iff.mp hx2)
    · exact Or.inr hq
  · rintro (rfl | hq)
    · simp
    · exact (mul_eq_zero.mp (by rw [hfac, hq, mul_zero])).resolve_left hm

theorem chartU2FieldLinear_zero_unique_nonneg {m c k : ℝ} (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (g ε₀ S V : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    chartU2FieldLinear m c k g ε₀ S V (0, x) = (0, 0) ↔ x = 0 := by
  rw [chartU2FieldLinear_zero_eq_zero_iff hm.ne']
  constructor
  · rintro (rfl | hq)
    · rfl
    · nlinarith [sq_nonneg x]
  · exact Or.inl

theorem hasFDerivAt_chartU2FieldLinear_zero_zero (m c k g ε₀ S V : ℝ) :
    HasFDerivAt (chartU2FieldLinear m c k g ε₀ S V)
      (chartJacCLM (0 : Matrix (Fin 2) (Fin 2) ℝ)) (0, 0) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartU2FieldLinear m c k g ε₀ S V p).1)
    (hasFDerivAt_snd_sq_mul (h := fun p : ℝ × ℝ => c / m * p.1 + k / m * p.1 * p.2) (by fun_prop))
    (hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      -(k * g / m * p.2 ^ 2) + ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 2) (by fun_prop))
    (fun p => by simp only [chartU2FieldLinear]; ring)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartU2FieldLinear m c k g ε₀ S V p).2)
    (hasFDerivAt_snd_sq_mul (h := fun p : ℝ × ℝ =>
      1 + c / m * p.2 + k / m * p.2 ^ 2 - k * g / m * p.1 * p.2) (by fun_prop))
    (hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      ε₀ * S * V ^ 2 / (2 * m) * p.1 * p.2) (by fun_prop))
    (fun p => by simp only [chartU2FieldLinear]; ring)
  exact hasFDerivAt_zero_origin hf1 hf2

theorem chartU2FieldLinear_fst_pos_on_lam_axis {m : ℝ} (hm : 0 < m) (c k g : ℝ)
    {ε₀ S V lam : ℝ} (hε : 0 < ε₀) (hS : 0 < S) (hV : V ≠ 0) (hlam : 0 < lam) :
    0 < (chartU2FieldLinear m c k g ε₀ S V (lam, 0)).1 := by
  simp only [chartU2FieldLinear, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, zero_add]
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV; positivity

theorem chartU2FieldLinear_snd_pos_on_x_axis {m c k : ℝ} (hm : 0 < m) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (g ε₀ S V : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < (chartU2FieldLinear m c k g ε₀ S V (0, x)).2 := by
  simp only [chartU2FieldLinear, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  have h1 : 0 < x ^ 2 := sq_pos_of_pos hx
  have h2 : 0 ≤ c / m * x ^ 3 := by positivity
  have h3 : 0 ≤ k / m * x ^ 4 := by positivity
  linarith

/-! ### Subsection 4.4: Linear spring ($b = 0$) chart $\overline{V}_2$ (`sub:IKYsh-d4`) -/

/-- The $\overline{V}_2$ local chart vector field in coordinates $(\lambda, x)$ for $b = 0$. -/
noncomputable def chartV2FieldLinear (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c / m * p.1 * p.2 ^ 2 + k / m * p.1 * p.2 ^ 3 + k * g / m * p.1 ^ 2 * p.2 ^ 2 -
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 4,
    p.2 ^ 2 + c / m * p.2 ^ 3 + k / m * p.2 ^ 4 + k * g / m * p.1 * p.2 ^ 3 -
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3 * p.2)

theorem chartV2FieldLinear_def (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    chartV2FieldLinear m c k g ε₀ S V p = (c / m * p.1 * p.2 ^ 2 + k / m * p.1 * p.2 ^ 3 +
      k * g / m * p.1 ^ 2 * p.2 ^ 2 - ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 4,
      p.2 ^ 2 + c / m * p.2 ^ 3 + k / m * p.2 ^ 4 + k * g / m * p.1 * p.2 ^ 3 -
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3 * p.2) := by rfl

/-- Pullback ODE theorem on $\overline{V}_2$ for $b = 0$: under $\phi = -x / \lambda$,
$\psi = -\lambda^{-1}$, and $d\tau / ds = \lambda^{-2}$, solutions to the $b = 0$
desingularized $s$-system pull back to `chartV2FieldLinear`. -/
theorem hasDerivAt_chartV2_linear {m c k g ε₀ S V : ℝ} {φ ψ s : ℝ → ℝ} {τ : ℝ}
    (hψ_ne : ψ (s τ) ≠ 0)
    (hφ : HasDerivAt φ (φ (s τ) ^ 2 * ψ (s τ)) (s τ))
    (hψ : HasDerivAt ψ (-(c / m) * φ (s τ) ^ 2 * ψ (s τ) - (k / m) * φ (s τ) ^ 3 +
      (k * g / m) * φ (s τ) ^ 2 - ε₀ * S * V ^ 2 / (2 * m)) (s τ))
    (hs : HasDerivAt s ((-(ψ (s τ))⁻¹) ^ 2) τ) :
    HasDerivAt (fun t => (-(ψ (s t))⁻¹, φ (s t) / ψ (s t)))
      (chartV2FieldLinear m c k g ε₀ S V (-(ψ (s τ))⁻¹, φ (s τ) / ψ (s τ))) τ := by
  have hφc := hφ.comp τ hs
  have hψc := hψ.comp τ hs
  have hlam : HasDerivAt (fun t => -(ψ (s t))⁻¹)
      (chartV2FieldLinear m c k g ε₀ S V (-(ψ (s τ))⁻¹, φ (s τ) / ψ (s τ))).1 τ := by
    refine (hψc.inv hψ_ne).neg.congr_deriv ?_
    dsimp; simp only [chartV2FieldLinear]; field_simp [hψ_ne]; ring
  have hx : HasDerivAt (fun t => φ (s t) / ψ (s t))
      (chartV2FieldLinear m c k g ε₀ S V (-(ψ (s τ))⁻¹, φ (s τ) / ψ (s τ))).2 τ := by
    refine (hφc.div hψc hψ_ne).congr_deriv ?_
    dsimp; simp only [chartV2FieldLinear]; field_simp [hψ_ne]; ring
  exact hlam.prodMk hx

@[simp]
theorem chartV2FieldLinear_zero_zero (m c k g ε₀ S V : ℝ) :
    chartV2FieldLinear m c k g ε₀ S V (0, 0) = (0, 0) := by simp [chartV2FieldLinear]

theorem chartV2FieldLinear_zero_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (c k g ε₀ S V x : ℝ) :
    chartV2FieldLinear m c k g ε₀ S V (0, x) = (0, 0) ↔
      x = 0 ∨ k * x ^ 2 + c * x + m = 0 := by
  simp only [chartV2FieldLinear, Prod.mk.injEq, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, sub_zero, true_and]
  have hfac : m * (x ^ 2 + c / m * x ^ 3 + k / m * x ^ 4) =
      x ^ 2 * (k * x ^ 2 + c * x + m) := by field_simp [hm]; ring
  constructor
  · intro hx
    rcases mul_eq_zero.mp (by rw [← hfac, hx, mul_zero]) with hx2 | hq
    · exact Or.inl (sq_eq_zero_iff.mp hx2)
    · exact Or.inr hq
  · rintro (rfl | hq)
    · simp
    · exact (mul_eq_zero.mp (by rw [hfac, hq, mul_zero])).resolve_left hm

theorem hasFDerivAt_chartV2FieldLinear_zero_zero (m c k g ε₀ S V : ℝ) :
    HasFDerivAt (chartV2FieldLinear m c k g ε₀ S V)
      (chartJacCLM (0 : Matrix (Fin 2) (Fin 2) ℝ)) (0, 0) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartV2FieldLinear m c k g ε₀ S V p).1)
    (hasFDerivAt_snd_sq_mul (h := fun p : ℝ × ℝ => c / m * p.1 + k / m * p.1 * p.2) (by fun_prop))
    (hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      k * g / m * p.2 ^ 2 - ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 2) (by fun_prop))
    (fun p => by simp only [chartV2FieldLinear]; ring)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartV2FieldLinear m c k g ε₀ S V p).2)
    (hasFDerivAt_snd_sq_mul (h := fun p : ℝ × ℝ =>
      1 + c / m * p.2 + k / m * p.2 ^ 2 + k * g / m * p.1 * p.2) (by fun_prop))
    (hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      -(ε₀ * S * V ^ 2 / (2 * m) * p.1 * p.2)) (by fun_prop))
    (fun p => by simp only [chartV2FieldLinear]; ring)
  exact hasFDerivAt_zero_origin hf1 hf2

/-- Blow-up vector field on $\{\bar{\lambda} = 1\}$ of the origin of $\overline{V}_2$ for $b = 0$,
in coordinates $(r, \bar{x})$. -/
noncomputable def blowupV2Lambda1Linear (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c / m * p.1 ^ 4 * p.2 ^ 2 + k / m * p.1 ^ 7 * p.2 ^ 3 + k * g / m * p.1 ^ 5 * p.2 ^ 2 -
      ε₀ * S * V ^ 2 / (2 * m) * p.1,
    p.2 ^ 2 - 2 * c / m * p.1 ^ 3 * p.2 ^ 3 - 2 * k / m * p.1 ^ 6 * p.2 ^ 4 -
      2 * k * g / m * p.1 ^ 4 * p.2 ^ 3 + ε₀ * S * V ^ 2 / m * p.2)

/-- Pullback ODE theorem on the blow-up chart $\{\bar{\lambda} = 1\}$ for $b = 0$: under
$\lambda = r$, $x = r^3 \bar{x}$, and $d\sigma / d\tau = r^3$ ($d\tau / d\sigma = r^{-3}$),
solutions to `chartV2FieldLinear` pull back to `blowupV2Lambda1Linear`. -/
theorem hasDerivAt_blowupV2Lambda1_linear {m c k g ε₀ S V : ℝ} {lam x τ : ℝ → ℝ} {σ : ℝ}
    (hlam_ne : lam (τ σ) ≠ 0)
    (hlam : HasDerivAt lam (chartV2FieldLinear m c k g ε₀ S V (lam (τ σ), x (τ σ))).1 (τ σ))
    (hx : HasDerivAt x (chartV2FieldLinear m c k g ε₀ S V (lam (τ σ), x (τ σ))).2 (τ σ))
    (hτ : HasDerivAt τ ((lam (τ σ))⁻¹ ^ 3) σ) :
    HasDerivAt (fun t => (lam (τ t), x (τ t) / lam (τ t) ^ 3))
      (blowupV2Lambda1Linear m c k g ε₀ S V (lam (τ σ), x (τ σ) / lam (τ σ) ^ 3)) σ := by
  have hlamc := hlam.comp σ hτ
  have hxc := hx.comp σ hτ
  have hpow : HasDerivAt (fun t => lam (τ t) ^ 3)
      (3 * lam (τ σ) ^ 2 * ((chartV2FieldLinear m c k g ε₀ S V
        (lam (τ σ), x (τ σ))).1 * (lam (τ σ))⁻¹ ^ 3)) σ := by
    refine (hlamc.pow 3).congr_deriv ?_; dsimp
  have hr : HasDerivAt (fun t => lam (τ t))
      (blowupV2Lambda1Linear m c k g ε₀ S V (lam (τ σ), x (τ σ) / lam (τ σ) ^ 3)).1 σ := by
    refine hlamc.congr_deriv ?_
    simp only [blowupV2Lambda1Linear, chartV2FieldLinear]; field_simp [hlam_ne]
  have hxbar : HasDerivAt (fun t => x (τ t) / lam (τ t) ^ 3)
      (blowupV2Lambda1Linear m c k g ε₀ S V (lam (τ σ), x (τ σ) / lam (τ σ) ^ 3)).2 σ := by
    refine (hxc.div hpow (pow_ne_zero 3 hlam_ne)).congr_deriv ?_
    dsimp; simp only [blowupV2Lambda1Linear, chartV2FieldLinear]; field_simp [hlam_ne]; ring
  exact hr.prodMk hxbar

theorem blowupV2Lambda1Linear_zero_eq_zero_iff (m c k g ε₀ S V xbar : ℝ) :
    blowupV2Lambda1Linear m c k g ε₀ S V (0, xbar) = (0, 0) ↔
      xbar = 0 ∨ xbar = -(ε₀ * S * V ^ 2 / m) := by
  simp only [blowupV2Lambda1Linear, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, sub_zero, Prod.mk.injEq, add_zero, true_and]
  have hfac : xbar ^ 2 + ε₀ * S * V ^ 2 / m * xbar =
      xbar * (xbar + ε₀ * S * V ^ 2 / m) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (neg_add_cancel _)

/-- Jacobian matrix of `blowupV2Lambda1Linear` at $(0, \bar{x})$. -/
noncomputable def blowupV2Lambda1JacLinear (m ε₀ S V xbar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => -(ε₀ * S * V ^ 2 / (2 * m)) | 0, 1 => 0 | 1, 0 => 0
    | 1, 1 => 2 * xbar + ε₀ * S * V ^ 2 / m

theorem hasFDerivAt_blowupV2Lambda1Linear_zero (m c k g ε₀ S V xbar : ℝ) :
    HasFDerivAt (blowupV2Lambda1Linear m c k g ε₀ S V)
      (chartJacCLM (blowupV2Lambda1JacLinear m ε₀ S V xbar)) (0, xbar) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (blowupV2Lambda1Linear m c k g ε₀ S V p).1)
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, xbar))).const_mul
      (-(ε₀ * S * V ^ 2 / (2 * m))))
    (hasFDerivAt_fst_sq_mul (x := xbar) (h := fun p : ℝ × ℝ =>
      c / m * p.1 ^ 2 * p.2 ^ 2 + k / m * p.1 ^ 5 * p.2 ^ 3 +
        k * g / m * p.1 ^ 3 * p.2 ^ 2) (by fun_prop))
    (fun p => by simp only [blowupV2Lambda1Linear]; ring)
  have hsq := (hasFDerivAt_snd_pow_at xbar 2).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, xbar))).const_mul
      (ε₀ * S * V ^ 2 / m))
  have hf2 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (blowupV2Lambda1Linear m c k g ε₀ S V p).2) hsq
    (hasFDerivAt_fst_sq_mul (x := xbar) (h := fun p : ℝ × ℝ =>
      -(2 * c / m * p.1 * p.2 ^ 3) - 2 * k / m * p.1 ^ 4 * p.2 ^ 4 -
        2 * k * g / m * p.1 ^ 2 * p.2 ^ 3) (by fun_prop))
    (fun p => by simp only [blowupV2Lambda1Linear]; ring)
  refine hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => by simp) (fun v => ?_)
  simp [ContinuousLinearMap.coe_snd']; ring

theorem blowupV2Lambda1JacLinear_hasEigenvalue_iff (m ε₀ S V xbar μ : ℝ) :
    Module.End.HasEigenvalue (blowupV2Lambda1JacLinear m ε₀ S V xbar).toLin' μ ↔
      μ = -(ε₀ * S * V ^ 2 / (2 * m)) ∨ μ = 2 * xbar + ε₀ * S * V ^ 2 / m :=
  hasEigenvalue_of_lowerTri (blowupV2Lambda1JacLinear m ε₀ S V xbar) rfl μ

theorem blowupV2Lambda1JacLinear_at_zero_eigs {m ε₀ S V : ℝ}
    (hm : 0 < m) (hε : 0 < ε₀) (hS : 0 < S) (hV : V ≠ 0) :
    Module.End.HasEigenvalue (blowupV2Lambda1JacLinear m ε₀ S V 0).toLin'
        (-(ε₀ * S * V ^ 2 / (2 * m))) ∧
      Module.End.HasEigenvalue (blowupV2Lambda1JacLinear m ε₀ S V 0).toLin'
        (ε₀ * S * V ^ 2 / m) ∧
      -(ε₀ * S * V ^ 2 / (2 * m)) < 0 ∧ 0 < ε₀ * S * V ^ 2 / m := by
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  refine ⟨(blowupV2Lambda1JacLinear_hasEigenvalue_iff m ε₀ S V 0 _).mpr (Or.inl rfl), ?_,
    neg_lt_zero.mpr (by positivity), by positivity⟩
  rw [blowupV2Lambda1JacLinear_hasEigenvalue_iff]; right; ring

/-- At $E^* = (0, -\varepsilon_0 S V^2 / m)$, the eigenvalues of `blowupV2Lambda1JacLinear`
are strictly negative and distinct (not multiple roots). -/
theorem blowupV2Lambda1JacLinear_at_Estar_eigs {m ε₀ S V : ℝ}
    (hm : 0 < m) (hε : 0 < ε₀) (hS : 0 < S) (hV : V ≠ 0) :
    let xbar := -(ε₀ * S * V ^ 2 / m)
    Module.End.HasEigenvalue (blowupV2Lambda1JacLinear m ε₀ S V xbar).toLin'
        (-(ε₀ * S * V ^ 2 / (2 * m))) ∧
      Module.End.HasEigenvalue (blowupV2Lambda1JacLinear m ε₀ S V xbar).toLin'
        (-(ε₀ * S * V ^ 2 / m)) ∧
      -(ε₀ * S * V ^ 2 / (2 * m)) < 0 ∧ -(ε₀ * S * V ^ 2 / m) < 0 ∧
      -(ε₀ * S * V ^ 2 / (2 * m)) ≠ -(ε₀ * S * V ^ 2 / m) := by
  intro xbar
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  have hpos : 0 < ε₀ * S * V ^ 2 / m := by positivity
  have h22 : 2 * xbar + ε₀ * S * V ^ 2 / m = -(ε₀ * S * V ^ 2 / m) := by
    change 2 * (-(ε₀ * S * V ^ 2 / m)) + ε₀ * S * V ^ 2 / m = -(ε₀ * S * V ^ 2 / m); ring
  refine ⟨(blowupV2Lambda1JacLinear_hasEigenvalue_iff m ε₀ S V xbar _).mpr (Or.inl rfl), ?_,
    neg_lt_zero.mpr (by positivity), neg_lt_zero.mpr hpos, ?_⟩
  · rw [blowupV2Lambda1JacLinear_hasEigenvalue_iff, h22]; exact Or.inr rfl
  · intro heq
    have h1 : ε₀ * S * V ^ 2 / (2 * m) = ε₀ * S * V ^ 2 / m := neg_inj.mp heq
    have h2 : ε₀ * S * V ^ 2 / (2 * m) = (1 / 2 : ℝ) * (ε₀ * S * V ^ 2 / m) := by ring
    linarith

/-- Blow-up vector field on $\{\bar{x} = -1\}$ of the origin of $\overline{V}_2$ for $b = 0$,
in coordinates $(r, \bar{\lambda})$. -/
noncomputable def blowupV2XNeg1Linear (m c k g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 / 3 : ℝ) * p.1 + c / (3 * m) * p.1 ^ 4 - k / (3 * m) * p.1 ^ 7 +
      k * g / (3 * m) * p.1 ^ 5 * p.2 - ε₀ * S * V ^ 2 / (6 * m) * p.1 * p.2 ^ 3,
    (1 / 3 : ℝ) * p.2 + 2 * c / (3 * m) * p.1 ^ 3 * p.2 - 2 * k / (3 * m) * p.1 ^ 6 * p.2 +
      2 * k * g / (3 * m) * p.1 ^ 4 * p.2 ^ 2 - ε₀ * S * V ^ 2 / (3 * m) * p.2 ^ 4)

/-- Pullback ODE theorem on $\{\bar{x} = -1\}$ for $b = 0$: under $\lambda = r \bar{\lambda}$,
$x = -r^3$ ($r = (-x)^{1/3} > 0$), and $d\sigma / d\tau = r^3$, solutions to `chartV2FieldLinear`
pull back to `blowupV2XNeg1Linear`. -/
theorem hasDerivAt_blowupV2XNeg1_linear {m c k g ε₀ S V : ℝ} {lam x τ : ℝ → ℝ} {σ : ℝ}
    (hx_neg : x (τ σ) < 0)
    (hlam : HasDerivAt lam (chartV2FieldLinear m c k g ε₀ S V (lam (τ σ), x (τ σ))).1 (τ σ))
    (hx : HasDerivAt x (chartV2FieldLinear m c k g ε₀ S V (lam (τ σ), x (τ σ))).2 (τ σ))
    (hτ : HasDerivAt τ ((-x (τ σ))⁻¹) σ) :
    HasDerivAt (fun t => ((-x (τ t)) ^ (1 / 3 : ℝ), lam (τ t) / (-x (τ t)) ^ (1 / 3 : ℝ)))
      (blowupV2XNeg1Linear m c k g ε₀ S V
        ((-x (τ σ)) ^ (1 / 3 : ℝ), lam (τ σ) / (-x (τ σ)) ^ (1 / 3 : ℝ))) σ := by
  set r₀ : ℝ := (-x (τ σ)) ^ (1 / 3 : ℝ)
  have hr₀_eq : (-x (τ σ)) ^ (1 / 3 : ℝ) = r₀ := by rfl
  have hnegx_pos : 0 < -x (τ σ) := neg_pos.mpr hx_neg
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hnegx_pos (1 / 3 : ℝ)
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  have hr₀_cub : r₀ ^ 3 = -x (τ σ) := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hnegx_pos.le]; norm_num
  have hx_eq : x (τ σ) = -r₀ ^ 3 := by linarith
  have hnegx_rpow : (-x (τ σ)) ^ ((1 / 3 : ℝ) - 1) = (r₀ ^ 2)⁻¹ := by
    rw [← hr₀_cub, ← Real.rpow_natCast r₀ 3, ← Real.rpow_mul hr₀_pos.le,
      show ((3 : ℕ) : ℝ) * ((1 / 3 : ℝ) - 1) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, zpow_neg, zpow_ofNat]
  have hlamc := hlam.comp σ hτ
  have hxc := (hx.comp σ hτ).neg
  have hr : HasDerivAt (fun t => (-x (τ t)) ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * (r₀ ^ 2)⁻¹ *
        (-((chartV2FieldLinear m c k g ε₀ S V (lam (τ σ), x (τ σ))).2 * (-x (τ σ))⁻¹))) σ := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hnegx_pos.ne') (p := (1 / 3 : ℝ))).comp σ
      hxc).congr_deriv ?_
    rw [hnegx_rpow]
  have hr' : HasDerivAt (fun t => (-x (τ t)) ^ (1 / 3 : ℝ))
      (blowupV2XNeg1Linear m c k g ε₀ S V (r₀, lam (τ σ) / r₀)).1 σ := by
    refine hr.congr_deriv ?_
    simp only [blowupV2XNeg1Linear, chartV2FieldLinear, hx_eq]; field_simp [hr₀_ne]; ring
  have hlbar : HasDerivAt (fun t => lam (τ t) / (-x (τ t)) ^ (1 / 3 : ℝ))
      (blowupV2XNeg1Linear m c k g ε₀ S V (r₀, lam (τ σ) / r₀)).2 σ := by
    refine (hlamc.div hr' hr₀_ne).congr_deriv ?_
    dsimp; rw [hr₀_eq]; simp only [blowupV2XNeg1Linear, chartV2FieldLinear, hx_eq]
    field_simp [hr₀_ne]; ring
  exact hr'.prodMk hlbar

@[simp]
theorem blowupV2XNeg1Linear_zero_zero (m c k g ε₀ S V : ℝ) :
    blowupV2XNeg1Linear m c k g ε₀ S V (0, 0) = (0, 0) := by simp [blowupV2XNeg1Linear]

theorem blowupV2XNeg1Linear_zero_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (c k g ε₀ S V lbar : ℝ) :
    blowupV2XNeg1Linear m c k g ε₀ S V (0, lbar) = (0, 0) ↔
      lbar = 0 ∨ ε₀ * S * V ^ 2 * lbar ^ 3 = m := by
  simp only [blowupV2XNeg1Linear, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, add_zero, zero_mul, Prod.mk.injEq, true_and]
  have hfac : (3 * m) * ((1 / 3 : ℝ) * lbar - ε₀ * S * V ^ 2 / (3 * m) * lbar ^ 4) =
      lbar * (m - ε₀ * S * V ^ 2 * lbar ^ 3) := by field_simp [hm]
  constructor
  · intro h
    rcases mul_eq_zero.mp (by rw [← hfac, h, mul_zero]) with rfl | h0
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | h0)
    · simp
    · exact (mul_eq_zero.mp (by rw [hfac, show m - ε₀ * S * V ^ 2 * lbar ^ 3 = 0 by linarith,
        mul_zero])).resolve_left (by simp [hm])

/-- Jacobian matrix of `blowupV2XNeg1Linear` at $(0, 0)$. -/
noncomputable def blowupV2XNeg1JacLinear : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with | 0, 0 => -(1 / 3 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 / 3 : ℝ)

theorem hasFDerivAt_blowupV2XNeg1Linear_zero_zero (m c k g ε₀ S V : ℝ) :
    HasFDerivAt (blowupV2XNeg1Linear m c k g ε₀ S V)
      (chartJacCLM blowupV2XNeg1JacLinear) (0, 0) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem (fun p => (blowupV2XNeg1Linear m c k g ε₀ S V p).1)
    (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul
      (-(1 / 3 : ℝ))).fun_add
      (hasFDerivAt_fst_pow_snd (x := 0) (c := -(ε₀ * S * V ^ 2 / (6 * m))) 3))
    (hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      c / (3 * m) * p.1 ^ 2 - k / (3 * m) * p.1 ^ 5 + k * g / (3 * m) * p.1 ^ 3 * p.2)
      (by fun_prop))
    (fun p => by simp only [blowupV2XNeg1Linear]; ring)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem (fun p => (blowupV2XNeg1Linear m c k g ε₀ S V p).2)
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul (1 / 3 : ℝ))
    ((hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      2 * c / (3 * m) * p.1 * p.2 - 2 * k / (3 * m) * p.1 ^ 4 * p.2 +
        2 * k * g / (3 * m) * p.1 ^ 2 * p.2 ^ 2) (by fun_prop)).fun_add
      (hasFDerivAt_snd_sq_mul (h := fun p : ℝ × ℝ => -(ε₀ * S * V ^ 2 / (3 * m) * p.2 ^ 2))
        (by fun_prop)))
    (fun p => by simp only [blowupV2XNeg1Linear]; ring)
  exact hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => by simp) (fun v => by simp)

theorem blowupV2XNeg1JacLinear_eigs :
    Module.End.HasEigenvalue blowupV2XNeg1JacLinear.toLin' (-(1 / 3 : ℝ)) ∧
      Module.End.HasEigenvalue blowupV2XNeg1JacLinear.toLin' (1 / 3 : ℝ) ∧
      -(1 / 3 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 3 := by
  have heig : ∀ μ, Module.End.HasEigenvalue blowupV2XNeg1JacLinear.toLin' μ ↔
      μ = -(1 / 3 : ℝ) ∨ μ = (1 / 3 : ℝ) := hasEigenvalue_of_lowerTri blowupV2XNeg1JacLinear rfl
  refine ⟨(heig _).mpr (Or.inl rfl), (heig _).mpr (Or.inr rfl), by norm_num, by norm_num⟩

/-! ### Subsection 5.1: Nonlinear spring ($b \neq 0$) chart $\overline{U}_1$ (`sub:IKYsh-dib1`) -/

/-- The repaired $\overline{U}_1$ local chart vector field in coordinates $(\lambda, x)$ for
$b \neq 0$, obtained via $d\tau / ds = \lambda^{-3}$. -/
noncomputable def chartU1FieldNonlinear (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * p.2,
    -(c / m) * p.1 * p.2 - b / m + 3 * g * b / m * p.1 - (3 * g ^ 2 * b + k) / m * p.1 ^ 2 +
      g * (k + b * g ^ 2) / m * p.1 ^ 3 - ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 5 - 2 * p.2 ^ 2)

theorem chartU1FieldNonlinear_def (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) :
    chartU1FieldNonlinear m c k b g ε₀ S V p = (-p.1 * p.2,
      -(c / m) * p.1 * p.2 - b / m + 3 * g * b / m * p.1 - (3 * g ^ 2 * b + k) / m * p.1 ^ 2 +
        g * (k + b * g ^ 2) / m * p.1 ^ 3 -
        ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 5 - 2 * p.2 ^ 2) := by rfl

/-- Pullback ODE theorem on $\overline{U}_1$ for $b \neq 0$: under $\phi = \lambda^{-1}$,
$\psi = x / \lambda^2$, and the repaired time rescaling $d\tau / ds = \lambda^{-3}$
($ds / d\tau = \lambda^3$), solutions to the general $s$-system pull back to
`chartU1FieldNonlinear`. -/
theorem hasDerivAt_chartU1_nonlinear {m c k b g ε₀ S V : ℝ} {φ ψ s : ℝ → ℝ} {τ : ℝ}
    (hφ_ne : φ (s τ) ≠ 0)
    (hφ : HasDerivAt φ (φ (s τ) ^ 2 * ψ (s τ)) (s τ))
    (hψ : HasDerivAt ψ (-(c / m) * φ (s τ) ^ 2 * ψ (s τ) - (b / m) * φ (s τ) ^ 5 +
      (3 * g * b / m) * φ (s τ) ^ 4 - ((3 * g ^ 2 * b + k) / m) * φ (s τ) ^ 3 +
      ((k * g + b * g ^ 3) / m) * φ (s τ) ^ 2 - ε₀ * S * V ^ 2 / (2 * m)) (s τ))
    (hs : HasDerivAt s ((φ (s τ))⁻¹ ^ 3) τ) :
    HasDerivAt (fun t => ((φ (s t))⁻¹, ψ (s t) / φ (s t) ^ 2))
      (chartU1FieldNonlinear m c k b g ε₀ S V ((φ (s τ))⁻¹, ψ (s τ) / φ (s τ) ^ 2)) τ := by
  have hφc := hφ.comp τ hs
  have hψc := hψ.comp τ hs
  have hφ2 : HasDerivAt (fun t => φ (s t) ^ 2)
      (2 * φ (s τ) * (φ (s τ) ^ 2 * ψ (s τ) * (φ (s τ))⁻¹ ^ 3)) τ := by
    refine (hφc.pow 2).congr_deriv ?_; dsimp; ring
  have hlam : HasDerivAt (fun t => (φ (s t))⁻¹)
      (chartU1FieldNonlinear m c k b g ε₀ S V ((φ (s τ))⁻¹, ψ (s τ) / φ (s τ) ^ 2)).1 τ := by
    refine (hφc.inv hφ_ne).congr_deriv ?_
    dsimp; simp only [chartU1FieldNonlinear]; field_simp [hφ_ne]
  have hx : HasDerivAt (fun t => ψ (s t) / φ (s t) ^ 2)
      (chartU1FieldNonlinear m c k b g ε₀ S V ((φ (s τ))⁻¹, ψ (s τ) / φ (s τ) ^ 2)).2 τ := by
    refine (hψc.div hφ2 (pow_ne_zero 2 hφ_ne)).congr_deriv ?_
    dsimp; simp only [chartU1FieldNonlinear]; field_simp [hφ_ne]
  exact hlam.prodMk hx

theorem chartU1FieldNonlinear_zero_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (c k b g ε₀ S V x : ℝ) :
    chartU1FieldNonlinear m c k b g ε₀ S V (0, x) = (0, 0) ↔ 2 * m * x ^ 2 = -b := by
  simp only [chartU1FieldNonlinear, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, neg_zero, Prod.mk.injEq, true_and]
  constructor
  · intro h
    have h0 : -(b / m) - 2 * x ^ 2 = 0 := by linarith
    have hmul : m * (-(b / m) - 2 * x ^ 2) = 0 := by rw [h0, mul_zero]
    field_simp [hm] at hmul; linarith
  · intro h; field_simp [hm]; linarith

theorem chartU1FieldNonlinear_zero_ne_zero_of_pos {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (c k g ε₀ S V x : ℝ) :
    chartU1FieldNonlinear m c k b g ε₀ S V (0, x) ≠ (0, 0) := by
  rw [ne_eq, chartU1FieldNonlinear_zero_eq_zero_iff hm.ne']
  nlinarith [sq_nonneg x]

theorem chartU1FieldNonlinear_zero_eq_zero_iff_of_neg {m b : ℝ} (hm : 0 < m) (hb : b < 0)
    (c k g ε₀ S V x : ℝ) :
    chartU1FieldNonlinear m c k b g ε₀ S V (0, x) = (0, 0) ↔
      x = -Real.sqrt (-b / (2 * m)) ∨ x = Real.sqrt (-b / (2 * m)) := by
  rw [chartU1FieldNonlinear_zero_eq_zero_iff hm.ne']
  have hnonneg : 0 ≤ -b / (2 * m) := div_nonneg (neg_nonneg.mpr hb.le) (by positivity)
  have hsq : Real.sqrt (-b / (2 * m)) ^ 2 = -b / (2 * m) := Real.sq_sqrt hnonneg
  constructor
  · intro h
    have hx2 : x ^ 2 = Real.sqrt (-b / (2 * m)) ^ 2 := by rw [hsq]; field_simp [hm.ne']; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hx2).symm
  · rintro (rfl | rfl)
    · rw [neg_sq, hsq]; field_simp [hm.ne']
    · rw [hsq]; field_simp [hm.ne']

/-- Repaired Jacobian matrix of `chartU1FieldNonlinear` at $(0, x)$: the $(1, 0)$ entry equals
$-(c x - 3 g b)/m$ (fixing the sign error on $-m^{-1} 3 g b$ in the source). -/
noncomputable def chartU1JacNonlinear (m c b g x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with | 0, 0 => -x | 0, 1 => 0 | 1, 0 => -(c * x - 3 * g * b) / m | 1, 1 => -4 * x

theorem hasFDerivAt_chartU1FieldNonlinear_zero (m c k b g ε₀ S V x : ℝ) :
    HasFDerivAt (chartU1FieldNonlinear m c k b g ε₀ S V)
      (chartJacCLM (chartU1JacNonlinear m c b g x)) (0, x) := by
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ => -p.1 * p.2)
      ((-x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, x) := by
    refine (hasFDerivAt_fst_pow_snd (x := x) (c := -1) 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by ring) |>.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  have hlin := (((hasFDerivAt_fst_pow_snd (x := x) (c := -(c / m)) 1).fun_sub
    (hasFDerivAt_const (b / m) (0, x))).fun_add
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, x))).const_mul
      (3 * g * b / m))).fun_sub ((hasFDerivAt_snd_pow_at x 2).const_mul 2)
  have hrem := hasFDerivAt_fst_sq_mul (x := x) (h := fun p : ℝ × ℝ =>
    -((3 * g ^ 2 * b + k) / m) + g * (k + b * g ^ 2) / m * p.1 -
      ε₀ * S * V ^ 2 / (2 * m) * p.1 ^ 3) (by fun_prop)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (chartU1FieldNonlinear m c k b g ε₀ S V p).2) hlin hrem
    (fun p => by simp only [chartU1FieldNonlinear]; ring)
  refine hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => by simp) (fun v => ?_)
  simp [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', div_eq_mul_inv]; ring

theorem chartU1JacNonlinear_hasEigenvalue_iff (m c b g x μ : ℝ) :
    Module.End.HasEigenvalue (chartU1JacNonlinear m c b g x).toLin' μ ↔ μ = -x ∨ μ = -4 * x :=
  hasEigenvalue_of_lowerTri (chartU1JacNonlinear m c b g x) rfl μ

theorem chartU1JacNonlinear_at_neg_eigs {m b : ℝ} (hm : 0 < m) (hb : b < 0) (c g : ℝ) :
    let r₀ := Real.sqrt (-b / (2 * m))
    Module.End.HasEigenvalue (chartU1JacNonlinear m c b g (-r₀)).toLin' r₀ ∧
      Module.End.HasEigenvalue (chartU1JacNonlinear m c b g (-r₀)).toLin' (4 * r₀) ∧
      0 < r₀ ∧ 0 < 4 * r₀ := by
  intro r₀
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hb) (by positivity))
  refine ⟨?_, ?_, hr₀, by positivity⟩
  · rw [chartU1JacNonlinear_hasEigenvalue_iff]; left; ring
  · rw [chartU1JacNonlinear_hasEigenvalue_iff]; right; ring

theorem chartU1JacNonlinear_at_pos_eigs {m b : ℝ} (hm : 0 < m) (hb : b < 0) (c g : ℝ) :
    let r₀ := Real.sqrt (-b / (2 * m))
    Module.End.HasEigenvalue (chartU1JacNonlinear m c b g r₀).toLin' (-r₀) ∧
      Module.End.HasEigenvalue (chartU1JacNonlinear m c b g r₀).toLin' (-4 * r₀) ∧
      -r₀ < 0 ∧ -4 * r₀ < 0 := by
  intro r₀
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hb) (by positivity))
  refine ⟨?_, ?_, neg_lt_zero.mpr hr₀, by linarith⟩
  · rw [chartU1JacNonlinear_hasEigenvalue_iff]; exact Or.inl rfl
  · rw [chartU1JacNonlinear_hasEigenvalue_iff]; exact Or.inr rfl

/-! ### Subsection 5.2: Nonlinear spring ($b \neq 0$) chart $\overline{V}_2$ (`sub:IKYsh-dib2`) -/

/-- The $\overline{V}_2$ local chart vector field in coordinates $(\lambda, x)$ for $b \neq 0$. -/
noncomputable def chartV2FieldNonlinear (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 * m)⁻¹ * (c * p.1 ^ 2 * p.2 ^ 2 + b * p.1 * p.2 ^ 5 + 3 * g * b * p.1 ^ 2 * p.2 ^ 4 +
      (3 * g ^ 2 * b + k) * p.1 ^ 3 * p.2 ^ 3 + g * (k + b * g ^ 2) * p.1 ^ 4 * p.2 ^ 2 -
      ε₀ * S * V ^ 2 / 2 * p.1 ^ 6),
    p.2 ^ 2 + (2 * m)⁻¹ * (c * p.1 * p.2 ^ 3 + b * p.2 ^ 6 + 3 * g * b * p.1 * p.2 ^ 5 +
      (3 * g ^ 2 * b + k) * p.1 ^ 2 * p.2 ^ 4 + g * (k + b * g ^ 2) * p.1 ^ 3 * p.2 ^ 3 -
      ε₀ * S * V ^ 2 / 2 * p.1 ^ 5 * p.2))

/-- Pullback ODE theorem on $\overline{V}_2$ for $b \neq 0$: under $\phi = -x / \lambda$,
$\psi = -\lambda^{-2}$ ($\lambda = (-\psi)^{-1/2}$ for $\psi < 0$), and $d\tau / ds = \lambda^{-3}$,
solutions to the general $s$-system pull back to `chartV2FieldNonlinear`. -/
theorem hasDerivAt_chartV2_nonlinear {m c k b g ε₀ S V : ℝ} {φ ψ s : ℝ → ℝ} {τ : ℝ}
    (hψ_neg : ψ (s τ) < 0)
    (hφ : HasDerivAt φ (φ (s τ) ^ 2 * ψ (s τ)) (s τ))
    (hψ : HasDerivAt ψ (-(c / m) * φ (s τ) ^ 2 * ψ (s τ) - (b / m) * φ (s τ) ^ 5 +
      (3 * g * b / m) * φ (s τ) ^ 4 - ((3 * g ^ 2 * b + k) / m) * φ (s τ) ^ 3 +
      ((k * g + b * g ^ 3) / m) * φ (s τ) ^ 2 - ε₀ * S * V ^ 2 / (2 * m)) (s τ))
    (hs : HasDerivAt s ((Real.sqrt (-ψ (s τ)))⁻¹ ^ 3) τ) :
    HasDerivAt (fun t => ((Real.sqrt (-ψ (s t)))⁻¹, -(Real.sqrt (-ψ (s t)))⁻¹ * φ (s t)))
      (chartV2FieldNonlinear m c k b g ε₀ S V
        ((Real.sqrt (-ψ (s τ)))⁻¹, -(Real.sqrt (-ψ (s τ)))⁻¹ * φ (s τ))) τ := by
  set sq0 : ℝ := Real.sqrt (-ψ (s τ))
  have hsq0_eq : Real.sqrt (-ψ (s τ)) = sq0 := by rfl
  have hnegψ : 0 < -ψ (s τ) := neg_pos.mpr hψ_neg
  have hsq0_ne : sq0 ≠ 0 := (Real.sqrt_pos.mpr hnegψ).ne'
  have hsq0_sq : sq0 ^ 2 = -ψ (s τ) := Real.sq_sqrt hnegψ.le
  have hψ_eq : ψ (s τ) = -sq0 ^ 2 := by linarith
  have hφc := hφ.comp τ hs
  have hψc := (hψ.comp τ hs).neg
  have hsqrt : HasDerivAt (fun t => Real.sqrt (-ψ (s t)))
      ((-((-(c / m) * φ (s τ) ^ 2 * ψ (s τ) - (b / m) * φ (s τ) ^ 5 +
        (3 * g * b / m) * φ (s τ) ^ 4 - ((3 * g ^ 2 * b + k) / m) * φ (s τ) ^ 3 +
        ((k * g + b * g ^ 3) / m) * φ (s τ) ^ 2 - ε₀ * S * V ^ 2 / (2 * m)) *
        sq0⁻¹ ^ 3)) / (2 * sq0)) τ := by
    refine ((Real.hasDerivAt_sqrt hnegψ.ne').comp τ hψc).congr_deriv ?_
    rw [hsq0_eq]; ring
  have hlam : HasDerivAt (fun t => (Real.sqrt (-ψ (s t)))⁻¹)
      (chartV2FieldNonlinear m c k b g ε₀ S V (sq0⁻¹, -sq0⁻¹ * φ (s τ))).1 τ := by
    refine (hsqrt.inv hsq0_ne).congr_deriv ?_
    rw [hsq0_eq]; simp only [chartV2FieldNonlinear, hψ_eq]; field_simp [hsq0_ne]; ring
  have hx : HasDerivAt (fun t => -(Real.sqrt (-ψ (s t)))⁻¹ * φ (s t))
      (chartV2FieldNonlinear m c k b g ε₀ S V (sq0⁻¹, -sq0⁻¹ * φ (s τ))).2 τ := by
    refine (hlam.neg.mul hφc).congr_deriv ?_
    dsimp; rw [hsq0_eq]; simp only [chartV2FieldNonlinear, hψ_eq]; field_simp [hsq0_ne]; ring
  exact hlam.prodMk hx

@[simp]
theorem chartV2FieldNonlinear_zero_zero (m c k b g ε₀ S V : ℝ) :
    chartV2FieldNonlinear m c k b g ε₀ S V (0, 0) = (0, 0) := by simp [chartV2FieldNonlinear]

theorem chartV2FieldNonlinear_zero_eq_zero_iff {m : ℝ} (hm : m ≠ 0) (c k b g ε₀ S V x : ℝ) :
    chartV2FieldNonlinear m c k b g ε₀ S V (0, x) = (0, 0) ↔ x = 0 ∨ b * x ^ 4 = -2 * m := by
  simp only [chartV2FieldNonlinear, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, Prod.mk.injEq, true_and]
  have hfac : 2 * m * (x ^ 2 + (2 * m)⁻¹ * (b * x ^ 6)) = x ^ 2 * (2 * m + b * x ^ 4) := by
    field_simp [hm]
  constructor
  · intro h
    rcases mul_eq_zero.mp (by rw [← hfac, h, mul_zero]) with hx2 | hq
    · exact Or.inl (sq_eq_zero_iff.mp hx2)
    · exact Or.inr (by linarith)
  · rintro (rfl | hq)
    · simp
    · exact (mul_eq_zero.mp (by rw [hfac, show 2 * m + b * x ^ 4 = 0 by linarith,
        mul_zero])).resolve_left (by simp [hm])

theorem chartV2FieldNonlinear_zero_eq_zero_of_pos {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (c k g ε₀ S V x : ℝ) :
    chartV2FieldNonlinear m c k b g ε₀ S V (0, x) = (0, 0) ↔ x = 0 := by
  rw [chartV2FieldNonlinear_zero_eq_zero_iff hm.ne']
  constructor
  · rintro (rfl | h)
    · rfl
    · have : 0 ≤ b * x ^ 4 := by positivity
      linarith
  · exact Or.inl

theorem chartV2FieldNonlinear_zero_eq_zero_of_neg {m b : ℝ} (hm : 0 < m) (hb : b < 0)
    (c k g ε₀ S V x : ℝ) :
    chartV2FieldNonlinear m c k b g ε₀ S V (0, x) = (0, 0) ↔
      x = 0 ∨ x = -(2 * m / (-b)) ^ (1 / 4 : ℝ) ∨ x = (2 * m / (-b)) ^ (1 / 4 : ℝ) := by
  rw [chartV2FieldNonlinear_zero_eq_zero_iff hm.ne']
  have hquot : 0 < 2 * m / (-b) := div_pos (by positivity) (neg_pos.mpr hb)
  set r₀ : ℝ := (2 * m / (-b)) ^ (1 / 4 : ℝ)
  have hr₀_pow : r₀ ^ 4 = 2 * m / (-b) := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hquot.le]; norm_num
  have hbr : b * r₀ ^ 4 = -2 * m := by rw [hr₀_pow]; field_simp [hb.ne]
  have heqv : b * x ^ 4 = -2 * m ↔ x ^ 2 = r₀ ^ 2 := by
    have hfac : x ^ 4 - r₀ ^ 4 = (x ^ 2 + r₀ ^ 2) * (x ^ 2 - r₀ ^ 2) := by ring
    constructor
    · intro h
      have h1 : x ^ 4 = r₀ ^ 4 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (-b) * (x ^ 4 - r₀ ^ 4) = 0)).resolve_left
          (by linarith))
      have hpos : 0 < x ^ 2 + r₀ ^ 2 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [← hfac, h1, sub_self])).resolve_left hpos.ne')
    · intro h
      have hx4 : x ^ 4 = r₀ ^ 4 := by linear_combination (x ^ 2 + r₀ ^ 2) * h
      rw [hx4, hbr]
  rw [heqv, sq_eq_sq_iff_eq_or_eq_neg]; tauto

/-- Jacobian matrix of `chartV2FieldNonlinear` at $(0, x)$. -/
noncomputable def chartV2JacNonlinear (m c b g x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => b * x ^ 5 / (2 * m) | 0, 1 => 0
    | 1, 0 => (c * x ^ 3 + 3 * g * b * x ^ 5) / (2 * m) | 1, 1 => 2 * x + 3 * b * x ^ 5 / m

@[simp]
theorem chartV2JacNonlinear_zero (m c b g : ℝ) :
    chartV2JacNonlinear m c b g 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chartV2JacNonlinear]

theorem hasFDerivAt_chartV2FieldNonlinear_zero (m c k b g ε₀ S V x : ℝ) :
    HasFDerivAt (chartV2FieldNonlinear m c k b g ε₀ S V)
      (chartJacCLM (chartV2JacNonlinear m c b g x)) (0, x) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartV2FieldNonlinear m c k b g ε₀ S V p).1)
    (hasFDerivAt_fst_pow_snd (x := x) (c := b * (2 * m)⁻¹) 5)
    (hasFDerivAt_fst_sq_mul (x := x) (h := fun p : ℝ × ℝ =>
      (2 * m)⁻¹ * (c * p.2 ^ 2 + 3 * g * b * p.2 ^ 4 + (3 * g ^ 2 * b + k) * p.1 * p.2 ^ 3 +
        g * (k + b * g ^ 2) * p.1 ^ 2 * p.2 ^ 2 - ε₀ * S * V ^ 2 / 2 * p.1 ^ 4)) (by fun_prop))
    (fun p => by simp only [chartV2FieldNonlinear]; ring)
  have h2main := (hasFDerivAt_snd_pow_at x 2).fun_add
    ((hasFDerivAt_snd_pow_at x 6).const_mul (b * (2 * m)⁻¹))
  have h2fst := (hasFDerivAt_fst_pow_snd (x := x) (c := c * (2 * m)⁻¹) 3).fun_add
    (hasFDerivAt_fst_pow_snd (x := x) (c := 3 * g * b * (2 * m)⁻¹) 5)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem (fun p => (chartV2FieldNonlinear m c k b g ε₀ S V p).2)
    (h2main.fun_add h2fst)
    (hasFDerivAt_fst_sq_mul (x := x) (h := fun p : ℝ × ℝ =>
      (2 * m)⁻¹ * ((3 * g ^ 2 * b + k) * p.2 ^ 4 + g * (k + b * g ^ 2) * p.1 * p.2 ^ 3 -
        ε₀ * S * V ^ 2 / 2 * p.1 ^ 3 * p.2)) (by fun_prop))
    (fun p => by simp only [chartV2FieldNonlinear]; ring)
  refine hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => ?_) (fun v => ?_)
  · simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, div_eq_mul_inv,
      mul_inv_rev]; ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev]; ring

theorem chartV2JacNonlinear_hasEigenvalue_iff (m c b g x μ : ℝ) :
    Module.End.HasEigenvalue (chartV2JacNonlinear m c b g x).toLin' μ ↔
      μ = b * x ^ 5 / (2 * m) ∨ μ = 2 * x + 3 * b * x ^ 5 / m :=
  hasEigenvalue_of_lowerTri (chartV2JacNonlinear m c b g x) rfl μ

theorem chartV2JacNonlinear_at_neg_root_eigs {m b : ℝ} (hm : 0 < m) (hb : b < 0) (c g : ℝ) :
    let r₀ := (2 * m / (-b)) ^ (1 / 4 : ℝ)
    Module.End.HasEigenvalue (chartV2JacNonlinear m c b g (-r₀)).toLin' r₀ ∧
      Module.End.HasEigenvalue (chartV2JacNonlinear m c b g (-r₀)).toLin' (4 * r₀) ∧
      0 < r₀ ∧ 0 < 4 * r₀ := by
  intro r₀
  have hquot : 0 < 2 * m / (-b) := div_pos (by positivity) (neg_pos.mpr hb)
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hquot (1 / 4 : ℝ)
  have hr₀_pow : r₀ ^ 4 = 2 * m / (-b) := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hquot.le]; norm_num
  have hbr : b * r₀ ^ 4 = -2 * m := by rw [hr₀_pow]; field_simp [hb.ne]
  have hbr5 : b * (-r₀) ^ 5 = 2 * m * r₀ := by
    rw [show b * (-r₀) ^ 5 = -(b * r₀ ^ 4) * r₀ by ring, hbr]; ring
  have h11 : b * (-r₀) ^ 5 / (2 * m) = r₀ := by rw [hbr5]; field_simp [hm.ne']
  have h22 : 2 * (-r₀) + 3 * b * (-r₀) ^ 5 / m = 4 * r₀ := by
    rw [mul_assoc 3 b, hbr5]; field_simp [hm.ne']; ring
  refine ⟨?_, ?_, hr₀, by positivity⟩
  · rw [chartV2JacNonlinear_hasEigenvalue_iff, h11]; exact Or.inl rfl
  · rw [chartV2JacNonlinear_hasEigenvalue_iff, h22]; exact Or.inr rfl

/-- Blow-up vector field on $\{\bar{\lambda} = 1\}$ of the origin of $\overline{V}_2$ for
$b \neq 0$, in coordinates $(r, \bar{x})$. -/
noncomputable def blowupV2Lambda1Nonlinear (m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 * m)⁻¹ * (c * p.1 ^ 7 * p.2 ^ 2 + b * p.1 ^ 21 * p.2 ^ 5 +
      3 * g * b * p.1 ^ 17 * p.2 ^ 4 + (3 * g ^ 2 * b + k) * p.1 ^ 13 * p.2 ^ 3 +
      (k * g + b * g ^ 3) * p.1 ^ 9 * p.2 ^ 2 - ε₀ * S * V ^ 2 / 2 * p.1),
    p.2 ^ 2 - m⁻¹ * (2 * c * p.1 ^ 6 * p.2 ^ 3 + 2 * b * p.1 ^ 20 * p.2 ^ 6 +
      6 * g * b * p.1 ^ 16 * p.2 ^ 5 + 2 * (3 * g ^ 2 * b + k) * p.1 ^ 12 * p.2 ^ 4 +
      2 * (k * g + b * g ^ 3) * p.1 ^ 8 * p.2 ^ 3 - ε₀ * S * V ^ 2 * p.2))

/-- Pullback ODE theorem on the blow-up chart $\{\bar{\lambda} = 1\}$ for $b \neq 0$: under
$\lambda = r$, $x = r^5 \bar{x}$, and $d\sigma / d\tau = r^5$ ($d\tau / d\sigma = r^{-5}$),
solutions to `chartV2FieldNonlinear` pull back to `blowupV2Lambda1Nonlinear`. -/
theorem hasDerivAt_blowupV2Lambda1_nonlinear {m c k b g ε₀ S V : ℝ} {lam x τ : ℝ → ℝ} {σ : ℝ}
    (hlam_ne : lam (τ σ) ≠ 0)
    (hlam : HasDerivAt lam (chartV2FieldNonlinear m c k b g ε₀ S V (lam (τ σ), x (τ σ))).1 (τ σ))
    (hx : HasDerivAt x (chartV2FieldNonlinear m c k b g ε₀ S V (lam (τ σ), x (τ σ))).2 (τ σ))
    (hτ : HasDerivAt τ ((lam (τ σ))⁻¹ ^ 5) σ) :
    HasDerivAt (fun t => (lam (τ t), x (τ t) / lam (τ t) ^ 5))
      (blowupV2Lambda1Nonlinear m c k b g ε₀ S V (lam (τ σ), x (τ σ) / lam (τ σ) ^ 5)) σ := by
  have hlamc := hlam.comp σ hτ
  have hxc := hx.comp σ hτ
  have hpow : HasDerivAt (fun t => lam (τ t) ^ 5)
      (5 * lam (τ σ) ^ 4 * ((chartV2FieldNonlinear m c k b g ε₀ S V
        (lam (τ σ), x (τ σ))).1 * (lam (τ σ))⁻¹ ^ 5)) σ := by
    refine (hlamc.pow 5).congr_deriv ?_; dsimp
  have hr : HasDerivAt (fun t => lam (τ t))
      (blowupV2Lambda1Nonlinear m c k b g ε₀ S V
        (lam (τ σ), x (τ σ) / lam (τ σ) ^ 5)).1 σ := by
    refine hlamc.congr_deriv ?_
    simp only [blowupV2Lambda1Nonlinear, chartV2FieldNonlinear]; field_simp [hlam_ne]
  have hxbar : HasDerivAt (fun t => x (τ t) / lam (τ t) ^ 5)
      (blowupV2Lambda1Nonlinear m c k b g ε₀ S V
        (lam (τ σ), x (τ σ) / lam (τ σ) ^ 5)).2 σ := by
    refine (hxc.div hpow (pow_ne_zero 5 hlam_ne)).congr_deriv ?_
    dsimp; simp only [blowupV2Lambda1Nonlinear, chartV2FieldNonlinear]; field_simp [hlam_ne]; ring
  exact hr.prodMk hxbar

theorem blowupV2Lambda1Nonlinear_zero_eq_zero_iff (m c k b g ε₀ S V xbar : ℝ) :
    blowupV2Lambda1Nonlinear m c k b g ε₀ S V (0, xbar) = (0, 0) ↔
      xbar = 0 ∨ xbar = -(ε₀ * S * V ^ 2 / m) := by
  simp only [blowupV2Lambda1Nonlinear, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul, add_zero, sub_zero, zero_sub, mul_neg, sub_neg_eq_add, Prod.mk.injEq,
    true_and]
  have hfac : xbar ^ 2 + m⁻¹ * (ε₀ * S * V ^ 2 * xbar) =
      xbar * (xbar + ε₀ * S * V ^ 2 / m) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (neg_add_cancel _)

/-- Jacobian matrix of `blowupV2Lambda1Nonlinear` at $(0, \bar{x})$. -/
noncomputable def blowupV2Lambda1JacNonlinear (m ε₀ S V xbar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 => match i, j with
    | 0, 0 => -(ε₀ * S * V ^ 2 / (4 * m)) | 0, 1 => 0 | 1, 0 => 0
    | 1, 1 => 2 * xbar + ε₀ * S * V ^ 2 / m

theorem hasFDerivAt_blowupV2Lambda1Nonlinear_zero (m c k b g ε₀ S V xbar : ℝ) :
    HasFDerivAt (blowupV2Lambda1Nonlinear m c k b g ε₀ S V)
      (chartJacCLM (blowupV2Lambda1JacNonlinear m ε₀ S V xbar)) (0, xbar) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (blowupV2Lambda1Nonlinear m c k b g ε₀ S V p).1)
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, xbar))).const_mul
      (-(ε₀ * S * V ^ 2 / (4 * m))))
    (hasFDerivAt_fst_sq_mul (x := xbar) (h := fun p : ℝ × ℝ =>
      (2 * m)⁻¹ * (c * p.1 ^ 5 * p.2 ^ 2 + b * p.1 ^ 19 * p.2 ^ 5 +
        3 * g * b * p.1 ^ 15 * p.2 ^ 4 + (3 * g ^ 2 * b + k) * p.1 ^ 11 * p.2 ^ 3 +
        (k * g + b * g ^ 3) * p.1 ^ 7 * p.2 ^ 2)) (by fun_prop))
    (fun p => by simp only [blowupV2Lambda1Nonlinear]; ring)
  have hmain := (hasFDerivAt_snd_pow_at xbar 2).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, xbar))).const_mul
      (ε₀ * S * V ^ 2 / m))
  have hf2 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (blowupV2Lambda1Nonlinear m c k b g ε₀ S V p).2) hmain
    (hasFDerivAt_fst_sq_mul (x := xbar) (h := fun p : ℝ × ℝ =>
      -(m⁻¹ * (2 * c * p.1 ^ 4 * p.2 ^ 3 + 2 * b * p.1 ^ 18 * p.2 ^ 6 +
        6 * g * b * p.1 ^ 14 * p.2 ^ 5 + 2 * (3 * g ^ 2 * b + k) * p.1 ^ 10 * p.2 ^ 4 +
        2 * (k * g + b * g ^ 3) * p.1 ^ 6 * p.2 ^ 3))) (by fun_prop))
    (fun p => by simp only [blowupV2Lambda1Nonlinear]; ring)
  refine hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => by simp) (fun v => ?_)
  simp [ContinuousLinearMap.coe_snd']; ring

theorem blowupV2Lambda1JacNonlinear_hasEigenvalue_iff (m ε₀ S V xbar μ : ℝ) :
    Module.End.HasEigenvalue (blowupV2Lambda1JacNonlinear m ε₀ S V xbar).toLin' μ ↔
      μ = -(ε₀ * S * V ^ 2 / (4 * m)) ∨ μ = 2 * xbar + ε₀ * S * V ^ 2 / m :=
  hasEigenvalue_of_lowerTri (blowupV2Lambda1JacNonlinear m ε₀ S V xbar) rfl μ

theorem blowupV2Lambda1JacNonlinear_at_zero_eigs {m ε₀ S V : ℝ}
    (hm : 0 < m) (hε : 0 < ε₀) (hS : 0 < S) (hV : V ≠ 0) :
    Module.End.HasEigenvalue (blowupV2Lambda1JacNonlinear m ε₀ S V 0).toLin'
        (-(ε₀ * S * V ^ 2 / (4 * m))) ∧
      Module.End.HasEigenvalue (blowupV2Lambda1JacNonlinear m ε₀ S V 0).toLin'
        (ε₀ * S * V ^ 2 / m) ∧
      -(ε₀ * S * V ^ 2 / (4 * m)) < 0 ∧ 0 < ε₀ * S * V ^ 2 / m := by
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  refine ⟨(blowupV2Lambda1JacNonlinear_hasEigenvalue_iff m ε₀ S V 0 _).mpr (Or.inl rfl), ?_,
    neg_lt_zero.mpr (by positivity), by positivity⟩
  rw [blowupV2Lambda1JacNonlinear_hasEigenvalue_iff]; right; ring

theorem blowupV2Lambda1JacNonlinear_at_Estar_eigs {m ε₀ S V : ℝ}
    (hm : 0 < m) (hε : 0 < ε₀) (hS : 0 < S) (hV : V ≠ 0) :
    let xbar := -(ε₀ * S * V ^ 2 / m)
    Module.End.HasEigenvalue (blowupV2Lambda1JacNonlinear m ε₀ S V xbar).toLin'
        (-(ε₀ * S * V ^ 2 / (4 * m))) ∧
      Module.End.HasEigenvalue (blowupV2Lambda1JacNonlinear m ε₀ S V xbar).toLin'
        (-(ε₀ * S * V ^ 2 / m)) ∧
      -(ε₀ * S * V ^ 2 / (4 * m)) < 0 ∧ -(ε₀ * S * V ^ 2 / m) < 0 := by
  intro xbar
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  have h22 : 2 * xbar + ε₀ * S * V ^ 2 / m = -(ε₀ * S * V ^ 2 / m) := by
    change 2 * (-(ε₀ * S * V ^ 2 / m)) + ε₀ * S * V ^ 2 / m = -(ε₀ * S * V ^ 2 / m); ring
  refine ⟨(blowupV2Lambda1JacNonlinear_hasEigenvalue_iff m ε₀ S V xbar _).mpr (Or.inl rfl), ?_,
    neg_lt_zero.mpr (by positivity), neg_lt_zero.mpr (by positivity)⟩
  rw [blowupV2Lambda1JacNonlinear_hasEigenvalue_iff, h22]; exact Or.inr rfl

/-- Blow-up vector field on $\{\bar{x} = s\}$ ($s = \pm 1$) of the origin of $\overline{V}_2$ for
$b \neq 0$, in coordinates $(r, \bar{\lambda})$. -/
noncomputable def blowupV2XSignNonlinear (s m c k b g ε₀ S V : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s / 5 * p.1 + (10 * m)⁻¹ * (c * p.1 ^ 7 * p.2 + b * s * p.1 ^ 21 +
      3 * g * b * p.1 ^ 17 * p.2 + (3 * g ^ 2 * b + k) * s * p.1 ^ 13 * p.2 ^ 2 +
      g * (k + b * g ^ 2) * p.1 ^ 9 * p.2 ^ 3 - ε₀ * S * V ^ 2 / 2 * p.1 * p.2 ^ 5),
    -(s / 5) * p.2 + 2 / (5 * m) * (c * p.1 ^ 6 * p.2 ^ 2 + b * s * p.1 ^ 20 * p.2 +
      3 * g * b * p.1 ^ 16 * p.2 ^ 2 + (3 * g ^ 2 * b + k) * s * p.1 ^ 12 * p.2 ^ 3 +
      g * (k + b * g ^ 2) * p.1 ^ 8 * p.2 ^ 4 - ε₀ * S * V ^ 2 / 2 * p.2 ^ 6))

/-- Pullback ODE theorem on the blow-up charts $\{\bar{x} = s\}$ ($s^2 = 1$) for $b \neq 0$:
under $\lambda = r \bar{\lambda}$, $x = s r^5$ ($r = (sx)^{1/5} > 0$), and $d\sigma / d\tau = r^5$
($d\tau / d\sigma = (sx)^{-1}$), solutions to `chartV2FieldNonlinear` pull back to
`blowupV2XSignNonlinear`. -/
theorem hasDerivAt_blowupV2XSign_nonlinear {s m c k b g ε₀ S V : ℝ} {lam x τ : ℝ → ℝ} {σ : ℝ}
    (hs_sq : s ^ 2 = 1) (hsx_pos : 0 < s * x (τ σ))
    (hlam : HasDerivAt lam (chartV2FieldNonlinear m c k b g ε₀ S V (lam (τ σ), x (τ σ))).1 (τ σ))
    (hx : HasDerivAt x (chartV2FieldNonlinear m c k b g ε₀ S V (lam (τ σ), x (τ σ))).2 (τ σ))
    (hτ : HasDerivAt τ ((s * x (τ σ))⁻¹) σ) :
    HasDerivAt (fun t => ((s * x (τ t)) ^ (1 / 5 : ℝ), lam (τ t) / (s * x (τ t)) ^ (1 / 5 : ℝ)))
      (blowupV2XSignNonlinear s m c k b g ε₀ S V
        ((s * x (τ σ)) ^ (1 / 5 : ℝ), lam (τ σ) / (s * x (τ σ)) ^ (1 / 5 : ℝ))) σ := by
  set r₀ : ℝ := (s * x (τ σ)) ^ (1 / 5 : ℝ)
  have hr₀_eq : (s * x (τ σ)) ^ (1 / 5 : ℝ) = r₀ := by rfl
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hsx_pos (1 / 5 : ℝ)
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  have hr₀_pow : r₀ ^ 5 = s * x (τ σ) := by
    dsimp [r₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hsx_pos.le]; norm_num
  have hx_eq : x (τ σ) = s * r₀ ^ 5 := by
    linear_combination -x (τ σ) * hs_sq - s * hr₀_pow
  have hsx_rpow : (s * x (τ σ)) ^ ((1 / 5 : ℝ) - 1) = (r₀ ^ 4)⁻¹ := by
    rw [← hr₀_pow, ← Real.rpow_natCast r₀ 5, ← Real.rpow_mul hr₀_pos.le,
      show ((5 : ℕ) : ℝ) * ((1 / 5 : ℝ) - 1) = ((-4 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, zpow_neg, zpow_ofNat]
  have hlamc := hlam.comp σ hτ
  have hxc := (hx.comp σ hτ).const_mul s
  have hr : HasDerivAt (fun t => (s * x (τ t)) ^ (1 / 5 : ℝ))
      ((1 / 5 : ℝ) * (r₀ ^ 4)⁻¹ * (s * ((chartV2FieldNonlinear m c k b g ε₀ S V
        (lam (τ σ), x (τ σ))).2 * (s * x (τ σ))⁻¹))) σ := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hsx_pos.ne') (p := (1 / 5 : ℝ))).comp σ
      hxc).congr_deriv ?_
    rw [hsx_rpow]
  have hsne : s ≠ 0 := fun h0 => by norm_num [h0] at hs_sq
  have hs3 : s ^ 3 = s := by linear_combination s * hs_sq
  have hr' : HasDerivAt (fun t => (s * x (τ t)) ^ (1 / 5 : ℝ))
      (blowupV2XSignNonlinear s m c k b g ε₀ S V (r₀, lam (τ σ) / r₀)).1 σ := by
    refine hr.congr_deriv ?_
    simp only [blowupV2XSignNonlinear, chartV2FieldNonlinear, hx_eq]
    field_simp [hr₀_ne, hsne]; simp only [hs_sq, hs3]; ring
  have hlbar : HasDerivAt (fun t => lam (τ t) / (s * x (τ t)) ^ (1 / 5 : ℝ))
      (blowupV2XSignNonlinear s m c k b g ε₀ S V (r₀, lam (τ σ) / r₀)).2 σ := by
    refine (hlamc.div hr' hr₀_ne).congr_deriv ?_
    dsimp; rw [hr₀_eq]; simp only [blowupV2XSignNonlinear, chartV2FieldNonlinear, hx_eq]
    field_simp [hr₀_ne, hsne]; simp only [hs_sq, hs3]; ring
  exact hr'.prodMk hlbar

@[simp]
theorem blowupV2XSignNonlinear_zero_zero (s m c k b g ε₀ S V : ℝ) :
    blowupV2XSignNonlinear s m c k b g ε₀ S V (0, 0) = (0, 0) := by simp [blowupV2XSignNonlinear]

/-- Jacobian matrix of `blowupV2XSignNonlinear` at $(0, 0)$. -/
noncomputable def blowupV2XSignJacNonlinear (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with | 0, 0 => s / 5 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -(s / 5)

theorem hasFDerivAt_blowupV2XSignNonlinear_zero_zero (s m c k b g ε₀ S V : ℝ) :
    HasFDerivAt (blowupV2XSignNonlinear s m c k b g ε₀ S V)
      (chartJacCLM (blowupV2XSignJacNonlinear s)) (0, 0) := by
  have hf1 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (blowupV2XSignNonlinear s m c k b g ε₀ S V p).1)
    (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul (s / 5)).fun_add
      (hasFDerivAt_fst_pow_snd (x := 0) (c := -((10 * m)⁻¹ * (ε₀ * S * V ^ 2 / 2))) 5))
    (hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      (10 * m)⁻¹ * (c * p.1 ^ 5 * p.2 + b * s * p.1 ^ 19 + 3 * g * b * p.1 ^ 15 * p.2 +
        (3 * g ^ 2 * b + k) * s * p.1 ^ 11 * p.2 ^ 2 +
        g * (k + b * g ^ 2) * p.1 ^ 7 * p.2 ^ 3)) (by fun_prop))
    (fun p => by simp only [blowupV2XSignNonlinear]; ring)
  have hf2 := hasFDerivAt_eq_of_add_zero_rem
    (fun p => (blowupV2XSignNonlinear s m c k b g ε₀ S V p).2)
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).const_mul (-(s / 5)))
    ((hasFDerivAt_fst_sq_mul (x := 0) (h := fun p : ℝ × ℝ =>
      2 / (5 * m) * (c * p.1 ^ 4 * p.2 ^ 2 + b * s * p.1 ^ 18 * p.2 +
        3 * g * b * p.1 ^ 14 * p.2 ^ 2 + (3 * g ^ 2 * b + k) * s * p.1 ^ 10 * p.2 ^ 3 +
        g * (k + b * g ^ 2) * p.1 ^ 6 * p.2 ^ 4)) (by fun_prop)).fun_add
      (hasFDerivAt_snd_sq_mul (h := fun p : ℝ × ℝ =>
        -(2 / (5 * m) * (ε₀ * S * V ^ 2 / 2 * p.2 ^ 4))) (by fun_prop)))
    (fun p => by simp only [blowupV2XSignNonlinear]; ring)
  exact hasFDerivAt_lowerTri_chart hf1 hf2 (fun v => by simp) (fun v => by simp)

theorem blowupV2XSignJacNonlinear_eigs {s : ℝ} (hs : s ^ 2 = 1) :
    Module.End.HasEigenvalue (blowupV2XSignJacNonlinear s).toLin' (s / 5) ∧
      Module.End.HasEigenvalue (blowupV2XSignJacNonlinear s).toLin' (-(s / 5)) ∧
      Module.End.HasEigenvalue (blowupV2XSignJacNonlinear s).toLin' (-(1 / 5 : ℝ)) ∧
      Module.End.HasEigenvalue (blowupV2XSignJacNonlinear s).toLin' (1 / 5 : ℝ) := by
  have heig : ∀ μ, Module.End.HasEigenvalue (blowupV2XSignJacNonlinear s).toLin' μ ↔
      μ = s / 5 ∨ μ = -(s / 5) := hasEigenvalue_of_lowerTri (blowupV2XSignJacNonlinear s) rfl
  have hs1 : s = 1 ∨ s = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hs)
  refine ⟨(heig _).mpr (Or.inl rfl), (heig _).mpr (Or.inr rfl), ?_, ?_⟩
  · rcases hs1 with rfl | rfl <;> rw [heig] <;> norm_num
  · rcases hs1 with rfl | rfl <;> rw [heig] <;> norm_num

attribute [nolint defsWithUnderscore] chartJacCLM poincareDelta poincareMapPos poincareMapNeg
  unitSphereS2 equatorS1 hemispherePos hemisphereNeg chartDomU chartDomV chartPlaneU chartPlaneV
  chartProjPos chartProjNeg chartU1FieldLinear chartU1EquilMinus chartU1EquilPlus
  chartU1JacLinear chartU2FieldLinear chartV2FieldLinear blowupV2Lambda1Linear
  blowupV2Lambda1JacLinear blowupV2XNeg1Linear blowupV2XNeg1JacLinear chartU1FieldNonlinear
  chartU1JacNonlinear chartV2FieldNonlinear chartV2JacNonlinear blowupV2Lambda1Nonlinear
  blowupV2Lambda1JacNonlinear blowupV2XSignNonlinear blowupV2XSignJacNonlinear

end Papers.arxiv_2606_06796

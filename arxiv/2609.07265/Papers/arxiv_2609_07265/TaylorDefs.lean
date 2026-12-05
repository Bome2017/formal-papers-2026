module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.ODE.PowerLawKinetics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Derivatives and Taylor Coefficients for Parameterised Vector Fields

Formalization of Section 3.2 (*Derivatives and Taylor coefficients*) of Murad Banaji,
*"On the computation of fold and cusp bifurcations in mass action networks via dual equations"*
(`arXiv:2609.07265`), inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `paramDeriv`, `paramPartial`, `dirParamDeriv`: parameter Fréchet, coordinate partial, and
  two-parameter directional derivatives $\partial_\beta f$, $f_{\beta_i}$, and $\mathcal{D}f$.
- `stateJac`, `quadForm`, `cubicForm`, `dirParamStateJac`: state Jacobian $J^{(f)}$, second- and
  third-order Taylor multilinear forms $B^{(f)}$ and $C^{(f)}$, and directional parameter
  derivative $\mathcal{D}[f_y] q$.
- `quadForm_comm`, `cubicForm_swap₁₂`, `cubicForm_swap₂₃`, `cubicForm_swap₁₃`, `cubicForm_perm`:
  symmetry of $B^{(f)}$ and $C^{(f)}$ under $C^2$ and $C^3$ regularity.
- `quadForm_eq_deriv_deriv`, `quadForm_diag_eq_iteratedDeriv_two`,
  `cubicForm_diag_eq_iteratedDeriv_three`: iterated directional derivative characterizations of
  $B^{(f)}(u, v)$, $B^{(f)}(u, u)$, and $C^{(f)}(u, u, u)$.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.2 (lines 256–269).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Set Topology
open scoped ContDiff

section ParamOnly

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}

/-- The parameter derivative $f_\beta(y_0, \beta_0) : \mathbb{R}^m \to_L E_2$. -/
noncomputable def paramDeriv (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    (Fin m → ℝ) →L[ℝ] E₂ := fderiv ℝ (fun β ↦ f (p₀.1, β)) p₀.2
theorem paramDeriv_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    paramDeriv f p₀ = fderiv ℝ (fun β ↦ f (p₀.1, β)) p₀.2 := by rfl
theorem paramDeriv_apply (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (v : Fin m → ℝ) :
    paramDeriv f p₀ v = fderiv ℝ (fun β ↦ f (p₀.1, β)) p₀.2 v := by rfl

/-- The $i$-th parameter partial derivative $f_{\beta_i}(p_0) = f_\beta(p_0) e_i \in E_2$. -/
noncomputable def paramPartial (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i : Fin m) : E₂ := paramDeriv f p₀ (Pi.single i 1)
theorem paramPartial_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (i : Fin m) :
    paramPartial f p₀ i = paramDeriv f p₀ (Pi.single i 1) := by rfl

/-- The directional parameter derivative $\mathcal{D}f(p_0) =
(K_1 \partial_{\beta_i} + K_2 \partial_{\beta_j}) f(p_0)$. -/
noncomputable def dirParamDeriv (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) : E₂ := K₁ • paramPartial f p₀ i + K₂ • paramPartial f p₀ j
theorem dirParamDeriv_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f p₀ i j K₁ K₂ = K₁ • paramPartial f p₀ i + K₂ • paramPartial f p₀ j := by rfl
@[simp, grind =] theorem dirParamDeriv_zero_coeffs (f : E₁ × (Fin m → ℝ) → E₂)
    (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) : dirParamDeriv f p₀ i j 0 0 = 0 := by
  simp [dirParamDeriv_def]
@[simp, grind =] theorem dirParamDeriv_self (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f p₀ i i K₁ K₂ = (K₁ + K₂) • paramPartial f p₀ i := by
  rw [dirParamDeriv_def, ← add_smul]
@[grind =] theorem dirParamDeriv_comm (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f p₀ i j K₁ K₂ = dirParamDeriv f p₀ j i K₂ K₁ := by
  rw [dirParamDeriv_def, dirParamDeriv_def, add_comm]
@[simp, grind =] theorem dirParamDeriv_smul (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (c K₁ K₂ : ℝ) :
    dirParamDeriv f p₀ i j (c * K₁) (c * K₂) = c • dirParamDeriv f p₀ i j K₁ K₂ := by
  simp only [dirParamDeriv_def, smul_add, mul_smul]

/-- `dirParamDeriv` as evaluation of `paramDeriv` on $K_1 e_i + K_2 e_j$. -/
theorem dirParamDeriv_eq_paramDeriv (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv f p₀ i j K₁ K₂ = paramDeriv f p₀ (K₁ • Pi.single i 1 + K₂ • Pi.single j 1) := by
  rw [dirParamDeriv_def, paramPartial_def, paramPartial_def, map_add, map_smul, map_smul]

end ParamOnly

section StateAndParam

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}

/-- The state Jacobian $J^{(f)}(p_0) = f_y(y_0, \beta_0) : E_1 \to_L E_2$. -/
noncomputable def stateJac (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    E₁ →L[ℝ] E₂ := fderiv ℝ (fun y ↦ f (y, p₀.2)) p₀.1
theorem stateJac_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) :
    stateJac f p₀ = fderiv ℝ (fun y ↦ f (y, p₀.2)) p₀.1 := by rfl
theorem stateJac_apply (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (v : E₁) :
    stateJac f p₀ v = fderiv ℝ (fun y ↦ f (y, p₀.2)) p₀.1 v := by rfl

/-- The second-order state Taylor bilinear form $B^{(f)}(u, v) = f_{yy}(p_0)(u, v)$. -/
noncomputable def quadForm (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (u v : E₁) : E₂ :=
  iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1 ![u, v]
theorem quadForm_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (u v : E₁) :
    quadForm f p₀ u v = iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1 ![u, v] := by rfl

/-- The third-order state Taylor trilinear form $C^{(f)}(u_1, u_2, u_3) =
f_{yyy}(p_0)(u_1, u_2, u_3)$. -/
noncomputable def cubicForm (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ u₃ : E₁) : E₂ := iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1 ![u₁, u₂, u₃]
theorem cubicForm_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (u₁ u₂ u₃ : E₁) :
    cubicForm f p₀ u₁ u₂ u₃ = iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1 ![u₁, u₂, u₃] := by rfl

/-- The directional parameter derivative of the state Jacobian applied to $q \in E_1$. -/
noncomputable def dirParamStateJac (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁) : E₂ :=
  K₁ • fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 (Pi.single i 1) +
    K₂ • fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 (Pi.single j 1)
theorem dirParamStateJac_def (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁) :
    dirParamStateJac f p₀ i j K₁ K₂ q =
      K₁ • fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 (Pi.single i 1) +
        K₂ • fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 (Pi.single j 1) := by rfl

/-- At a differentiable point $p_0$, `stateJac f p₀` is `(fderiv ℝ f p₀).comp inl`. -/
theorem stateJac_eq_fderiv_comp_inl {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f p₀) :
    stateJac f p₀ = (fderiv ℝ f p₀).comp (.inl ℝ E₁ (Fin m → ℝ)) :=
  (hf.hasFDerivAt.comp p₀.1 (hasFDerivAt_prodMk_left p₀.1 p₀.2)).fderiv
/-- At a differentiable point $p_0$, `paramDeriv f p₀` is `(fderiv ℝ f p₀).comp inr`. -/
theorem paramDeriv_eq_fderiv_comp_inr {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f p₀) :
    paramDeriv f p₀ = (fderiv ℝ f p₀).comp (.inr ℝ E₁ (Fin m → ℝ)) :=
  (hf.hasFDerivAt.comp p₀.2 (hasFDerivAt_prodMk_right p₀.1 p₀.2)).fderiv
/-- At a differentiable point $p_0$, the total derivative decomposes as $f_y \oplus f_\beta$. -/
theorem fderiv_eq_coprod_stateJac_paramDeriv {f : E₁ × (Fin m → ℝ) → E₂}
    {p₀ : E₁ × (Fin m → ℝ)} (hf : DifferentiableAt ℝ f p₀) :
    fderiv ℝ f p₀ = (stateJac f p₀).coprod (paramDeriv f p₀) := by
  ext w <;> simp [stateJac_eq_fderiv_comp_inl hf, paramDeriv_eq_fderiv_comp_inr hf]

private lemma upd2_0 {α : Type*} (u₁ u₂ v : α) : Function.update ![u₁, v] 0 u₂ = ![u₂, v] := by
  ext i; fin_cases i <;> rfl
private lemma upd2_1 {α : Type*} (u v₁ v₂ : α) : Function.update ![u, v₁] 1 v₂ = ![u, v₂] := by
  ext i; fin_cases i <;> rfl
private lemma upd3_0 {α : Type*} (u u' v w : α) : Function.update ![u, v, w] 0 u' = ![u', v, w] :=
  by ext i; fin_cases i <;> rfl
private lemma upd3_1 {α : Type*} (u v v' w : α) : Function.update ![u, v, w] 1 v' = ![u, v', w] :=
  by ext i; fin_cases i <;> rfl
private lemma upd3_2 {α : Type*} (u v w w' : α) : Function.update ![u, v, w] 2 w' = ![u, v, w'] :=
  by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem quadForm_zero_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (v : E₁) : quadForm f p₀ 0 v = 0 := by
  simpa [quadForm_def] using
    (iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1).map_coord_zero (0 : Fin 2) (by simp)
@[simp, grind =] theorem quadForm_zero_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u : E₁) : quadForm f p₀ u 0 = 0 := by
  simpa [quadForm_def] using
    (iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1).map_coord_zero (1 : Fin 2) (by simp)
@[grind =] theorem quadForm_add_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ v : E₁) : quadForm f p₀ (u₁ + u₂) v = quadForm f p₀ u₁ v + quadForm f p₀ u₂ v := by
  simpa [quadForm_def, upd2_0] using
    (iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_add ![u₁, v] 0 u₁ u₂
@[grind =] theorem quadForm_add_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u v₁ v₂ : E₁) : quadForm f p₀ u (v₁ + v₂) = quadForm f p₀ u v₁ + quadForm f p₀ u v₂ := by
  simpa [quadForm_def, upd2_1] using
    (iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_add ![u, v₁] 1 v₁ v₂
@[simp, grind =] theorem quadForm_smul_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (c : ℝ) (u v : E₁) : quadForm f p₀ (c • u) v = c • quadForm f p₀ u v := by
  simpa [quadForm_def, upd2_0] using
    (iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_smul ![u, v] 0 c u
@[simp, grind =] theorem quadForm_smul_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (c : ℝ) (u v : E₁) : quadForm f p₀ u (c • v) = c • quadForm f p₀ u v := by
  simpa [quadForm_def, upd2_1] using
    (iteratedFDeriv ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_smul ![u, v] 1 c v
@[simp, grind =] theorem quadForm_neg_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u v : E₁) : quadForm f p₀ (-u) v = -quadForm f p₀ u v := by
  simpa using quadForm_smul_left f p₀ (-1) u v
@[simp, grind =] theorem quadForm_neg_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u v : E₁) : quadForm f p₀ u (-v) = -quadForm f p₀ u v := by
  simpa using quadForm_smul_right f p₀ (-1) u v
@[grind =] theorem quadForm_sub_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ v : E₁) : quadForm f p₀ (u₁ - u₂) v = quadForm f p₀ u₁ v - quadForm f p₀ u₂ v := by
  rw [sub_eq_add_neg, quadForm_add_left, quadForm_neg_left, ← sub_eq_add_neg]
@[grind =] theorem quadForm_sub_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u v₁ v₂ : E₁) : quadForm f p₀ u (v₁ - v₂) = quadForm f p₀ u v₁ - quadForm f p₀ u v₂ := by
  rw [sub_eq_add_neg, quadForm_add_right, quadForm_neg_right, ← sub_eq_add_neg]

/-- `quadForm` expressed via nested `fderiv`s:
`quadForm f p₀ u v = fderiv ℝ (fderiv ℝ (fun y ↦ f (y, p₀.2))) p₀.1 u v`. -/
theorem quadForm_eq_fderiv_fderiv (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u v : E₁) :
    quadForm f p₀ u v = fderiv ℝ (fderiv ℝ (fun y ↦ f (y, p₀.2))) p₀.1 u v := by
  rw [quadForm_def, iteratedFDeriv_two_apply]; rfl

/-- Symmetry of `quadForm` where $y \mapsto f(y, \beta_0)$ is $C^2$ at $y_0$. -/
theorem quadForm_comm {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1) (u v : E₁) :
    quadForm f p₀ u v = quadForm f p₀ v u := by
  rw [quadForm_def, quadForm_def, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (hf.isSymmSndFDerivAt (by simp)).eq u v

/-- Diagonal sum expansion of `quadForm` under $C^2$ regularity. -/
theorem quadForm_diag_add {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1) (u v : E₁) :
    quadForm f p₀ (u + v) (u + v) =
      quadForm f p₀ u u + (2 : ℝ) • quadForm f p₀ u v + quadForm f p₀ v v := by
  rw [quadForm_add_left, quadForm_add_right, quadForm_add_right, quadForm_comm hf v u, two_smul]
  abel

@[simp, grind =] theorem cubicForm_zero_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₂ u₃ : E₁) : cubicForm f p₀ 0 u₂ u₃ = 0 := by
  simpa [cubicForm_def] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_coord_zero (0 : Fin 3) (by simp)
@[simp, grind =] theorem cubicForm_zero_mid (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₃ : E₁) : cubicForm f p₀ u₁ 0 u₃ = 0 := by
  simpa [cubicForm_def] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_coord_zero (1 : Fin 3) (by simp)
@[simp, grind =] theorem cubicForm_zero_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ : E₁) : cubicForm f p₀ u₁ u₂ 0 = 0 := by
  simpa [cubicForm_def] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_coord_zero (2 : Fin 3) (by simp)
@[grind =] theorem cubicForm_add_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₁' u₂ u₃ : E₁) :
    cubicForm f p₀ (u₁ + u₁') u₂ u₃ = cubicForm f p₀ u₁ u₂ u₃ + cubicForm f p₀ u₁' u₂ u₃ := by
  simpa [cubicForm_def, upd3_0] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_add ![u₁, u₂, u₃] 0 u₁ u₁'
@[grind =] theorem cubicForm_add_mid (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ u₂' u₃ : E₁) :
    cubicForm f p₀ u₁ (u₂ + u₂') u₃ = cubicForm f p₀ u₁ u₂ u₃ + cubicForm f p₀ u₁ u₂' u₃ := by
  simpa [cubicForm_def, upd3_1] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_add ![u₁, u₂, u₃] 1 u₂ u₂'
@[grind =] theorem cubicForm_add_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ u₃ u₃' : E₁) :
    cubicForm f p₀ u₁ u₂ (u₃ + u₃') = cubicForm f p₀ u₁ u₂ u₃ + cubicForm f p₀ u₁ u₂ u₃' := by
  simpa [cubicForm_def, upd3_2] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_add ![u₁, u₂, u₃] 2 u₃ u₃'
@[simp, grind =] theorem cubicForm_smul_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (c : ℝ) (u₁ u₂ u₃ : E₁) : cubicForm f p₀ (c • u₁) u₂ u₃ = c • cubicForm f p₀ u₁ u₂ u₃ := by
  simpa [cubicForm_def, upd3_0] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_smul ![u₁, u₂, u₃] 0 c u₁
@[simp, grind =] theorem cubicForm_smul_mid (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (c : ℝ) (u₁ u₂ u₃ : E₁) : cubicForm f p₀ u₁ (c • u₂) u₃ = c • cubicForm f p₀ u₁ u₂ u₃ := by
  simpa [cubicForm_def, upd3_1] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_smul ![u₁, u₂, u₃] 1 c u₂
@[simp, grind =] theorem cubicForm_smul_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (c : ℝ) (u₁ u₂ u₃ : E₁) : cubicForm f p₀ u₁ u₂ (c • u₃) = c • cubicForm f p₀ u₁ u₂ u₃ := by
  simpa [cubicForm_def, upd3_2] using
    (iteratedFDeriv ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1).map_update_smul ![u₁, u₂, u₃] 2 c u₃
@[simp, grind =] theorem cubicForm_neg_left (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ u₃ : E₁) : cubicForm f p₀ (-u₁) u₂ u₃ = -cubicForm f p₀ u₁ u₂ u₃ := by
  simpa using cubicForm_smul_left f p₀ (-1) u₁ u₂ u₃
@[simp, grind =] theorem cubicForm_neg_mid (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ u₃ : E₁) : cubicForm f p₀ u₁ (-u₂) u₃ = -cubicForm f p₀ u₁ u₂ u₃ := by
  simpa using cubicForm_smul_mid f p₀ (-1) u₁ u₂ u₃
@[simp, grind =] theorem cubicForm_neg_right (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (u₁ u₂ u₃ : E₁) : cubicForm f p₀ u₁ u₂ (-u₃) = -cubicForm f p₀ u₁ u₂ u₃ := by
  simpa using cubicForm_smul_right f p₀ (-1) u₁ u₂ u₃

/-- `cubicForm` expressed via three nested `fderiv`s under $C^3$ regularity. -/
theorem cubicForm_eq_fderiv_fderiv_fderiv {f : E₁ × (Fin m → ℝ) → E₂}
    {p₀ : E₁ × (Fin m → ℝ)} (hf : ContDiffAt ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1)
    (u₁ u₂ u₃ : E₁) :
    cubicForm f p₀ u₁ u₂ u₃ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ f (y, p₀.2)))) p₀.1 u₁ u₂ u₃ := by
  let g : E₁ → E₂ := fun y ↦ f (y, p₀.2)
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) p₀.1 :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) p₀.1 :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have htail : Fin.tail ![u₁, u₂, u₃] = ![u₂, u₃] := by ext i; fin_cases i <;> rfl
  rw [cubicForm_def, hd2.iteratedFDeriv_succ_apply_left', htail]
  have hfun : (fun y ↦ iteratedFDeriv ℝ 2 g y ![u₂, u₃]) =
      fun y ↦ fderiv ℝ (fderiv ℝ g) y u₂ u₃ := funext fun y ↦ by rw [iteratedFDeriv_two_apply]; rfl
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ g) y u₂ u₃) p₀.1 =
      (fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ g) y u₂) p₀.1).flip u₃ := by
    rw [fderiv_clm_apply (hD2.clm_apply (differentiableAt_const u₂)) (differentiableAt_const u₃)]
    simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ g) y u₂) p₀.1 =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) p₀.1).flip u₂ := by
    rw [fderiv_clm_apply hD2 (differentiableAt_const u₂)]; simp
  rw [hfun, h1, ContinuousLinearMap.flip_apply, h2]; rfl

/-- Symmetry of `cubicForm` in its first two arguments under $C^3$ regularity. -/
theorem cubicForm_swap₁₂ {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1) (u₁ u₂ u₃ : E₁) :
    cubicForm f p₀ u₁ u₂ u₃ = cubicForm f p₀ u₂ u₁ u₃ := by
  rw [cubicForm_eq_fderiv_fderiv_fderiv hf, cubicForm_eq_fderiv_fderiv_fderiv hf]
  exact congrArg (fun L : E₁ →L[ℝ] E₂ ↦ L u₃)
    (((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq u₁ u₂)

/-- Symmetry of `cubicForm` in its last two arguments under $C^3$ regularity. -/
theorem cubicForm_swap₂₃ {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1) (u₁ u₂ u₃ : E₁) :
    cubicForm f p₀ u₁ u₂ u₃ = cubicForm f p₀ u₁ u₃ u₂ := by
  rw [cubicForm_eq_fderiv_fderiv_fderiv hf, cubicForm_eq_fderiv_fderiv_fderiv hf]
  exact TauCeti.fderiv_fderiv_fderiv_apply_comm hf (by norm_num) u₁ u₂ u₃

/-- Symmetry of `cubicForm` in its first and third arguments under $C^3$ regularity. -/
theorem cubicForm_swap₁₃ {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1) (u₁ u₂ u₃ : E₁) :
    cubicForm f p₀ u₁ u₂ u₃ = cubicForm f p₀ u₃ u₂ u₁ := by
  rw [cubicForm_swap₁₂ hf, cubicForm_swap₂₃ hf, cubicForm_swap₁₂ hf]

/-- Full $S_3$-permutation invariance of `cubicForm` under $C^3$ regularity. -/
theorem cubicForm_perm {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1) (σ : Equiv.Perm (Fin 3))
    (v : Fin 3 → E₁) :
    cubicForm f p₀ (v (σ 0)) (v (σ 1)) (v (σ 2)) = cubicForm f p₀ (v 0) (v 1) (v 2) := by
  match h0 : σ 0, h1 : σ 1, h2 : σ 2 with
  | 0, 1, 2 => rfl
  | 0, 2, 1 => exact cubicForm_swap₂₃ hf (v 0) (v 2) (v 1)
  | 1, 0, 2 => exact cubicForm_swap₁₂ hf (v 1) (v 0) (v 2)
  | 1, 2, 0 => rw [cubicForm_swap₂₃ hf, cubicForm_swap₁₂ hf]
  | 2, 0, 1 => rw [cubicForm_swap₁₂ hf, cubicForm_swap₂₃ hf]
  | 2, 1, 0 => exact cubicForm_swap₁₃ hf (v 2) (v 1) (v 0)
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  | 0, 1, 0 | 0, 1, 1 | 0, 2, 0 | 0, 2, 2 | 1, 0, 0 | 1, 0, 1 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 2 | 2, 1, 1 | 2, 1, 2 =>
    first
    | exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
    | exact absurd (σ.injective (h1.trans h2.symm)) (by decide)

@[simp, grind =] theorem dirParamStateJac_zero_coeffs (f : E₁ × (Fin m → ℝ) → E₂)
    (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) (q : E₁) :
    dirParamStateJac f p₀ i j 0 0 q = 0 := by simp [dirParamStateJac_def]
@[simp, grind =] theorem dirParamStateJac_zero_right (f : E₁ × (Fin m → ℝ) → E₂)
    (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamStateJac f p₀ i j K₁ K₂ 0 = 0 := by simp [dirParamStateJac_def, stateJac_def]
@[simp, grind =] theorem dirParamStateJac_self (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i : Fin m) (K₁ K₂ : ℝ) (q : E₁) : dirParamStateJac f p₀ i i K₁ K₂ q =
      (K₁ + K₂) • fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 (Pi.single i 1) := by
  rw [dirParamStateJac_def, ← add_smul]
@[grind =] theorem dirParamStateJac_comm (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁) :
    dirParamStateJac f p₀ i j K₁ K₂ q = dirParamStateJac f p₀ j i K₂ K₁ q := by
  rw [dirParamStateJac_def, dirParamStateJac_def, add_comm]
@[simp, grind =] theorem dirParamStateJac_smul_right (f : E₁ × (Fin m → ℝ) → E₂)
    (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) (K₁ K₂ c : ℝ) (q : E₁) :
    dirParamStateJac f p₀ i j K₁ K₂ (c • q) = c • dirParamStateJac f p₀ i j K₁ K₂ q := by
  by_cases hc : c = 0
  · subst hc; simp
  · have : Invertible c := invertibleOfNonzero hc
    have h1 : (fun β ↦ stateJac f (p₀.1, β) (c • q)) = c • fun β ↦ stateJac f (p₀.1, β) q :=
      funext fun β ↦ map_smul _ c q
    simp only [dirParamStateJac_def, h1, fderiv_const_smul_of_invertible,
      smul_apply, smul_add, smul_comm _ c]
@[simp, grind =] theorem dirParamStateJac_neg_right (f : E₁ × (Fin m → ℝ) → E₂)
    (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁) :
    dirParamStateJac f p₀ i j K₁ K₂ (-q) = -dirParamStateJac f p₀ i j K₁ K₂ q := by
  simpa using dirParamStateJac_smul_right f p₀ i j K₁ K₂ (-1) q
@[simp, grind =] theorem dirParamStateJac_smul_coeffs (f : E₁ × (Fin m → ℝ) → E₂)
    (p₀ : E₁ × (Fin m → ℝ)) (i j : Fin m) (c K₁ K₂ : ℝ) (q : E₁) :
    dirParamStateJac f p₀ i j (c * K₁) (c * K₂) q = c • dirParamStateJac f p₀ i j K₁ K₂ q := by
  simp only [dirParamStateJac_def, smul_add, mul_smul]

/-- `dirParamStateJac` as evaluation of `fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2` on
$K_1 e_i + K_2 e_j$. -/
theorem dirParamStateJac_eq_fderiv (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ))
    (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁) :
    dirParamStateJac f p₀ i j K₁ K₂ q =
      fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2 (K₁ • Pi.single i 1 + K₂ • Pi.single j 1) := by
  rw [dirParamStateJac_def, map_add, map_smul, map_smul]

/-- Mixed directional derivative formula:
$B^{(f)}(u, v) = \left.\frac{\partial}{\partial t}\left[\frac{\partial}{\partial t'}
f(y_0 + t' v + t u, \beta_0)\right]\right|_{t = t' = 0}$ under $C^2$ regularity. -/
theorem quadForm_eq_deriv_deriv {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1) (u v : E₁) :
    quadForm f p₀ u v =
      _root_.deriv (fun t : ℝ ↦
        _root_.deriv (fun t' : ℝ ↦ f (p₀.1 + t' • v + t • u, p₀.2)) 0) 0 := by
  let g : E₁ → E₂ := fun y ↦ f (y, p₀.2)
  have ht_diff : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (p₀.1 + t • u) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually <| by
      simpa using ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
        fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hev : (fun t : ℝ ↦ _root_.deriv (fun t' : ℝ ↦ f (p₀.1 + t' • v + t • u, p₀.2)) 0) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ g (p₀.1 + t • u) v := by
    filter_upwards [ht_diff] with t ht
    have hline : HasDerivAt (fun t' : ℝ ↦ p₀.1 + t' • v + t • u) v 0 := by
      simpa [add_right_comm] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (p₀.1 + t • u)
    exact ((by simpa using ht.hasFDerivAt : HasFDerivAt g _ _).comp_hasDerivAt 0 hline).deriv
  have houter : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (p₀.1 + t • u) v)
      (fderiv ℝ (fderiv ℝ g) p₀.1 u v) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ p₀.1 + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p₀.1
    have hD : HasFDerivAt (fun y ↦ fderiv ℝ g y v)
        ((fderiv ℝ (fderiv ℝ g) p₀.1).flip v) (p₀.1 + (0 : ℝ) • u) := by
      simpa using hf.hasFDerivAt_fderiv_apply le_rfl v
    simpa [Function.comp_def] using hD.comp_hasDerivAt 0 hline
  rw [hev.deriv_eq, houter.deriv, quadForm_def, iteratedFDeriv_two_apply]; rfl

/-- Diagonal second-order directional derivative formula:
$B^{(f)}(u, u) = \left.\frac{\partial^2}{\partial t^2} f(y_0 + t u, \beta_0)\right|_{t = 0}$. -/
theorem quadForm_diag_eq_iteratedDeriv_two {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hf : ContDiffAt ℝ 2 (fun y ↦ f (y, p₀.2)) p₀.1) (u : E₁) :
    quadForm f p₀ u u = iteratedDeriv 2 (fun t : ℝ ↦ f (p₀.1 + t • u, p₀.2)) 0 := by
  have hvec : (fun _ : Fin 2 ↦ u) = ![u, u] := by ext i; fin_cases i <;> rfl
  rw [quadForm_def, ← hvec]; exact (ODE.iteratedDeriv_comp_add_smul_zero (n := 2) hf).symm

/-- Diagonal third-order directional derivative formula:
$C^{(f)}(u, u, u) = \left.\frac{\partial^3}{\partial t^3} f(y_0 + t u, \beta_0)\right|_{t = 0}$. -/
theorem cubicForm_diag_eq_iteratedDeriv_three {f : E₁ × (Fin m → ℝ) → E₂}
    {p₀ : E₁ × (Fin m → ℝ)} (hf : ContDiffAt ℝ 3 (fun y ↦ f (y, p₀.2)) p₀.1) (u : E₁) :
    cubicForm f p₀ u u u = iteratedDeriv 3 (fun t : ℝ ↦ f (p₀.1 + t • u, p₀.2)) 0 := by
  have hvec : (fun _ : Fin 3 ↦ u) = ![u, u, u] := by ext i; fin_cases i <;> rfl
  rw [cubicForm_def, ← hvec]; exact (ODE.iteratedDeriv_comp_add_smul_zero (n := 3) hf).symm

end StateAndParam

end Papers.arxiv_2609_07265

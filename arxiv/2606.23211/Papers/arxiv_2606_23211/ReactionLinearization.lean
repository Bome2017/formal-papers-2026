module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.SplittingSchemes
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local First-Order Reaction Schemes, Matrix Splitting Steps, and Fréchet Linearization

All nine local first-order reaction integrators (`EE` and Table `\ref{tab:reaction_variants}`),
entrywise matrix reaction substeps, full `IE-S` and `EX-S` matrix splitting steps, and rigorous
Fréchet/implicit-function linearization of every local reaction step around a homogeneous
equilibrium to Table `\ref{tab:reaction_jacobians}` (`arXiv:2606.23211`, Sections
`\ref{sec:first_order_families}` and `\ref{sec:discrete_turing}`).

## Main declarations

* `IsLocalReactionStep`, `isLocalReactionStep_def`, `IsMatrixReactionStep`,
  `isMatrixReactionStep_def`, `IsSplittingStep`, `isSplittingStep_def`.
* `linearizedMatrix`, `linearized_localReactionStep_eq_reactionJacobian`,
  `exists_localReactionMap_hasStrictFDerivAt`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{sec:first_order_families}` (Table `\ref{tab:reaction_variants}`, `IE-S` and `EX-S`
  splitting steps) and `\label{sec:discrete_turing}` (Table `\ref{tab:reaction_jacobians}`).

## Formalization Notes

None (under the standard nondegeneracy assumptions `1 - h_t f_u ≠ 0` and `1 - h_t g_v ≠ 0` for
implicit stages `SE/PE` and `ASE/APE`, and nonzero equilibrium coordinates for Poisson exponential
steps).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix
open scoped Topology

/-- Local first-order reaction substep relation `(u, v) ↦ (u₁, v₁)` for `EE` and every
symplectic/Poisson integrator of Table `\ref{tab:reaction_variants}`. -/
def IsLocalReactionStep (s : ReactionScheme) (f g : ℝ → ℝ → ℝ)
    (h_t u v u₁ v₁ : ℝ) : Prop :=
  match s with
  | .ee => u₁ - u = h_t * f u v ∧ v₁ - v = h_t * g u v
  | .se => u₁ - u = h_t * f u₁ v ∧ v₁ - v = h_t * g u₁ v
  | .evse => u₁ - u = h_t * f u v ∧ v₁ - v = h_t * g u₁ v
  | .ase => u₁ - u = h_t * f u v₁ ∧ v₁ - v = h_t * g u v₁
  | .evase => u₁ - u = h_t * f u v₁ ∧ v₁ - v = h_t * g u v
  | .pe => u₁ = u * Real.exp (h_t * (f u₁ v / u)) ∧
      v₁ = v * Real.exp (h_t * (g u₁ v / v))
  | .evpe => u₁ = u * Real.exp (h_t * (f u v / u)) ∧
      v₁ = v * Real.exp (h_t * (g u₁ v / v))
  | .ape => u₁ = u * Real.exp (h_t * (f u v₁ / u)) ∧
      v₁ = v * Real.exp (h_t * (g u v₁ / v₁))
  | .evape => u₁ = u * Real.exp (h_t * (f u v₁ / u)) ∧
      v₁ = v * Real.exp (h_t * (g u v / v))

/-- Definitional unfolding of `IsLocalReactionStep`. -/
theorem isLocalReactionStep_def (s : ReactionScheme) (f g : ℝ → ℝ → ℝ)
    (h_t u v u₁ v₁ : ℝ) :
    IsLocalReactionStep s f g h_t u v u₁ v₁ =
      match s with
      | .ee => u₁ - u = h_t * f u v ∧ v₁ - v = h_t * g u v
      | .se => u₁ - u = h_t * f u₁ v ∧ v₁ - v = h_t * g u₁ v
      | .evse => u₁ - u = h_t * f u v ∧ v₁ - v = h_t * g u₁ v
      | .ase => u₁ - u = h_t * f u v₁ ∧ v₁ - v = h_t * g u v₁
      | .evase => u₁ - u = h_t * f u v₁ ∧ v₁ - v = h_t * g u v
      | .pe => u₁ = u * Real.exp (h_t * (f u₁ v / u)) ∧
          v₁ = v * Real.exp (h_t * (g u₁ v / v))
      | .evpe => u₁ = u * Real.exp (h_t * (f u v / u)) ∧
          v₁ = v * Real.exp (h_t * (g u₁ v / v))
      | .ape => u₁ = u * Real.exp (h_t * (f u v₁ / u)) ∧
          v₁ = v * Real.exp (h_t * (g u v₁ / v₁))
      | .evape => u₁ = u * Real.exp (h_t * (f u v₁ / u)) ∧
          v₁ = v * Real.exp (h_t * (g u v / v)) := rfl

/-- Componentwise matrix reaction substep relation `\Phi_{h_t}^{[R,\mathcal S]}` applied
entrywise to grid matrices `(U, V)`. -/
def IsMatrixReactionStep {Nx Ny : Type*} (s : ReactionScheme) (f g : ℝ → ℝ → ℝ)
    (h_t : ℝ) (U V U₁ V₁ : Matrix Nx Ny ℝ) : Prop :=
  ∀ i : Nx, ∀ j : Ny, IsLocalReactionStep s f g h_t (U i j) (V i j) (U₁ i j) (V₁ i j)

/-- Definitional unfolding of `IsMatrixReactionStep`. -/
theorem isMatrixReactionStep_def {Nx Ny : Type*} (s : ReactionScheme) (f g : ℝ → ℝ → ℝ)
    (h_t : ℝ) (U V U₁ V₁ : Matrix Nx Ny ℝ) :
    IsMatrixReactionStep s f g h_t U V U₁ V₁ =
      (∀ i : Nx, ∀ j : Ny, IsLocalReactionStep s f g h_t (U i j) (V i j) (U₁ i j) (V₁ i j)) :=
  rfl

/-- Fully discrete matrix-oriented first-order splitting step `\mathcal D-\mathcal S`
(`IE-S` or `EX-S`) composing the componentwise reaction substep `IsMatrixReactionStep` with the
diffusive substep (`IsIEDiffStep` or `exactDiffFlow`). -/
def IsSplittingStep {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx] [Fintype Ny] [DecidableEq Ny]
    (d : DiffusionScheme) (s : ReactionScheme)
    (T₁₁ : Matrix Nx Nx ℝ) (T₁₂ : Matrix Ny Ny ℝ)
    (T₂₁ : Matrix Nx Nx ℝ) (T₂₂ : Matrix Ny Ny ℝ)
    (f g : ℝ → ℝ → ℝ) (h_t : ℝ) (U V U_next V_next : Matrix Nx Ny ℝ) : Prop :=
  ∃ U₁ V₁ : Matrix Nx Ny ℝ,
    IsMatrixReactionStep s f g h_t U V U₁ V₁ ∧
      match d with
      | .ie => IsIEDiffStep T₁₁ T₁₂ h_t U₁ U_next ∧ IsIEDiffStep T₂₁ T₂₂ h_t V₁ V_next
      | .ex => U_next = exactDiffFlow T₁₁ T₁₂ h_t U₁ ∧ V_next = exactDiffFlow T₂₁ T₂₂ h_t V₁

/-- Definitional unfolding of `IsSplittingStep`. -/
theorem isSplittingStep_def {Nx Ny : Type*} [Fintype Nx] [DecidableEq Nx] [Fintype Ny]
    [DecidableEq Ny] (d : DiffusionScheme) (s : ReactionScheme)
    (T₁₁ : Matrix Nx Nx ℝ) (T₁₂ : Matrix Ny Ny ℝ)
    (T₂₁ : Matrix Nx Nx ℝ) (T₂₂ : Matrix Ny Ny ℝ)
    (f g : ℝ → ℝ → ℝ) (h_t : ℝ) (U V U_next V_next : Matrix Nx Ny ℝ) :
    IsSplittingStep d s T₁₁ T₁₂ T₂₁ T₂₂ f g h_t U V U_next V_next =
      (∃ U₁ V₁ : Matrix Nx Ny ℝ,
        IsMatrixReactionStep s f g h_t U V U₁ V₁ ∧
          match d with
          | .ie => IsIEDiffStep T₁₁ T₁₂ h_t U₁ U_next ∧ IsIEDiffStep T₂₁ T₂₂ h_t V₁ V_next
          | .ex => U_next = exactDiffFlow T₁₁ T₁₂ h_t U₁ ∧
              V_next = exactDiffFlow T₂₁ T₂₂ h_t V₁) := rfl

/-- Matrix representation `[[(L (1, 0)).1, (L (0, 1)).1], [(L (1, 0)).2, (L (0, 1)).2]]` of a
continuous linear map `L : ℝ × ℝ →L[ℝ] ℝ × ℝ`. -/
def linearizedMatrix (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (L (1, 0)).1 else (L (0, 1)).1)
    else (if j = 0 then (L (1, 0)).2 else (L (0, 1)).2)

/-- Definitional unfolding of `linearizedMatrix`. -/
theorem linearizedMatrix_def (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    linearizedMatrix L = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (L (1, 0)).1 else (L (0, 1)).1)
      else (if j = 0 then (L (1, 0)).2 else (L (0, 1)).2) := rfl

@[simp, grind =] theorem linearizedMatrix_zero_zero (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    linearizedMatrix L 0 0 = (L (1, 0)).1 := rfl
@[simp, grind =] theorem linearizedMatrix_zero_one (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    linearizedMatrix L 0 1 = (L (0, 1)).1 := rfl
@[simp, grind =] theorem linearizedMatrix_one_zero (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    linearizedMatrix L 1 0 = (L (1, 0)).2 := rfl
@[simp, grind =] theorem linearizedMatrix_one_one (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    linearizedMatrix L 1 1 = (L (0, 1)).2 := rfl

private lemma hasFDerivAt_poisson_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ coord denom : E → ℝ} {dφ dc dden : E →L[ℝ] ℝ} {pt : E} {c₀ denom₀ h_t : ℝ}
    (hφ : HasFDerivAt φ dφ pt) (hc : HasFDerivAt coord dc pt)
    (hden : HasFDerivAt denom dden pt)
    (hc₀ : coord pt = c₀) (hd₀ : denom pt = denom₀)
    (hden_ne : denom₀ ≠ 0) (hφ0 : φ pt = 0) (hca : c₀ = denom₀) :
    HasFDerivAt (fun q ↦ coord q * Real.exp (h_t * (φ q / denom q)))
      (dc + h_t • dφ) pt := by
  have hinv := (hasDerivAt_inv (by rw [hd₀]; exact hden_ne)).comp_hasFDerivAt pt hden
  have hdiv : HasFDerivAt (fun q ↦ φ q / denom q) (denom₀⁻¹ • dφ) pt := by
    convert hφ.fun_mul hinv using 1
    · ext q; simp [div_eq_mul_inv]
    · apply ContinuousLinearMap.ext; intro q
      simp [hd₀, hφ0, smul_eq_mul]
  have hmul := hdiv.const_mul h_t
  have hexp0 : Real.exp (h_t * (φ pt / denom pt)) = 1 := by
    rw [hd₀, hφ0, zero_div, mul_zero, Real.exp_zero]
  have hexp : HasFDerivAt (fun q ↦ Real.exp (h_t * (φ q / denom q)))
      ((1 : ℝ) • (h_t • (denom₀⁻¹ • dφ))) pt := by
    have hd := (Real.hasDerivAt_exp (h_t * (φ pt / denom pt))).congr_deriv (by rw [hexp0])
    exact hd.comp_hasFDerivAt pt hmul
  have hprod := hc.fun_mul hexp
  have hfin : (coord pt • ((1 : ℝ) • (h_t • (denom₀⁻¹ • dφ))) +
      Real.exp (h_t * (φ pt / denom pt)) • dc) = dc + h_t • dφ := by
    apply ContinuousLinearMap.ext; intro q
    rw [hc₀, hexp0, hca]
    simp only [add_apply, smul_apply, smul_eq_mul, one_mul]
    rw [add_comm, mul_left_comm denom₀, ← mul_assoc denom₀, mul_inv_cancel₀ hden_ne, one_mul]
  rwa [hfin] at hprod

private lemma hasStrictFDerivAt_poisson_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ coord denom : E → ℝ} {dφ dc dden : E →L[ℝ] ℝ} {pt : E} {c₀ denom₀ : ℝ} (h_t : ℝ)
    (hφ : HasStrictFDerivAt φ dφ pt) (hc : HasStrictFDerivAt coord dc pt)
    (hden : HasStrictFDerivAt denom dden pt)
    (hc₀ : coord pt = c₀) (hd₀ : denom pt = denom₀)
    (hden_ne : denom₀ ≠ 0) (hφ0 : φ pt = 0) (hca : c₀ = denom₀) :
    HasStrictFDerivAt (fun q ↦ coord q * Real.exp (h_t * (φ q / denom q)))
      (dc + h_t • dφ) pt := by
  have hinv := (hasStrictDerivAt_inv (by rw [hd₀]; exact hden_ne)).comp_hasStrictFDerivAt pt hden
  have hdiv : HasStrictFDerivAt (fun q ↦ φ q / denom q) (denom₀⁻¹ • dφ) pt := by
    convert hφ.fun_mul hinv using 1
    · ext q; simp [div_eq_mul_inv]
    · apply ContinuousLinearMap.ext; intro q
      simp [hd₀, hφ0, smul_eq_mul]
  have hmul := hdiv.const_mul h_t
  have hexp0 : Real.exp (h_t * (φ pt / denom pt)) = 1 := by
    rw [hd₀, hφ0, zero_div, mul_zero, Real.exp_zero]
  have hexp : HasStrictFDerivAt (fun q ↦ Real.exp (h_t * (φ q / denom q)))
      ((1 : ℝ) • (h_t • (denom₀⁻¹ • dφ))) pt := by
    have hd := (Real.hasStrictDerivAt_exp (h_t * (φ pt / denom pt))).congr_deriv (by rw [hexp0])
    exact hd.comp_hasStrictFDerivAt pt hmul
  have hprod := hc.fun_mul hexp
  have hfin : (coord pt • ((1 : ℝ) • (h_t • (denom₀⁻¹ • dφ))) +
      Real.exp (h_t * (φ pt / denom pt)) • dc) = dc + h_t • dφ := by
    apply ContinuousLinearMap.ext; intro q
    rw [hc₀, hexp0, hca]
    simp only [add_apply, smul_apply, smul_eq_mul, one_mul]
    rw [add_comm, mul_left_comm denom₀, ← mul_assoc denom₀, mul_inv_cancel₀ hden_ne, one_mul]
  rwa [hfin] at hprod

private lemma hasFDerivAt_zero_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {dφ : E →L[ℝ] ℝ} {x₀ : E}
    (hφ : HasFDerivAt φ dφ x₀) (heq : ∀ᶠ x in 𝓝 x₀, φ x = 0) : dφ = 0 :=
  hφ.unique ((hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq heq)

private lemma fderiv_comp_pair_apply {φ : ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℝ}
    {dφ : ℝ × ℝ →L[ℝ] ℝ} {da db : ℝ × ℝ →L[ℝ] ℝ} {u₀ v₀ a₀ b₀ : ℝ}
    (hφ : HasFDerivAt φ dφ (a₀, b₀)) (ha : HasFDerivAt a da (u₀, v₀))
    (hb : HasFDerivAt b db (u₀, v₀)) (ha₀ : a (u₀, v₀) = a₀) (hb₀ : b (u₀, v₀) = b₀) :
    HasFDerivAt (fun p ↦ φ (a p, b p))
      (dφ.comp (da.prod db)) (u₀, v₀) := by
  have hpair : (a (u₀, v₀), b (u₀, v₀)) = (a₀, b₀) := Prod.ext ha₀ hb₀
  rw [← hpair] at hφ
  exact hφ.comp (u₀, v₀) (ha.prodMk hb)

private lemma linear_prod_pair_apply (dφ : ℝ × ℝ →L[ℝ] ℝ) (da db : ℝ × ℝ →L[ℝ] ℝ) (q : ℝ × ℝ) :
    dφ.comp (da.prod db) q = dφ (1, 0) * da q + dφ (0, 1) * db q := by
  have hsplit : (da q, db q) = da q • (1, 0) + db q • (0, 1) := by
    ext <;> simp
  change dφ (da q, db q) = _
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Linearization of the first-order reaction schemes: every differentiable local reaction branch
`Φ : ℝ × ℝ → ℝ × ℝ` fixing an equilibrium `(u₀, v₀)` has Jacobian matrix at `(u₀, v₀)` equal to
`reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ`. -/
theorem linearized_localReactionStep_eq_reactionJacobian (s : ReactionScheme)
    (f g : ℝ → ℝ → ℝ) (df dg : ℝ × ℝ →L[ℝ] ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (dΦ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (h_t u₀ v₀ : ℝ)
    (hf : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2) df (u₀, v₀))
    (hg : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2) dg (u₀, v₀))
    (hf0 : f u₀ v₀ = 0) (hg0 : g u₀ v₀ = 0)
    (hΦ0 : Φ (u₀, v₀) = (u₀, v₀)) (hΦ : HasFDerivAt Φ dΦ (u₀, v₀))
    (hstep : ∀ᶠ p in 𝓝 (u₀, v₀), IsLocalReactionStep s f g h_t p.1 p.2 (Φ p).1 (Φ p).2)
    (hpos : (s = .pe ∨ s = .evpe ∨ s = .ape ∨ s = .evape) → u₀ ≠ 0 ∧ v₀ ≠ 0)
    (hsf : s.reactionClass = .se → 1 - h_t * df (1, 0) ≠ 0)
    (hsg : s.reactionClass = .ase → 1 - h_t * dg (0, 1) ≠ 0) :
    linearizedMatrix dΦ =
      reactionJacobian s h_t (df (1, 0)) (df (0, 1)) (dg (1, 0)) (dg (0, 1)) := by
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ (Φ p).1
  let v₁ : ℝ × ℝ → ℝ := fun p ↦ (Φ p).2
  let du₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp dΦ
  let dv₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp dΦ
  have hu₁ : HasFDerivAt u₁ du₁ (u₀, v₀) := hasFDerivAt_fst.comp (u₀, v₀) hΦ
  have hv₁ : HasFDerivAt v₁ dv₁ (u₀, v₀) := hasFDerivAt_snd.comp (u₀, v₀) hΦ
  have hu₁0 : u₁ (u₀, v₀) = u₀ := congrArg Prod.fst hΦ0
  have hv₁0 : v₁ (u₀, v₀) = v₀ := congrArg Prod.snd hΦ0
  have hp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) :=
    hasFDerivAt_snd
  set fᵤ := df (1, 0); set fᵥ := df (0, 1); set gᵤ := dg (1, 0); set gᵥ := dg (0, 1)
  set a₁₁ := du₁ (1, 0); set a₁₂ := du₁ (0, 1); set a₂₁ := dv₁ (1, 0); set a₂₂ := dv₁ (0, 1)
  have heq_sub_u : ∀ {a b : ℝ × ℝ → ℝ} {da db : ℝ × ℝ →L[ℝ] ℝ},
      HasFDerivAt a da (u₀, v₀) → HasFDerivAt b db (u₀, v₀) →
      a (u₀, v₀) = u₀ → b (u₀, v₀) = v₀ →
      (∀ᶠ p in 𝓝 (u₀, v₀), u₁ p - p.1 = h_t * f (a p) (b p)) →
      a₁₁ - 1 = h_t * (fᵤ * da (1, 0) + fᵥ * db (1, 0)) ∧
        a₁₂ = h_t * (fᵤ * da (0, 1) + fᵥ * db (0, 1)) := by
    intro a b da db ha hb ha0 hb0 hev
    have hcomp := fderiv_comp_pair_apply hf ha hb ha0 hb0
    have hzero := hasFDerivAt_zero_of_eventuallyEq ((hu₁.fun_sub hp1).fun_sub (hcomp.const_mul h_t))
      (hev.mono fun p hp ↦ by dsimp only; linarith)
    have h10 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hzero
    have h01 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hzero
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', zero_apply, smul_eq_mul,
      linear_prod_pair_apply] at h10 h01
    exact ⟨by dsimp only [a₁₁, fᵤ, fᵥ]; linarith, by dsimp only [a₁₂, fᵤ, fᵥ]; linarith⟩
  have heq_sub_v : ∀ {a b : ℝ × ℝ → ℝ} {da db : ℝ × ℝ →L[ℝ] ℝ},
      HasFDerivAt a da (u₀, v₀) → HasFDerivAt b db (u₀, v₀) →
      a (u₀, v₀) = u₀ → b (u₀, v₀) = v₀ →
      (∀ᶠ p in 𝓝 (u₀, v₀), v₁ p - p.2 = h_t * g (a p) (b p)) →
      a₂₁ = h_t * (gᵤ * da (1, 0) + gᵥ * db (1, 0)) ∧
        a₂₂ - 1 = h_t * (gᵤ * da (0, 1) + gᵥ * db (0, 1)) := by
    intro a b da db ha hb ha0 hb0 hev
    have hcomp := fderiv_comp_pair_apply hg ha hb ha0 hb0
    have hzero := hasFDerivAt_zero_of_eventuallyEq ((hv₁.fun_sub hp2).fun_sub (hcomp.const_mul h_t))
      (hev.mono fun p hp ↦ by dsimp only; linarith)
    have h10 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hzero
    have h01 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hzero
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul,
      linear_prod_pair_apply] at h10 h01
    exact ⟨by dsimp only [a₂₁, gᵤ, gᵥ]; linarith, by dsimp only [a₂₂, gᵤ, gᵥ]; linarith⟩
  have heq_exp_u : u₀ ≠ 0 → ∀ {a b : ℝ × ℝ → ℝ} {da db : ℝ × ℝ →L[ℝ] ℝ},
      HasFDerivAt a da (u₀, v₀) → HasFDerivAt b db (u₀, v₀) →
      a (u₀, v₀) = u₀ → b (u₀, v₀) = v₀ →
      (∀ᶠ p in 𝓝 (u₀, v₀), u₁ p = p.1 * Real.exp (h_t * (f (a p) (b p) / p.1))) →
      a₁₁ - 1 = h_t * (fᵤ * da (1, 0) + fᵥ * db (1, 0)) ∧
        a₁₂ = h_t * (fᵤ * da (0, 1) + fᵥ * db (0, 1)) := by
    intro hu0 a b da db ha hb ha0 hb0 hev
    have hcomp := fderiv_comp_pair_apply hf ha hb ha0 hb0
    have hcomp0 : f (a (u₀, v₀)) (b (u₀, v₀)) = 0 := by rw [ha0, hb0, hf0]
    have hexp := hasFDerivAt_poisson_exp (h_t := h_t) hcomp hp1 hp1 rfl rfl hu0 hcomp0 rfl
    have hzero := hasFDerivAt_zero_of_eventuallyEq (hu₁.fun_sub hexp)
      (hev.mono fun p hp ↦ by dsimp only; linarith)
    have h10 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hzero
    have h01 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hzero
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst', zero_apply,
      smul_eq_mul, linear_prod_pair_apply] at h10 h01
    exact ⟨by dsimp only [a₁₁, fᵤ, fᵥ]; linarith, by dsimp only [a₁₂, fᵤ, fᵥ]; linarith⟩
  have heq_exp_v : v₀ ≠ 0 → ∀ {a b denom : ℝ × ℝ → ℝ} {da db dden : ℝ × ℝ →L[ℝ] ℝ},
      HasFDerivAt a da (u₀, v₀) → HasFDerivAt b db (u₀, v₀) → HasFDerivAt denom dden (u₀, v₀) →
      a (u₀, v₀) = u₀ → b (u₀, v₀) = v₀ → denom (u₀, v₀) = v₀ →
      (∀ᶠ p in 𝓝 (u₀, v₀), v₁ p = p.2 * Real.exp (h_t * (g (a p) (b p) / denom p))) →
      a₂₁ = h_t * (gᵤ * da (1, 0) + gᵥ * db (1, 0)) ∧
        a₂₂ - 1 = h_t * (gᵤ * da (0, 1) + gᵥ * db (0, 1)) := by
    intro hv0 a b denom da db dden ha hb hden ha0 hb0 hden0 hev
    have hcomp := fderiv_comp_pair_apply hg ha hb ha0 hb0
    have hcomp0 : g (a (u₀, v₀)) (b (u₀, v₀)) = 0 := by rw [ha0, hb0, hg0]
    have hexp := hasFDerivAt_poisson_exp (h_t := h_t) hcomp hp2 hden rfl hden0 hv0 hcomp0 rfl
    have hzero := hasFDerivAt_zero_of_eventuallyEq (hv₁.fun_sub hexp)
      (hev.mono fun p hp ↦ by dsimp only; linarith)
    have h10 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hzero
    have h01 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hzero
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_snd', zero_apply,
      smul_eq_mul, linear_prod_pair_apply] at h10 h01
    exact ⟨by dsimp only [a₂₁, gᵤ, gᵥ]; linarith, by dsimp only [a₂₂, gᵤ, gᵥ]; linarith⟩
  have hentries : ∀ {m₁₁ m₁₂ m₂₁ m₂₂ : ℝ},
      a₁₁ = m₁₁ → a₁₂ = m₁₂ → a₂₁ = m₂₁ → a₂₂ = m₂₂ →
      linearizedMatrix dΦ = Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then m₁₁ else m₁₂) else (if j = 0 then m₂₁ else m₂₂) := by
    intro m₁₁ m₁₂ m₂₁ m₂₂ c11 c12 c21 c22
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [linearizedMatrix_zero_zero, a₁₁, du₁] using c11
    · simpa [linearizedMatrix_zero_one, a₁₂, du₁] using c12
    · simpa [linearizedMatrix_one_zero, a₂₁, dv₁] using c21
    · simpa [linearizedMatrix_one_one, a₂₂, dv₁] using c22
  have hmat_ee : a₁₁ - 1 = h_t * fᵤ → a₁₂ = h_t * fᵥ → a₂₁ = h_t * gᵤ → a₂₂ - 1 = h_t * gᵥ →
      linearizedMatrix dΦ = reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ := by
    intro e11 e12 e21 e22
    exact hentries (by linarith) e12 e21 (by linarith)
  have hmat_se : (1 - h_t * fᵤ) ≠ 0 →
      a₁₁ - 1 = h_t * (fᵤ * a₁₁) → a₁₂ = h_t * (fᵤ * a₁₂ + fᵥ) →
      a₂₁ = h_t * (gᵤ * a₁₁) → a₂₂ - 1 = h_t * (gᵤ * a₁₂ + gᵥ) →
      linearizedMatrix dΦ = reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ := by
    intro hne e11 e12 e21 e22
    have c11 : a₁₁ = 1 / (1 - h_t * fᵤ) := by
      have : (1 - h_t * fᵤ) * a₁₁ = 1 := by linarith
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact this)
    have c12 : a₁₂ = h_t * fᵥ / (1 - h_t * fᵤ) := by
      have : (1 - h_t * fᵤ) * a₁₂ = h_t * fᵥ := by linarith
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact this)
    have c21 : a₂₁ = h_t * gᵤ / (1 - h_t * fᵤ) := by rw [e21, c11]; ring
    have c22 : a₂₂ = 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ / (1 - h_t * fᵤ) := by
      rw [show a₂₂ = 1 + h_t * (gᵤ * a₁₂ + gᵥ) by linarith, c12]; ring
    exact hentries c11 c12 c21 c22
  have hmat_ase : (1 - h_t * gᵥ) ≠ 0 →
      a₁₁ - 1 = h_t * (fᵤ + fᵥ * a₂₁) → a₁₂ = h_t * (fᵥ * a₂₂) →
      a₂₁ = h_t * (gᵤ + gᵥ * a₂₁) → a₂₂ - 1 = h_t * (gᵥ * a₂₂) →
      linearizedMatrix dΦ = reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ := by
    intro hne e11 e12 e21 e22
    have c21 : a₂₁ = h_t * gᵤ / (1 - h_t * gᵥ) := by
      have : (1 - h_t * gᵥ) * a₂₁ = h_t * gᵤ := by linarith
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact this)
    have c22 : a₂₂ = 1 / (1 - h_t * gᵥ) := by
      have : (1 - h_t * gᵥ) * a₂₂ = 1 := by linarith
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact this)
    have c11 : a₁₁ = 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ / (1 - h_t * gᵥ) := by
      rw [show a₁₁ = 1 + h_t * (fᵤ + fᵥ * a₂₁) by linarith, c21]; ring
    have c12 : a₁₂ = h_t * fᵥ / (1 - h_t * gᵥ) := by rw [e12, c22]; ring
    exact hentries c11 c12 c21 c22
  have hmat_evse :
      a₁₁ - 1 = h_t * fᵤ → a₁₂ = h_t * fᵥ →
      a₂₁ = h_t * (gᵤ * a₁₁) → a₂₂ - 1 = h_t * (gᵤ * a₁₂ + gᵥ) →
      linearizedMatrix dΦ = reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ := by
    intro e11 e12 e21 e22
    have c11 : a₁₁ = 1 + h_t * fᵤ := by linarith
    have c21 : a₂₁ = h_t * gᵤ * (1 + h_t * fᵤ) := by rw [e21, c11]; ring
    have c22 : a₂₂ = 1 + h_t * gᵥ + h_t ^ 2 * gᵤ * fᵥ := by
      rw [show a₂₂ = 1 + h_t * (gᵤ * a₁₂ + gᵥ) by linarith, e12]; ring
    exact hentries c11 e12 c21 c22
  have hmat_evase :
      a₁₁ - 1 = h_t * (fᵤ + fᵥ * a₂₁) → a₁₂ = h_t * (fᵥ * a₂₂) →
      a₂₁ = h_t * gᵤ → a₂₂ - 1 = h_t * gᵥ →
      linearizedMatrix dΦ = reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ := by
    intro e11 e12 e21 e22
    have c22 : a₂₂ = 1 + h_t * gᵥ := by linarith
    have c11 : a₁₁ = 1 + h_t * fᵤ + h_t ^ 2 * fᵥ * gᵤ := by
      rw [show a₁₁ = 1 + h_t * (fᵤ + fᵥ * a₂₁) by linarith, e21]; ring
    have c12 : a₁₂ = h_t * fᵥ * (1 + h_t * gᵥ) := by rw [e12, c22]; ring
    exact hentries c11 c12 e21 c22
  cases s with
  | ee =>
    have hu := heq_sub_u hp1 hp2 rfl rfl (hstep.mono fun _ h ↦ h.1)
    have hv := heq_sub_v hp1 hp2 rfl rfl (hstep.mono fun _ h ↦ h.2)
    exact hmat_ee (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | se =>
    have hu := heq_sub_u hu₁ hp2 hu₁0 rfl (hstep.mono fun _ h ↦ h.1)
    have hv := heq_sub_v hu₁ hp2 hu₁0 rfl (hstep.mono fun _ h ↦ h.2)
    exact hmat_se (hsf rfl) (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | ase =>
    have hu := heq_sub_u hp1 hv₁ rfl hv₁0 (hstep.mono fun _ h ↦ h.1)
    have hv := heq_sub_v hp1 hv₁ rfl hv₁0 (hstep.mono fun _ h ↦ h.2)
    exact hmat_ase (hsg rfl) (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | evse =>
    have hu := heq_sub_u hp1 hp2 rfl rfl (hstep.mono fun _ h ↦ h.1)
    have hv := heq_sub_v hu₁ hp2 hu₁0 rfl (hstep.mono fun _ h ↦ h.2)
    exact hmat_evse (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | evase =>
    have hu := heq_sub_u hp1 hv₁ rfl hv₁0 (hstep.mono fun _ h ↦ h.1)
    have hv := heq_sub_v hp1 hp2 rfl rfl (hstep.mono fun _ h ↦ h.2)
    exact hmat_evase (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | pe =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inl rfl)
    have hu := heq_exp_u hu0 hu₁ hp2 hu₁0 rfl (hstep.mono fun _ h ↦ h.1)
    have hv := heq_exp_v hv0 hu₁ hp2 hp2 hu₁0 rfl rfl (hstep.mono fun _ h ↦ h.2)
    rw [reactionJacobian_pe_eq]
    exact hmat_se (hsf rfl) (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | ape =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inr (Or.inr (Or.inl rfl)))
    have hu := heq_exp_u hu0 hp1 hv₁ rfl hv₁0 (hstep.mono fun _ h ↦ h.1)
    have hv := heq_exp_v hv0 hp1 hv₁ hv₁ rfl hv₁0 hv₁0 (hstep.mono fun _ h ↦ h.2)
    rw [reactionJacobian_ape_eq]
    exact hmat_ase (hsg rfl) (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | evpe =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inr (Or.inl rfl))
    have hu := heq_exp_u hu0 hp1 hp2 rfl rfl (hstep.mono fun _ h ↦ h.1)
    have hv := heq_exp_v hv0 hu₁ hp2 hp2 hu₁0 rfl rfl (hstep.mono fun _ h ↦ h.2)
    rw [reactionJacobian_evpe_eq]
    exact hmat_evse (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)
  | evape =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inr (Or.inr (Or.inr rfl)))
    have hu := heq_exp_u hu0 hp1 hv₁ rfl hv₁0 (hstep.mono fun _ h ↦ h.1)
    have hv := heq_exp_v hv0 hp1 hp2 hp2 rfl rfl rfl (hstep.mono fun _ h ↦ h.2)
    rw [reactionJacobian_evape_eq]
    exact hmat_evase (by simpa using hu.1) (by simpa using hu.2)
      (by simpa using hv.1) (by simpa using hv.2)

private lemma exists_implicit_scalar {H : (ℝ × ℝ) × ℝ → ℝ}
    {dH : (ℝ × ℝ) × ℝ →L[ℝ] ℝ} {u₀ v₀ w₀ : ℝ}
    (hH0 : H ((u₀, v₀), w₀) = 0)
    (hH : HasStrictFDerivAt H dH ((u₀, v₀), w₀))
    (hdw : dH ((0, 0), 1) ≠ 0) :
    ∃ (φ : ℝ × ℝ → ℝ) (dφ : ℝ × ℝ →L[ℝ] ℝ),
      φ (u₀, v₀) = w₀ ∧
      (∀ᶠ p in 𝓝 (u₀, v₀), H (p, φ p) = 0) ∧
      HasStrictFDerivAt φ dφ (u₀, v₀) := by
  let d₀ := dH ((0, 0), 1)
  let e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toFun := fun q ↦ (q.1, dH q)
      invFun := fun r ↦ (r.1, (r.2 - dH (r.1, 0)) / d₀)
      map_add' := fun q₁ q₂ ↦ by simp [map_add]
      map_smul' := fun c q ↦ by simp [map_smul]
      left_inv := fun q ↦ by
        rcases q with ⟨p, w⟩
        refine Prod.ext rfl ?_
        have hlin : dH (p, w) = dH (p, 0) + w * d₀ := by
          have hs : (p, w) = (p, 0) + w • ((0, 0), 1) := by ext <;> simp
          rw [hs, map_add, map_smul, smul_eq_mul]
        dsimp only
        rw [hlin, add_sub_cancel_left, mul_div_cancel_right₀ w hdw]
      right_inv := fun r ↦ by
        rcases r with ⟨p, y⟩
        refine Prod.ext rfl ?_
        have hs : (p, (y - dH (p, 0)) / d₀) =
            (p, 0) + ((y - dH (p, 0)) / d₀) • ((0, 0), 1) := by
          ext <;> simp
        dsimp only
        rw [hs, map_add, map_smul, smul_eq_mul]
        change dH (p, 0) + (y - dH (p, 0)) / d₀ * d₀ = y
        rw [div_mul_cancel₀ _ hdw, add_sub_cancel]
      continuous_toFun := continuous_fst.prodMk dH.continuous
      continuous_invFun := continuous_fst.prodMk
        ((continuous_snd.sub
          (dH.continuous.comp (continuous_fst.prodMk continuous_const))).div_const d₀) }
  let G : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q ↦ (q.1, H q)
  have hG : HasStrictFDerivAt G (e : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ)) ((u₀, v₀), w₀) :=
    hasStrictFDerivAt_fst.prodMk hH
  let invG := hG.localInverse G e ((u₀, v₀), w₀)
  let φ : ℝ × ℝ → ℝ := fun p ↦ (invG (p, 0)).2
  have hGpt : G ((u₀, v₀), w₀) = ((u₀, v₀), 0) := Prod.ext rfl hH0
  have hφ0 : φ (u₀, v₀) = w₀ := by
    dsimp [φ, invG]
    rw [← hGpt, hG.localInverse_apply_image]
  have hten : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p, (0 : ℝ))) (𝓝 (u₀, v₀))
      (𝓝 (G ((u₀, v₀), w₀))) := by
    rw [hGpt]
    exact continuousAt_id.prodMk continuousAt_const
  have hev : ∀ᶠ p in 𝓝 (u₀, v₀), H (p, φ p) = 0 := by
    filter_upwards [hten.eventually hG.eventually_right_inverse] with p hp
    have hfst : (invG (p, 0)).1 = p := congrArg Prod.fst hp
    have hsnd : H (invG (p, 0)) = 0 := congrArg Prod.snd hp
    have hpair : (p, φ p) = invG (p, 0) := Prod.ext hfst.symm rfl
    rwa [hpair]
  have hinv_diff : HasStrictFDerivAt invG (e.symm : _ →L[ℝ] _) ((u₀, v₀), 0) := by
    rw [← hGpt]; exact hG.to_localInverse
  have hφ_diff : HasStrictFDerivAt φ
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
        ((e.symm : _ →L[ℝ] _).comp
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0))) (u₀, v₀) :=
    hasStrictFDerivAt_snd.comp (u₀, v₀)
      (hinv_diff.comp (u₀, v₀) ((hasStrictFDerivAt_id (u₀, v₀)).prodMk
        (hasStrictFDerivAt_const (0 : ℝ) (u₀, v₀))))
  exact ⟨φ, _, hφ0, hev, hφ_diff⟩

/-- Local existence and strict differentiability of the first-order reaction substep map `Φ`
for every `s : ReactionScheme` near an equilibrium `(u₀, v₀)`, together with its exact Jacobian
`reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ` (Table `\ref{tab:reaction_jacobians}`). -/
theorem exists_localReactionMap_hasStrictFDerivAt (s : ReactionScheme)
    (f g : ℝ → ℝ → ℝ) (df dg : ℝ × ℝ →L[ℝ] ℝ) (h_t u₀ v₀ : ℝ)
    (hf : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2) df (u₀, v₀))
    (hg : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2) dg (u₀, v₀))
    (hf0 : f u₀ v₀ = 0) (hg0 : g u₀ v₀ = 0)
    (hpos : (s = .pe ∨ s = .evpe ∨ s = .ape ∨ s = .evape) → u₀ ≠ 0 ∧ v₀ ≠ 0)
    (hsf : s.reactionClass = .se → 1 - h_t * df (1, 0) ≠ 0)
    (hsg : s.reactionClass = .ase → 1 - h_t * dg (0, 1) ≠ 0) :
    ∃ (Φ : ℝ × ℝ → ℝ × ℝ) (dΦ : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      Φ (u₀, v₀) = (u₀, v₀) ∧
      (∀ᶠ p in 𝓝 (u₀, v₀), IsLocalReactionStep s f g h_t p.1 p.2 (Φ p).1 (Φ p).2) ∧
      HasStrictFDerivAt Φ dΦ (u₀, v₀) ∧
      linearizedMatrix dΦ =
        reactionJacobian s h_t (df (1, 0)) (df (0, 1)) (dg (1, 0)) (dg (0, 1)) := by
  have finish : ∀ (Φ : ℝ × ℝ → ℝ × ℝ) (dΦ : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      Φ (u₀, v₀) = (u₀, v₀) →
      (∀ᶠ p in 𝓝 (u₀, v₀), IsLocalReactionStep s f g h_t p.1 p.2 (Φ p).1 (Φ p).2) →
      HasStrictFDerivAt Φ dΦ (u₀, v₀) →
      ∃ (Φ' : ℝ × ℝ → ℝ × ℝ) (dΦ' : ℝ × ℝ →L[ℝ] ℝ × ℝ),
        Φ' (u₀, v₀) = (u₀, v₀) ∧
        (∀ᶠ p in 𝓝 (u₀, v₀), IsLocalReactionStep s f g h_t p.1 p.2 (Φ' p).1 (Φ' p).2) ∧
        HasStrictFDerivAt Φ' dΦ' (u₀, v₀) ∧
        linearizedMatrix dΦ' =
          reactionJacobian s h_t (df (1, 0)) (df (0, 1)) (dg (1, 0)) (dg (0, 1)) := by
    intro Φ dΦ h0 hev hd
    exact ⟨Φ, dΦ, h0, hev, hd,
      linearized_localReactionStep_eq_reactionJacobian s f g df dg Φ dΦ h_t u₀ v₀
        hf.hasFDerivAt hg.hasFDerivAt hf0 hg0 h0 hd.hasFDerivAt hev hpos hsf hsg⟩
  let fst2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let fst3 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := fst2.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let snd3 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := snd2.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let w3 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hfst3 : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) fst3 ((u₀, v₀), u₀) :=
    hasStrictFDerivAt_fst.comp _ hasStrictFDerivAt_fst
  have hsnd3_u : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) snd3 ((u₀, v₀), u₀) :=
    hasStrictFDerivAt_snd.comp _ hasStrictFDerivAt_fst
  have hw3_u : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.2) w3 ((u₀, v₀), u₀) :=
    hasStrictFDerivAt_snd
  have hfst3_v : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) fst3 ((u₀, v₀), v₀) :=
    hasStrictFDerivAt_fst.comp _ hasStrictFDerivAt_fst
  have hsnd3_v : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2) snd3 ((u₀, v₀), v₀) :=
    hasStrictFDerivAt_snd.comp _ hasStrictFDerivAt_fst
  have hw3_v : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.2) w3 ((u₀, v₀), v₀) :=
    hasStrictFDerivAt_snd
  have hf_comp : ∀ {φ : ℝ × ℝ → ℝ} {dφ : ℝ × ℝ →L[ℝ] ℝ},
      φ (u₀, v₀) = u₀ → HasStrictFDerivAt φ dφ (u₀, v₀) →
      HasStrictFDerivAt (fun p ↦ f (φ p) p.2) (df.comp (dφ.prod snd2)) (u₀, v₀) := by
    intro φ dφ h0 hd
    have hpt : (φ (u₀, v₀), (u₀, v₀).2) = (u₀, v₀) := Prod.ext h0 rfl
    have hf' := hf; rw [← hpt] at hf'
    exact hf'.comp (u₀, v₀) (hd.prodMk hasStrictFDerivAt_snd)
  have hg_comp_u : ∀ {φ : ℝ × ℝ → ℝ} {dφ : ℝ × ℝ →L[ℝ] ℝ},
      φ (u₀, v₀) = u₀ → HasStrictFDerivAt φ dφ (u₀, v₀) →
      HasStrictFDerivAt (fun p ↦ g (φ p) p.2) (dg.comp (dφ.prod snd2)) (u₀, v₀) := by
    intro φ dφ h0 hd
    have hpt : (φ (u₀, v₀), (u₀, v₀).2) = (u₀, v₀) := Prod.ext h0 rfl
    have hg' := hg; rw [← hpt] at hg'
    exact hg'.comp (u₀, v₀) (hd.prodMk hasStrictFDerivAt_snd)
  have hf_comp_v : ∀ {ψ : ℝ × ℝ → ℝ} {dψ : ℝ × ℝ →L[ℝ] ℝ},
      ψ (u₀, v₀) = v₀ → HasStrictFDerivAt ψ dψ (u₀, v₀) →
      HasStrictFDerivAt (fun p ↦ f p.1 (ψ p)) (df.comp (fst2.prod dψ)) (u₀, v₀) := by
    intro ψ dψ h0 hd
    have hpt : ((u₀, v₀).1, ψ (u₀, v₀)) = (u₀, v₀) := Prod.ext rfl h0
    have hf' := hf; rw [← hpt] at hf'
    exact hf'.comp (u₀, v₀) (hasStrictFDerivAt_fst.prodMk hd)
  cases s with
  | ee =>
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + h_t * f p.1 p.2, p.2 + h_t * g p.1 p.2)
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ p.1 + h_t * f p.1 p.2) _ (u₀, v₀) :=
      hasStrictFDerivAt_fst.add (hf.const_mul h_t)
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ p.2 + h_t * g p.1 p.2) _ (u₀, v₀) :=
      hasStrictFDerivAt_snd.add (hg.const_mul h_t)
    exact finish Φ _ (Prod.ext (by simp [Φ, hf0]) (by simp [Φ, hg0]))
      (Filter.Eventually.of_forall fun p ↦ ⟨by dsimp [Φ]; ring, by dsimp [Φ]; ring⟩)
      (h1.prodMk h2)
  | evse =>
    let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 + h_t * f p.1 p.2
    have hu₁ : HasStrictFDerivAt u₁ _ (u₀, v₀) := hasStrictFDerivAt_fst.add (hf.const_mul h_t)
    have hu₁0 : u₁ (u₀, v₀) = u₀ := by simp [u₁, hf0]
    let v₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 + h_t * g (u₁ p) p.2
    have hv₁ : HasStrictFDerivAt v₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_snd.add ((hg_comp_u hu₁0 hu₁).const_mul h_t)
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext hu₁0 (by simp [v₁, hu₁0, hg0]))
      (Filter.Eventually.of_forall fun p ↦ ⟨by dsimp [u₁]; ring, by dsimp [v₁]; ring⟩)
      (hu₁.prodMk hv₁)
  | evase =>
    let v₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 + h_t * g p.1 p.2
    have hv₁ : HasStrictFDerivAt v₁ _ (u₀, v₀) := hasStrictFDerivAt_snd.add (hg.const_mul h_t)
    have hv₁0 : v₁ (u₀, v₀) = v₀ := by simp [v₁, hg0]
    let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 + h_t * f p.1 (v₁ p)
    have hu₁ : HasStrictFDerivAt u₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_fst.add ((hf_comp_v hv₁0 hv₁).const_mul h_t)
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext (by simp [u₁, hv₁0, hf0]) hv₁0)
      (Filter.Eventually.of_forall fun p ↦ ⟨by dsimp [u₁]; ring, by dsimp [v₁]; ring⟩)
      (hu₁.prodMk hv₁)
  | evpe =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inr (Or.inl rfl))
    let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (h_t * (f p.1 p.2 / p.1))
    have hu₁ : HasStrictFDerivAt u₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_poisson_exp (pt := (u₀, v₀)) h_t hf hasStrictFDerivAt_fst
        hasStrictFDerivAt_fst rfl rfl hu0 hf0 rfl
    have hu₁0 : u₁ (u₀, v₀) = u₀ := by simp [u₁, hf0]
    let v₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 * Real.exp (h_t * (g (u₁ p) p.2 / p.2))
    have hv₁ : HasStrictFDerivAt v₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_poisson_exp (pt := (u₀, v₀)) h_t (hg_comp_u hu₁0 hu₁)
        hasStrictFDerivAt_snd hasStrictFDerivAt_snd rfl rfl hv0 (by simpa [hu₁0] using hg0) rfl
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext hu₁0 (by simp [v₁, hu₁0, hg0]))
      (Filter.Eventually.of_forall fun p ↦ ⟨rfl, rfl⟩) (hu₁.prodMk hv₁)
  | evape =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inr (Or.inr (Or.inr rfl)))
    let v₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 * Real.exp (h_t * (g p.1 p.2 / p.2))
    have hv₁ : HasStrictFDerivAt v₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_poisson_exp (pt := (u₀, v₀)) h_t hg hasStrictFDerivAt_snd
        hasStrictFDerivAt_snd rfl rfl hv0 hg0 rfl
    have hv₁0 : v₁ (u₀, v₀) = v₀ := by simp [v₁, hg0]
    let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (h_t * (f p.1 (v₁ p) / p.1))
    have hu₁ : HasStrictFDerivAt u₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_poisson_exp (pt := (u₀, v₀)) h_t (hf_comp_v hv₁0 hv₁)
        hasStrictFDerivAt_fst hasStrictFDerivAt_fst rfl rfl hu0 (by simpa [hv₁0] using hf0) rfl
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext (by simp [u₁, hv₁0, hf0]) hv₁0)
      (Filter.Eventually.of_forall fun p ↦ ⟨rfl, rfl⟩) (hu₁.prodMk hv₁)
  | se =>
    let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2 - q.1.1 - h_t * f q.2 q.1.2
    have hfH : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ f q.2 q.1.2)
        (df.comp (w3.prod snd3)) ((u₀, v₀), u₀) :=
      hf.comp ((u₀, v₀), u₀) (hw3_u.prodMk hsnd3_u)
    have hH : HasStrictFDerivAt H (w3 - fst3 - h_t • (df.comp (w3.prod snd3))) ((u₀, v₀), u₀) :=
      (hw3_u.sub hfst3).sub (hfH.const_mul h_t)
    have hdw : (w3 - fst3 - h_t • (df.comp (w3.prod snd3))) ((0, 0), 1) ≠ 0 := by
      have heq : (w3 - fst3 - h_t • (df.comp (w3.prod snd3))) ((0, 0), 1) =
          1 - h_t * df (1, 0) := by
        change 1 - 0 - h_t * df (1, 0) = 1 - h_t * df (1, 0); ring
      rw [heq]; exact hsf rfl
    obtain ⟨u₁, du₁, hu₁0, hev, hu₁⟩ :=
      exists_implicit_scalar (by simp [H, hf0]) hH hdw
    let v₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 + h_t * g (u₁ p) p.2
    have hv₁ : HasStrictFDerivAt v₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_snd.add ((hg_comp_u hu₁0 hu₁).const_mul h_t)
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext hu₁0 (by simp [v₁, hu₁0, hg0]))
      (hev.mono fun p hp ↦ ⟨by dsimp [H] at hp; linarith, by dsimp [v₁]; ring⟩)
      (hu₁.prodMk hv₁)
  | ase =>
    let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2 - q.1.2 - h_t * g q.1.1 q.2
    have hgH : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.2)
        (dg.comp (fst3.prod w3)) ((u₀, v₀), v₀) :=
      hg.comp ((u₀, v₀), v₀) (hfst3_v.prodMk hw3_v)
    have hH : HasStrictFDerivAt H (w3 - snd3 - h_t • (dg.comp (fst3.prod w3))) ((u₀, v₀), v₀) :=
      (hw3_v.sub hsnd3_v).sub (hgH.const_mul h_t)
    have hdw : (w3 - snd3 - h_t • (dg.comp (fst3.prod w3))) ((0, 0), 1) ≠ 0 := by
      have heq : (w3 - snd3 - h_t • (dg.comp (fst3.prod w3))) ((0, 0), 1) =
          1 - h_t * dg (0, 1) := by
        change 1 - 0 - h_t * dg (0, 1) = 1 - h_t * dg (0, 1); ring
      rw [heq]; exact hsg rfl
    obtain ⟨v₁, dv₁, hv₁0, hev, hv₁⟩ :=
      exists_implicit_scalar (by simp [H, hg0]) hH hdw
    let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 + h_t * f p.1 (v₁ p)
    have hu₁ : HasStrictFDerivAt u₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_fst.add ((hf_comp_v hv₁0 hv₁).const_mul h_t)
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext (by simp [u₁, hv₁0, hf0]) hv₁0)
      (hev.mono fun p hp ↦ ⟨by dsimp [u₁]; ring, by dsimp [H] at hp; linarith⟩)
      (hu₁.prodMk hv₁)
  | pe =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inl rfl)
    let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2 - q.1.1 * Real.exp (h_t * (f q.2 q.1.2 / q.1.1))
    have hfH : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ f q.2 q.1.2)
        (df.comp (w3.prod snd3)) ((u₀, v₀), u₀) :=
      hf.comp ((u₀, v₀), u₀) (hw3_u.prodMk hsnd3_u)
    have hexpH := hasStrictFDerivAt_poisson_exp (pt := ((u₀, v₀), u₀)) h_t hfH hfst3 hfst3
      rfl rfl hu0 hf0 rfl
    have hH : HasStrictFDerivAt H (w3 - (fst3 + h_t • (df.comp (w3.prod snd3)))) ((u₀, v₀), u₀) :=
      hw3_u.sub hexpH
    have hdw : (w3 - (fst3 + h_t • (df.comp (w3.prod snd3)))) ((0, 0), 1) ≠ 0 := by
      have heq : (w3 - (fst3 + h_t • (df.comp (w3.prod snd3)))) ((0, 0), 1) =
          1 - h_t * df (1, 0) := by
        change 1 - (0 + h_t * df (1, 0)) = 1 - h_t * df (1, 0); ring
      rw [heq]; exact hsf rfl
    obtain ⟨u₁, du₁, hu₁0, hev, hu₁⟩ :=
      exists_implicit_scalar (by simp [H, hf0]) hH hdw
    let v₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 * Real.exp (h_t * (g (u₁ p) p.2 / p.2))
    have hv₁ : HasStrictFDerivAt v₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_poisson_exp (pt := (u₀, v₀)) h_t (hg_comp_u hu₁0 hu₁)
        hasStrictFDerivAt_snd hasStrictFDerivAt_snd rfl rfl hv0 (by simpa [hu₁0] using hg0) rfl
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext hu₁0 (by simp [v₁, hu₁0, hg0]))
      (hev.mono fun p hp ↦ ⟨by dsimp [H] at hp; linarith, rfl⟩) (hu₁.prodMk hv₁)
  | ape =>
    obtain ⟨hu0, hv0⟩ := hpos (Or.inr (Or.inr (Or.inl rfl)))
    let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2 - q.1.2 * Real.exp (h_t * (g q.1.1 q.2 / q.2))
    have hgH : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.2)
        (dg.comp (fst3.prod w3)) ((u₀, v₀), v₀) :=
      hg.comp ((u₀, v₀), v₀) (hfst3_v.prodMk hw3_v)
    have hexpH := hasStrictFDerivAt_poisson_exp (pt := ((u₀, v₀), v₀)) h_t hgH hsnd3_v hw3_v
      rfl rfl hv0 hg0 rfl
    have hH : HasStrictFDerivAt H (w3 - (snd3 + h_t • (dg.comp (fst3.prod w3)))) ((u₀, v₀), v₀) :=
      hw3_v.sub hexpH
    have hdw : (w3 - (snd3 + h_t • (dg.comp (fst3.prod w3)))) ((0, 0), 1) ≠ 0 := by
      have heq : (w3 - (snd3 + h_t • (dg.comp (fst3.prod w3)))) ((0, 0), 1) =
          1 - h_t * dg (0, 1) := by
        change 1 - (0 + h_t * dg (0, 1)) = 1 - h_t * dg (0, 1); ring
      rw [heq]; exact hsg rfl
    obtain ⟨v₁, dv₁, hv₁0, hev, hv₁⟩ :=
      exists_implicit_scalar (by simp [H, hg0]) hH hdw
    let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.exp (h_t * (f p.1 (v₁ p) / p.1))
    have hu₁ : HasStrictFDerivAt u₁ _ (u₀, v₀) :=
      hasStrictFDerivAt_poisson_exp (pt := (u₀, v₀)) h_t (hf_comp_v hv₁0 hv₁)
        hasStrictFDerivAt_fst hasStrictFDerivAt_fst rfl rfl hu0 (by simpa [hv₁0] using hf0) rfl
    exact finish (fun p ↦ (u₁ p, v₁ p)) _ (Prod.ext (by simp [u₁, hv₁0, hf0]) hv₁0)
      (hev.mono fun p hp ↦ ⟨rfl, by dsimp [H] at hp; linarith⟩) (hu₁.prodMk hv₁)

end Papers.arxiv_2606_23211

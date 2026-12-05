module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheheryar Mehmood, Florian Knoll, Peter
   Ochs, "Understanding the Curse of Unrolling", arXiv:2602.19733 (v1),
   https://arxiv.org/abs/2602.19733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2602_19733.ConvergenceBounds
public import Papers.arxiv_2602_19733.GradientAndBilevel
public import Papers.arxiv_2602_19733.OptimalTruncation
public import Papers.arxiv_2602_19733.BilevelWarmStart

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cross-Section Bridge Bounds, Quadratic Least-Squares Unrolling, and Ridge Regression

Formalizes cross-section bridge bounds for budget-reallocated truncation, general two-argument
outer hypergradients, warm-starting as implicit truncation, bilevel reverse-sweep hypergradient
error, quadratic linear least-squares unrolling with step-size contraction trade-offs, and
regularized (ridge) least-squares objectives from `arXiv:2602.19733v1` (*Understanding the Curse
of Unrolling*), proved under standard Lean axioms.

## Source correspondence

- `prob:outer:min` (`main.tex:68-70, 89-95`): `fderiv_bilevelOuterObj`,
  `gradient_bilevelOuterObj`.
- `ssec:truncation:realloc`, `prob:optimal:T`, `thm:AD:conv:Late:Start` (`main.tex:351-402`):
  `fwdErrLate_realloc_le_truncationObj`, `revErr_realloc_le_truncationObj`.
- `sec:warm:start`, `sec:bilevel:app` (`main.tex:420-432, 515-551`): `lipschitz_fixedPointMap`,
  `warmStart_init_err_le`, `warmStart_implicit_truncation_bound`,
  `fwdErr_warmStart_le_adUpperBound`, `norm_bilevelRevSweep_sub_hypergradient_le`.
- `sec:experiments:app` (`main.tex:558-584`): `leastSquaresObj`, `leastSquaresObj_def`,
  `leastSquaresObj_eq_quadObj_add`, `gradient_leastSquaresObj`,
  `strongConvexOn_leastSquaresObj`, `hasLipschitzGrad_leastSquaresObj`,
  `isMinOn_leastSquaresObj_iff`, `leastSquares_optimal_and_suboptimal_step`,
  `leastSquaresMinEig`, `leastSquaresMaxEig`, `leastSquares_eigenvalues_step`,
  `fderiv_leastSquaresSol_b`, `pow_ceil_log_div_log_le`.
- `fig:curse:intro`, `fig:curse:def` (`main.tex:85, 301`): `ridgeLeastSquaresObj`,
  `ridgeLeastSquaresObj_def`, `contDiff_ridgeLeastSquaresObj`,
  `gradient_ridgeLeastSquaresObj`, `strongConvexOn_ridgeLeastSquaresObj`,
  `hasLipschitzGrad_ridgeLeastSquaresObj`.

## Formalization notes

None in this module.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix MatrixOrder PiLp

namespace Papers.arxiv_2602_19733

section BanachBridges

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- Fixed-budget reallocated late-started forward-mode error (`T' = T + ω * T` idle steps,
`K - T` differentiated steps) is bounded above by `truncationObj` at `(T : ℝ)`. -/
theorem fwdErrLate_realloc_le_truncationObj {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) (ω : ℕ) {T K : ℕ} (hTK : T ≤ K) (u : U) :
    fwdErrLate A x₀ Xdot₀ ρ hA (T + ω * T) (K - T) u ≤
      truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) (ω : ℝ) K (T : ℝ) := by
  rw [truncationObj_nat_eq_adUpperBound _ _ _ _ ω hTK, adUpperBound_def]
  exact fwdErrLate_le x₀ Xdot₀ hA hL (T + ω * T) (K - T) u

/-- Fixed-budget reallocated truncated reverse-mode error (`K' = K + ω * T` primal steps stopped
at `T' = T + ω * T`) with `Xdot₀ u = 0` is bounded above by `truncationObj` at `(T : ℝ)`. -/
theorem revErr_realloc_le_truncationObj {A : X → U → X} (x₀ : U → X)
    {Xdot₀ : U → (U →L[ℝ] X)} {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) (ω : ℕ) {T K : ℕ} (hTK : T ≤ K) {u : U}
    (h0 : Xdot₀ u = 0) :
    revErr A x₀ ρ hA (K + ω * T) (T + ω * T) u ≤
      truncationObj (ρ u) (fwdErr A x₀ Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A x₀ ρ hA 0 u) (ω : ℝ) K (T : ℝ) := by
  rw [revErr_eq_fwdErrLate_of_zero x₀ hA (Nat.add_le_add_right hTK (ω * T)) h0,
    Nat.add_sub_add_right K (ω * T) T]
  exact fwdErrLate_realloc_le_truncationObj x₀ Xdot₀ hA hL ω hTK u

/-- Total Fréchet derivative of the general two-argument outer bilevel objective
`u ↦ ℓ(x^*(u), u)` decomposed into implicit state sensitivity and direct parameter sensitivity. -/
theorem fderiv_bilevelOuterObj {ell : X → U → ℝ} {A : X → U → X} {ρ : U → ℝ}
    (hell : ContDiff ℝ 1 (Function.uncurry ell)) (hA : IsC1Contraction A ρ) (u : U) :
    fderiv ℝ (bilevelOuterObj ell A ρ hA) u =
      (fderiv ℝ (fun x ↦ ell x u) (fixedPointMap A ρ hA u)).comp
        (fderiv ℝ (fixedPointMap A ρ hA) u) +
      fderiv ℝ (fun u' ↦ ell (fixedPointMap A ρ hA u) u') u := by
  set xStar := fixedPointMap A ρ hA u; set Jx := fderiv ℝ (fixedPointMap A ρ hA) u
  have hdiff := (hell.contDiffAt (x := (xStar, u))).differentiableAt (by simp)
  have h1 := hdiff.hasFDerivAt.comp xStar (hasFDerivAt_prodMk_left (𝕜 := ℝ) xStar u)
  have h2 := hdiff.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) xStar u)
  have hx : HasFDerivAt (fixedPointMap A ρ hA) Jx u := by
    dsimp only [Jx]; rw [fderiv_fixedPointMap hA u]
    exact (hasStrictFDerivAt_fixedPointMap hA u).hasFDerivAt
  have hcomp : HasFDerivAt (bilevelOuterObj ell A ρ hA)
      ((fderiv ℝ (Function.uncurry ell) (xStar, u)).comp
        (Jx.prod (ContinuousLinearMap.id ℝ U))) u :=
    (HasFDerivAt.comp (f := fun u' ↦ (fixedPointMap A ρ hA u', u')) u hdiff.hasFDerivAt
      (hx.prodMk (hasFDerivAt_id u))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [hcomp.fderiv, show fderiv ℝ (fun x ↦ ell x u) xStar = _ from h1.fderiv,
    show fderiv ℝ (fun u' ↦ ell xStar u') u = _ from h2.fderiv]; ext du
  have hsplit : (Jx du, du) =
      ContinuousLinearMap.inl ℝ X U (Jx du) + ContinuousLinearMap.inr ℝ X U du := by ext <;> simp
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]; rw [hsplit, map_add]

/-- Global `κMax / (1 - ρMax)`-Lipschitz continuity of `fixedPointMap` under uniform contraction
and parameter-Jacobian bounds `ρ u ≤ ρMax < 1` and `κ u ≤ κMax`. -/
theorem lipschitz_fixedPointMap {A : X → U → X} {ρ Mx Mu κ : U → ℝ}
    {ρMax κMax : ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (hρMax : ρMax < 1) (hρ : ∀ u : U, ρ u ≤ ρMax) (hκ : ∀ u : U, κ u ≤ κMax) (u₁ u₂ : U) :
    ‖fixedPointMap A ρ hA u₁ - fixedPointMap A ρ hA u₂‖ ≤ κMax / (1 - ρMax) * ‖u₁ - u₂‖ := by
  have hcd := contDiff_fixedPointMap hA
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ ↦ hcd.contDiffAt.differentiableAt (by simp)) (fun u _ ↦ ?_)
    convex_univ (Set.mem_univ u₂) (Set.mem_univ u₁)
  exact (norm_fderiv_fixedPointMap_le hA hL u).trans (div_le_div₀
    ((hL.kappa_nonneg u).trans (hκ u)) (hκ u) (sub_pos.mpr hρMax) (sub_le_sub_left (hρ u) 1))

/-- Initial iterate error bound when warm-starting `uNext` from `xFinal := fpiIter A x₀ K_r u_r`. -/
theorem warmStart_init_err_le {A : X → U → X} (x₀ : U → X) {ρ Mx Mu κ : U → ℝ}
    {ρMax κMax : ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (hρMax : ρMax < 1) (hρ : ∀ u : U, ρ u ≤ ρMax) (hκ : ∀ u : U, κ u ≤ κMax)
    (K_r : ℕ) (u_r uNext : U) :
    let xFinal := fpiIter A x₀ K_r u_r
    ‖xFinal - fixedPointMap A ρ hA uNext‖ ≤
      (ρ u_r) ^ K_r * itrErr A x₀ ρ hA 0 u_r + κMax / (1 - ρMax) * ‖uNext - u_r‖ := by
  intro xFinal
  have htri : ‖xFinal - fixedPointMap A ρ hA uNext‖ ≤
      itrErr A x₀ ρ hA K_r u_r + ‖fixedPointMap A ρ hA u_r - fixedPointMap A ρ hA uNext‖ := by
    rw [itrErr_def]; simpa only [xFinal, sub_add_sub_cancel] using norm_add_le
      (xFinal - fixedPointMap A ρ hA u_r) (fixedPointMap A ρ hA u_r - fixedPointMap A ρ hA uNext)
  refine htri.trans (add_le_add (itrErr_le x₀ hA K_r u_r) ?_)
  rw [norm_sub_rev uNext u_r]; exact lipschitz_fixedPointMap hA hL hρMax hρ hκ u_r uNext

/-- Warm-starting as implicit truncation: if `xWarm` attenuates initial iterate error by
`(ρ u) ^ T_eff` relative to `xCold`, then detached forward-mode and reverse-mode AD from `xWarm`
satisfy the `T_eff`-attenuated bound `adUpperBound` of `T_eff`-step truncation from `xCold`. -/
theorem warmStart_implicit_truncation_bound {A : X → U → X} (xWarm xCold : U → X)
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (T_eff : ℕ) {u : U}
    (hWarm : itrErr A xWarm ρ hA 0 u ≤ (ρ u) ^ T_eff * itrErr A xCold ρ hA 0 u) (k : ℕ) :
    fwdErr A xWarm (fun _ ↦ 0) ρ hA k u ≤
      adUpperBound (ρ u) ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ (gammaBound ρ Mx Mu κ u)
        (itrErr A xCold ρ hA 0 u) T_eff k ∧
    revErr A xWarm ρ hA k 0 u ≤
      adUpperBound (ρ u) ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ (gammaBound ρ Mx Mu κ u)
        (itrErr A xCold ρ hA 0 u) T_eff k := by
  set J := ‖fderiv ℝ (fixedPointMap A ρ hA) u‖; set γ := gammaBound ρ Mx Mu κ u
  have hd0 : fwdErr A xWarm (fun _ ↦ 0) ρ hA 0 u = J := by
    rw [fwdErr_def, fwdJac_zero, zero_sub, norm_neg]
  have hfwd : fwdErr A xWarm (fun _ ↦ 0) ρ hA k u ≤
      adUpperBound (ρ u) J γ (itrErr A xCold ρ hA 0 u) T_eff k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hd0, adUpperBound_zero]
    · have hbnd := fwdErr_le xWarm (fun _ ↦ 0) hA hL k u; rw [hd0] at hbnd
      have hcoeff : 0 ≤ (k : ℝ) * (ρ u) ^ (k - 1) * γ := mul_nonneg
        (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (hA.nonneg u) _)) (gammaBound_nonneg hA hL u)
      calc fwdErr A xWarm (fun _ ↦ 0) ρ hA k u
          ≤ (ρ u) ^ k * J + (k : ℝ) * (ρ u) ^ (k - 1) * γ *
              ((ρ u) ^ T_eff * itrErr A xCold ρ hA 0 u) :=
            hbnd.trans (add_le_add_right (mul_le_mul_of_nonneg_left hWarm hcoeff) _)
        _ = (ρ u) ^ k * J + (k : ℝ) * ((ρ u) ^ (k - 1) * (ρ u) ^ T_eff) * γ *
              itrErr A xCold ρ hA 0 u := by ring
        _ = adUpperBound (ρ u) J γ (itrErr A xCold ρ hA 0 u) T_eff k := by
            rw [← pow_add, show k - 1 + T_eff = k + T_eff - 1 by omega, adUpperBound_def]
  have hrev_eq : revErr A xWarm ρ hA k 0 u = fwdErr A xWarm (fun _ ↦ 0) ρ hA k u := by
    rw [revErr_eq_fwdErrLate_of_zero xWarm (Xdot₀ := fun _ ↦ 0) hA (Nat.zero_le k) rfl,
      Nat.sub_zero, fwdErr_def, fwdJac_def, ← fwdErrLate_def]
  exact ⟨hfwd, hrev_eq.symm ▸ hfwd⟩

/-- Forward-mode AD warm-start implicit truncation bound for general initial sensitivity `Xdot₀`:
when `itrErr A xWarm ρ hA 0 u ≤ (ρ u) ^ T_eff * itrErr A xCold ρ hA 0 u`, `fwdErr` from `xWarm`
is bounded above by `adUpperBound` with `T_eff`-step attenuation from `xCold`. -/
theorem fwdErr_warmStart_le_adUpperBound {A : X → U → X} (xWarm xCold : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) (T_eff : ℕ) {u : U}
    (hWarm : itrErr A xWarm ρ hA 0 u ≤ (ρ u) ^ T_eff * itrErr A xCold ρ hA 0 u) (k : ℕ) :
    fwdErr A xWarm Xdot₀ ρ hA k u ≤
      adUpperBound (ρ u) (fwdErr A xWarm Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
        (itrErr A xCold ρ hA 0 u) T_eff k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [adUpperBound_zero]
  · have hbnd := fwdErr_le xWarm Xdot₀ hA hL k u
    have hcoeff : 0 ≤ (k : ℝ) * (ρ u) ^ (k - 1) * gammaBound ρ Mx Mu κ u := mul_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (hA.nonneg u) _)) (gammaBound_nonneg hA hL u)
    calc fwdErr A xWarm Xdot₀ ρ hA k u
        ≤ (ρ u) ^ k * fwdErr A xWarm Xdot₀ ρ hA 0 u +
            (k : ℝ) * (ρ u) ^ (k - 1) * gammaBound ρ Mx Mu κ u *
              ((ρ u) ^ T_eff * itrErr A xCold ρ hA 0 u) :=
          hbnd.trans (add_le_add_right (mul_le_mul_of_nonneg_left hWarm hcoeff) _)
      _ = (ρ u) ^ k * fwdErr A xWarm Xdot₀ ρ hA 0 u +
            (k : ℝ) * ((ρ u) ^ (k - 1) * (ρ u) ^ T_eff) * gammaBound ρ Mx Mu κ u *
              itrErr A xCold ρ hA 0 u := by ring
      _ = adUpperBound (ρ u) (fwdErr A xWarm Xdot₀ ρ hA 0 u) (gammaBound ρ Mx Mu κ u)
            (itrErr A xCold ρ hA 0 u) T_eff k := by
          rw [← pow_add, show k - 1 + T_eff = k + T_eff - 1 by omega, adUpperBound_def]

end BanachBridges

section HilbertHypergradientError

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Non-asymptotic hypergradient approximation error between `bilevelRevSweep` and the exact
reduced bilevel hypergradient `∇(ℓ ∘ x^*)(u)` when `∇ ℓ` is `L_ell`-Lipschitz continuous. -/
theorem norm_bilevelRevSweep_sub_hypergradient_le {ell : X → ℝ} {L_ell : ℝ}
    {A : X → U → X} {ρ Mx Mu κ : U → ℝ} (hell : ContDiff ℝ 1 ell)
    (hL_ell : ∀ x y : X, ‖gradient ell x - gradient ell y‖ ≤ L_ell * ‖x - y‖)
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ) (xInit : X) (K : ℕ) (u : U) :
    ‖(bilevelRevSweep A xInit K u (gradient ell (fpiIter A (fun _ ↦ xInit) K u))).2 -
        gradient (bilevelReducedObj ell A ρ hA) u‖ ≤
      revErr A (fun _ ↦ xInit) ρ hA K 0 u * ‖gradient ell (fpiIter A (fun _ ↦ xInit) K u)‖ +
        (κ u / (1 - ρ u)) * L_ell * itrErr A (fun _ ↦ xInit) ρ hA K u := by
  set xK := fpiIter A (fun _ ↦ xInit) K u; set xStar := fixedPointMap A ρ hA u
  set UK := revJacPrm A (fun _ ↦ xInit) K 0 u; set JStar := fderiv ℝ (fixedPointMap A ρ hA) u
  rw [bilevelRevSweep_snd_eq_adjoint_revJacPrm, gradient_bilevelReducedObj hell hA u,
    show UK.adjoint (gradient ell xK) - JStar.adjoint (gradient ell xStar) =
      (UK - JStar).adjoint (gradient ell xK) + JStar.adjoint (gradient ell xK - gradient ell xStar)
      by rw [map_sub, sub_apply, map_sub]; abel]
  have h1 : ‖(UK - JStar).adjoint (gradient ell xK)‖ ≤
      revErr A (fun _ ↦ xInit) ρ hA K 0 u * ‖gradient ell xK‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map, revErr_def] using
      ((UK - JStar).adjoint).le_opNorm (gradient ell xK)
  have hJ : ‖JStar.adjoint‖ ≤ κ u / (1 - ρ u) := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_fderiv_fixedPointMap_le hA hL u
  have hg : ‖gradient ell xK - gradient ell xStar‖ ≤ L_ell * itrErr A (fun _ ↦ xInit) ρ hA K u :=
    itrErr_def A (fun _ ↦ xInit) ρ hA K u ▸ hL_ell xK xStar
  refine (norm_add_le _ _).trans (add_le_add h1 ((JStar.adjoint.le_opNorm _).trans ?_))
  simpa only [mul_assoc] using mul_le_mul hJ hg (norm_nonneg _)
    (div_nonneg (hL.kappa_nonneg u) (hA.one_sub_pos u).le)

/-- Euclidean hypergradient decomposition of the general two-argument outer bilevel objective
`u ↦ ℓ(x^*(u), u)` into adjoint state sensitivity and direct parameter gradient. -/
theorem gradient_bilevelOuterObj {ell : X → U → ℝ} {A : X → U → X} {ρ : U → ℝ}
    (hell : ContDiff ℝ 1 (Function.uncurry ell)) (hA : IsC1Contraction A ρ) (u : U) :
    gradient (bilevelOuterObj ell A ρ hA) u =
      (fderiv ℝ (fixedPointMap A ρ hA) u).adjoint
        (gradient (fun x ↦ ell x u) (fixedPointMap A ρ hA u)) +
      gradient (fun u' ↦ ell (fixedPointMap A ρ hA u) u') u := by
  apply (InnerProductSpace.toDual ℝ U).injective
  rw [map_add, toDual_gradient, toDual_gradient, fderiv_bilevelOuterObj hell hA u,
    ← toDual_gradient]
  ext du
  simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

end HilbertHypergradientError

section LeastSquaresUnrolling

/-- Quadratic linear least-squares objective `(1 / 2) * ‖M_mat x - b‖^2` on Euclidean space. -/
noncomputable def leastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ‖M_mat.toEuclideanLin x - b‖ ^ 2
/-- Definitional unfolding of `leastSquaresObj`. -/
theorem leastSquaresObj_def {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    leastSquaresObj M_mat b x = (1 / 2 : ℝ) * ‖M_mat.toEuclideanLin x - b‖ ^ 2 := by rfl

private lemma inner_toEuclideanLin_transpose {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    ⟪M_mat.toEuclideanLin x, y⟫_ℝ = ⟪x, M_matᵀ.toEuclideanLin y⟫_ℝ := by
  have hadj : M_matᵀ.toEuclideanLin = LinearMap.adjoint M_mat.toEuclideanLin := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint M_mat
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma posSemidef_transpose_mul_self {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ) :
    (M_matᵀ * M_mat).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M_mat

/-- Decomposition of `leastSquaresObj` into `Optimization.quadObj` for `(M_matᵀ M_mat, M_matᵀ b)`
plus `(1 / 2) * ‖b‖^2`. -/
theorem leastSquaresObj_eq_quadObj_add {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    leastSquaresObj M_mat b x =
      Optimization.quadObj (M_matᵀ * M_mat) (M_matᵀ.toEuclideanLin b) x +
        (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  rw [leastSquaresObj_def, Optimization.quadObj_def, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose,
    inner_toEuclideanLin_transpose M_mat x b, real_inner_comm (M_matᵀ.toEuclideanLin b)]
  simp [Matrix.toEuclideanLin]; ring

private lemma hasGradientAt_leastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (leastSquaresObj M_mat b)
      ((M_matᵀ * M_mat).toEuclideanLin x - M_matᵀ.toEuclideanLin b) x := by
  rw [funext (leastSquaresObj_eq_quadObj_add M_mat b), hasGradientAt_iff_hasFDerivAt]
  exact ((hasGradientAt_iff_hasFDerivAt.mp (Optimization.hasGradientAt_quadObj
    (posSemidef_transpose_mul_self M_mat).isHermitian (M_matᵀ.toEuclideanLin b) x)).add_const _)

/-- Closed-form Euclidean gradient `(M_matᵀ M_mat) x - M_matᵀ b` of `leastSquaresObj`. -/
theorem gradient_leastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (leastSquaresObj M_mat b) x =
      (M_matᵀ * M_mat).toEuclideanLin x - M_matᵀ.toEuclideanLin b :=
  (hasGradientAt_leastSquaresObj M_mat b x).gradient

/-- Strong convexity of `leastSquaresObj M_mat b` when `m • 1 ≤ M_matᵀ * M_mat`. -/
theorem strongConvexOn_leastSquaresObj {M N : ℕ} {m : ℝ} {M_mat : Matrix (Fin M) (Fin N) ℝ}
    (hmA : m • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ M_matᵀ * M_mat) (b : EuclideanSpace ℝ (Fin M)) :
    StrongConvexOn Set.univ m (leastSquaresObj M_mat b) := by
  rw [strongConvexOn_iff_convex]
  refine ((strongConvexOn_iff_convex.mp (Optimization.strongConvexOn_quadObj hmA
    (M_matᵀ.toEuclideanLin b))).add_const ((1 / 2 : ℝ) * ‖b‖ ^ 2)).congr fun x _ ↦ ?_
  dsimp only [Pi.add_apply]; rw [leastSquaresObj_eq_quadObj_add]; ring

private lemma toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E) : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by ext d; simp

/-- Global `L`-Lipschitz gradient smoothness of `leastSquaresObj M_mat b` when
`M_matᵀ * M_mat ≤ L • 1` and `0 ≤ L`. -/
theorem hasLipschitzGrad_leastSquaresObj {M N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {M_mat : Matrix (Fin M) (Fin N) ℝ} (hAL : M_matᵀ * M_mat ≤ L • (1 : Matrix (Fin N) (Fin N) ℝ))
    (b : EuclideanSpace ℝ (Fin M)) :
    TauCeti.HasLipschitzGrad L (leastSquaresObj M_mat b) (gradient (leastSquaresObj M_mat b)) := by
  have hq := Optimization.hasLipschitzGrad_quadObj hL
    (posSemidef_transpose_mul_self M_mat) hAL (M_matᵀ.toEuclideanLin b)
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_leastSquaresObj, ← toDual_eq_innerSL]
    exact (hasGradientAt_leastSquaresObj M_mat b x).hasFDerivAt
  · rw [gradient_leastSquaresObj, gradient_leastSquaresObj]; exact hq.lipschitz x y

/-- Normal-equation characterization of the unique global minimizer `(M_matᵀ M_mat)⁻¹ M_matᵀ b`
of `leastSquaresObj M_mat b` when `M_matᵀ * M_mat` is positive definite. -/
theorem isMinOn_leastSquaresObj_iff {M N : ℕ} {M_mat : Matrix (Fin M) (Fin N) ℝ}
    (hPD : (M_matᵀ * M_mat).PosDef) (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (leastSquaresObj M_mat b) Set.univ x ↔
      x = (M_matᵀ * M_mat)⁻¹.toEuclideanLin (M_matᵀ.toEuclideanLin b) := by
  rw [← Optimization.isMinOn_quadObj_iff_eq hPD (M_matᵀ.toEuclideanLin b) x]
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_univ, forall_true_left,
    leastSquaresObj_eq_quadObj_add, add_le_add_iff_right]

/-- Optimal step size `α_opt = 2 / (L + m)` vs. conservative step size `α_sub = 1 / (3 * L)` on
strongly convex linear least squares: `α_opt` yields contraction rate `(L - m) / (L + m) ∈ [0, 1)`,
while `0 < α_sub < α_opt` trades a smaller derivative-Lipschitz scale for a strictly slower
contraction rate `(L - m) / (L + m) < 1 - m * α_sub < 1`. -/
theorem leastSquares_optimal_and_suboptimal_step {M N : ℕ} {m L : ℝ}
    {M_mat : Matrix (Fin M) (Fin N) ℝ} (hm : 0 < m) (hL : 0 < L) (hmL : m ≤ L)
    (hmA : m • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ M_matᵀ * M_mat)
    (hAL : M_matᵀ * M_mat ≤ L • (1 : Matrix (Fin N) (Fin N) ℝ)) (b : EuclideanSpace ℝ (Fin M)) :
    let α_opt := 2 / (L + m); let α_sub := 1 / (3 * L)
    1 - m * α_opt = (L - m) / (L + m) ∧ (L - m) / (L + m) ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ x y, ‖(x - α_opt • gradient (leastSquaresObj M_mat b) x) -
          (y - α_opt • gradient (leastSquaresObj M_mat b) y)‖ ≤ ((L - m) / (L + m)) * ‖x - y‖) ∧
      0 < α_sub ∧ α_sub < α_opt ∧ (L - m) / (L + m) < 1 - m * α_sub ∧
      1 - m * α_sub ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ x y, ‖(x - α_sub • gradient (leastSquaresObj M_mat b) x) -
          (y - α_sub • gradient (leastSquaresObj M_mat b) y)‖ ≤ (1 - m * α_sub) * ‖x - y‖) := by
  intro α_opt α_sub
  have hLm : 0 < L + m := add_pos hL hm
  have hstrong := strongConvexOn_leastSquaresObj hmA b
  have hsmooth := hasLipschitzGrad_leastSquaresObj hL.le hAL b
  have hrate_opt : 1 - m * α_opt = (L - m) / (L + m) := by
    dsimp only [α_opt]; field_simp [hLm.ne']; ring
  have hrho_Ico : (L - m) / (L + m) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hmL) hLm.le, (div_lt_one hLm).mpr (by linarith)⟩
  have hα_opt_pos : 0 < α_opt := div_pos zero_lt_two hLm
  have hα_opt_le : α_opt ≤ 2 / (m + L) := by dsimp only [α_opt]; rw [add_comm L m]
  have hα_sub_pos : 0 < α_sub := div_pos zero_lt_one (by linarith)
  have hα_sub_lt : α_sub < α_opt := by
    dsimp only [α_sub, α_opt]; rw [div_lt_div_iff₀ (by linarith) hLm]; linarith
  have hrate_lt : (L - m) / (L + m) < 1 - m * α_sub := by
    rw [← hrate_opt]; linarith [mul_lt_mul_of_pos_left hα_sub_lt hm]
  have hsub_Ico : 1 - m * α_sub ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hrho_Ico.1.trans hrate_lt.le, by linarith [mul_pos hm hα_sub_pos]⟩
  refine ⟨hrate_opt, hrho_Ico, fun x y ↦ ?_, hα_sub_pos, hα_sub_lt, hrate_lt, hsub_Ico,
    fun x y ↦ TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hm hL hstrong
      hsmooth hα_sub_pos.le (hα_sub_lt.le.trans hα_opt_le) (by linarith [hsub_Ico.1]) x y⟩
  rw [← hrate_opt]; exact TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
    hm hL hstrong hsmooth hα_opt_pos.le hα_opt_le (by linarith [hrate_opt, hrho_Ico.1]) x y

/-- Smallest eigenvalue `m` of the normal matrix `M_matᵀ * M_mat` on `Fin N` (`N ≥ 1`). -/
noncomputable def leastSquaresMinEig {M N : ℕ} [NeZero N] (M_mat : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (by simp [Matrix.IsHermitian, Matrix.transpose_mul] : (M_matᵀ * M_mat).IsHermitian).eigenvalues

/-- Definitional unfolding of `leastSquaresMinEig`. -/
theorem leastSquaresMinEig_def {M N : ℕ} [NeZero N] (M_mat : Matrix (Fin M) (Fin N) ℝ) :
    leastSquaresMinEig M_mat =
      Finset.univ.inf' Finset.univ_nonempty
        (by simp [Matrix.IsHermitian, Matrix.transpose_mul] :
          (M_matᵀ * M_mat).IsHermitian).eigenvalues := by rfl

/-- Largest eigenvalue `L` of the normal matrix `M_matᵀ * M_mat` on `Fin N` (`N ≥ 1`). -/
noncomputable def leastSquaresMaxEig {M N : ℕ} [NeZero N] (M_mat : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (by simp [Matrix.IsHermitian, Matrix.transpose_mul] : (M_matᵀ * M_mat).IsHermitian).eigenvalues

/-- Definitional unfolding of `leastSquaresMaxEig`. -/
theorem leastSquaresMaxEig_def {M N : ℕ} [NeZero N] (M_mat : Matrix (Fin M) (Fin N) ℝ) :
    leastSquaresMaxEig M_mat =
      Finset.univ.sup' Finset.univ_nonempty
        (by simp [Matrix.IsHermitian, Matrix.transpose_mul] :
          (M_matᵀ * M_mat).IsHermitian).eigenvalues := by rfl

private lemma hermitian_loewner_eigenvalue_bounds {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) {m L : ℝ} (hm : ∀ i, m ≤ hH.eigenvalues i)
    (hL : ∀ i, hH.eigenvalues i ≤ L) :
    m • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ H ∧ H ≤ L • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hdiag (c : ℝ) :
      Matrix.diagonal (fun _ : Fin N ↦ c) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hscalar (c : ℝ) :
      c • (1 : Matrix (Fin N) (Fin N) ℝ) =
        Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary (Matrix.diagonal fun _ ↦ c) := by
    rw [hdiag c, map_smul, map_one]
  have hH_eq : H =
      Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary (Matrix.diagonal hH.eigenvalues) := by
    simpa using hH.spectral_theorem
  have hu : IsUnit (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := Unitary.isUnit_coe
  refine ⟨?_, ?_⟩
  · have hsub : H - m • (1 : Matrix (Fin N) (Fin N) ℝ) =
        Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ hH.eigenvalues i - m) := by
      conv_lhs => enter [1]; rw [hH_eq]
      rw [hscalar m, ← map_sub, ← Matrix.diagonal_sub]
    rw [Matrix.le_iff, hsub, Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu, Matrix.posSemidef_diagonal_iff]
    intro i; exact sub_nonneg.mpr (hm i)
  · have hsub : L • (1 : Matrix (Fin N) (Fin N) ℝ) - H =
        Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
          (Matrix.diagonal fun i ↦ L - hH.eigenvalues i) := by
      conv_lhs => enter [2]; rw [hH_eq]
      rw [hscalar L, ← map_sub, ← Matrix.diagonal_sub]
    rw [Matrix.le_iff, hsub, Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu, Matrix.posSemidef_diagonal_iff]
    intro i; exact sub_nonneg.mpr (hL i)

/-- Eigenvalue-parameterized quadratic least-squares contraction and unique normal-equation
solution in terms of `m = leastSquaresMinEig M_mat` and `L = leastSquaresMaxEig M_mat`. -/
theorem leastSquares_eigenvalues_step {M N : ℕ} [NeZero N] (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (hm : 0 < leastSquaresMinEig M_mat) (b : EuclideanSpace ℝ (Fin M)) :
    let m := leastSquaresMinEig M_mat; let L := leastSquaresMaxEig M_mat
    let α_opt := 2 / (L + m); let α_sub := 1 / (3 * L)
    m ≤ L ∧ (M_matᵀ * M_mat).PosDef ∧
      (∀ x, IsMinOn (leastSquaresObj M_mat b) Set.univ x ↔
        x = (M_matᵀ * M_mat)⁻¹.toEuclideanLin (M_matᵀ.toEuclideanLin b)) ∧
      1 - m * α_opt = (L - m) / (L + m) ∧ (L - m) / (L + m) ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ x y, ‖(x - α_opt • gradient (leastSquaresObj M_mat b) x) -
          (y - α_opt • gradient (leastSquaresObj M_mat b) y)‖ ≤ ((L - m) / (L + m)) * ‖x - y‖) ∧
      0 < α_sub ∧ α_sub < α_opt ∧ (L - m) / (L + m) < 1 - m * α_sub ∧
      1 - m * α_sub ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ x y, ‖(x - α_sub • gradient (leastSquaresObj M_mat b) x) -
          (y - α_sub • gradient (leastSquaresObj M_mat b) y)‖ ≤ (1 - m * α_sub) * ‖x - y‖) := by
  intro m L α_opt α_sub
  have hH : (M_matᵀ * M_mat).IsHermitian := by simp [Matrix.IsHermitian, Matrix.transpose_mul]
  have hm_le : ∀ i, m ≤ hH.eigenvalues i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hle_L : ∀ i, hH.eigenvalues i ≤ L := fun i ↦ Finset.le_sup' _ (Finset.mem_univ i)
  have hmL : m ≤ L := (hm_le 0).trans (hle_L 0)
  have hPD : (M_matᵀ * M_mat).PosDef :=
    hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ hm.trans_le (hm_le i)
  obtain ⟨hmA, hAL⟩ := hermitian_loewner_eigenvalue_bounds hH hm_le hle_L
  exact ⟨hmL, hPD, isMinOn_leastSquaresObj_iff hPD b,
    leastSquares_optimal_and_suboptimal_step hm (hm.trans_le hmL) hmL hmA hAL b⟩

/-- Fréchet derivative with respect to `b` of the normal-equation solution map
`b' ↦ (M_matᵀ * M_mat)⁻¹ M_matᵀ b'`. -/
theorem fderiv_leastSquaresSol_b {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (fun b' : EuclideanSpace ℝ (Fin M) ↦
        (M_matᵀ * M_mat)⁻¹.toEuclideanLin (M_matᵀ.toEuclideanLin b')) b =
      ((M_matᵀ * M_mat)⁻¹ * M_matᵀ).toEuclideanLin.toContinuousLinearMap := by
  let T := ((M_matᵀ * M_mat)⁻¹ * M_matᵀ).toEuclideanLin.toContinuousLinearMap
  have hfun : (fun b' : EuclideanSpace ℝ (Fin M) ↦
      (M_matᵀ * M_mat)⁻¹.toEuclideanLin (M_matᵀ.toEuclideanLin b')) = T := by
    funext b'
    change _ = ((M_matᵀ * M_mat)⁻¹ * M_matᵀ).toEuclideanLin b'
    rw [show Matrix.toEuclideanLin ((M_matᵀ * M_mat)⁻¹ * M_matᵀ) =
        (M_matᵀ * M_mat)⁻¹.toEuclideanLin ∘ₗ M_matᵀ.toEuclideanLin from
      Matrix.toLpLin_mul 2 2 2 _ _]
    rfl
  rw [hfun]
  exact T.hasFDerivAt.fderiv

/-- Iteration-complexity bound for geometric contraction: for `0 < ρ < 1` and `0 < δ ≤ 1`,
`⌈log δ / log ρ⌉₊` steps suffice to achieve `ρ ^ ⌈log δ / log ρ⌉₊ ≤ δ`. -/
theorem pow_ceil_log_div_log_le {ρ δ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ρ ^ Nat.ceil (Real.log δ / Real.log ρ) ≤ δ := by
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ₀.le hδ₁
  have hceil : Real.log δ / Real.log ρ ≤ (Nat.ceil (Real.log δ / Real.log ρ) : ℝ) :=
    Nat.le_ceil _
  have hmul : (Nat.ceil (Real.log δ / Real.log ρ) : ℝ) * Real.log ρ ≤ Real.log δ := by
    calc (Nat.ceil (Real.log δ / Real.log ρ) : ℝ) * Real.log ρ
        ≤ (Real.log δ / Real.log ρ) * Real.log ρ := mul_le_mul_of_nonpos_right hceil hlogρ.le
      _ = Real.log δ := div_mul_cancel₀ _ hlogρ.ne
  calc ρ ^ Nat.ceil (Real.log δ / Real.log ρ)
      = Real.exp (Real.log ρ) ^ Nat.ceil (Real.log δ / Real.log ρ) := by rw [Real.exp_log hρ₀]
    _ = Real.exp ((Nat.ceil (Real.log δ / Real.log ρ) : ℝ) * Real.log ρ) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hmul
    _ = δ := Real.exp_log hδ₀

end LeastSquaresUnrolling

section RidgeLeastSquares

/-- Regularized (ridge) least-squares objective
`f(x, u) = (1 / 2) * ‖M_mat x - b‖^2 + (u / 2) * ‖x‖^2` on `EuclideanSpace ℝ (Fin N) × ℝ`. -/
noncomputable def ridgeLeastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) : ℝ :=
  leastSquaresObj M_mat b x + (u / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `ridgeLeastSquaresObj`. -/
theorem ridgeLeastSquaresObj_def {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) :
    ridgeLeastSquaresObj M_mat b x u = leastSquaresObj M_mat b x + (u / 2) * ‖x‖ ^ 2 := by rfl

private lemma ridgeLeastSquaresObj_eq_quadObj_add {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) :
    ridgeLeastSquaresObj M_mat b x u =
      Optimization.quadObj (M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ))
        (M_matᵀ.toEuclideanLin b) x + (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  rw [ridgeLeastSquaresObj_def, leastSquaresObj_eq_quadObj_add, Optimization.quadObj_def,
    Optimization.quadObj_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    (by simp [Matrix.toEuclideanLin] : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x),
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma isHermitian_transpose_mul_self_add_smul {M N : ℕ}
    (M_mat : Matrix (Fin M) (Fin N) ℝ) (u : ℝ) :
    (M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.transpose_mul]

private lemma hasGradientAt_ridgeLeastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) :
    HasGradientAt (fun y ↦ ridgeLeastSquaresObj M_mat b y u)
      ((M_matᵀ * M_mat).toEuclideanLin x - M_matᵀ.toEuclideanLin b + u • x) x := by
  have hfun : (fun y ↦ ridgeLeastSquaresObj M_mat b y u) =
      fun y ↦ Optimization.quadObj (M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ))
        (M_matᵀ.toEuclideanLin b) y + (1 / 2 : ℝ) * ‖b‖ ^ 2 :=
    funext fun y ↦ ridgeLeastSquaresObj_eq_quadObj_add M_mat b y u
  have hg : ((M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ)).toEuclideanLin x -
        M_matᵀ.toEuclideanLin b) =
      (M_matᵀ * M_mat).toEuclideanLin x - M_matᵀ.toEuclideanLin b + u • x := by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      (by simp [Matrix.toEuclideanLin] : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x)]
    abel
  rw [hfun, ← hg, hasGradientAt_iff_hasFDerivAt]
  exact ((hasGradientAt_iff_hasFDerivAt.mp (Optimization.hasGradientAt_quadObj
    (isHermitian_transpose_mul_self_add_smul M_mat u) (M_matᵀ.toEuclideanLin b) x)).add_const _)

/-- Joint `C^2`-smoothness of the regularized least-squares objective `ridgeLeastSquaresObj`. -/
theorem contDiff_ridgeLeastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) :
    ContDiff ℝ 2 (Function.uncurry (ridgeLeastSquaresObj M_mat b)) := by
  let Lmap := M_mat.toEuclideanLin.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℝ)
  have hfun : Function.uncurry (ridgeLeastSquaresObj M_mat b) =
      fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (1 / 2 : ℝ) * ‖Lmap q - b‖ ^ 2 + (q.2 / 2) * ‖q.1‖ ^ 2 := by
    ext ⟨x, u⟩
    simp [ridgeLeastSquaresObj_def, leastSquaresObj_def, Lmap]
  rw [hfun]
  have h1 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ ‖Lmap q - b‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (Lmap.contDiff.sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦ ‖q.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  exact (contDiff_const.mul h1).add ((contDiff_snd.div_const 2).mul h2)

/-- Closed-form Euclidean gradient `(M_matᵀ M_mat) x - M_matᵀ b + u • x` of
`ridgeLeastSquaresObj` with respect to `x`. -/
theorem gradient_ridgeLeastSquaresObj {M N : ℕ} (M_mat : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) (u : ℝ) :
    gradient (fun y ↦ ridgeLeastSquaresObj M_mat b y u) x =
      (M_matᵀ * M_mat).toEuclideanLin x - M_matᵀ.toEuclideanLin b + u • x :=
  (hasGradientAt_ridgeLeastSquaresObj M_mat b x u).gradient

/-- Strong convexity of `x ↦ ridgeLeastSquaresObj M_mat b x u` with modulus `m + u` whenever
`m • 1 ≤ M_matᵀ * M_mat` (for any `u : ℝ`). -/
theorem strongConvexOn_ridgeLeastSquaresObj {M N : ℕ} {m : ℝ} {M_mat : Matrix (Fin M) (Fin N) ℝ}
    (hmA : m • (1 : Matrix (Fin N) (Fin N) ℝ) ≤ M_matᵀ * M_mat)
    (b : EuclideanSpace ℝ (Fin M)) (u : ℝ) :
    StrongConvexOn Set.univ (m + u) (fun x ↦ ridgeLeastSquaresObj M_mat b x u) := by
  have hmAu : (m + u) • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [Matrix.le_iff] at hmA ⊢
    simpa [add_smul, add_sub_add_right_eq_sub] using hmA
  rw [strongConvexOn_iff_convex]
  refine ((strongConvexOn_iff_convex.mp (Optimization.strongConvexOn_quadObj hmAu
    (M_matᵀ.toEuclideanLin b))).add_const ((1 / 2 : ℝ) * ‖b‖ ^ 2)).congr fun x _ ↦ ?_
  dsimp only [Pi.add_apply]; rw [ridgeLeastSquaresObj_eq_quadObj_add]; ring

/-- Global `(L + u)`-Lipschitz gradient smoothness of `x ↦ ridgeLeastSquaresObj M_mat b x u`
whenever `0 ≤ L`, `M_matᵀ * M_mat ≤ L • 1`, and `0 ≤ u`. -/
theorem hasLipschitzGrad_ridgeLeastSquaresObj {M N : ℕ} {L u : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u)
    {M_mat : Matrix (Fin M) (Fin N) ℝ} (hAL : M_matᵀ * M_mat ≤ L • (1 : Matrix (Fin N) (Fin N) ℝ))
    (b : EuclideanSpace ℝ (Fin M)) :
    TauCeti.HasLipschitzGrad (L + u) (fun x ↦ ridgeLeastSquaresObj M_mat b x u)
      (gradient (fun x ↦ ridgeLeastSquaresObj M_mat b x u)) := by
  have hPSD : (M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
    (posSemidef_transpose_mul_self M_mat).add (Matrix.PosSemidef.one.smul hu)
  have hALu : M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      (L + u) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [Matrix.le_iff] at hAL ⊢
    simpa [add_smul, add_sub_add_right_eq_sub] using hAL
  have hq := Optimization.hasLipschitzGrad_quadObj (add_nonneg hL hu) hPSD hALu
    (M_matᵀ.toEuclideanLin b)
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨add_nonneg hL hu, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_ridgeLeastSquaresObj, ← toDual_eq_innerSL]
    exact (hasGradientAt_ridgeLeastSquaresObj M_mat b x u).hasFDerivAt
  · rw [gradient_ridgeLeastSquaresObj, gradient_ridgeLeastSquaresObj]
    have hrew (z : EuclideanSpace ℝ (Fin N)) :
        (M_matᵀ * M_mat).toEuclideanLin z - M_matᵀ.toEuclideanLin b + u • z =
          (M_matᵀ * M_mat + u • (1 : Matrix (Fin N) (Fin N) ℝ)).toEuclideanLin z -
            M_matᵀ.toEuclideanLin b := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        (by simp [Matrix.toEuclideanLin] : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin z = z)]
      abel
    rw [hrew x, hrew y]
    exact hq.lipschitz x y

end RidgeLeastSquares

end Papers.arxiv_2602_19733

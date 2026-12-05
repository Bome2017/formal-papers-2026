module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2610_18043.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Profiled Equivalence, Schur-Complement Hessian, Single-Step Newton Error, and Drift

Formalizes the comparative local analysis of exact, Newton, and Lipschitz-gradient intercept
updates in direct coordinate descent from Section 3.3 of Johan Larsson and Frederik
Fabricius-Bjerre, *"How to Train Your Intercept: A Comparison of Intercept Update Strategies in
Coordinate Descent"* (`arXiv:2610.18043v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_18043.condMinimizer`,
  `Papers.arxiv_2610_18043.contDiffAt_condMinimizer`,
  `Papers.arxiv_2610_18043.partialCoord_eq_deriv_profiledObjective`,
  `Papers.arxiv_2610_18043.first_update_profile_equiv`,
  `Papers.arxiv_2610_18043.hasDerivAt_condMinimizer_coord`,
  `Papers.arxiv_2610_18043.deriv_partialCoord_profiledObjective_eq_schurHessian`,
  `Papers.arxiv_2610_18043.deriv_partialCoord_profiledObjective_eq_schurDiag`: conditional
  intercept minimizer $\beta_0^\star(\beta) = \arg\min_{\beta_0} F(\beta_0, \beta)$, its local
  $C^1$ regularity and directional derivative $-H_{0k}/H_{00}$, first-update gradient equality
  $\partial_j F(\beta_0^{(t)}, \beta^{(t)}) = \partial_j \tilde F$, step-size comparison
  $H_{jj}^{-1} \le \tilde H_{jj}^{-1}$, and Schur-complement Hessian identities
  $\partial_k \partial_j \tilde F = H_{jk} - H_{0j} H_{0k} / H_{00}$ and
  $\partial_j^2 \tilde F = H_{jj}(1 - \rho_{0j}^2)$.
- `Papers.arxiv_2610_18043.intercept_taylor_lagrange`,
  `Papers.arxiv_2610_18043.abs_newtonInterceptUpdate_sub_eq`,
  `Papers.arxiv_2610_18043.abs_newtonInterceptUpdate_sub_le`,
  `Papers.arxiv_2610_18043.abs_partialCoord_newton_sub_profiled_grad_le`,
  `Papers.arxiv_2610_18043.abs_coordProxDisp_newton_sub_profiled_le`,
  `Papers.arxiv_2610_18043.dampedNewtonInterceptUpdate_sub_eq`: Lagrange Taylor identity for
  the intercept slice, quadratic single-step Newton iterate and gradient-squared error bounds,
  combined $O(|\partial_0 F|^2)$ Newton-coupling coordinate gradient and proximal coordinate-step
  perturbation bounds, and damped Newton error decomposition.
- `Papers.arxiv_2610_18043.partialCoord_add_sub_isLittleO`,
  `Papers.arxiv_2610_18043.abs_partialCoord_intercept_step_sub_le`,
  `Papers.arxiv_2610_18043.schurGradTarget`,
  `Papers.arxiv_2610_18043.abs_partialCoord_gradientInterceptUpdate_sub_schurGradTarget_le`,
  `Papers.arxiv_2610_18043.abs_partialIntercept_coord_step_sub_hessian0j_le`: coordinate
  gradient response after an intercept step, gradient-strategy Schur-coupling residual, and
  within-pass intercept drift after a coordinate step via Schwarz mixed-partial symmetry.

## Source correspondence

- `main.tex`, Equations `eq-schur` and `eq-schur-diag`
  (lines 892–899), Equation `eq-gradient-response` (lines 1020–1040), Proposition
  `prp-profile-equiv` (lines 1050–1092), Equations `eq-intercept-taylor`, `eq-newton-iterate`,
  `eq-newton-error`, `eq-newton-coupling`, `eq-newton-good-enough`, and `eq-damped-newton-error`
  (lines 1101–1195), Equation `eq-grad-residual` (lines 1202–1238), and Equation
  `eq-intercept-drift` (lines 1240–1309) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators NNReal Topology ContDiff
open Filter Real Set Finset

/-! ### Mixed partial derivatives and $C^2$ Fréchet calculus helpers -/

section SmoothCalculus

variable {p : ℕ}

private lemma hasDerivAt_slice_intercept {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)) :
    HasDerivAt (fun t ↦ F t β)
      (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β) (1, 0)) β₀ := by
  have hemb : HasDerivAt (fun t : ℝ ↦ (t, β)) (1, (0 : EuclideanSpace ℝ (Fin p))) β₀ :=
    (hasDerivAt_id β₀).prodMk (hasDerivAt_const β₀ β)
  exact hd.hasFDerivAt.comp_hasDerivAt β₀ hemb

private lemma partialIntercept_eq_fderiv_inl {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)) :
    partialIntercept F β₀ β =
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β) (1, 0) := by
  rw [partialIntercept_apply]; exact (hasDerivAt_slice_intercept hd).deriv

private lemma hasDerivAt_slice_coord {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)) :
    HasDerivAt (fun s : ℝ ↦ F β₀ (β + s • EuclideanSpace.single j (1 : ℝ)))
      (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)
        (0, EuclideanSpace.single j (1 : ℝ))) 0 := by
  let ej : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j (1 : ℝ)
  have hlin : HasDerivAt (fun s : ℝ ↦ β + s • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add β
  have hemb : HasDerivAt (fun s : ℝ ↦ (β₀, β + s • ej)) ((0 : ℝ), ej) 0 :=
    (hasDerivAt_const (0 : ℝ) β₀).prodMk hlin
  have hf : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2)
      (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β))
      (β₀, β + (0 : ℝ) • ej) := by simp [hd.hasFDerivAt]
  exact hf.comp_hasDerivAt 0 hemb

private lemma partialCoord_eq_fderiv_inr {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)) :
    partialCoord F j β₀ β =
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)
        (0, EuclideanSpace.single j (1 : ℝ)) := by
  rw [partialCoord_apply]; exact (hasDerivAt_slice_coord j hd).deriv

private lemma contDiff_partialIntercept_prod {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2)) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin p) × ℝ ↦ partialIntercept F u.2 u.1) := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦ F q.1 q.2
  have heq : (fun u : EuclideanSpace ℝ (Fin p) × ℝ ↦ partialIntercept F u.2 u.1) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin p)))) ∘
        (fderiv ℝ Φ) ∘ fun u ↦ (u.2, u.1) := by
    ext ⟨β, β₀⟩; exact partialIntercept_eq_fderiv_inl (hF.differentiable two_ne_zero (β₀, β))
  rw [heq]
  exact (ContinuousLinearMap.contDiff _).comp
    ((hF.fderiv_right (by norm_num)).comp (contDiff_snd.prodMk contDiff_fst))

private lemma contDiff_partialCoord_prod {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j : Fin p)
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2)) :
    ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ partialCoord F j q.1 q.2) := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦ F q.1 q.2
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ partialCoord F j q.1 q.2) =
      (ContinuousLinearMap.apply ℝ ℝ
        ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) ∘ (fderiv ℝ Φ) := by
    ext ⟨β₀, β⟩; exact partialCoord_eq_fderiv_inr j (hF.differentiable two_ne_zero (β₀, β))
  rw [heq]; exact (ContinuousLinearMap.contDiff _).comp (hF.fderiv_right (by norm_num))

private lemma continuous_hessian00_prod {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ hessian00 F q.1 q.2) := by
  let G : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦ partialIntercept F q.1 q.2
  have hG : ContDiff ℝ 1 G :=
    (contDiff_partialIntercept_prod hF).comp (contDiff_snd.prodMk contDiff_fst)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ hessian00 F q.1 q.2) =
      (ContinuousLinearMap.apply ℝ ℝ
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin p)))) ∘ (fderiv ℝ G) := by
    ext ⟨β₀, β⟩
    have hemb : HasDerivAt (fun t : ℝ ↦ (t, β)) (1, (0 : EuclideanSpace ℝ (Fin p))) β₀ :=
      (hasDerivAt_id β₀).prodMk (hasDerivAt_const β₀ β)
    have hd : HasDerivAt (fun t : ℝ ↦ G (t, β)) (fderiv ℝ G (β₀, β) (1, 0)) β₀ := by
      simpa [Function.comp_def] using
        (hG.differentiable one_ne_zero (β₀, β)).hasFDerivAt.comp_hasDerivAt β₀ hemb
    rw [hessian00_apply]; exact hd.deriv
  rw [heq]; exact (ContinuousLinearMap.continuous _).comp (hG.continuous_fderiv one_ne_zero)

private lemma hasDerivAt_prod_curve {Ψ : ℝ × EuclideanSpace ℝ (Fin p) → ℝ}
    {a₀ a' : ℝ} {b₀ b' : EuclideanSpace ℝ (Fin p)} {φ : ℝ → ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hΨ : DifferentiableAt ℝ Ψ (a₀, b₀)) (hφ0 : φ 0 = a₀) (hψ0 : ψ 0 = b₀)
    (hφ : HasDerivAt φ a' 0) (hψ : HasDerivAt ψ b' 0) :
    HasDerivAt (fun s : ℝ ↦ Ψ (φ s, ψ s))
      (a' * deriv (fun t : ℝ ↦ Ψ (t, b₀)) a₀ +
        deriv (fun s : ℝ ↦ Ψ (a₀, b₀ + s • b')) (0 : ℝ)) 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (φ s, ψ s)) (a', b') 0 := hφ.prodMk hψ
  have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ (a₀, b₀)) (φ 0, ψ 0) := by
    rw [hφ0, hψ0]; exact hΨ.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ Ψ (φ s, ψ s)) (fderiv ℝ Ψ (a₀, b₀) (a', b')) 0 := by
    simpa [Function.comp_def] using hΨ0.comp_hasDerivAt 0 hcurve
  have hemb1 : HasDerivAt (fun t : ℝ ↦ (t, b₀)) (1, (0 : EuclideanSpace ℝ (Fin p))) a₀ :=
    (hasDerivAt_id a₀).prodMk (hasDerivAt_const a₀ b₀)
  have hd1 : HasDerivAt (fun t : ℝ ↦ Ψ (t, b₀)) (fderiv ℝ Ψ (a₀, b₀) (1, 0)) a₀ := by
    simpa [Function.comp_def] using hΨ.hasFDerivAt.comp_hasDerivAt a₀ hemb1
  have hlin2 : HasDerivAt (fun s : ℝ ↦ b₀ + s • b') b' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b').const_add b₀
  have hemb2 : HasDerivAt (fun s : ℝ ↦ (a₀, b₀ + s • b')) ((0 : ℝ), b') 0 :=
    (hasDerivAt_const (0 : ℝ) a₀).prodMk hlin2
  have hΨ0' : HasFDerivAt Ψ (fderiv ℝ Ψ (a₀, b₀)) (a₀, b₀ + (0 : ℝ) • b') := by
    simp [hΨ.hasFDerivAt]
  have hd2 : HasDerivAt (fun s : ℝ ↦ Ψ (a₀, b₀ + s • b')) (fderiv ℝ Ψ (a₀, b₀) (0, b')) 0 := by
    simpa [Function.comp_def] using hΨ0'.comp_hasDerivAt 0 hemb2
  have hsplit : (a', b') = a' • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin p))) + ((0 : ℝ), b') := by
    ext <;> simp
  have hval : fderiv ℝ Ψ (a₀, b₀) (a', b') =
      a' * deriv (fun t : ℝ ↦ Ψ (t, b₀)) a₀ +
        deriv (fun s : ℝ ↦ Ψ (a₀, b₀ + s • b')) (0 : ℝ) := by
    rw [hsplit, map_add, map_smul, smul_eq_mul, hd1.deriv, hd2.deriv]
  rwa [hval] at hcomp

/-- Schwarz mixed-partial symmetry along coordinate $j$: when $F$ is $C^2$ at $(\beta_0, \beta)$,
differentiating $\partial_0 F(\beta_0, \beta + s e_j)$ at $s = 0$ yields
$H_{0j}(\beta_0, \beta)$. -/
theorem hasDerivAt_partialIntercept_coord_hessian0j {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)) :
    HasDerivAt (fun s : ℝ ↦ partialIntercept F β₀ (β + s • EuclideanSpace.single j (1 : ℝ)))
      (hessian0j F j β₀ β) 0 := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦ F q.1 q.2
  let ej : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j (1 : ℝ)
  have hev : ∀ᶠ q in 𝓝 (β₀, β), ContDiffAt ℝ 2 Φ q := hF.eventually (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ Φ) (β₀, β) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ Φ) (β₀, β) (0, ej) (1, 0) =
      fderiv ℝ (fderiv ℝ Φ) (β₀, β) (1, 0) (0, ej) :=
    (hF.isSymmSndFDerivAt (by simp)).eq (0, ej) (1, 0)
  have h0j : hessian0j F j β₀ β = fderiv ℝ (fderiv ℝ Φ) (β₀, β) (1, 0) (0, ej) := by
    have hemb : HasDerivAt (fun t : ℝ ↦ (t, β)) (1, (0 : EuclideanSpace ℝ (Fin p))) β₀ :=
      (hasDerivAt_id β₀).prodMk (hasDerivAt_const β₀ β)
    have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (t, β) (0, ej))
        (fderiv ℝ (fderiv ℝ Φ) (β₀, β) (1, 0) (0, ej)) β₀ :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ej)).hasFDerivAt.comp_hasDerivAt β₀
        (hdf.hasFDerivAt.comp_hasDerivAt β₀ hemb)
    have hcongr : (fun t : ℝ ↦ partialCoord F j t β) =ᶠ[𝓝 β₀]
        fun t : ℝ ↦ fderiv ℝ Φ (t, β) (0, ej) := by
      filter_upwards [hemb.continuousAt.eventually hev] with t ht
        using partialCoord_eq_fderiv_inr j (ht.differentiableAt two_ne_zero)
    rw [hessian0j_apply]; exact (hcomp.congr_of_eventuallyEq hcongr).deriv
  have hlin2 : HasDerivAt (fun s : ℝ ↦ β + s • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add β
  have hemb2 : HasDerivAt (fun s : ℝ ↦ (β₀, β + s • ej)) ((0 : ℝ), ej) 0 :=
    (hasDerivAt_const (0 : ℝ) β₀).prodMk hlin2
  have hpt : (β₀, β + (0 : ℝ) • ej) = (β₀, β) := by simp
  have hdf' : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (β₀, β))
      (β₀, β + (0 : ℝ) • ej) := by rw [hpt]; exact hdf.hasFDerivAt
  have hcomp2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ (β₀, β + s • ej) (1, 0))
      (fderiv ℝ (fderiv ℝ Φ) (β₀, β) (0, ej) (1, 0)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin p)))).hasFDerivAt.comp_hasDerivAt 0
      (hdf'.comp_hasDerivAt 0 hemb2)
  have hcongr2 : (fun s : ℝ ↦ partialIntercept F β₀ (β + s • ej)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ fderiv ℝ Φ (β₀, β + s • ej) (1, 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ (β₀, β + s • ej)) (𝓝 0) (𝓝 (β₀, β)) := by
      simpa [hpt] using hemb2.continuousAt.tendsto
    filter_upwards [hlim.eventually hev] with s hs
      using partialIntercept_eq_fderiv_inl (hs.differentiableAt two_ne_zero)
  rw [h0j, ← hsymm]; exact hcomp2.congr_of_eventuallyEq hcongr2

/-- Schwarz mixed-partial identity
$\partial_j \partial_0 F(\beta_0, \beta) = H_{0j}(\beta_0, \beta)$ for $F$ twice continuously
differentiable at $(\beta_0, \beta)$. -/
theorem deriv_partialIntercept_coord_eq_hessian0j {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiffAt ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2) (β₀, β)) :
    deriv (fun s : ℝ ↦ partialIntercept F β₀ (β + s • EuclideanSpace.single j (1 : ℝ))) 0 =
      hessian0j F j β₀ β :=
  (hasDerivAt_partialIntercept_coord_hessian0j j hF).deriv

end SmoothCalculus

/-! ### Conditional intercept minimizer and first-update profile equivalence -/

section ProfileEquivalence

variable {p : ℕ}

/-- Conditional intercept minimizer $\beta_0^\star(\beta) \in \arg\min_{\beta_0 \in \mathbb{R}}
F(\beta_0, \beta)$ when the intercept slice attains a global minimum, defaulting to $0$
otherwise. -/
noncomputable def condMinimizer (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact if h : ∃ β₀ : ℝ, IsMinOn (fun t ↦ F t β) Set.univ β₀ then Classical.choose h else 0

theorem condMinimizer_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) :
    condMinimizer F = fun β ↦ by
      classical
      exact if h : ∃ β₀ : ℝ, IsMinOn (fun t ↦ F t β) Set.univ β₀ then Classical.choose h else 0 :=
  (rfl)

/-- Strict convexity of the intercept slice implies uniqueness of any global conditional
minimizer. -/
theorem conditionalMinimizer_unique {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {β₀₁ β₀₂ : ℝ}
    (hconv : StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (h₁ : IsMinOn (fun β₀ ↦ F β₀ β) Set.univ β₀₁)
    (h₂ : IsMinOn (fun β₀ ↦ F β₀ β) Set.univ β₀₂) :
    β₀₁ = β₀₂ :=
  hconv.eq_of_isMinOn h₁ h₂ (mem_univ β₀₁) (mem_univ β₀₂)

/-- When $\beta_0$ minimizes a strictly convex intercept slice
$\beta_0 \mapsto F(\beta_0, \beta)$, `condMinimizer F β` equals $\beta_0$. -/
theorem condMinimizer_eq_of_isMinOn {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {β₀ : ℝ}
    (hconv : StrictConvexOn ℝ Set.univ (fun t ↦ F t β))
    (hmin : IsMinOn (fun t ↦ F t β) Set.univ β₀) :
    condMinimizer F β = β₀ := by
  classical
  have hex : ∃ t : ℝ, IsMinOn (fun s ↦ F s β) Set.univ t := ⟨β₀, hmin⟩
  rw [condMinimizer_def]; simp only [hex, ↓reduceDIte]
  exact conditionalMinimizer_unique hconv (Classical.choose_spec hex) hmin

/-- First-order stationarity $\partial_0 F(\beta_0, \beta) = 0$ at any conditional minimizer of
the intercept slice. -/
theorem partialIntercept_eq_zero_of_isMinOn {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {β₀ : ℝ}
    (hmin : IsMinOn (fun t ↦ F t β) Set.univ β₀) :
    partialIntercept F β₀ β = 0 := by
  rw [partialIntercept_apply]; exact (hmin.isLocalMin univ_mem).deriv_eq_zero

/-- Conversely, for a convex differentiable intercept slice, vanishing intercept partial
derivative $\partial_0 F(\beta_0, \beta) = 0$ implies global conditional optimality. -/
theorem isMinOn_of_partialIntercept_eq_zero {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {β₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun t ↦ F t β))
    (hdiff : DifferentiableAt ℝ (fun t ↦ F t β) β₀)
    (hstat : partialIntercept F β₀ β = 0) :
    IsMinOn (fun t ↦ F t β) Set.univ β₀ := by
  refine hconv.isMinOn_of_rightDeriv_eq_zero (by simp) ?_
  rwa [hdiff.derivWithin (uniqueDiffWithinAt_Ioi β₀), ← partialIntercept_apply]

private lemma isInvertible_fderiv_partialIntercept_inr {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (h00 : hessian00 F β₀t βt ≠ 0) :
    (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin p) × ℝ ↦ partialIntercept F u.2 u.1) (βt, β₀t) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) ℝ).IsInvertible := by
  let G : EuclideanSpace ℝ (Fin p) × ℝ → ℝ := fun u ↦ partialIntercept F u.2 u.1
  let L : ℝ →L[ℝ] ℝ :=
    fderiv ℝ G (βt, β₀t) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) ℝ
  have hG : DifferentiableAt ℝ G (βt, β₀t) :=
    (contDiff_partialIntercept_prod hF).differentiable one_ne_zero (βt, β₀t)
  have hemb : HasDerivAt (fun t : ℝ ↦ (βt, t)) ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)) β₀t :=
    (hasDerivAt_const β₀t βt).prodMk (hasDerivAt_id β₀t)
  have hL1 : L 1 = hessian00 F β₀t βt := by
    rw [hessian00_apply, (show HasDerivAt (fun t : ℝ ↦ partialIntercept F t βt) (L 1) β₀t from
      hG.hasFDerivAt.comp_hasDerivAt β₀t hemb).deriv]
  change L.IsInvertible
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (hessian00 F β₀t βt)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ h00]
  · apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [hL1, smul_eq_mul, inv_mul_cancel₀ h00]

private lemma implicit_condMinimizer_props {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    ContDiffAt ℝ 1 (condMinimizer F) βt ∧
      (∀ᶠ β in 𝓝 βt,
        IsMinOn (fun β₀ ↦ F β₀ β) Set.univ (condMinimizer F β) ∧
          partialIntercept F (condMinimizer F β) β = 0 ∧
          profiledObjective F β = F (condMinimizer F β) β) := by
  let G : EuclideanSpace ℝ (Fin p) × ℝ → ℝ := fun u ↦ partialIntercept F u.2 u.1
  have hcdf : ContDiffAt ℝ 1 G (βt, β₀t) := (contDiff_partialIntercept_prod hF).contDiffAt
  have hinv := isInvertible_fderiv_partialIntercept_inr hF h00.ne'
  let ψ : EuclideanSpace ℝ (Fin p) → ℝ := hcdf.implicitFunction one_ne_zero hinv
  have hψ_ev : ∀ᶠ β in 𝓝 βt, partialIntercept F (ψ β) β = 0 := by
    filter_upwards [hcdf.eventually_apply_implicitFunction one_ne_zero hinv] with β hβ
      using hβ.trans (partialIntercept_eq_zero_of_isMinOn hmin)
  have hψ_min : ∀ᶠ β in 𝓝 βt, IsMinOn (fun β₀ ↦ F β₀ β) Set.univ (ψ β) := by
    filter_upwards [hψ_ev] with β hβ
    exact isMinOn_of_partialIntercept_eq_zero (hconv β).convexOn
      (hasDerivAt_slice_intercept (hF.differentiable two_ne_zero (ψ β, β))).differentiableAt hβ
  have heq : condMinimizer F =ᶠ[𝓝 βt] ψ := by
    filter_upwards [hψ_min] with β hβ using condMinimizer_eq_of_isMinOn (hconv β) hβ
  refine ⟨(hcdf.contDiffAt_implicitFunction one_ne_zero hinv).congr_of_eventuallyEq heq, ?_⟩
  filter_upwards [hψ_min, hψ_ev, heq] with β hβmin hβ0 hβeq
  rw [hβeq]; exact ⟨hβmin, hβ0, profiledObjective_eq_of_isMinOn hβmin⟩

/-- Implicit-function regularity of the conditional intercept minimizer: when $F$ is $C^2$,
strictly convex in $\beta_0$, minimized at $\beta_0^{(t)}$ for $\beta^{(t)}$, and satisfies
$H_{00}(\beta_0^{(t)}, \beta^{(t)}) > 0$, the conditional minimizer curve `condMinimizer F` is
locally $C^1$ at $\beta^{(t)}$. -/
theorem contDiffAt_condMinimizer {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    ContDiffAt ℝ 1 (condMinimizer F) βt :=
  (implicit_condMinimizer_props hF hconv hmin h00).1

/-- Local representation of the profiled objective
$\tilde F(\beta) = F(\beta_0^\star(\beta), \beta)$ together with conditional optimality and
stationarity on a neighborhood of $\beta^{(t)}$. -/
theorem eventually_profiledObjective_eq_condMinimizer {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    ∀ᶠ β in 𝓝 βt,
      IsMinOn (fun β₀ ↦ F β₀ β) Set.univ (condMinimizer F β) ∧
        partialIntercept F (condMinimizer F β) β = 0 ∧
        profiledObjective F β = F (condMinimizer F β) β :=
  (implicit_condMinimizer_props hF hconv hmin h00).2

/-- Fréchet derivative of the profiled objective at $\beta^{(t)}$: because $\partial_0 F = 0$ at
$(\beta_0^{(t)}, \beta^{(t)})$, the Fréchet derivative of $\tilde F$ equals that of the
fixed-intercept slice $\beta \mapsto F(\beta_0^{(t)}, \beta)$. -/
theorem hasFDerivAt_profiledObjective {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    HasFDerivAt (profiledObjective F) (fderiv ℝ (fun β ↦ F β₀t β) βt) βt := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun q ↦ F q.1 q.2
  have hprops := implicit_condMinimizer_props hF hconv hmin h00
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (β₀t, βt)) (condMinimizer F βt, βt) := by
    rw [condMinimizer_eq_of_isMinOn (hconv βt) hmin]
    exact (hF.differentiable two_ne_zero (β₀t, βt)).hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun β ↦ (condMinimizer F β, β)) βt hΦ
    ((hprops.1.differentiableAt one_ne_zero).hasFDerivAt.prodMk (hasFDerivAt_id βt))
  have hfixed : HasFDerivAt (fun β ↦ F β₀t β)
      (fderiv ℝ Φ (β₀t, βt) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin p))) βt :=
    ((hF.differentiable two_ne_zero (β₀t, βt)).hasFDerivAt).comp βt
      ((hasFDerivAt_const β₀t βt).prodMk (hasFDerivAt_id βt))
  have hstat : fderiv ℝ Φ (β₀t, βt) (1, 0) = 0 := by
    rw [← partialIntercept_eq_fderiv_inl (hF.differentiable two_ne_zero (β₀t, βt))]
    exact partialIntercept_eq_zero_of_isMinOn hmin
  have hlin_eq : fderiv ℝ Φ (β₀t, βt) ∘L
      ((fderiv ℝ (condMinimizer F) βt).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))) =
      fderiv ℝ (fun β ↦ F β₀t β) βt := by
    rw [hfixed.fderiv]
    ext v
    have hdecomp : (fderiv ℝ (condMinimizer F) βt v, v) =
        (fderiv ℝ (condMinimizer F) βt v) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin p))) +
          ((0 : ℝ), v) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inr_apply]
    rw [hdecomp, map_add, map_smul, hstat, smul_zero, zero_add]
  have hev : profiledObjective F =ᶠ[𝓝 βt] fun β ↦ Φ (condMinimizer F β, β) := by
    filter_upwards [hprops.2] with β hβ using hβ.2.2
  rw [← hlin_eq]; exact hcomp.congr_of_eventuallyEq hev

/-- Coordinate gradient equivalence at a conditional intercept minimizer:
$\partial_j F(\beta_0^{(t)}, \beta^{(t)}) = \partial_j \tilde F(\beta^{(t)})$. -/
theorem partialCoord_eq_deriv_profiledObjective {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    partialCoord F j β₀t βt =
      deriv (fun s : ℝ ↦ profiledObjective F (βt + s • EuclideanSpace.single j (1 : ℝ))) 0 := by
  let ej : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j (1 : ℝ)
  have hlin : HasDerivAt (fun s : ℝ ↦ βt + s • ej) ej 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add βt
  have hpt : βt + (0 : ℝ) • ej = βt := by simp
  have hprof : HasFDerivAt (profiledObjective F) (fderiv ℝ (fun β ↦ F β₀t β) βt)
      (βt + (0 : ℝ) • ej) := by rw [hpt]; exact hasFDerivAt_profiledObjective hF hconv hmin h00
  have hfixed : HasFDerivAt (fun β ↦ F β₀t β) (fderiv ℝ (fun β ↦ F β₀t β) βt)
      (βt + (0 : ℝ) • ej) := by
    rw [hpt]
    exact (((hF.differentiable two_ne_zero (β₀t, βt)).hasFDerivAt).comp βt
      ((hasFDerivAt_const β₀t βt).prodMk (hasFDerivAt_id βt))).differentiableAt.hasFDerivAt
  have hd1 : deriv (fun s : ℝ ↦ F β₀t (βt + s • ej)) 0 = fderiv ℝ (fun β ↦ F β₀t β) βt ej :=
    (show HasDerivAt (fun s : ℝ ↦ F β₀t (βt + s • ej))
      (fderiv ℝ (fun β ↦ F β₀t β) βt ej) 0 from hfixed.comp_hasDerivAt 0 hlin).deriv
  have hd2 : deriv (fun s : ℝ ↦ profiledObjective F (βt + s • ej)) 0 =
      fderiv ℝ (fun β ↦ F β₀t β) βt ej :=
    (show HasDerivAt (fun s : ℝ ↦ profiledObjective F (βt + s • ej))
      (fderiv ℝ (fun β ↦ F β₀t β) βt ej) 0 from hprof.comp_hasDerivAt 0 hlin).deriv
  rw [partialCoord_apply]; exact hd1.trans hd2.symm

/-- At a conditional intercept minimizer, the composite proximal coordinate step using
$\partial_j F(\beta_0^{(t)}, \beta^{(t)})$ coincides at any common step size $\gamma$ with the
corresponding step driven by $\partial_j \tilde F(\beta^{(t)})$. -/
theorem coordProxDisp_eq_profiled_of_isMinOn {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (φ : ℝ → EReal) (γ : ℝ≥0) (j : Fin p) {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    coordProxDisp φ γ (βt j) (partialCoord F j β₀t βt) =
      coordProxDisp φ γ (βt j)
        (deriv (fun s : ℝ ↦
          profiledObjective F (βt + s • EuclideanSpace.single j (1 : ℝ))) 0) := by
  rw [partialCoord_eq_deriv_profiledObjective j hF hconv hmin h00]

/-- Positive Schur curvature $\tilde H_{jj} > 0$ together with $H_{00} > 0$ implies positive
fixed-intercept diagonal curvature $H_{jj} > 0$ and step-size bound
$H_{jj}^{-1} \le \tilde H_{jj}^{-1}$. -/
theorem hessianDiag_pos_and_inv_le_inv_schurDiag {H00 H0j Hjj : ℝ}
    (h00 : 0 < H00) (hschur : 0 < schurDiag H00 H0j Hjj) :
    0 < Hjj ∧ 0 < Hjj⁻¹ ∧ Hjj⁻¹ ≤ (schurDiag H00 H0j Hjj)⁻¹ := by
  have hle : schurDiag H00 H0j Hjj ≤ Hjj := schurDiag_le H0j Hjj h00
  have hjj : 0 < Hjj := hschur.trans_le hle
  exact ⟨hjj, inv_pos.mpr hjj, (inv_le_inv₀ hjj hschur).mpr hle⟩

/-- **First-update profile equivalence**: at a conditional intercept minimizer $\beta_0^{(t)}$
with $H_{00} > 0$ and $\tilde H_{jj} > 0$, the conditional minimizer curve is locally $C^1$,
$\tilde F(\beta) = F(\beta_0^\star(\beta), \beta)$ near $\beta^{(t)}$, the coordinate gradient
satisfies $\partial_j F(\beta_0^{(t)}, \beta^{(t)}) = \partial_j \tilde F(\beta^{(t)})$, the
diagonal curvature satisfies $0 < H_{jj}$ with step size $H_{jj}^{-1} \le \tilde H_{jj}^{-1}$, and
the fixed-intercept quadratic coordinate direction equals the positive fraction
$(\tilde H_{jj} / H_{jj}) \in (0, 1]$ times the profiled quadratic coordinate direction. -/
theorem first_update_profile_equiv {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt)
    (hschur : 0 < schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt)
      (hessianDiag F j β₀t βt)) :
    ContDiffAt ℝ 1 (condMinimizer F) βt ∧
      (∀ᶠ β in 𝓝 βt, profiledObjective F β = F (condMinimizer F β) β) ∧
      partialCoord F j β₀t βt =
        deriv (fun s : ℝ ↦ profiledObjective F (βt + s • EuclideanSpace.single j (1 : ℝ))) 0 ∧
      0 < hessianDiag F j β₀t βt ∧
      (hessianDiag F j β₀t βt)⁻¹ ≤
        (schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt) (hessianDiag F j β₀t βt))⁻¹ ∧
      -(hessianDiag F j β₀t βt)⁻¹ * partialCoord F j β₀t βt =
        (schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt) (hessianDiag F j β₀t βt) /
            hessianDiag F j β₀t βt) *
          (-(schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt) (hessianDiag F j β₀t βt))⁻¹ *
            deriv (fun s : ℝ ↦
              profiledObjective F (βt + s • EuclideanSpace.single j (1 : ℝ))) 0) := by
  have hev : ∀ᶠ β in 𝓝 βt, profiledObjective F β = F (condMinimizer F β) β := by
    filter_upwards [eventually_profiledObjective_eq_condMinimizer hF hconv hmin h00] with β hβ
      using hβ.2.2
  have hgrad := partialCoord_eq_deriv_profiledObjective j hF hconv hmin h00
  obtain ⟨hjj, _, hstep⟩ := hessianDiag_pos_and_inv_le_inv_schurDiag h00 hschur
  refine ⟨contDiffAt_condMinimizer hF hconv hmin h00, hev, hgrad, hjj, hstep, ?_⟩
  rw [hgrad]; field_simp [hjj.ne', hschur.ne']

/-- Directional derivative of the conditional intercept minimizer curve along coordinate $k$:
differentiating $\partial_0 F(\beta_0^\star(\beta), \beta) = 0$ gives
$\partial_k \beta_0^\star(\beta^{(t)}) = -H_{0k}(\beta_0^{(t)}, \beta^{(t)}) /
H_{00}(\beta_0^{(t)}, \beta^{(t)})$. -/
theorem hasDerivAt_condMinimizer_coord {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (k : Fin p) {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    HasDerivAt (fun s : ℝ ↦ condMinimizer F (βt + s • EuclideanSpace.single k (1 : ℝ)))
      (-(hessian0j F k β₀t βt / hessian00 F β₀t βt)) 0 := by
  let ek : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single k (1 : ℝ)
  have hprops := implicit_condMinimizer_props hF hconv hmin h00
  have hlin : HasDerivAt (fun s : ℝ ↦ βt + s • ek) ek 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add βt
  have hpt : βt + (0 : ℝ) • ek = βt := by simp
  have hcd : HasFDerivAt (condMinimizer F) (fderiv ℝ (condMinimizer F) βt)
      (βt + (0 : ℝ) • ek) := by rw [hpt]; exact (hprops.1.differentiableAt one_ne_zero).hasFDerivAt
  set c' := fderiv ℝ (condMinimizer F) βt ek
  have hφ : HasDerivAt (fun s : ℝ ↦ condMinimizer F (βt + s • ek)) c' 0 := by
    simpa [Function.comp_def] using hcd.comp_hasDerivAt 0 hlin
  have hφ0 : condMinimizer F (βt + (0 : ℝ) • ek) = β₀t := by
    rw [hpt, condMinimizer_eq_of_isMinOn (hconv βt) hmin]
  have hG_diff : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ partialIntercept F q.1 q.2) (β₀t, βt) :=
    ((contDiff_partialIntercept_prod hF).comp
      (contDiff_snd.prodMk contDiff_fst)).differentiable one_ne_zero (β₀t, βt)
  have hcomp := hasDerivAt_prod_curve hG_diff hφ0 hpt hφ hlin
  have hev0 : (fun s : ℝ ↦ partialIntercept F (condMinimizer F (βt + s • ek)) (βt + s • ek)) =ᶠ[𝓝 0]
      fun _ : ℝ ↦ (0 : ℝ) := by
    have hlim : Tendsto (fun s : ℝ ↦ βt + s • ek) (𝓝 0) (𝓝 βt) := by
      simpa [hpt] using hlin.continuousAt.tendsto
    filter_upwards [hlim.eventually hprops.2] with s hs using hs.2.1
  have hzero := hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
  dsimp only [ek] at hzero
  rw [← hessian00_apply, deriv_partialIntercept_coord_eq_hessian0j k hF.contDiffAt] at hzero
  have hc_eq : c' = -(hessian0j F k β₀t βt / hessian00 F β₀t βt) := by
    field_simp [h00.ne']; linarith
  rwa [hc_eq] at hφ

/-- Local identity $\partial_j \tilde F(\beta) = \partial_j F(\beta_0^\star(\beta), \beta)$ for all
$\beta$ in a neighborhood of $\beta^{(t)}$. -/
theorem eventually_partialCoord_profiledObjective_eq {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    ∀ᶠ β in 𝓝 βt,
      deriv (fun u : ℝ ↦ profiledObjective F (β + u • EuclideanSpace.single j (1 : ℝ))) 0 =
        partialCoord F j (condMinimizer F β) β := by
  have hprops := implicit_condMinimizer_props hF hconv hmin h00
  have hself : condMinimizer F βt = β₀t := condMinimizer_eq_of_isMinOn (hconv βt) hmin
  have hcont_h00 : ContinuousAt (fun β ↦ hessian00 F (condMinimizer F β) β) βt :=
    (continuous_hessian00_prod hF).continuousAt.comp
      (hprops.1.continuousAt.prodMk continuousAt_id)
  have hpos0 : 0 < hessian00 F (condMinimizer F βt) βt := by rwa [hself]
  filter_upwards [hprops.2, hcont_h00.eventually (isOpen_Ioi.mem_nhds hpos0)] with β hβ hβ00
  exact (partialCoord_eq_deriv_profiledObjective j hF hconv hβ.1 hβ00).symm

/-- Directional derivative of the profiled coordinate gradient along coordinate $k$, yielding the
Schur-complement Hessian entry $\tilde H_{jk} = H_{jk} - H_{0j} H_{0k} / H_{00}$ (Equation
`eq-schur`). -/
theorem hasDerivAt_partialCoord_profiledObjective_schurHessian
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j k : Fin p)
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun u : ℝ ↦
        profiledObjective F
          ((βt + s • EuclideanSpace.single k (1 : ℝ)) +
            u • EuclideanSpace.single j (1 : ℝ))) 0)
      (schurHessian (hessian00 F β₀t βt) (hessian0j F j β₀t βt)
        (hessian0j F k β₀t βt) (hessianjk F j k β₀t βt)) 0 := by
  let ek : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single k (1 : ℝ)
  have hΨ_diff : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ partialCoord F j q.1 q.2) (β₀t, βt) :=
    (contDiff_partialCoord_prod j hF).differentiable one_ne_zero (β₀t, βt)
  have hlin : HasDerivAt (fun s : ℝ ↦ βt + s • ek) ek 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add βt
  have hpt : βt + (0 : ℝ) • ek = βt := by simp
  have hφ0 : condMinimizer F (βt + (0 : ℝ) • ek) = β₀t := by
    rw [hpt, condMinimizer_eq_of_isMinOn (hconv βt) hmin]
  have hcomp := hasDerivAt_prod_curve hΨ_diff hφ0 hpt
    (hasDerivAt_condMinimizer_coord k hF hconv hmin h00) hlin
  dsimp only [ek] at hcomp
  have hval : -(hessian0j F k β₀t βt / hessian00 F β₀t βt) *
      deriv (fun t : ℝ ↦ partialCoord F j t βt) β₀t +
      deriv (fun s : ℝ ↦ partialCoord F j β₀t
        (βt + s • EuclideanSpace.single k (1 : ℝ))) (0 : ℝ) =
      schurHessian (hessian00 F β₀t βt) (hessian0j F j β₀t βt)
        (hessian0j F k β₀t βt) (hessianjk F j k β₀t βt) := by
    rw [← hessian0j_apply, ← hessianjk_apply, schurHessian_apply]; ring
  rw [hval] at hcomp
  have hev : (fun s : ℝ ↦ deriv (fun u : ℝ ↦
      profiledObjective F ((βt + s • ek) + u • EuclideanSpace.single j (1 : ℝ))) 0) =ᶠ[𝓝 0]
      fun s : ℝ ↦ partialCoord F j (condMinimizer F (βt + s • ek)) (βt + s • ek) := by
    have hlim : Tendsto (fun s : ℝ ↦ βt + s • ek) (𝓝 0) (𝓝 βt) := by
      simpa [hpt] using hlin.continuousAt.tendsto
    filter_upwards [hlim.eventually (eventually_partialCoord_profiledObjective_eq j hF hconv
      hmin h00)] with s hs using hs
  exact hcomp.congr_of_eventuallyEq hev

/-- Second partial derivative identity $\partial_k \partial_j \tilde F(\beta^{(t)}) =
H_{jk} - H_{0j} H_{0k} / H_{00}$ for the profiled objective (Equation `eq-schur`). -/
theorem deriv_partialCoord_profiledObjective_eq_schurHessian
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j k : Fin p)
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦
      profiledObjective F
        ((βt + s • EuclideanSpace.single k (1 : ℝ)) +
          u • EuclideanSpace.single j (1 : ℝ))) 0) 0 =
      schurHessian (hessian00 F β₀t βt) (hessian0j F j β₀t βt)
        (hessian0j F k β₀t βt) (hessianjk F j k β₀t βt) :=
  (hasDerivAt_partialCoord_profiledObjective_schurHessian j k hF hconv hmin h00).deriv

/-- Diagonal Schur-complement curvature of the profiled objective:
$\partial_j^2 \tilde F(\beta^{(t)}) = H_{jj} - H_{0j}^2 / H_{00}$ (Equation `eq-schur-diag`). -/
theorem deriv_partialCoord_profiledObjective_eq_schurDiag
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j : Fin p)
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt) :
    deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦
      profiledObjective F
        ((βt + s • EuclideanSpace.single j (1 : ℝ)) +
          u • EuclideanSpace.single j (1 : ℝ))) 0) 0 =
      schurDiag (hessian00 F β₀t βt) (hessian0j F j β₀t βt) (hessianDiag F j β₀t βt) := by
  rw [deriv_partialCoord_profiledObjective_eq_schurHessian j j hF hconv hmin h00,
    ← hessianDiag_apply, schurHessian_diag]

/-- Normalized-coupling representation of the profiled diagonal curvature: when $H_{00} > 0$ and
$H_{jj} > 0$, $\partial_j^2 \tilde F(\beta^{(t)}) = H_{jj}(1 - \rho_{0j}^2)$
(Equation `eq-schur-diag`). -/
theorem deriv_partialCoord_profiledObjective_eq_mul_one_sub_sq
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j : Fin p)
    {β₀t : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ β : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun β₀ ↦ F β₀ β))
    (hmin : IsMinOn (fun β₀ ↦ F β₀ βt) Set.univ β₀t)
    (h00 : 0 < hessian00 F β₀t βt)
    (hjj : 0 < hessianDiag F j β₀t βt) :
    deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦
      profiledObjective F
        ((βt + s • EuclideanSpace.single j (1 : ℝ)) +
          u • EuclideanSpace.single j (1 : ℝ))) 0) 0 =
      hessianDiag F j β₀t βt *
        (1 - (normalizedCoupling (hessian00 F β₀t βt) (hessian0j F j β₀t βt)
          (hessianDiag F j β₀t βt)) ^ 2) := by
  rw [deriv_partialCoord_profiledObjective_eq_schurDiag j hF hconv hmin h00,
    schurDiag_eq_mul_one_sub_sq h00 hjj]

end ProfileEquivalence

/-! ### Single-step Newton Taylor identities, quadratic error bound, and proximal perturbation -/

section NewtonAnalysis

variable {p : ℕ}

private lemma abs_sub_deriv_mul_le_half_sq {φ φ' : ℝ → ℝ} {x y L : ℝ}
    (hd : ∀ t ∈ uIcc x y, HasDerivAt φ (φ' t) t)
    (hlip : ∀ t ∈ uIcc x y, |φ' t - φ' x| ≤ L * |t - x|) :
    |φ y - (φ x + φ' x * (y - x))| ≤ (L / 2) * (y - x) ^ 2 := by
  have hupper : ∀ {ψ ψ' : ℝ → ℝ}, (∀ t ∈ uIcc x y, HasDerivAt ψ (ψ' t) t) →
      (∀ t ∈ uIcc x y, |ψ' t - ψ' x| ≤ L * |t - x|) →
      ψ y - (ψ x + ψ' x * (y - x)) ≤ (L / 2) * (y - x) ^ 2 := by
    intro ψ ψ' hdψ hlipψ
    let u : ℝ → ℝ := fun t ↦ ψ t - ψ x - ψ' x * (t - x) - (L / 2) * (t - x) ^ 2
    have hdu : ∀ t ∈ uIcc x y, HasDerivAt u (ψ' t - ψ' x - L * (t - x)) t := fun t ht ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
      have hlin : HasDerivAt (fun s : ℝ ↦ ψ' x * (s - x)) (ψ' x) t := by
        simpa using hsub.const_mul (ψ' x)
      have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * (s - x) ^ 2) (L * (t - x)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2) (2 * (t - x) ^ 1 * 1) t := hsub.pow 2
        have hp' := hp.const_mul (L / 2)
        rwa [show (L / 2) * (2 * (t - x) ^ 1 * 1) = L * (t - x) by ring] at hp'
      exact (((hdψ t ht).sub_const (ψ x)).sub hlin).sub hquad
    have hux : u x = 0 := by simp [u]
    rcases le_total x y with hxy | hyx
    · have hu : uIcc x y = Icc x y := uIcc_of_le hxy
      have hanti : AntitoneOn u (Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc x y)
        (fun t ht ↦ (hdu t (hu.symm ▸ ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdu t (hu.symm ▸ interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Icc x y := interior_subset ht
          rw [(hdu t (hu.symm ▸ ht')).deriv]
          have habs := hlipψ t (hu.symm ▸ ht')
          rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)] at habs
          linarith [le_abs_self (ψ' t - ψ' x)]
      have hle : u y ≤ u x := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
      rw [hux] at hle; dsimp only [u] at hle; linarith
    · have hu : uIcc x y = Icc y x := uIcc_of_ge hyx
      have hmono : MonotoneOn u (Icc y x) := monotoneOn_of_deriv_nonneg (convex_Icc y x)
        (fun t ht ↦ (hdu t (hu.symm ▸ ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdu t (hu.symm ▸ interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Icc y x := interior_subset ht
          rw [(hdu t (hu.symm ▸ ht')).deriv]
          have habs := hlipψ t (hu.symm ▸ ht')
          rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)] at habs
          linarith [neg_le_abs (ψ' t - ψ' x)]
      have hle : u y ≤ u x := hmono ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
      rw [hux] at hle; dsimp only [u] at hle; linarith
  refine abs_le.mpr ⟨?_, hupper hd hlip⟩
  have hneg := hupper (ψ := fun t ↦ -φ t) (ψ' := fun t ↦ -φ' t) (fun t ht ↦ (hd t ht).neg)
    (fun t ht ↦ by
      have h := hlip t ht; rwa [show -φ' t - -φ' x = -(φ' t - φ' x) by ring, abs_neg])
  linarith

/-- Lagrange Taylor identity for the intercept gradient slice $g(t) = \partial_0 F(t, \beta)$
around the current iterate $\beta_0$ at a root $\beta_0^\star$ with $g(\beta_0^\star) = 0$:
there exists $\xi \in \mathrm{uIcc}\ \beta_0\ \beta_0^\star$ such that
$\partial_0 F(\beta_0, \beta) = H_{00}(\beta_0 - \beta_0^\star) -
\frac{1}{2} \partial_0 H_{00}(\xi, \beta) (\beta_0 - \beta_0^\star)^2$. -/
theorem intercept_taylor_lagrange {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ β₀Star : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hg : ∀ t ∈ uIcc β₀ β₀Star, ContDiffAt ℝ 2 (fun s ↦ partialIntercept F s β) t)
    (hroot : partialIntercept F β₀Star β = 0) :
    ∃ ξ ∈ uIcc β₀ β₀Star,
      partialIntercept F β₀ β =
        hessian00 F β₀ β * (β₀ - β₀Star) -
          (1 / 2 : ℝ) * deriv (fun s ↦ hessian00 F s β) ξ * (β₀ - β₀Star) ^ 2 := by
  rcases eq_or_ne β₀ β₀Star with rfl | hne
  · exact ⟨β₀, left_mem_uIcc, by rw [hroot]; ring⟩
  let g : ℝ → ℝ := fun s ↦ partialIntercept F s β
  let g' : ℝ → ℝ := fun s ↦ hessian00 F s β
  let P : ℝ → ℝ := fun t ↦ g β₀Star - g t - g' t * (β₀Star - t)
  let Q : ℝ → ℝ := fun t ↦ (β₀Star - t) ^ 2
  have hdg : ∀ t ∈ uIcc β₀ β₀Star, HasDerivAt g (g' t) t := fun t ht ↦ by
    rw [show g' t = deriv g t from hessian00_apply F t β]
    exact ((hg t ht).differentiableAt two_ne_zero).hasDerivAt
  have hdg' : ∀ t ∈ uIcc β₀ β₀Star, HasDerivAt g' (deriv g' t) t := fun t ht ↦ by
    have hcd1 : ContDiffAt ℝ 1 (deriv g) t := (hg t ht).derivWithin (by norm_num)
    rw [show g' = deriv g by ext s; exact hessian00_apply F s β]
    exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
  have hdP : ∀ t ∈ uIcc β₀ β₀Star, HasDerivAt P (-deriv g' t * (β₀Star - t)) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ β₀Star - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub β₀Star
    have h1 := ((hasDerivAt_const t (g β₀Star)).sub (hdg t ht)).sub ((hdg' t ht).mul hsub)
    rwa [show 0 - g' t - (deriv g' t * (β₀Star - t) + g' t * (-1)) =
      -deriv g' t * (β₀Star - t) by ring] at h1
  have hdQ : ∀ t : ℝ, HasDerivAt Q (-2 * (β₀Star - t)) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ β₀Star - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub β₀Star
    convert hsub.pow 2 using 1; push_cast; ring
  have hPcont : ContinuousOn P (uIcc β₀ β₀Star) :=
    fun t ht ↦ (hdP t ht).continuousAt.continuousWithinAt
  have hQcont : ContinuousOn Q (uIcc β₀ β₀Star) :=
    fun t _ ↦ (hdQ t).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu : uIcc β₀ β₀Star = Icc β₀ β₀Star := uIcc_of_le hlt.le
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope P
      (fun t ↦ -deriv g' t * (β₀Star - t)) hlt (hu ▸ hPcont)
      (fun t ht ↦ hdP t (hu.symm ▸ Ioo_subset_Icc_self ht))
      Q (fun t ↦ -2 * (β₀Star - t)) (hu ▸ hQcont) (fun t _ ↦ hdQ t)
    refine ⟨ξ, hu.symm ▸ Ioo_subset_Icc_self hξ, ?_⟩
    simp only [P, Q, g, g', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, hroot] at hratio
    have hcancel := mul_right_cancel₀ (sub_ne_zero.mpr hξ.2.ne') (by linarith :
      (-2 * (0 - (0 - partialIntercept F β₀ β - hessian00 F β₀ β * (β₀Star - β₀)))) *
        (β₀Star - ξ) = (-deriv (fun s ↦ hessian00 F s β) ξ * (0 - (β₀Star - β₀) ^ 2)) *
        (β₀Star - ξ))
    linarith
  · have hu : uIcc β₀ β₀Star = Icc β₀Star β₀ := uIcc_of_ge hgt.le
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope P
      (fun t ↦ -deriv g' t * (β₀Star - t)) hgt (hu ▸ hPcont)
      (fun t ht ↦ hdP t (hu.symm ▸ Ioo_subset_Icc_self ht))
      Q (fun t ↦ -2 * (β₀Star - t)) (hu ▸ hQcont) (fun t _ ↦ hdQ t)
    refine ⟨ξ, hu.symm ▸ Ioo_subset_Icc_self hξ, ?_⟩
    simp only [P, Q, g, g', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, hroot] at hratio
    have hcancel := mul_right_cancel₀ (sub_ne_zero.mpr hξ.1.ne) (by linarith :
      (-2 * ((0 - partialIntercept F β₀ β - hessian00 F β₀ β * (β₀Star - β₀)) - 0)) *
        (β₀Star - ξ) = (-deriv (fun s ↦ hessian00 F s β) ξ * ((β₀Star - β₀) ^ 2 - 0)) *
        (β₀Star - ξ))
    linarith

/-- Exact single-step Newton iterate error identity: when $H_{00}(\beta_0, \beta) \ne 0$ and
$\partial_0 F(\beta_0^\star, \beta) = 0$, there exists
$\xi \in \mathrm{uIcc}\ \beta_0\ \beta_0^\star$ such that
$|\beta_0^{\mathrm{Newton}} - \beta_0^\star| =
\frac{|\partial_0 H_{00}(\xi, \beta)|}{2 |H_{00}(\beta_0, \beta)|}
(\beta_0 - \beta_0^\star)^2$. -/
theorem abs_newtonInterceptUpdate_sub_eq {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ β₀Star : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hg : ∀ t ∈ uIcc β₀ β₀Star, ContDiffAt ℝ 2 (fun s ↦ partialIntercept F s β) t)
    (hroot : partialIntercept F β₀Star β = 0)
    (h00 : hessian00 F β₀ β ≠ 0) :
    ∃ ξ ∈ uIcc β₀ β₀Star,
      |newtonInterceptUpdate F β₀ β - β₀Star| =
        (|deriv (fun s ↦ hessian00 F s β) ξ| / (2 * |hessian00 F β₀ β|)) *
          (β₀ - β₀Star) ^ 2 := by
  obtain ⟨ξ, hξ, htaylor⟩ := intercept_taylor_lagrange hg hroot
  refine ⟨ξ, hξ, ?_⟩
  have hdiff : newtonInterceptUpdate F β₀ β - β₀Star =
      (deriv (fun s ↦ hessian00 F s β) ξ / (2 * hessian00 F β₀ β)) * (β₀ - β₀Star) ^ 2 := by
    rw [newtonInterceptUpdate_apply, htaylor]; field_simp [h00]; ring
  rw [hdiff, abs_mul, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg (β₀ - β₀Star))]

/-- For an intercept slice with vanishing third partial derivative ($\partial_0 H_{00} \equiv 0$,
such as squared error loss), a single full Newton intercept step reaches $\beta_0^\star$ in one
step. -/
theorem newtonInterceptUpdate_eq_of_third_deriv_zero {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ β₀Star : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hg : ∀ t ∈ uIcc β₀ β₀Star, ContDiffAt ℝ 2 (fun s ↦ partialIntercept F s β) t)
    (hroot : partialIntercept F β₀Star β = 0)
    (h00 : hessian00 F β₀ β ≠ 0)
    (hthird : ∀ t ∈ uIcc β₀ β₀Star, deriv (fun s ↦ hessian00 F s β) t = 0) :
    newtonInterceptUpdate F β₀ β = β₀Star := by
  obtain ⟨ξ, hξ, herr⟩ := abs_newtonInterceptUpdate_sub_eq hg hroot h00
  rwa [hthird ξ hξ, abs_zero, zero_div, zero_mul, abs_eq_zero, sub_eq_zero] at herr

/-- Mean-value lower bound $m |\beta_0 - \beta_0^\star| \le |\partial_0 F(\beta_0, \beta)|$ when
$H_{00}(t, \beta) \ge m > 0$ along the segment between $\beta_0$ and $\beta_0^\star$. -/
theorem mul_abs_sub_le_abs_partialIntercept {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ β₀Star m : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hg : ∀ t ∈ uIcc β₀ β₀Star, DifferentiableAt ℝ (fun s ↦ partialIntercept F s β) t)
    (hroot : partialIntercept F β₀Star β = 0)
    (hm_le : ∀ t ∈ uIcc β₀ β₀Star, m ≤ hessian00 F t β) :
    m * |β₀ - β₀Star| ≤ |partialIntercept F β₀ β| := by
  rcases lt_trichotomy β₀ β₀Star with hlt | rfl | hgt
  · have hu : uIcc β₀ β₀Star = Icc β₀ β₀Star := uIcc_of_le hlt.le
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s ↦ partialIntercept F s β) hlt
      (fun t ht ↦ (hg t (hu.symm ▸ ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (hu.symm ▸ Ioo_subset_Icc_self ht)).differentiableWithinAt)
    have hmc : m ≤ hessian00 F c β := hm_le c (hu.symm ▸ Ioo_subset_Icc_self hc)
    rw [hessian00_apply, hslope, hroot, zero_sub, le_div_iff₀ (sub_pos.mpr hlt)] at hmc
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]; exact hmc.trans (neg_le_abs _)
  · rw [hroot]; simp
  · have hu : uIcc β₀ β₀Star = Icc β₀Star β₀ := uIcc_of_ge hgt.le
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun s ↦ partialIntercept F s β) hgt
      (fun t ht ↦ (hg t (hu.symm ▸ ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (hu.symm ▸ Ioo_subset_Icc_self ht)).differentiableWithinAt)
    have hmc : m ≤ hessian00 F c β := hm_le c (hu.symm ▸ Ioo_subset_Icc_self hc)
    rw [hessian00_apply, hslope, hroot, sub_zero, le_div_iff₀ (sub_pos.mpr hgt)] at hmc
    rw [abs_of_pos (sub_pos.mpr hgt)]; exact hmc.trans (le_abs_self _)

/-- Local quadratic Newton intercept error bound in terms of the current intercept gradient:
when $H_{00}(t, \beta) \ge m > 0$ and $|\partial_0 H_{00}(t, \beta)| \le M$ between $\beta_0$ and
$\beta_0^\star$, $|\beta_0^{\mathrm{Newton}} - \beta_0^\star| \le
\frac{M}{2 m^3} |\partial_0 F(\beta_0, \beta)|^2$. -/
theorem abs_newtonInterceptUpdate_sub_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {β₀ β₀Star m M : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hg : ∀ t ∈ uIcc β₀ β₀Star, ContDiffAt ℝ 2 (fun s ↦ partialIntercept F s β) t)
    (hroot : partialIntercept F β₀Star β = 0)
    (hm : 0 < m)
    (hm_le : ∀ t ∈ uIcc β₀ β₀Star, m ≤ hessian00 F t β)
    (hM_le : ∀ t ∈ uIcc β₀ β₀Star, |deriv (fun s ↦ hessian00 F s β) t| ≤ M) :
    |newtonInterceptUpdate F β₀ β - β₀Star| ≤
      (M / (2 * m ^ 3)) * |partialIntercept F β₀ β| ^ 2 := by
  have h00_pos : 0 < hessian00 F β₀ β := hm.trans_le (hm_le β₀ left_mem_uIcc)
  obtain ⟨ξ, hξ, herr⟩ := abs_newtonInterceptUpdate_sub_eq hg hroot h00_pos.ne'
  have hmvt := mul_abs_sub_le_abs_partialIntercept
    (fun t ht ↦ (hg t ht).differentiableAt two_ne_zero) hroot hm_le
  have herr_le : |β₀ - β₀Star| ≤ |partialIntercept F β₀ β| / m :=
    (le_div_iff₀ hm).mpr (by linarith)
  have hsq_le : (β₀ - β₀Star) ^ 2 ≤ (|partialIntercept F β₀ β| / m) ^ 2 := by
    rw [← sq_abs (β₀ - β₀Star)]
    exact sq_le_sq' (by linarith [abs_nonneg (β₀ - β₀Star)]) herr_le
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM_le ξ hξ)
  have hcoef_le :
      |deriv (fun s ↦ hessian00 F s β) ξ| / (2 * |hessian00 F β₀ β|) ≤ M / (2 * m) := by
    rw [abs_of_pos h00_pos]
    exact (div_le_div_of_nonneg_right (hM_le ξ hξ) (by positivity)).trans
      (div_le_div_of_nonneg_left hM_nonneg (by positivity)
        (by linarith [hm_le β₀ left_mem_uIcc]))
  calc
    |newtonInterceptUpdate F β₀ β - β₀Star|
        = (|deriv (fun s ↦ hessian00 F s β) ξ| / (2 * |hessian00 F β₀ β|)) *
            (β₀ - β₀Star) ^ 2 := herr
    _ ≤ (M / (2 * m)) * (|partialIntercept F β₀ β| / m) ^ 2 :=
        mul_le_mul hcoef_le hsq_le (sq_nonneg _) (div_nonneg hM_nonneg (by positivity))
    _ = (M / (2 * m ^ 3)) * |partialIntercept F β₀ β| ^ 2 := by field_simp [hm.ne']

/-- Coupling expansion of the coordinate gradient after a Newton intercept step around a
conditional minimizer $\beta_0^\star$: when $t \mapsto H_{0j}(t, \beta)$ is $L$-Lipschitz between
$\beta_0^\star$ and $\beta_0^{\mathrm{Newton}}$, the coordinate gradient differs from the profiled
gradient $\partial_j \tilde F(\beta)$ by $H_{0j}(\beta_0^\star, \beta) r_0 + O(r_0^2)$ where
$r_0 = \beta_0^{\mathrm{Newton}} - \beta_0^\star$. -/
theorem abs_partialCoord_newton_sub_profiled_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ β₀Star L : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ b : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun t ↦ F t b))
    (hmin : IsMinOn (fun t ↦ F t β) Set.univ β₀Star)
    (h00Star : 0 < hessian00 F β₀Star β)
    (hd : ∀ t ∈ uIcc β₀Star (newtonInterceptUpdate F β₀ β),
      DifferentiableAt ℝ (fun s ↦ partialCoord F j s β) t)
    (hlip : ∀ t ∈ uIcc β₀Star (newtonInterceptUpdate F β₀ β),
      |hessian0j F j t β - hessian0j F j β₀Star β| ≤ L * |t - β₀Star|) :
    |partialCoord F j (newtonInterceptUpdate F β₀ β) β -
        (deriv (fun s : ℝ ↦ profiledObjective F (β + s • EuclideanSpace.single j (1 : ℝ))) 0 +
          hessian0j F j β₀Star β * (newtonInterceptUpdate F β₀ β - β₀Star))| ≤
      (L / 2) * (newtonInterceptUpdate F β₀ β - β₀Star) ^ 2 := by
  rw [← partialCoord_eq_deriv_profiledObjective j hF hconv hmin h00Star]
  exact abs_sub_deriv_mul_le_half_sq
    (fun t ht ↦ by rw [hessian0j_apply]; exact (hd t ht).hasDerivAt) hlip

/-- Nonexpansive proximal coordinate perturbation bound: for any proper closed convex penalty
$\varphi : \mathbb{R} \to \mathrm{EReal}$ and positive step size $\gamma > 0$, perturbing the
coordinate gradient from $g_{\mathrm{prof}}$ to $g_{\mathrm{prof}} + b_j$ changes the proximal
step displacement by at most $\gamma |b_j|$. -/
theorem abs_coordProxDisp_add_sub_le {φ : ℝ → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {γ : ℝ≥0} (hγ : 0 < γ) (βj gProf bj : ℝ) :
    |coordProxDisp φ γ βj (gProf + bj) - coordProxDisp φ γ βj gProf| ≤ (γ : ℝ) * |bj| := by
  have hdist := (TauCeti.lipschitzWith_proximalMap hφ hconv hlsc hγ).dist_le_mul
    (βj - (γ : ℝ) * (gProf + bj)) (βj - (γ : ℝ) * gProf)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
  have hsub1 : coordProxDisp φ γ βj (gProf + bj) - coordProxDisp φ γ βj gProf =
      TauCeti.proximalMap φ γ (βj - (γ : ℝ) * (gProf + bj)) -
        TauCeti.proximalMap φ γ (βj - (γ : ℝ) * gProf) := by
    simp only [coordProxDisp_apply, coordProxUpdate_apply]; ring
  rw [hsub1]
  rwa [show (βj - (γ : ℝ) * (gProf + bj)) - (βj - (γ : ℝ) * gProf) = -((γ : ℝ) * bj) by ring,
    abs_neg, abs_mul, abs_of_nonneg (NNReal.coe_nonneg γ)] at hdist

/-- Proximal coordinate step perturbation bound at positive curvature $h_j > 0$
(step size $\gamma = h_j^{-1}$): $|d_j^{\mathrm{N}} - d_j^{\mathrm{prof}}| \le |b_j| / h_j$. -/
theorem abs_coordProxDisp_add_sub_le_div {φ : ℝ → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {hj : ℝ} (hhj : 0 < hj) (βj gProf bj : ℝ) :
    |coordProxDisp φ ⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ βj (gProf + bj) -
        coordProxDisp φ ⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ βj gProf| ≤
      |bj| / hj := by
  have h := abs_coordProxDisp_add_sub_le hφ hconv hlsc
    (show 0 < (⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ : ℝ≥0) from inv_pos.mpr hhj) βj gProf bj
  change |coordProxDisp φ ⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ βj (gProf + bj) -
      coordProxDisp φ ⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ βj gProf| ≤ hj⁻¹ * |bj| at h
  rwa [mul_comm, ← div_eq_mul_inv] at h

/-- Combined Newton-coupling coordinate gradient error bound (Equations `eq-newton-error` and
`eq-newton-coupling`): under $H_{00}(t, \beta) \ge m > 0$, $|\partial_0 H_{00}(t, \beta)| \le M$
between $\beta_0$ and $\beta_0^\star$, and $L$-Lipschitz cross-Hessian $H_{0j}(\cdot, \beta)$
between $\beta_0^\star$ and $\beta_0^{\mathrm{Newton}}$, the post-Newton coordinate gradient
differs from the profiled gradient $\partial_j \tilde F(\beta)$ by $O(|\partial_0 F|^2)$ plus a
quartic remainder $O(|\partial_0 F|^4)$. -/
theorem abs_partialCoord_newton_sub_profiled_grad_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ β₀Star m M L : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ b : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun t ↦ F t b))
    (hmin : IsMinOn (fun t ↦ F t β) Set.univ β₀Star)
    (hg : ∀ t ∈ uIcc β₀ β₀Star, ContDiffAt ℝ 2 (fun s ↦ partialIntercept F s β) t)
    (hm : 0 < m)
    (hm_le : ∀ t ∈ uIcc β₀ β₀Star, m ≤ hessian00 F t β)
    (hM_le : ∀ t ∈ uIcc β₀ β₀Star, |deriv (fun s ↦ hessian00 F s β) t| ≤ M)
    (hL : 0 ≤ L)
    (hlip : ∀ t ∈ uIcc β₀Star (newtonInterceptUpdate F β₀ β),
      |hessian0j F j t β - hessian0j F j β₀Star β| ≤ L * |t - β₀Star|) :
    |partialCoord F j (newtonInterceptUpdate F β₀ β) β -
        deriv (fun s : ℝ ↦ profiledObjective F (β + s • EuclideanSpace.single j (1 : ℝ))) 0| ≤
      (|hessian0j F j β₀Star β| * M / (2 * m ^ 3)) * |partialIntercept F β₀ β| ^ 2 +
        (L * M ^ 2 / (8 * m ^ 6)) * |partialIntercept F β₀ β| ^ 4 := by
  have hroot : partialIntercept F β₀Star β = 0 := partialIntercept_eq_zero_of_isMinOn hmin
  have h00Star : 0 < hessian00 F β₀Star β := hm.trans_le (hm_le β₀Star right_mem_uIcc)
  have hd : ∀ t ∈ uIcc β₀Star (newtonInterceptUpdate F β₀ β),
      DifferentiableAt ℝ (fun s ↦ partialCoord F j s β) t := fun t _ ↦ by
    have hcd := (contDiff_partialCoord_prod j hF).differentiable one_ne_zero (t, β)
    have hemb : HasDerivAt (fun s : ℝ ↦ (s, β)) (1, (0 : EuclideanSpace ℝ (Fin p))) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t β)
    exact (show HasDerivAt (fun s ↦ partialCoord F j s β) _ t by
      simpa [Function.comp_def] using hcd.hasFDerivAt.comp_hasDerivAt t hemb).differentiableAt
  have hr₀ := abs_newtonInterceptUpdate_sub_le hg hroot hm hm_le hM_le
  have hcoup := abs_partialCoord_newton_sub_profiled_le j hF hconv hmin h00Star hd hlip
  set r₀ := newtonInterceptUpdate F β₀ β - β₀Star
  set B := (M / (2 * m ^ 3)) * |partialIntercept F β₀ β| ^ 2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM_le β₀ left_mem_uIcc)
  have hB0 : 0 ≤ B := by positivity
  have hr₀_sq : r₀ ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs r₀]; exact sq_le_sq' (by linarith [abs_nonneg r₀]) hr₀
  set gProf := deriv (fun s : ℝ ↦ profiledObjective F (β + s • EuclideanSpace.single j (1 : ℝ))) 0
  have htri : |partialCoord F j (newtonInterceptUpdate F β₀ β) β - gProf| ≤
      |partialCoord F j (newtonInterceptUpdate F β₀ β) β -
          (gProf + hessian0j F j β₀Star β * r₀)| + |hessian0j F j β₀Star β| * |r₀| := by
    have hsplit : partialCoord F j (newtonInterceptUpdate F β₀ β) β - gProf =
        (partialCoord F j (newtonInterceptUpdate F β₀ β) β -
          (gProf + hessian0j F j β₀Star β * r₀)) + hessian0j F j β₀Star β * r₀ := by ring
    rw [hsplit, ← abs_mul]; exact abs_add_le _ _
  have h1 : |hessian0j F j β₀Star β| * |r₀| ≤ |hessian0j F j β₀Star β| * B :=
    mul_le_mul_of_nonneg_left hr₀ (abs_nonneg _)
  have h2 : (L / 2) * r₀ ^ 2 ≤ (L / 2) * B ^ 2 := mul_le_mul_of_nonneg_left hr₀_sq (by positivity)
  have hcomb : |hessian0j F j β₀Star β| * B + (L / 2) * B ^ 2 =
      (|hessian0j F j β₀Star β| * M / (2 * m ^ 3)) * |partialIntercept F β₀ β| ^ 2 +
        (L * M ^ 2 / (8 * m ^ 6)) * |partialIntercept F β₀ β| ^ 4 := by
    dsimp only [B]; field_simp [hm.ne']; ring
  linarith

/-- Combined Newton-coupling and proximal coordinate perturbation bound (Equations
`eq-newton-error`, `eq-newton-coupling`, and `eq-newton-good-enough`): at positive coordinate
curvature $h_j > 0$ ($\gamma = h_j^{-1}$), replacing exact intercept optimization by one full
Newton intercept step perturbs the composite proximal coordinate displacement by at most
$O(|\partial_0 F|^2) / h_j$. -/
theorem abs_coordProxDisp_newton_sub_profiled_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {φ : ℝ → EReal} (hφ : TauCeti.IsProper φ) (hφ_conv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (j : Fin p) {hj β₀ β₀Star m M L : ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (hhj : 0 < hj)
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hconv : ∀ b : EuclideanSpace ℝ (Fin p), StrictConvexOn ℝ Set.univ (fun t ↦ F t b))
    (hmin : IsMinOn (fun t ↦ F t β) Set.univ β₀Star)
    (hg : ∀ t ∈ uIcc β₀ β₀Star, ContDiffAt ℝ 2 (fun s ↦ partialIntercept F s β) t)
    (hm : 0 < m)
    (hm_le : ∀ t ∈ uIcc β₀ β₀Star, m ≤ hessian00 F t β)
    (hM_le : ∀ t ∈ uIcc β₀ β₀Star, |deriv (fun s ↦ hessian00 F s β) t| ≤ M)
    (hL : 0 ≤ L)
    (hlip : ∀ t ∈ uIcc β₀Star (newtonInterceptUpdate F β₀ β),
      |hessian0j F j t β - hessian0j F j β₀Star β| ≤ L * |t - β₀Star|) :
    |coordProxDisp φ ⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ (β j)
          (partialCoord F j (newtonInterceptUpdate F β₀ β) β) -
        coordProxDisp φ ⟨hj⁻¹, inv_nonneg.mpr hhj.le⟩ (β j)
          (deriv (fun s : ℝ ↦
            profiledObjective F (β + s • EuclideanSpace.single j (1 : ℝ))) 0)| ≤
      ((|hessian0j F j β₀Star β| * M / (2 * m ^ 3)) * |partialIntercept F β₀ β| ^ 2 +
        (L * M ^ 2 / (8 * m ^ 6)) * |partialIntercept F β₀ β| ^ 4) / hj := by
  set gProf := deriv (fun s : ℝ ↦ profiledObjective F (β + s • EuclideanSpace.single j (1 : ℝ))) 0
  set gNewt := partialCoord F j (newtonInterceptUpdate F β₀ β) β
  have hprox := abs_coordProxDisp_add_sub_le_div hφ hφ_conv hlsc hhj (β j) gProf (gNewt - gProf)
  rw [add_sub_cancel] at hprox
  exact hprox.trans (div_le_div_of_nonneg_right
    (abs_partialCoord_newton_sub_profiled_grad_le j hF hconv hmin hg hm hm_le hM_le hL hlip)
    hhj.le)

/-- Damped Newton intercept error decomposition: for step fraction $\alpha$, current error
$e_0 = \beta_0 - \beta_0^\star$, and full-step Newton residual
$r_0 = \beta_0^{\mathrm{Newton}} - \beta_0^\star$, the damped update satisfies
$\beta_0^+ - \beta_0^\star = (1 - \alpha) e_0 + \alpha r_0$. -/
theorem dampedNewtonInterceptUpdate_sub_eq (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (α β₀ β₀Star : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    dampedNewtonInterceptUpdate F α β₀ β - β₀Star =
      (1 - α) * (β₀ - β₀Star) + α * (newtonInterceptUpdate F β₀ β - β₀Star) := by
  rw [dampedNewtonInterceptUpdate_apply, newtonInterceptUpdate_apply]; ring

end NewtonAnalysis

/-! ### Gradient response, Schur-coupling residual, and within-pass intercept drift -/

section GradientResidualAndDrift

variable {p : ℕ}

/-- Local Schur-corrected coordinate gradient target
$\partial_j F(\beta_0, \beta) - \frac{H_{0j}(\beta_0, \beta)}{H_{00}(\beta_0, \beta)}
\partial_0 F(\beta_0, \beta)$ predicted at first order by a full Newton intercept step. -/
noncomputable def schurGradTarget (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  partialCoord F j β₀ β - (hessian0j F j β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β

theorem schurGradTarget_def (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p) :
    schurGradTarget F j = fun β₀ β ↦
      partialCoord F j β₀ β - (hessian0j F j β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β :=
  (rfl)

@[simp]
theorem schurGradTarget_apply (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (j : Fin p)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    schurGradTarget F j β₀ β =
      partialCoord F j β₀ β - (hessian0j F j β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β :=
  (rfl)

/-- First-order coordinate gradient response for a differentiable coordinate gradient slice: as
the intercept displacement $d_0$ tends to $0$, the remainder
$\partial_j F(\beta_0 + d_0, \beta) - (\partial_j F(\beta_0, \beta) + H_{0j}(\beta_0, \beta) d_0)$
is $o(d_0)$. -/
theorem partialCoord_add_sub_isLittleO {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : DifferentiableAt ℝ (fun t ↦ partialCoord F j t β) β₀) :
    Asymptotics.IsLittleO (𝓝 0)
      (fun d₀ : ℝ ↦
        partialCoord F j (β₀ + d₀) β - (partialCoord F j β₀ β + hessian0j F j β₀ β * d₀))
      (fun d₀ : ℝ ↦ d₀) := by
  have hderiv : HasDerivAt (fun t ↦ partialCoord F j t β) (hessian0j F j β₀ β) β₀ := by
    rw [hessian0j_apply]; exact hd.hasDerivAt
  have heq : (fun d₀ : ℝ ↦ partialCoord F j (β₀ + d₀) β -
      (partialCoord F j β₀ β + hessian0j F j β₀ β * d₀)) =
      fun d₀ : ℝ ↦ partialCoord F j (β₀ + d₀) β - partialCoord F j β₀ β -
        d₀ • hessian0j F j β₀ β := by
    ext d₀; simp only [smul_eq_mul]; ring
  rw [heq]; exact hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv

/-- Coordinate gradient expansion after an intercept gradient step
$\beta_0 \mapsto \beta_0 - \alpha \, \partial_0 F(\beta_0, \beta)$ with locally $L$-Lipschitz
cross-Hessian $t \mapsto H_{0j}(t, \beta)$:
$|\partial_j F(\beta_0 - \alpha \partial_0 F, \beta) - (\partial_j F(\beta_0, \beta) -
\alpha H_{0j} \partial_0 F)| \le \frac{L}{2} (\alpha \partial_0 F)^2$. -/
theorem abs_partialCoord_intercept_step_sub_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {α β₀ L : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : ∀ t ∈ uIcc β₀ (β₀ - α * partialIntercept F β₀ β),
      DifferentiableAt ℝ (fun s ↦ partialCoord F j s β) t)
    (hlip : ∀ t ∈ uIcc β₀ (β₀ - α * partialIntercept F β₀ β),
      |hessian0j F j t β - hessian0j F j β₀ β| ≤ L * |t - β₀|) :
    |partialCoord F j (β₀ - α * partialIntercept F β₀ β) β -
        (partialCoord F j β₀ β - α * hessian0j F j β₀ β * partialIntercept F β₀ β)| ≤
      (L / 2) * (α * partialIntercept F β₀ β) ^ 2 := by
  have h := abs_sub_deriv_mul_le_half_sq
    (φ := fun s ↦ partialCoord F j s β) (φ' := fun s ↦ hessian0j F j s β)
    (x := β₀) (y := β₀ - α * partialIntercept F β₀ β) (L := L)
    (fun t ht ↦ by rw [hessian0j_apply]; exact (hd t ht).hasDerivAt) hlip
  have hdisp : (β₀ - α * partialIntercept F β₀ β) - β₀ = -(α * partialIntercept F β₀ β) := by ring
  have hlin : partialCoord F j β₀ β +
      hessian0j F j β₀ β * ((β₀ - α * partialIntercept F β₀ β) - β₀) =
      partialCoord F j β₀ β - α * hessian0j F j β₀ β * partialIntercept F β₀ β := by ring
  rwa [hlin, hdisp, neg_sq] at h

/-- When the cross-Hessian $t \mapsto H_{0j}(t, \beta)$ is constant (affine coordinate gradient,
as in a quadratic objective), the intercept-step gradient expansion has zero remainder. -/
theorem partialCoord_intercept_step_eq_of_const_hessian0j {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {α β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hd : ∀ t ∈ uIcc β₀ (β₀ - α * partialIntercept F β₀ β),
      DifferentiableAt ℝ (fun s ↦ partialCoord F j s β) t)
    (hconst : ∀ t ∈ uIcc β₀ (β₀ - α * partialIntercept F β₀ β),
      hessian0j F j t β = hessian0j F j β₀ β) :
    partialCoord F j (β₀ - α * partialIntercept F β₀ β) β =
      partialCoord F j β₀ β - α * hessian0j F j β₀ β * partialIntercept F β₀ β := by
  have h := abs_partialCoord_intercept_step_sub_le j (L := 0) hd fun t ht ↦ by
    rw [hconst t ht, sub_self]; simp
  rwa [zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at h

/-- Algebraic decomposition of the gradient-strategy leading-order coordinate gradient into the
local Schur target plus the unapplied coupling residual
$(1 - H_{00}/L_0) (H_{0j}/H_{00}) \partial_0 F$, where $H_{00}/L_0 \in (0, 1]$ when
$0 < H_{00} \le L_0$. -/
theorem grad_step_leading_order_eq_schurGradTarget {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {L₀ β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (h00 : hessian00 F β₀ β ≠ 0) :
    partialCoord F j β₀ β - L₀⁻¹ * hessian0j F j β₀ β * partialIntercept F β₀ β =
      schurGradTarget F j β₀ β +
        (1 - hessian00 F β₀ β / L₀) *
          ((hessian0j F j β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β) := by
  rw [schurGradTarget_apply]; field_simp [h00]; ring

/-- Gradient-strategy coordinate residual bound relative to the local Schur-corrected target:
after $\beta_0^+ = \beta_0 - L_0^{-1} \partial_0 F(\beta_0, \beta)$ with
$H_{00}(\beta_0, \beta) \ne 0$ and $L$-Lipschitz $t \mapsto H_{0j}(t, \beta)$, the resulting
coordinate gradient differs from
$\mathrm{schurGradTarget} + (1 - H_{00}/L_0)(H_{0j}/H_{00})\partial_0 F$ by at most
$\frac{L}{2} (\partial_0 F / L_0)^2$. -/
theorem abs_partialCoord_gradientInterceptUpdate_sub_schurGradTarget_le
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j : Fin p) {L₀ β₀ L : ℝ}
    {β : EuclideanSpace ℝ (Fin p)}
    (h00 : hessian00 F β₀ β ≠ 0)
    (hd : ∀ t ∈ uIcc β₀ (gradientInterceptUpdate F L₀ β₀ β),
      DifferentiableAt ℝ (fun s ↦ partialCoord F j s β) t)
    (hlip : ∀ t ∈ uIcc β₀ (gradientInterceptUpdate F L₀ β₀ β),
      |hessian0j F j t β - hessian0j F j β₀ β| ≤ L * |t - β₀|) :
    |partialCoord F j (gradientInterceptUpdate F L₀ β₀ β) β -
        (schurGradTarget F j β₀ β +
           (1 - hessian00 F β₀ β / L₀) *
             ((hessian0j F j β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β))| ≤
      (L / 2) * (partialIntercept F β₀ β / L₀) ^ 2 := by
  have hstep : gradientInterceptUpdate F L₀ β₀ β = β₀ - L₀⁻¹ * partialIntercept F β₀ β := by
    rw [gradientInterceptUpdate_apply, div_eq_inv_mul]
  rw [← grad_step_leading_order_eq_schurGradTarget j h00, hstep]
  convert abs_partialCoord_intercept_step_sub_le j (α := L₀⁻¹) (hstep ▸ hd) (hstep ▸ hlip) using 2
  ring

/-- Exact gradient-strategy residual identity in a frozen quadratic ($t \mapsto H_{0j}(t, \beta)$
constant): the remainder vanishes identically and the coordinate gradient equals the Schur target
plus $(1 - H_{00}/L_0)(H_{0j}/H_{00})\partial_0 F$. -/
theorem partialCoord_gradientInterceptUpdate_eq_of_const_hessian0j
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} (j : Fin p) {L₀ β₀ : ℝ}
    {β : EuclideanSpace ℝ (Fin p)}
    (h00 : hessian00 F β₀ β ≠ 0)
    (hd : ∀ t ∈ uIcc β₀ (gradientInterceptUpdate F L₀ β₀ β),
      DifferentiableAt ℝ (fun s ↦ partialCoord F j s β) t)
    (hconst : ∀ t ∈ uIcc β₀ (gradientInterceptUpdate F L₀ β₀ β),
      hessian0j F j t β = hessian0j F j β₀ β) :
    partialCoord F j (gradientInterceptUpdate F L₀ β₀ β) β =
      schurGradTarget F j β₀ β +
        (1 - hessian00 F β₀ β / L₀) *
          ((hessian0j F j β₀ β / hessian00 F β₀ β) * partialIntercept F β₀ β) := by
  have h := abs_partialCoord_gradientInterceptUpdate_sub_schurGradTarget_le j (L := 0) h00 hd
    fun t ht ↦ by rw [hconst t ht, sub_self]; simp
  rwa [zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at h

/-- Within-pass intercept gradient drift after a single coordinate step
$\beta^{(t)} \mapsto \beta^{(t)} + \delta_j e_j$ starting at a stationary intercept
$\partial_0 F(\beta_0^{(t)}, \beta^{(t)}) = 0$, expressed in terms of the directional derivative
of $\partial_0 F$ along $e_j$. -/
theorem abs_partialIntercept_coord_step_sub_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀t δj L : ℝ} {βt : EuclideanSpace ℝ (Fin p)} {h' : ℝ → ℝ}
    (hstat : partialIntercept F β₀t βt = 0)
    (hd : ∀ s ∈ uIcc 0 δj,
      HasDerivAt (fun t : ℝ ↦ partialIntercept F β₀t (βt + t • EuclideanSpace.single j (1 : ℝ)))
        (h' s) s)
    (hlip : ∀ s ∈ uIcc 0 δj, |h' s - h' 0| ≤ L * |s|) :
    |partialIntercept F β₀t (βt + δj • EuclideanSpace.single j (1 : ℝ)) - h' 0 * δj| ≤
      (L / 2) * δj ^ 2 := by
  have h := abs_sub_deriv_mul_le_half_sq
    (φ := fun t : ℝ ↦ partialIntercept F β₀t (βt + t • EuclideanSpace.single j (1 : ℝ)))
    (φ' := h') (x := 0) (y := δj) (L := L) hd (by simpa [sub_zero] using hlip)
  have h0 : βt + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = βt := by simp
  rwa [h0, hstat, zero_add, sub_zero] at h

/-- Within-pass intercept drift for a $C^2$ objective starting at
$\partial_0 F(\beta_0^{(t)}, \beta^{(t)}) = 0$: by Schwarz symmetry,
$|\partial_0 F(\beta_0^{(t)}, \beta^{(t)} + \delta_j e_j) - H_{0j}(\beta_0^{(t)}, \beta^{(t)})
\delta_j| \le \frac{L}{2} \delta_j^2$ whenever
$s \mapsto H_{0j}(\beta_0^{(t)}, \beta^{(t)} + s e_j)$ is $L$-Lipschitz on
$\mathrm{uIcc}\ 0\ \delta_j$. -/
theorem abs_partialIntercept_coord_step_sub_hessian0j_le {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀t δj L : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hF : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ F q.1 q.2))
    (hstat : partialIntercept F β₀t βt = 0)
    (hlip : ∀ s ∈ uIcc 0 δj,
      |hessian0j F j β₀t (βt + s • EuclideanSpace.single j (1 : ℝ)) - hessian0j F j β₀t βt| ≤
        L * |s|) :
    |partialIntercept F β₀t (βt + δj • EuclideanSpace.single j (1 : ℝ)) -
        hessian0j F j β₀t βt * δj| ≤
      (L / 2) * δj ^ 2 := by
  let ej : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j (1 : ℝ)
  have hd : ∀ s ∈ uIcc 0 δj,
      HasDerivAt (fun t : ℝ ↦ partialIntercept F β₀t (βt + t • ej))
        (hessian0j F j β₀t (βt + s • ej)) s := fun s _ ↦ by
    have hshift : HasDerivAt (fun u : ℝ ↦ partialIntercept F β₀t ((βt + s • ej) + u • ej))
        (hessian0j F j β₀t (βt + s • ej)) (s - s) := by
      rw [sub_self]; exact hasDerivAt_partialIntercept_coord_hessian0j j hF.contDiffAt
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ partialIntercept F β₀t ((βt + s • ej) + (t - s) • ej))
        (hessian0j F j β₀t (βt + s • ej) * 1) s :=
      HasDerivAt.comp (h := fun t : ℝ ↦ t - s) s hshift ((hasDerivAt_id s).sub_const s)
    have hcongr : (fun t : ℝ ↦ partialIntercept F β₀t ((βt + s • ej) + (t - s) • ej)) =
        fun t : ℝ ↦ partialIntercept F β₀t (βt + t • ej) := by
      ext t; congr 1; rw [add_assoc, ← add_smul, add_sub_cancel]
    rwa [hcongr, mul_one] at hcomp
  have h0 : βt + (0 : ℝ) • ej = βt := by simp
  have hlip' : ∀ s ∈ uIcc 0 δj,
      |hessian0j F j β₀t (βt + s • ej) - hessian0j F j β₀t (βt + (0 : ℝ) • ej)| ≤ L * |s| := by
    rw [h0]; exact hlip
  have h := abs_partialIntercept_coord_step_sub_le j hstat hd hlip'
  rwa [h0] at h

/-- Whenever a coordinate update $\beta^{(t)} \mapsto \beta^{(t)} + \delta_j e_j$ produces a
nonzero intercept gradient $\partial_0 F(\beta_0^{(t)}, \beta^{(t)} + \delta_j e_j) \ne 0$, the
previous intercept $\beta_0^{(t)}$ is no longer a conditional minimizer. -/
theorem not_isMinOn_after_coord_step_of_drift_ne_zero {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (j : Fin p) {β₀t δj : ℝ} {βt : EuclideanSpace ℝ (Fin p)}
    (hdrift : partialIntercept F β₀t (βt + δj • EuclideanSpace.single j (1 : ℝ)) ≠ 0) :
    ¬ IsMinOn (fun β₀ ↦ F β₀ (βt + δj • EuclideanSpace.single j (1 : ℝ))) Set.univ β₀t :=
  fun hmin ↦ hdrift (partialIntercept_eq_zero_of_isMinOn hmin)

end GradientResidualAndDrift

end Papers.arxiv_2610_18043

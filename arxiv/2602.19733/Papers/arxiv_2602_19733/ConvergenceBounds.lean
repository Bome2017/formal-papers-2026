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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2602_19733.FixedPointIFT

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Non-Asymptotic Derivative Convergence Bounds and Forward/Reverse AD Duality

This module formalizes the automatic differentiation chain-rule identities, forward/reverse mode
duality, and non-asymptotic derivative error bounds from Sections 2–4 and Appendix A of
`arXiv:2602.19733v1` (*Understanding the Curse of Unrolling*), proved under standard Lean axioms:

1. **Existential Banach–IFT theorem** (`thm:BFPT:IFT`, `main.tex:163-180`):
   `exists_fixedPointMap_of_isC1ContractionMap` and
   `exists_fixedPointMap_with_rate_of_isC1ContractionMap`.
2. **Smoothness and forward-mode AD exactness** (`main.tex:103-106, 186-196`):
   `contDiff_fpiIter`, `hasFDerivAt_fpiIter`, and `fderiv_fpiIter_eq_fwdJac`.
3. **Forward-mode vs reverse-mode AD chain-rule duality** (`rem:fwAD:bwAD:equivalence`,
   `main.tex:201-211, 233-235, 345-347`): `fwdJacLate_eq_revJacPrm_add_comp` and its
   specializations when `Xdot₀ u = 0` or `x₀` is constant.
4. **Scalar non-asymptotic recursion bounds** (`lem:AD:conv`, `main.tex:240-253, 449-452`):
   `ad_err_bound_sum` and `ad_err_bound_linear`.
5. **Fixed-point Jacobian bound and iterate Jacobian mismatch** (`lem:FixMap:Derivative:Bound`,
   `main.tex:266-278, 454-457`): `isInvertible_id_sub_partialFDerivX_fixedPointMap`,
   `norm_fderiv_fixedPointMap_le`, `fderiv_fixedPointMap_fixed_eq`, and
   `norm_iterJacobian_mismatch_le`.
6. **Non-asymptotic and asymptotic AD convergence** (`thm:AD:conv`, `thm:AD:conv:Late:Start`,
   `main.tex:281-287, 351-357, 459-493`): `fwdErrLate_succ_le`, `fwdErrLate_le`,
   `tendsto_fwdJacLate_fderiv_fixedPointMap`, `fwdErr_succ_le`, `fwdErr_le`,
   `tendsto_fwdJac_fderiv_fixedPointMap`, `revErr_le_of_zero`, `revErr_le`, `revErr_zero_le`,
   and `tendsto_revJacPrm_zero_fderiv_fixedPointMap`.

## Source correspondence

- `thm:BFPT:IFT` (`main.tex:163-180`): `exists_fixedPointMap_of_isC1ContractionMap`,
  `exists_fixedPointMap_with_rate_of_isC1ContractionMap`.
- `itr:FPI:Forward:Mode` (`main.tex:103-106, 186-196`): `contDiff_fpiIter`,
  `hasFDerivAt_fpiIter`, `fderiv_fpiIter_eq_fwdJac`.
- `rem:fwAD:bwAD:equivalence` and truncation duality (`main.tex:201-211, 233-235, 345-347`):
  `fwdJacLate_eq_revJacPrm_add_comp`, `fwdJac_eq_revJacPrm_add_comp`,
  `fwdJacLate_eq_revJacPrm_of_zero`, `fwdJac_eq_revJacPrm_of_zero`,
  `fderiv_fpiIter_eq_revJacPrm_of_const`, `revErr_eq_fwdErrLate_of_zero`.
- `lem:AD:conv` (`main.tex:240-253, 449-452`): `ad_err_bound_sum`, `ad_err_bound_linear`.
- `lem:FixMap:Derivative:Bound` (`main.tex:266-278, 454-457`):
  `isInvertible_id_sub_partialFDerivX_fixedPointMap`, `norm_fderiv_fixedPointMap_le`,
  `fderiv_fixedPointMap_fixed_eq`, `norm_iterJacobian_mismatch_le`.
- `thm:AD:conv` (`main.tex:281-287, 459-473`): `fwdErr_succ_le`, `fwdErr_le`,
  `tendsto_fwdJac_fderiv_fixedPointMap`.
- `thm:AD:conv:Late:Start` (`main.tex:351-357, 475-493`): `fwdErrLate_succ_le`, `fwdErrLate_le`,
  `tendsto_fwdJacLate_fderiv_fixedPointMap`, `revErr_le_of_zero`, `revErr_zero_le`,
  `tendsto_revJacPrm_zero_fderiv_fixedPointMap`.

## Formalization notes

1. **Initial-sensitivity term in `main.tex:208, 234` (`rem:fwAD:bwAD:equivalence`)**:
   The backward recursion `eq:reverse-recursion` propagates parameter derivatives back to `k = 0`
   without differentiating `x^{(0)}(u)`. The exact identity proved in
   `fwdJac_eq_revJacPrm_add_comp` is
   `fwdJac A x₀ Xdot₀ K u = revJacPrm A x₀ K 0 u + (revJacVar A x₀ K 0 u).comp (Xdot₀ u)`.
   Thus `D x^{(K)}(u) = \bar U_K^{(0)}(u)` holds when `D x^{(0)}(u) = 0` (e.g., constant cold
   start `x^{(0)}(u) = c`), whereas for non-constant `x^{(0)}` the term `\bar X_K^{(0)} D x^{(0)}`
   cannot be omitted; see `errata_revJacPrm_zero_ne_fderiv_fpiIter`.
2. **Iteration count in `main.tex:347`**:
   After `T'` idle iterations out of `K'` total iterations, late-started forward-mode AD executes
   `K' - T'` derivative steps (as stated in `main.tex:343`), yielding
   `fwdJacLate A x₀ Xdot₀ T' (K' - T') u = revJacPrm A x₀ K' T' u` when `Xdot₀ u = 0` rather than
   superscript `K'`; see `errata_fwdJacLate_K_ne_revJacPrm`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2602_19733

section ExistentialFixedPointIFT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- Existential formulation of the Banach fixed-point and implicit function theorem for a
parametric `C^1` contraction `A : X → U → X`. -/
theorem exists_fixedPointMap_of_isC1ContractionMap {A : X → U → X}
    (hA : IsC1ContractionMap A) :
    ∃ xStar : U → X,
      ContDiff ℝ 1 xStar ∧
      (∀ u, xStar u = A (xStar u) u) ∧
      (∀ u x, x = A x u → x = xStar u) ∧
      ∀ u, fderiv ℝ xStar u =
        (ContinuousLinearMap.id ℝ X - partialFDerivX A (xStar u) u).inverse.comp
          (partialFDerivU A (xStar u) u) := by
  rcases isC1ContractionMap_iff.mp hA with ⟨ρ, hAρ⟩
  refine ⟨fixedPointMap A ρ hAρ, contDiff_fixedPointMap hAρ, fixedPointMap_eq hAρ,
    fun u x hx ↦ eq_fixedPointMap_of_eq hAρ hx, fun u ↦ ?_⟩
  rw [fderiv_fixedPointMap hAρ u, fixedPointJacobianX_def, fixedPointJacobianU_def]

/-- Existential Banach fixed-point and implicit function theorem with explicit contraction
modulus `ρ : U → [0, 1)` and geometric iterate convergence bound
`‖x^{(k)}(u) - x^*(u)‖ ≤ ρ(u)^k ‖x^{(0)}(u) - x^*(u)‖`. -/
theorem exists_fixedPointMap_with_rate_of_isC1ContractionMap {A : X → U → X}
    (hA : IsC1ContractionMap A) :
    ∃ (ρ : U → ℝ) (xStar : U → X),
      IsC1Contraction A ρ ∧
      ContDiff ℝ 1 xStar ∧
      (∀ u, xStar u = A (xStar u) u) ∧
      (∀ u x, x = A x u → x = xStar u) ∧
      (∀ u, fderiv ℝ xStar u =
        (ContinuousLinearMap.id ℝ X - partialFDerivX A (xStar u) u).inverse.comp
          (partialFDerivU A (xStar u) u)) ∧
      (∀ (x₀ : U → X) (k : ℕ) (u : U),
        ‖fpiIter A x₀ k u - xStar u‖ ≤ (ρ u) ^ k * ‖x₀ u - xStar u‖) := by
  rcases isC1ContractionMap_iff.mp hA with ⟨ρ, hAρ⟩
  refine ⟨ρ, fixedPointMap A ρ hAρ, hAρ, contDiff_fixedPointMap hAρ, fixedPointMap_eq hAρ,
    fun u x hx ↦ eq_fixedPointMap_of_eq hAρ hx, fun u ↦ ?_, fun x₀ k u ↦ ?_⟩
  · rw [fderiv_fixedPointMap hAρ u, fixedPointJacobianX_def, fixedPointJacobianU_def]
  · simpa only [itrErr_def, fpiIter_zero] using itrErr_le x₀ hAρ k u

end ExistentialFixedPointIFT

section ForwardModeExactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- If `A` and the initialization `x₀` are `C^1`-smooth, then every fixed-point iterate
`u ↦ fpiIter A x₀ k u` is `C^1`-smooth. -/
theorem contDiff_fpiIter {A : X → U → X} {x₀ : U → X}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (hx₀ : ContDiff ℝ 1 x₀) (k : ℕ) :
    ContDiff ℝ 1 (fun u ↦ fpiIter A x₀ k u) := by
  induction k with
  | zero =>
    simp only [fpiIter_zero]
    exact hx₀
  | succ k ih =>
    simp only [fpiIter_succ]
    exact hA.comp (ih.prodMk contDiff_id)

/-- Forward-mode AD recursion computes the exact Fréchet derivative of the `k`-th fixed-point
iterate `u' ↦ fpiIter A x₀ k u'` when initialized with `HasFDerivAt x₀ (Xdot₀ u) u`. -/
theorem hasFDerivAt_fpiIter {A : X → U → X} {x₀ : U → X} {Xdot₀ : U → (U →L[ℝ] X)}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) {u : U}
    (hx₀ : HasFDerivAt x₀ (Xdot₀ u) u) (k : ℕ) :
    HasFDerivAt (fun u' ↦ fpiIter A x₀ k u') (fwdJac A x₀ Xdot₀ k u) u := by
  induction k with
  | zero =>
    simp only [fpiIter_zero, fwdJac_zero]
    exact hx₀
  | succ k ih =>
    have hpair : HasFDerivAt (fun u' ↦ (fpiIter A x₀ k u', u'))
        ((fwdJac A x₀ Xdot₀ k u).prod (ContinuousLinearMap.id ℝ U)) u :=
      ih.prodMk (hasFDerivAt_id u)
    have hcomp := HasFDerivAt.comp (f := fun u' ↦ (fpiIter A x₀ k u', u')) u
      (hasFDerivAt_uncurry_of_contDiff hA (fpiIter A x₀ k u) u) hpair
    have hfun : (fun u' ↦ fpiIter A x₀ (k + 1) u') =
        Function.uncurry A ∘ fun u' ↦ (fpiIter A x₀ k u', u') := by
      funext u'
      exact fpiIter_succ A x₀ k u'
    have hjac :
        (((partialFDerivX A (fpiIter A x₀ k u) u).comp (ContinuousLinearMap.fst ℝ X U) +
          (partialFDerivU A (fpiIter A x₀ k u) u).comp (ContinuousLinearMap.snd ℝ X U)).comp
            ((fwdJac A x₀ Xdot₀ k u).prod (ContinuousLinearMap.id ℝ U))) =
          fwdJac A x₀ Xdot₀ (k + 1) u := by
      rw [fwdJac_succ, iterJacobianX_def, iterJacobianU_def]
      ext du
      simp
    rw [hfun, ← hjac]
    exact hcomp

/-- When `A` is `C^1`-smooth and `x₀` is differentiable at `u`, the Fréchet derivative of the
`k`-th iterate equals the forward-mode AD output initialized with `fderiv ℝ x₀`. -/
theorem fderiv_fpiIter_eq_fwdJac {A : X → U → X} {x₀ : U → X}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) {u : U}
    (hx₀ : DifferentiableAt ℝ x₀ u) (k : ℕ) :
    fderiv ℝ (fun u' ↦ fpiIter A x₀ k u') u = fwdJac A x₀ (fderiv ℝ x₀) k u :=
  (hasFDerivAt_fpiIter hA hx₀.hasFDerivAt k).fderiv

end ForwardModeExactness

section ForwardReverseDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma revJac_duality_invariant (A : X → U → X) (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) (T' K' : ℕ) (u : U) :
    ∀ d : ℕ, T' + d ≤ K' →
      revJacPrm A x₀ K' T' u + (revJacVar A x₀ K' T' u).comp (Xdot₀ u) =
        revJacPrm A x₀ K' (T' + d) u +
          (revJacVar A x₀ K' (T' + d) u).comp (fwdJacLate A x₀ Xdot₀ T' d u)
  | 0, _ => by simp
  | d + 1, hd => by
    have hd' : T' + d ≤ K' := by omega
    have hlt : T' + d < K' := by omega
    rw [revJac_duality_invariant A x₀ Xdot₀ T' K' u d hd',
      revJacPrm_step hlt u, revJacVar_step hlt u]
    have hadd : T' + (d + 1) = T' + d + 1 := by omega
    have hcomm : T' + d = d + T' := Nat.add_comm T' d
    rw [hadd, fwdJacLate_succ]
    conv_lhs =>
      rw [show iterJacobianU A x₀ (T' + d) u = iterJacobianU A x₀ (d + T') u by rw [hcomm]]
      rw [show iterJacobianX A x₀ (T' + d) u = iterJacobianX A x₀ (d + T') u by rw [hcomm]]
    ext du
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
    abel

/-- Exact chain-rule duality between late-started forward-mode AD (after `K' - T'` derivative
steps) and truncated reverse-mode AD (stopped at `T' ≤ K'`), accounting for initial sensitivity
`Xdot₀ u`. -/
theorem fwdJacLate_eq_revJacPrm_add_comp (A : X → U → X) (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {T' K' : ℕ} (hTK : T' ≤ K') (u : U) :
    fwdJacLate A x₀ Xdot₀ T' (K' - T') u =
      revJacPrm A x₀ K' T' u + (revJacVar A x₀ K' T' u).comp (Xdot₀ u) := by
  have hinv := revJac_duality_invariant A x₀ Xdot₀ T' K' u (K' - T') (by omega)
  have hsum : T' + (K' - T') = K' := Nat.add_sub_of_le hTK
  rw [hsum, revJacPrm_self, revJacVar_self, zero_add, ContinuousLinearMap.id_comp] at hinv
  exact hinv.symm

/-- Exact chain-rule duality between full forward-mode AD and full reverse-mode AD over `K`
iterations, including the initial-sensitivity term `(revJacVar A x₀ K 0 u).comp (Xdot₀ u)`. -/
theorem fwdJac_eq_revJacPrm_add_comp (A : X → U → X) (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) (K : ℕ) (u : U) :
    fwdJac A x₀ Xdot₀ K u =
      revJacPrm A x₀ K 0 u + (revJacVar A x₀ K 0 u).comp (Xdot₀ u) := by
  rw [fwdJac_def]
  simpa using fwdJacLate_eq_revJacPrm_add_comp A x₀ Xdot₀ (Nat.zero_le K) u

/-- When the initial sensitivity vanishes (`Xdot₀ u = 0`), late-started forward-mode AD after
`K' - T'` steps coincides with truncated reverse-mode AD stopped at `T'`. -/
theorem fwdJacLate_eq_revJacPrm_of_zero (A : X → U → X) (x₀ : U → X)
    {Xdot₀ : U → (U →L[ℝ] X)} {T' K' : ℕ} (hTK : T' ≤ K') {u : U}
    (h0 : Xdot₀ u = 0) :
    fwdJacLate A x₀ Xdot₀ T' (K' - T') u = revJacPrm A x₀ K' T' u := by
  rw [fwdJacLate_eq_revJacPrm_add_comp A x₀ Xdot₀ hTK u, h0,
    ContinuousLinearMap.comp_zero, add_zero]

/-- When the initial sensitivity vanishes (`Xdot₀ u = 0`), full forward-mode AD coincides with
full reverse-mode AD after `K` iterations. -/
theorem fwdJac_eq_revJacPrm_of_zero (A : X → U → X) (x₀ : U → X)
    {Xdot₀ : U → (U →L[ℝ] X)} (K : ℕ) {u : U} (h0 : Xdot₀ u = 0) :
    fwdJac A x₀ Xdot₀ K u = revJacPrm A x₀ K 0 u := by
  rw [fwdJac_eq_revJacPrm_add_comp A x₀ Xdot₀ K u, h0,
    ContinuousLinearMap.comp_zero, add_zero]

/-- For a constant initialization `x₀ = fun _ ↦ c`, the Fréchet derivative of the `K`-th iterate
coincides exactly with the reverse-mode parameter sensitivity `revJacPrm A (fun _ ↦ c) K 0 u`. -/
theorem fderiv_fpiIter_eq_revJacPrm_of_const {A : X → U → X}
    (hA : ContDiff ℝ 1 (Function.uncurry A)) (c : X) (K : ℕ) (u : U) :
    fderiv ℝ (fun u' ↦ fpiIter A (fun _ ↦ c) K u') u =
      revJacPrm A (fun _ ↦ c) K 0 u := by
  rw [fderiv_fpiIter_eq_fwdJac hA (differentiableAt_const c) K]
  exact fwdJac_eq_revJacPrm_of_zero A (fun _ ↦ c) K (fderiv_const_apply c)

/-- When `Xdot₀ u = 0` and `T' ≤ K'`, the truncated reverse-mode error equals the late-started
forward-mode error after `K' - T'` derivative iterations. -/
theorem revErr_eq_fwdErrLate_of_zero [CompleteSpace X] {A : X → U → X} (x₀ : U → X)
    {Xdot₀ : U → (U →L[ℝ] X)} {ρ : U → ℝ} (hA : IsC1Contraction A ρ)
    {T' K' : ℕ} (hTK : T' ≤ K') {u : U} (h0 : Xdot₀ u = 0) :
    revErr A x₀ ρ hA K' T' u = fwdErrLate A x₀ Xdot₀ ρ hA T' (K' - T') u := by
  rw [revErr_def, fwdErrLate_def, fwdJacLate_eq_revJacPrm_of_zero A x₀ hTK h0]

end ForwardReverseDuality

section DualityErrataCounterexamples

/-- Counterexample on `X = ℝ`, `U = ℝ` showing that when `D x₀(u) ≠ 0`, `revJacPrm A x₀ K 0 u`
differs from both `fderiv ℝ (fun u' ↦ fpiIter A x₀ K u') u` and `fwdJac A x₀ (fderiv ℝ x₀) K u`
because `revJacPrm` omits `(revJacVar A x₀ K 0 u).comp (fderiv ℝ x₀ u)`. -/
theorem errata_revJacPrm_zero_ne_fderiv_fpiIter :
    let A : ℝ → ℝ → ℝ := fun x _ ↦ (1 / 2 : ℝ) * x
    let x₀ : ℝ → ℝ := fun u ↦ u
    IsC1Contraction A (fun _ ↦ 1 / 2) ∧
      IsLipschitzDeriv A (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      ContDiff ℝ 1 x₀ ∧
      revJacPrm A x₀ 1 0 0 ≠ fderiv ℝ (fun u' ↦ fpiIter A x₀ 1 u') 0 ∧
      revJacPrm A x₀ 1 0 0 ≠ fwdJac A x₀ (fderiv ℝ x₀) 1 0 := by
  intro A x₀
  have hAcd : ContDiff ℝ 1 (Function.uncurry A) := contDiff_const.mul contDiff_fst
  have hA : IsC1Contraction A (fun _ ↦ 1 / 2) := by
    rw [isC1Contraction_iff]
    refine ⟨hAcd, fun _ ↦ ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
    dsimp only [A]
    rw [← mul_sub, norm_mul]
    norm_num
  have hpx : ∀ x u : ℝ, partialFDerivX A x u = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    intro x u
    rw [partialFDerivX_def]
    have hd : HasFDerivAt (fun x' : ℝ ↦ A x' u) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
      simpa [A] using (hasFDerivAt_id x).const_mul (1 / 2 : ℝ)
    exact hd.fderiv
  have hpu : ∀ x u : ℝ, partialFDerivU A x u = 0 := by
    intro x u
    rw [partialFDerivU_def]
    exact fderiv_const_apply (A x 0)
  have hL : IsLipschitzDeriv A (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isLipschitzDeriv_iff]
    refine fun u ↦ ⟨le_rfl, le_rfl, le_rfl, fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [hpx, hpx, sub_self, norm_zero, zero_mul]
    · rw [hpu, hpu, sub_self, norm_zero, zero_mul]
    · rw [hpu, norm_zero]
  have hrev0 : revJacPrm A x₀ 1 0 0 = 0 := by
    rw [revJacPrm_step (by omega) 0, revJacPrm_self, revJacVar_self, iterJacobianU_def, hpu]
    simp
  have hfderiv : fderiv ℝ (fun u' ↦ fpiIter A x₀ 1 u') 0 1 = 1 / 2 := by
    have h1 : HasFDerivAt (fun u' : ℝ ↦ (1 / 2 : ℝ) * u')
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      simpa using (hasFDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have hfun : (fun u' ↦ fpiIter A x₀ 1 u') = fun u' : ℝ ↦ (1 / 2 : ℝ) * u' := by
      funext u'
      simp [A, x₀]
    rw [hfun, h1.fderiv]
    simp
  have hne1 : revJacPrm A x₀ 1 0 0 ≠ fderiv ℝ (fun u' ↦ fpiIter A x₀ 1 u') 0 := by
    intro heq
    have hval := DFunLike.congr_fun heq 1
    rw [hrev0, zero_apply, hfderiv] at hval
    norm_num at hval
  have hne2 : revJacPrm A x₀ 1 0 0 ≠ fwdJac A x₀ (fderiv ℝ x₀) 1 0 := by
    have hid : DifferentiableAt ℝ x₀ 0 := differentiableAt_id
    rw [← fderiv_fpiIter_eq_fwdJac hAcd hid 1]
    exact hne1
  exact ⟨hA, hL, contDiff_id, hne1, hne2⟩

/-- Counterexample on `X = ℝ`, `U = ℝ` with constant initialization `x₀ = 0` showing that for
`T' = 1` and `K' = 2`, `fwdJacLate` matches `revJacPrm A x₀ K' T' 0` at step `K' - T' = 1`,
whereas evaluating `fwdJacLate` at step `K' = 2` disagrees with `revJacPrm A x₀ K' T' 0`. -/
theorem errata_fwdJacLate_K_ne_revJacPrm :
    let A : ℝ → ℝ → ℝ := fun x u ↦ (1 / 2 : ℝ) * x + u
    let x₀ : ℝ → ℝ := fun _ ↦ 0
    IsC1Contraction A (fun _ ↦ 1 / 2) ∧
      IsLipschitzDeriv A (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ContDiff ℝ 1 x₀ ∧
      fderiv ℝ x₀ 0 = 0 ∧
      fwdJacLate A x₀ (fderiv ℝ x₀) 1 (2 - 1) 0 = revJacPrm A x₀ 2 1 0 ∧
      fwdJacLate A x₀ (fderiv ℝ x₀) 1 2 0 ≠ revJacPrm A x₀ 2 1 0 := by
  intro A x₀
  have hAcd : ContDiff ℝ 1 (Function.uncurry A) :=
    (contDiff_const.mul contDiff_fst).add contDiff_snd
  have hA : IsC1Contraction A (fun _ ↦ 1 / 2) := by
    rw [isC1Contraction_iff]
    refine ⟨hAcd, fun u ↦ ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
    have hsub : A x u - A y u = (1 / 2 : ℝ) * (x - y) := by dsimp only [A]; ring
    rw [hsub, norm_mul]
    norm_num
  have hpx : ∀ x u : ℝ, partialFDerivX A x u = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    intro x u
    rw [partialFDerivX_def]
    have hd : HasFDerivAt (fun x' : ℝ ↦ A x' u) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
      simpa [A] using ((hasFDerivAt_id x).const_mul (1 / 2 : ℝ)).add_const u
    exact hd.fderiv
  have hpu : ∀ x u : ℝ, partialFDerivU A x u = ContinuousLinearMap.id ℝ ℝ := by
    intro x u
    rw [partialFDerivU_def]
    have hd : HasFDerivAt (fun u' : ℝ ↦ A x u') (ContinuousLinearMap.id ℝ ℝ) u := by
      simpa [A] using (hasFDerivAt_id u).const_add ((1 / 2 : ℝ) * x)
    exact hd.fderiv
  have hL : IsLipschitzDeriv A (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [isLipschitzDeriv_iff]
    refine fun u ↦ ⟨le_rfl, le_rfl, by norm_num, fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [hpx, hpx, sub_self, norm_zero, zero_mul]
    · rw [hpu, hpu, sub_self, norm_zero, zero_mul]
    · rw [hpu]
      exact ContinuousLinearMap.norm_id_le
  have hx0_deriv : fderiv ℝ x₀ 0 = 0 := fderiv_const_apply 0
  have heq_correct : fwdJacLate A x₀ (fderiv ℝ x₀) 1 (2 - 1) 0 = revJacPrm A x₀ 2 1 0 :=
    fwdJacLate_eq_revJacPrm_of_zero A x₀ (by omega) hx0_deriv
  have hrev_val : revJacPrm A x₀ 2 1 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [revJacPrm_step (by omega) 0, revJacPrm_self, revJacVar_self, iterJacobianU_def, hpu]
    simp
  have hfwd2_ne : fwdJacLate A x₀ (fderiv ℝ x₀) 1 2 0 ≠ revJacPrm A x₀ 2 1 0 := by
    intro heq
    have hval := DFunLike.congr_fun heq 1
    have h1 : fwdJacLate A x₀ (fderiv ℝ x₀) 1 1 0 = ContinuousLinearMap.id ℝ ℝ :=
      heq_correct.trans hrev_val
    rw [show (2 : ℕ) = 1 + 1 from rfl, fwdJacLate_succ, h1, hrev_val,
      iterJacobianX_def, iterJacobianU_def, hpx, hpu] at hval
    simp at hval
  exact ⟨hA, hL, contDiff_const, hx0_deriv, heq_correct, hfwd2_ne⟩

end DualityErrataCounterexamples

section ScalarRecursionBounds

private lemma seq_geom_bound {e : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (he_step : ∀ k, e (k + 1) ≤ ρ * e k) (i : ℕ) :
    e i ≤ ρ ^ i * e 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc e (i + 1)
        ≤ ρ * e i := he_step i
      _ ≤ ρ * (ρ ^ i * e 0) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (i + 1) * e 0 := by ring

/-- Non-asymptotic convolution bound for any sequence `d` satisfying
`d (k + 1) ≤ ρ * d k + Γ * e k` with `0 ≤ ρ`. -/
theorem ad_err_bound_sum {e d : ℕ → ℝ} {ρ Γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hstep : ∀ k, d (k + 1) ≤ ρ * d k + Γ * e k) (k : ℕ) :
    d k ≤ ρ ^ k * d 0 + Γ * ∑ i ∈ Finset.range k, ρ ^ (k - i - 1) * e i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdist : ρ * ∑ i ∈ Finset.range k, ρ ^ (k - i - 1) * e i =
        ∑ i ∈ Finset.range k, ρ * (ρ ^ (k - i - 1) * e i) := Finset.mul_sum _ _ _
    have hsum : (∑ i ∈ Finset.range k, ρ * (ρ ^ (k - i - 1) * e i)) + e k =
        ∑ i ∈ Finset.range (k + 1), ρ ^ (k + 1 - i - 1) * e i := by
      rw [Finset.sum_range_succ]
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) (by simp)
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k + 1 - i - 1 = k - i - 1 + 1 := by omega
      rw [hexp, pow_succ']
      ring
    calc d (k + 1)
        ≤ ρ * d k + Γ * e k := hstep k
      _ ≤ ρ * (ρ ^ k * d 0 + Γ * ∑ i ∈ Finset.range k, ρ ^ (k - i - 1) * e i) + Γ * e k :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hρ0) _
      _ = ρ ^ (k + 1) * d 0 +
            Γ * (ρ * ∑ i ∈ Finset.range k, ρ ^ (k - i - 1) * e i + e k) := by ring
      _ = ρ ^ (k + 1) * d 0 +
            Γ * ∑ i ∈ Finset.range (k + 1), ρ ^ (k + 1 - i - 1) * e i := by
          rw [hdist, hsum]

/-- Non-asymptotic linear-times-geometric bound when `d (k + 1) ≤ ρ * d k + Γ * e k` and
`e (k + 1) ≤ ρ * e k` with `0 ≤ ρ` and `0 ≤ Γ`, exhibiting the `k * ρ ^ (k - 1) * Γ * e 0`
term. -/
theorem ad_err_bound_linear {e d : ℕ → ℝ} {ρ Γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hΓ : 0 ≤ Γ)
    (hstep : ∀ k, d (k + 1) ≤ ρ * d k + Γ * e k)
    (he_step : ∀ k, e (k + 1) ≤ ρ * e k) (k : ℕ) :
    d k ≤ ρ ^ k * d 0 + (k : ℝ) * ρ ^ (k - 1) * Γ * e 0 := by
  have hsum_le : ∑ i ∈ Finset.range k, ρ ^ (k - i - 1) * e i ≤
      ∑ _i ∈ Finset.range k, (ρ ^ (k - 1) * e 0) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    calc ρ ^ (k - i - 1) * e i
        ≤ ρ ^ (k - i - 1) * (ρ ^ i * e 0) :=
          mul_le_mul_of_nonneg_left (seq_geom_bound hρ0 he_step i) (pow_nonneg hρ0 _)
      _ = ρ ^ (k - i - 1 + i) * e 0 := by rw [← mul_assoc, ← pow_add]
      _ = ρ ^ (k - 1) * e 0 := by rw [show k - i - 1 + i = k - 1 by omega]
  calc d k
      ≤ ρ ^ k * d 0 + Γ * ∑ i ∈ Finset.range k, ρ ^ (k - i - 1) * e i :=
        ad_err_bound_sum hρ0 hstep k
    _ ≤ ρ ^ k * d 0 + Γ * ∑ _i ∈ Finset.range k, (ρ ^ (k - 1) * e 0) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hΓ) _
    _ = ρ ^ k * d 0 + (k : ℝ) * ρ ^ (k - 1) * Γ * e 0 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end ScalarRecursionBounds

section FixedPointDerivativeBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

omit [CompleteSpace U] in
/-- Invertibility of `I - D_x A(x^*(u), u)` for a parametric `C^1` contraction `A`. -/
theorem isInvertible_id_sub_partialFDerivX_fixedPointMap {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (u : U) :
    (ContinuousLinearMap.id ℝ X - partialFDerivX A (fixedPointMap A ρ hA u) u).IsInvertible :=
  isInvertible_id_sub_of_norm_lt_one
    ((norm_partialFDerivX_le_of_isC1Contraction hA _ u).trans_lt (hA.lt_one u))

/-- Operator norm bound `‖D x^*(u)‖ ≤ κ(u) / (1 - ρ(u))` on the Jacobian of the fixed-point
solution map. -/
theorem norm_fderiv_fixedPointMap_le {A : X → U → X} {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ) (u : U) :
    ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ ≤ κ u / (1 - ρ u) := by
  rw [fderiv_fixedPointMap hA u]
  have hB : ‖fixedPointJacobianX A ρ hA u‖ ≤ ρ u := by
    rw [fixedPointJacobianX_def]
    exact norm_partialFDerivX_le_of_isC1Contraction hA _ u
  have hB_lt : ‖fixedPointJacobianX A ρ hA u‖ < 1 := hB.trans_lt (hA.lt_one u)
  have hinv : ‖(ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).inverse‖ ≤
      (1 - ρ u)⁻¹ :=
    (norm_inverse_id_sub_le hB_lt).trans (inv_anti₀ (hA.one_sub_pos u) (sub_le_sub_left hB 1))
  have hC : ‖fixedPointJacobianU A ρ hA u‖ ≤ κ u := by
    rw [fixedPointJacobianU_def]
    exact hL.bound_u u _
  calc ‖(ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).inverse.comp
          (fixedPointJacobianU A ρ hA u)‖
      ≤ ‖(ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).inverse‖ *
          ‖fixedPointJacobianU A ρ hA u‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - ρ u)⁻¹ * κ u :=
        mul_le_mul hinv hC (norm_nonneg _) (inv_nonneg.mpr (hA.one_sub_pos u).le)
    _ = κ u / (1 - ρ u) := inv_mul_eq_div (1 - ρ u) (κ u)

/-- Fixed-point equation satisfied by the exact Jacobian `D x^*(u) = B_*(u) D x^*(u) + C_*(u)`. -/
theorem fderiv_fixedPointMap_fixed_eq {A : X → U → X} {ρ : U → ℝ}
    (hA : IsC1Contraction A ρ) (u : U) :
    fderiv ℝ (fixedPointMap A ρ hA) u =
      (fixedPointJacobianX A ρ hA u).comp (fderiv ℝ (fixedPointMap A ρ hA) u) +
        fixedPointJacobianU A ρ hA u := by
  have hB : ‖fixedPointJacobianX A ρ hA u‖ < 1 := by
    rw [fixedPointJacobianX_def]
    exact (norm_partialFDerivX_le_of_isC1Contraction hA _ u).trans_lt (hA.lt_one u)
  have hinv := (isInvertible_id_sub_of_norm_lt_one hB).self_comp_inverse
  have hsub : fderiv ℝ (fixedPointMap A ρ hA) u -
      (fixedPointJacobianX A ρ hA u).comp (fderiv ℝ (fixedPointMap A ρ hA) u) =
      fixedPointJacobianU A ρ hA u := by
    calc fderiv ℝ (fixedPointMap A ρ hA) u -
            (fixedPointJacobianX A ρ hA u).comp (fderiv ℝ (fixedPointMap A ρ hA) u)
        = (ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).comp
            (fderiv ℝ (fixedPointMap A ρ hA) u) := by
            ext du
            simp
      _ = ((ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).comp
            (ContinuousLinearMap.id ℝ X - fixedPointJacobianX A ρ hA u).inverse).comp
            (fixedPointJacobianU A ρ hA u) := by
            rw [fderiv_fixedPointMap hA u, ContinuousLinearMap.comp_assoc]
      _ = fixedPointJacobianU A ρ hA u := by
            rw [hinv, ContinuousLinearMap.id_comp]
  exact sub_eq_iff_eq_add'.mp hsub

/-- Bound on the Jacobian mismatch `(B_k(u) - B_*(u)) D x^*(u) + C_k(u) - C_*(u)` along the
`k`-th iterate in terms of `Γ(u) * e^{(k)}(u)`. -/
theorem norm_iterJacobian_mismatch_le {A : X → U → X} (x₀ : U → X) {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ) (k : ℕ) (u : U) :
    ‖(iterJacobianX A x₀ k u - fixedPointJacobianX A ρ hA u).comp
        (fderiv ℝ (fixedPointMap A ρ hA) u) +
      iterJacobianU A x₀ k u - fixedPointJacobianU A ρ hA u‖ ≤
      gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA k u := by
  have hx : ‖iterJacobianX A x₀ k u - fixedPointJacobianX A ρ hA u‖ ≤
      Mx u * itrErr A x₀ ρ hA k u := by
    rw [iterJacobianX_def, fixedPointJacobianX_def, itrErr_def]
    exact hL.lip_x u (fpiIter A x₀ k u) (fixedPointMap A ρ hA u)
  have hu : ‖iterJacobianU A x₀ k u - fixedPointJacobianU A ρ hA u‖ ≤
      Mu u * itrErr A x₀ ρ hA k u := by
    rw [iterJacobianU_def, fixedPointJacobianU_def, itrErr_def]
    exact hL.lip_u u (fpiIter A x₀ k u) (fixedPointMap A ρ hA u)
  have hstar : ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ ≤ κ u / (1 - ρ u) :=
    norm_fderiv_fixedPointMap_le hA hL u
  calc ‖(iterJacobianX A x₀ k u - fixedPointJacobianX A ρ hA u).comp
          (fderiv ℝ (fixedPointMap A ρ hA) u) +
        iterJacobianU A x₀ k u - fixedPointJacobianU A ρ hA u‖
      = ‖(iterJacobianX A x₀ k u - fixedPointJacobianX A ρ hA u).comp
          (fderiv ℝ (fixedPointMap A ρ hA) u) +
        (iterJacobianU A x₀ k u - fixedPointJacobianU A ρ hA u)‖ := by rw [add_sub_assoc]
    _ ≤ ‖(iterJacobianX A x₀ k u - fixedPointJacobianX A ρ hA u).comp
          (fderiv ℝ (fixedPointMap A ρ hA) u)‖ +
        ‖iterJacobianU A x₀ k u - fixedPointJacobianU A ρ hA u‖ := norm_add_le _ _
    _ ≤ ‖iterJacobianX A x₀ k u - fixedPointJacobianX A ρ hA u‖ *
          ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ +
        ‖iterJacobianU A x₀ k u - fixedPointJacobianU A ρ hA u‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Mx u * itrErr A x₀ ρ hA k u) * (κ u / (1 - ρ u)) + Mu u * itrErr A x₀ ρ hA k u := by
        refine add_le_add ?_ hu
        exact mul_le_mul hx hstar (norm_nonneg _)
          (mul_nonneg (hL.mx_nonneg u) (itrErr_nonneg A x₀ ρ hA k u))
    _ = gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA k u := by
        rw [gammaBound_def]
        ring

end FixedPointDerivativeBound

section ADConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

private lemma tendsto_nat_mul_pow_add_sub_one_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (T' : ℕ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ (k + T' - 1)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h2 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hcomb : Tendsto (fun k : ℕ ↦ ((k : ℝ) * r ^ k + r ^ k) * r ^ T') atTop (𝓝 0) := by
    simpa using (h1.add h2).mul_const (r ^ T')
  refine hcomb.congr fun k ↦ ?_
  have hexp : k + 1 + T' - 1 = k + T' := by omega
  rw [hexp, pow_add]
  push_cast
  ring

/-- One-step contraction-plus-mismatch bound for late-started forward-mode AD derivative error. -/
theorem fwdErrLate_succ_le {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (T' k : ℕ) (u : U) :
    fwdErrLate A x₀ Xdot₀ ρ hA T' (k + 1) u ≤
      ρ u * fwdErrLate A x₀ Xdot₀ ρ hA T' k u +
        gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA (k + T') u := by
  rw [fwdErrLate_def, fwdErrLate_def]
  have hdecomp : fwdJacLate A x₀ Xdot₀ T' (k + 1) u - fderiv ℝ (fixedPointMap A ρ hA) u =
      (iterJacobianX A x₀ (k + T') u).comp
        (fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u) +
      ((iterJacobianX A x₀ (k + T') u - fixedPointJacobianX A ρ hA u).comp
        (fderiv ℝ (fixedPointMap A ρ hA) u) +
        iterJacobianU A x₀ (k + T') u - fixedPointJacobianU A ρ hA u) := by
    conv_lhs => rw [fwdJacLate_succ, fderiv_fixedPointMap_fixed_eq hA u]
    ext du
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hBk : ‖iterJacobianX A x₀ (k + T') u‖ ≤ ρ u := by
    rw [iterJacobianX_def]
    exact norm_partialFDerivX_le_of_isC1Contraction hA _ u
  calc ‖fwdJacLate A x₀ Xdot₀ T' (k + 1) u - fderiv ℝ (fixedPointMap A ρ hA) u‖
      ≤ ‖(iterJacobianX A x₀ (k + T') u).comp
          (fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u)‖ +
        ‖(iterJacobianX A x₀ (k + T') u - fixedPointJacobianX A ρ hA u).comp
          (fderiv ℝ (fixedPointMap A ρ hA) u) +
          iterJacobianU A x₀ (k + T') u - fixedPointJacobianU A ρ hA u‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ ≤ ‖iterJacobianX A x₀ (k + T') u‖ *
          ‖fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u‖ +
        gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA (k + T') u := by
        exact add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_iterJacobian_mismatch_le x₀ hA hL (k + T') u)
    _ ≤ ρ u * ‖fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u‖ +
        gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA (k + T') u := by
        gcongr

/-- Non-asymptotic derivative convergence rate for late-started forward-mode AD after `T'` idle
iterations, showing attenuation of the curse term by `ρ(u) ^ T'`. -/
theorem fwdErrLate_le {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (T' k : ℕ) (u : U) :
    fwdErrLate A x₀ Xdot₀ ρ hA T' k u ≤
      (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
        (k : ℝ) * (ρ u) ^ (k + T' - 1) * gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
  have hlin := ad_err_bound_linear
    (e := fun j ↦ itrErr A x₀ ρ hA (j + T') u)
    (d := fun j ↦ fwdErrLate A x₀ Xdot₀ ρ hA T' j u)
    (hA.nonneg u) (gammaBound_nonneg hA hL u)
    (fun j ↦ fwdErrLate_succ_le x₀ Xdot₀ hA hL T' j u)
    (fun j ↦ by rw [Nat.succ_add]; exact itrErr_succ_le x₀ hA (j + T') u) k
  rw [fwdErrLate_zero, Nat.zero_add] at hlin
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · calc fwdErrLate A x₀ Xdot₀ ρ hA T' k u
        ≤ (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
            (k : ℝ) * (ρ u) ^ (k - 1) * gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA T' u := hlin
      _ ≤ (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
            (k : ℝ) * (ρ u) ^ (k - 1) * gammaBound ρ Mx Mu κ u *
              ((ρ u) ^ T' * itrErr A x₀ ρ hA 0 u) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left (itrErr_le x₀ hA T' u) ?_) _
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (hA.nonneg u) _))
            (gammaBound_nonneg hA hL u)
      _ = (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
            (k : ℝ) * (ρ u) ^ ((k - 1) + T') * gammaBound ρ Mx Mu κ u *
              itrErr A x₀ ρ hA 0 u := by
          have hpow : (ρ u) ^ (k - 1) * (ρ u) ^ T' = (ρ u) ^ ((k - 1) + T') :=
            (pow_add (ρ u) (k - 1) T').symm
          calc (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
                  (k : ℝ) * (ρ u) ^ (k - 1) * gammaBound ρ Mx Mu κ u *
                    ((ρ u) ^ T' * itrErr A x₀ ρ hA 0 u)
              = (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
                  (k : ℝ) * ((ρ u) ^ (k - 1) * (ρ u) ^ T') * gammaBound ρ Mx Mu κ u *
                    itrErr A x₀ ρ hA 0 u := by ring
            _ = (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
                  (k : ℝ) * (ρ u) ^ ((k - 1) + T') * gammaBound ρ Mx Mu κ u *
                    itrErr A x₀ ρ hA 0 u := by rw [hpow]
      _ = (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
            (k : ℝ) * (ρ u) ^ (k + T' - 1) * gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
          rw [show k - 1 + T' = k + T' - 1 by omega]

/-- Asymptotic convergence `fwdJacLate A x₀ Xdot₀ T' k u → D x^*(u)` as `k → ∞` for any late-start
index `T'`. -/
theorem tendsto_fwdJacLate_fderiv_fixedPointMap {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) (T' : ℕ) (u : U) :
    Tendsto (fun k ↦ fwdJacLate A x₀ Xdot₀ T' k u) atTop
      (𝓝 (fderiv ℝ (fixedPointMap A ρ hA) u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbnd : ∀ k, ‖fwdJacLate A x₀ Xdot₀ T' k u - fderiv ℝ (fixedPointMap A ρ hA) u‖ ≤
      (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
        (k : ℝ) * (ρ u) ^ (k + T' - 1) * gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
    intro k
    rw [← fwdErrLate_def]
    exact fwdErrLate_le x₀ Xdot₀ hA hL T' k u
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbnd ?_
  have h1 : Tendsto (fun k : ℕ ↦ (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hA.nonneg u) (hA.lt_one u)).mul_const
      (fwdErr A x₀ Xdot₀ ρ hA 0 u)
  have h2 : Tendsto
      (fun k : ℕ ↦ (k : ℝ) * (ρ u) ^ (k + T' - 1) * gammaBound ρ Mx Mu κ u *
        itrErr A x₀ ρ hA 0 u)
      atTop (𝓝 0) := by
    simpa [mul_assoc] using
      (tendsto_nat_mul_pow_add_sub_one_of_lt_one (hA.nonneg u) (hA.lt_one u) T').mul_const
        (gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u)
  simpa using h1.add h2

/-- One-step contraction-plus-mismatch bound for standard forward-mode AD derivative error. -/
theorem fwdErr_succ_le {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (k : ℕ) (u : U) :
    fwdErr A x₀ Xdot₀ ρ hA (k + 1) u ≤
      ρ u * fwdErr A x₀ Xdot₀ ρ hA k u +
        gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA k u := by
  have heq : ∀ j, fwdErr A x₀ Xdot₀ ρ hA j u = fwdErrLate A x₀ Xdot₀ ρ hA 0 j u := fun j ↦ by
    rw [fwdErr_def, fwdJac_def, ← fwdErrLate_def]
  rw [heq (k + 1), heq k]
  simpa using fwdErrLate_succ_le x₀ Xdot₀ hA hL 0 k u

/-- Non-asymptotic derivative convergence bound for standard forward-mode AD unrolling. -/
theorem fwdErr_le {A : X → U → X} (x₀ : U → X) (Xdot₀ : U → (U →L[ℝ] X))
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (k : ℕ) (u : U) :
    fwdErr A x₀ Xdot₀ ρ hA k u ≤
      (ρ u) ^ k * fwdErr A x₀ Xdot₀ ρ hA 0 u +
        (k : ℝ) * (ρ u) ^ (k - 1) * gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
  rw [fwdErr_def, fwdJac_def, ← fwdErrLate_def]
  simpa using fwdErrLate_le x₀ Xdot₀ hA hL 0 k u

/-- Asymptotic linear convergence `fwdJac A x₀ Xdot₀ k u → D x^*(u)` as `k → ∞`. -/
theorem tendsto_fwdJac_fderiv_fixedPointMap {A : X → U → X} (x₀ : U → X)
    (Xdot₀ : U → (U →L[ℝ] X)) {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ)
    (hL : IsLipschitzDeriv A Mx Mu κ) (u : U) :
    Tendsto (fun k ↦ fwdJac A x₀ Xdot₀ k u) atTop
      (𝓝 (fderiv ℝ (fixedPointMap A ρ hA) u)) := by
  have hfun : (fun k ↦ fwdJac A x₀ Xdot₀ k u) = fun k ↦ fwdJacLate A x₀ Xdot₀ 0 k u := by
    funext k
    rw [fwdJac_def]
  rw [hfun]
  exact tendsto_fwdJacLate_fderiv_fixedPointMap x₀ Xdot₀ hA hL 0 u

/-- Non-asymptotic bound on truncated reverse-mode AD error at step `T' ≤ K'` when
`Xdot₀ u = 0`. -/
theorem revErr_le_of_zero {A : X → U → X} (x₀ : U → X) {Xdot₀ : U → (U →L[ℝ] X)}
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    {T' K' : ℕ} (hTK : T' ≤ K') {u : U} (h0 : Xdot₀ u = 0) :
    revErr A x₀ ρ hA K' T' u ≤
      (ρ u) ^ (K' - T') * fwdErr A x₀ Xdot₀ ρ hA 0 u +
        ((K' - T' : ℕ) : ℝ) * (ρ u) ^ (K' - 1) *
          gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
  rw [revErr_eq_fwdErrLate_of_zero x₀ hA hTK h0]
  have hbnd := fwdErrLate_le x₀ Xdot₀ hA hL T' (K' - T') u
  rcases eq_or_lt_of_le hTK with rfl | hlt
  · simp
  · rwa [show K' - T' + T' - 1 = K' - 1 by omega] at hbnd

/-- Non-asymptotic bound on truncated reverse-mode AD error at step `T' ≤ K'` expressed directly
in terms of `‖D x^*(u)‖` and `itrErr A x₀ ρ hA 0 u`. -/
theorem revErr_le {A : X → U → X} (x₀ : U → X) {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    {T' K' : ℕ} (hTK : T' ≤ K') (u : U) :
    revErr A x₀ ρ hA K' T' u ≤
      (ρ u) ^ (K' - T') * ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ +
        ((K' - T' : ℕ) : ℝ) * (ρ u) ^ (K' - 1) *
          gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
  have hbnd := revErr_le_of_zero x₀ (Xdot₀ := fun _ ↦ 0) hA hL hTK (u := u) rfl
  have h0 : fwdErr A x₀ (fun _ ↦ 0) ρ hA 0 u = ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ := by
    rw [fwdErr_def, fwdJac_zero, zero_sub, norm_neg]
  rwa [h0] at hbnd

/-- Non-asymptotic bound on full reverse-mode AD error `revErr A x₀ ρ hA K 0 u`. -/
theorem revErr_zero_le {A : X → U → X} (x₀ : U → X) {ρ Mx Mu κ : U → ℝ}
    (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ) (K : ℕ) (u : U) :
    revErr A x₀ ρ hA K 0 u ≤
      (ρ u) ^ K * ‖fderiv ℝ (fixedPointMap A ρ hA) u‖ +
        (K : ℝ) * (ρ u) ^ (K - 1) * gammaBound ρ Mx Mu κ u * itrErr A x₀ ρ hA 0 u := by
  simpa using revErr_le x₀ hA hL (Nat.zero_le K) u

/-- Asymptotic convergence `revJacPrm A x₀ K 0 u → D x^*(u)` of full reverse-mode AD as
`K → ∞`. -/
theorem tendsto_revJacPrm_zero_fderiv_fixedPointMap {A : X → U → X} (x₀ : U → X)
    {ρ Mx Mu κ : U → ℝ} (hA : IsC1Contraction A ρ) (hL : IsLipschitzDeriv A Mx Mu κ)
    (u : U) :
    Tendsto (fun K ↦ revJacPrm A x₀ K 0 u) atTop
      (𝓝 (fderiv ℝ (fixedPointMap A ρ hA) u)) := by
  have hfun : (fun K ↦ revJacPrm A x₀ K 0 u) = fun K ↦ fwdJac A x₀ (fun _ ↦ 0) K u := by
    funext K
    exact (fwdJac_eq_revJacPrm_of_zero A x₀ (Xdot₀ := fun _ ↦ 0) K (u := u) rfl).symm
  rw [hfun]
  exact tendsto_fwdJac_fderiv_fixedPointMap x₀ (fun _ ↦ 0) hA hL u

end ADConvergence

end Papers.arxiv_2602_19733

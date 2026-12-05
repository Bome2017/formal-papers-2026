module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import Papers.arxiv_2601_13237.SemiLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Source Erratum Analysis for Section 3 Momentum Equation (`\eqref{Euler-full}`)

Formalizes the mathematical analysis and counterexample for the typographical omission in
equation `\eqref{Euler-full}` of V. A. Vladimirov, *"Discover the GLM and pseudo-Lagrangian
equations of fluid dynamics on four pages"* (`arXiv:2601.13237v1`):
- In Section 3 (`\eqref{Euler-full}`), the printed equation omits `(uHat_k D_hat ξ_k)_{,i}` on the
  left-hand side while retaining `p^* = p^ξ - u_k^ξ u_k^ξ / 2` and `Π_i = -ξ_{k,i} D_hat ξ_k`.
- Under `RepairedSemiLagrangianMomentumEqs`, the un-repaired equation holds if and only if
  `∂_i (∑_k uHat_k D_hat ξ_k) = 0` for each `i`.
- A concrete smooth 3D resting-fluid motion (`u = 0`, `p = 0`) observed from the globally
  invertible reference map `xRef(X, t) = ((1 + t²) X₀, X₁, X₂)` satisfies `IncompressibleEulerEqs`,
  `RepairedSemiLagrangianMomentumEqs`, and `SemiLagrangianContinuityEqs`, yet violates
  `UnrepairedSemiLagrangianMomentumEqs` at `(xHat = e₀, t = 1)`.

## Main declarations

* `UnrepairedSemiLagrangianMomentumEqs`, `unrepairedSemiLagrangianMomentumEqs_iff`: literal
  formalization of `\eqref{Euler-full}` as printed in `main.tex`.
* `unrepairedSemiLagrangianMomentum_iff_repaired_and_zero_grad`: exact characterization of when
  the un-repaired and repaired equations agree.
* `unrepairedSemiLagrangianMomentum_counterexample`: genuine 3D fluid-at-rest counterexample.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 3.
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2601_13237

/-- Un-repaired semi-Lagrangian momentum equation as printed in `\eqref{Euler-full}`:
`D_hat^2 ξ_i + ξ_{k,i} D_hat uHat_k + D_hat(uHat_i - Π_i) + uHat_{k,i}(uHat_k - Π_k) = -p^*_{,i}`.
This equation omits `(uHat_k D_hat ξ_k)_{,i}` on the left-hand side; see
`unrepairedSemiLagrangianMomentum_counterexample`. -/
def UnrepairedSemiLagrangianMomentumEqs (uHat xi : VectorField) (pStar : ScalarField)
    (xhat : Coord3) (t : ℝ) : Prop :=
  ∀ i : Fin 3,
    materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r i) y s) xhat t +
      (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
        materialDeriv uHat (fun y s ↦ uHat y s k) xhat t) +
      materialDeriv uHat (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) xhat t +
      (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
        (uHat xhat t k - pseudomomentum uHat xi xhat t k)) =
      -partialX i pStar xhat t

theorem unrepairedSemiLagrangianMomentumEqs_iff (uHat xi : VectorField) (pStar : ScalarField)
    (xhat : Coord3) (t : ℝ) :
    UnrepairedSemiLagrangianMomentumEqs uHat xi pStar xhat t ↔
      ∀ i : Fin 3,
        materialDeriv uHat (fun y s ↦ materialDeriv uHat (fun z r ↦ xi z r i) y s) xhat t +
          (∑ k : Fin 3, partialX i (fun y s ↦ xi y s k) xhat t *
            materialDeriv uHat (fun y s ↦ uHat y s k) xhat t) +
          materialDeriv uHat (fun y s ↦ uHat y s i - pseudomomentum uHat xi y s i) xhat t +
          (∑ k : Fin 3, partialX i (fun y s ↦ uHat y s k) xhat t *
            (uHat xhat t k - pseudomomentum uHat xi xhat t k)) =
          -partialX i pStar xhat t :=
  Iff.rfl

/-- Given a solution to `RepairedSemiLagrangianMomentumEqs`, the un-repaired printed form
`\eqref{Euler-full}` holds at `(xhat, t)` if and only if the missing gradient term
`∂_i (∑_k uHat_k D_hat ξ_k)` vanishes for every `i : Fin 3`. -/
theorem unrepairedSemiLagrangianMomentum_iff_repaired_and_zero_grad
    {uHat xi : VectorField} {pStar : ScalarField} {xhat : Coord3} {t : ℝ}
    (hRep : RepairedSemiLagrangianMomentumEqs uHat xi pStar xhat t) :
    UnrepairedSemiLagrangianMomentumEqs uHat xi pStar xhat t ↔
      ∀ i : Fin 3,
        partialX i (fun y s ↦ ∑ k : Fin 3, uHat y s k *
          materialDeriv uHat (fun z r ↦ xi z r k) y s) xhat t = 0 := by
  rw [unrepairedSemiLagrangianMomentumEqs_iff]
  rw [repairedSemiLagrangianMomentumEqs_iff] at hRep
  constructor
  · intro hUnrep i
    have h1 := hRep i
    have h2 := hUnrep i
    linarith
  · intro hZero i
    have h1 := hRep i
    have h2 := hZero i
    linarith

/-- Concrete smooth counterexample demonstrating the erratum in the un-repaired momentum
equation `\eqref{Euler-full}`: a resting 3D fluid (`u = 0`, `p = 0`) observed from the globally
invertible `C^∞` reference motion `xRef(X, t) = ((1 + t²) X₀, X₁, X₂)` satisfies the Eulerian
incompressible Euler equations and `RepairedSemiLagrangianMomentumEqs`, yet violates
`UnrepairedSemiLagrangianMomentumEqs` at `(xHat = e₀, t = 1)`. -/
theorem unrepairedSemiLagrangianMomentum_counterexample :
    ∃ (xAct xActInv xRef xRefInv u p : _),
      (∀ X s, xActInv (xAct X s) s = X) ∧
      (∀ x s, xAct (xActInv x s) s = x) ∧
      (∀ X s, xRefInv (xRef X s) s = X) ∧
      (∀ xhat s, xRef (xRefInv xhat s) s = xhat) ∧
      (∀ X s, u (xAct X s) s = lagrangianVelocity xAct X s) ∧
      (∀ x s, IncompressibleEulerEqs u p x s) ∧
      (let xMap := inducedActualToRef xAct xRefInv
       let xMapInv := inducedActualToRef xRef xActInv
       let xi := displacementForward xMap
       let uHat : VectorField := fun xhat s ↦ lagrangianVelocity xRef (xRefInv xhat s) s
       let uPull := xiPullbackVec xi u
       let pPull := xiPullback xi p
       let pStar := modifiedPressure pPull uPull
       (∀ xhat s, RepairedSemiLagrangianMomentumEqs uHat xi pStar xhat s) ∧
       (∀ xhat s, SemiLagrangianContinuityEqs uHat xi (displacementBackward xMapInv) xhat s) ∧
       ¬ UnrepairedSemiLagrangianMomentumEqs uHat xi pStar (EuclideanSpace.single 0 1) 1) := by
  let xAct : VectorField := fun X _ ↦ X
  let xActInv : VectorField := fun x _ ↦ x
  let xRef : VectorField := fun X t ↦ WithLp.toLp 2 ![(1 + t ^ 2) * X 0, X 1, X 2]
  let xRefInv : VectorField := fun xhat t ↦ WithLp.toLp 2 ![xhat 0 / (1 + t ^ 2), xhat 1, xhat 2]
  let u : VectorField := fun _ _ ↦ 0
  let p : ScalarField := fun _ _ ↦ 0
  refine ⟨xAct, xActInv, xRef, xRefInv, u, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X s; rfl
  · intro x s; rfl
  · intro X s
    have hpos : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    ext i; fin_cases i <;> simp [xRef, xRefInv, hpos]
  · intro xhat s
    have hpos : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i
    · change (1 + s ^ 2) * (xhat 0 / (1 + s ^ 2)) = xhat 0
      field_simp [hpos]
    · simp [xRef, xRefInv]
    · simp [xRef, xRefInv]
  · intro X s
    ext i
    simp [u, lagrangianVelocity_apply, xAct, partialT_def]
  · intro x s
    rw [incompressibleEulerEqs_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp [materialDeriv_def, partialT_def, partialX_def, u, p]
    · simp [divergence3_def, partialX_def, u]
  · dsimp only
    let xMap := inducedActualToRef xAct xRefInv
    let xMapInv := inducedActualToRef xRef xActInv
    let xi := displacementForward xMap
    let uHat : VectorField := fun xhat s ↦ lagrangianVelocity xRef (xRefInv xhat s) s
    let uPull := xiPullbackVec xi u
    let pPull := xiPullback xi p
    let pStar := modifiedPressure pPull uPull
    have huPull_zero : ∀ y s, uPull y s = 0 := fun y s ↦ by
      simp [uPull, xiPullbackVec_apply, u]
    have hxRef_diff : ∀ X s (i : Fin 3),
        HasDerivAt (fun r ↦ xRef X r i)
          (if i = 0 then (2 * s) * X 0 else 0) s := by
      intro X s i
      fin_cases i
      · change HasDerivAt (fun r ↦ (1 + r ^ 2) * X 0) ((2 * s) * X 0) s
        have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
          have hmul := (hasDerivAt_id s).fun_mul (hasDerivAt_id s)
          simpa [sq, two_mul] using hmul
        simpa using (((hasDerivAt_const s (1 : ℝ)).add hsq).mul_const (X 0))
      · change HasDerivAt (fun _ : ℝ ↦ X 1) 0 s
        exact hasDerivAt_const s (X 1)
      · change HasDerivAt (fun _ : ℝ ↦ X 2) 0 s
        exact hasDerivAt_const s (X 2)
    have huHat_eq : ∀ y s, uHat y s =
        WithLp.toLp 2 ![2 * s / (1 + s ^ 2) * y 0, 0, 0] := by
      intro y s
      ext i
      fin_cases i
      · have hd := (hxRef_diff (xRefInv y s) s 0).deriv
        change lagrangianVelocity xRef (xRefInv y s) s 0 = _
        rw [lagrangianVelocity_apply, partialT_def, hd]
        change (if (0 : Fin 3) = 0 then 2 * s * (y 0 / (1 + s ^ 2)) else 0) =
          2 * s / (1 + s ^ 2) * y 0
        simp only [ite_true]
        ring
      · have hd := (hxRef_diff (xRefInv y s) s 1).deriv
        change lagrangianVelocity xRef (xRefInv y s) s 1 = _
        rw [lagrangianVelocity_apply, partialT_def, hd]
        simp
      · have hd := (hxRef_diff (xRefInv y s) s 2).deriv
        change lagrangianVelocity xRef (xRefInv y s) s 2 = _
        rw [lagrangianVelocity_apply, partialT_def, hd]
        simp
    have hxi_eq : ∀ y s, xi y s = WithLp.toLp 2 ![-(s ^ 2 / (1 + s ^ 2)) * y 0, 0, 0] := by
      intro y s
      have hpos : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
      ext i
      fin_cases i
      · simp only [xi, displacementForward_apply, xMap, inducedActualToRef_apply, xAct, xRefInv,
          PiLp.sub_apply]
        change y 0 / (1 + s ^ 2) - y 0 = -(s ^ 2 / (1 + s ^ 2)) * y 0
        field_simp [hpos]
        ring
      · simp [xi, xMap, xAct, xRefInv]
      · simp [xi, xMap, xAct, xRefInv]
    have hxi_smooth : ∀ i : Fin 3, ∀ y s,
        ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ xi q.1 q.2 i) (y, s) := by
      intro i y s
      have hfun : (fun q : Coord3 × ℝ ↦ xi q.1 q.2 i) = fun q ↦
          if i = 0 then -(q.2 ^ 2 / (1 + q.2 ^ 2)) * q.1 0 else 0 := by
        funext q
        rw [hxi_eq]
        fin_cases i <;> rfl
      rw [hfun]
      split_ifs
      · have hden : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
        have hq0 : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ q.1 0) (y, s) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst).contDiffAt
        have hq2 : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ q.2) (y, s) := contDiff_snd.contDiffAt
        have hdiv : ContDiffAt ℝ 2 (fun q : Coord3 × ℝ ↦ q.2 ^ 2 / (1 + q.2 ^ 2)) (y, s) :=
          (hq2.pow 2).div (contDiffAt_const.add (hq2.pow 2)) hden
        exact hdiv.neg.mul hq0
      · exact contDiffAt_const
    have huHat_smooth : ∀ i : Fin 3, ∀ y s,
        ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ uHat q.1 q.2 i) (y, s) := by
      intro i y s
      have hfun : (fun q : Coord3 × ℝ ↦ uHat q.1 q.2 i) = fun q ↦
          if i = 0 then 2 * q.2 / (1 + q.2 ^ 2) * q.1 0 else 0 := by
        funext q
        rw [huHat_eq]
        fin_cases i <;> rfl
      rw [hfun]
      split_ifs
      · have hden : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
        have hq0 : ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ q.1 0) (y, s) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst).contDiffAt
        have hq2 : ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ q.2) (y, s) := contDiff_snd.contDiffAt
        have hdiv : ContDiffAt ℝ 1 (fun q : Coord3 × ℝ ↦ 2 * q.2 / (1 + q.2 ^ 2)) (y, s) :=
          (contDiffAt_const.mul hq2).div (contDiffAt_const.add (hq2.pow 2)) hden
        exact hdiv.mul hq0
      · exact contDiffAt_const
    have hDxi_eq : ∀ y s (i : Fin 3),
        materialDeriv uHat (fun z r ↦ xi z r i) y s = -uHat y s i := by
      intro y s i
      have h_eq := materialDeriv_xi_eq_uPull_sub_uHat (xAct := xAct)
        (xRef := xRef) (xRefInv := xRefInv) (u := u) (uHat := uHat) (xi := xi)
        (xhat := y) (t := s)
        (fun X r ↦ by
          have hpos : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
          ext j; fin_cases j <;> simp [xRef, xRefInv, hpos])
        (fun xhat' r ↦ by
          have hpos : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
          ext j
          fin_cases j
          · change (1 + r ^ 2) * (xhat' 0 / (1 + r ^ 2)) = xhat' 0
            field_simp [hpos]
          · simp [xRef, xRefInv]
          · simp [xRef, xRefInv])
        (fun z r ↦ displacementForward_apply xMap z r)
        (differentiableAt_const (xRefInv y s))
        (differentiableAt_coord3 fun j ↦ (hxRef_diff (xRefInv y s) s j).differentiableAt)
        (fun j ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ xi q1 q2 j)
          ((hxi_smooth j y s).differentiableAt (by norm_num)))
        (fun j ↦ (hxi_smooth j y s).differentiableAt (by norm_num))
        (fun X r ↦ by
          ext j; simp [u, lagrangianVelocity_apply, xAct, partialT_def])
        (fun X r ↦ by
          have hpos : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
          have hinv : xRefInv (xRef X r) r = X := by
            ext j; fin_cases j <;> simp [xRef, xRefInv, hpos]
          change lagrangianVelocity xRef (xRefInv (xRef X r) r) r = lagrangianVelocity xRef X r
          rw [hinv]) i
      simpa [u, xiPullbackVec_apply] using h_eq
    have hRep : ∀ xhat s, RepairedSemiLagrangianMomentumEqs uHat xi pStar xhat s := by
      intro xhat s
      have hpPull_diff : DifferentiableAt ℝ (fun y ↦ pPull y s) xhat := by
        have hfn : (fun y ↦ pPull y s) = fun _ ↦ 0 := by
          funext y
          simp [pPull, xiPullback_apply, p]
        rw [hfn]
        exact differentiableAt_const 0
      have huPull_ev : ∀ i : Fin 3, ∀ᶠ q in nhds (xhat, s),
          uPull q.1 q.2 i = uHat q.1 q.2 i + materialDeriv uHat (fun z r ↦ xi z r i) q.1 q.2 :=
        fun i ↦ Filter.Eventually.of_forall fun q ↦ by
          rw [hDxi_eq q.1 q.2 i, huPull_zero q.1 q.2]
          simp
      have hiff := (repairedSemiLagrangianMomentum_iff_pseudoLagrangianMomentum
        (uHat := uHat) (uPull := uPull) (xi := xi) (pPull := pPull) (xhat := xhat) (t := s)
        (fun i ↦ hxi_smooth i xhat s) (fun i ↦ huHat_smooth i xhat s) hpPull_diff huPull_ev)
      have hpStar_eq : modifiedPressure pPull uPull = pStar := rfl
      rw [hpStar_eq] at hiff
      refine hiff.mp fun i ↦ ?_
      have hzero_mat : ∀ k : Fin 3,
          materialDeriv uHat (fun y r ↦ uPull y r k) xhat s = 0 := fun k ↦ by
        simp [materialDeriv_def, partialT_def, partialX_def, huPull_zero]
      simp_rw [hzero_mat, mul_zero, Finset.sum_const_zero]
      simp [pPull, xiPullback_apply, p, partialX_def]
    refine ⟨hRep, ?_, ?_⟩
    · intro xhat s
      have heta_diff : DifferentiableAt ℝ (fun y ↦ displacementBackward xMapInv y s)
          (xhat + xi xhat s) := by
        have hfn : (fun y ↦ displacementBackward xMapInv y s) =
            fun y ↦ WithLp.toLp 2 ![s ^ 2 * y 0, 0, 0] := by
          funext y
          ext j
          fin_cases j <;> simp [displacementBackward_apply, xMapInv, inducedActualToRef_apply,
            xRef, xActInv]; ring
        rw [hfn]
        refine differentiableAt_coord3 fun j ↦ ?_
        fin_cases j
        · exact differentiableAt_const (s ^ 2) |>.mul
            (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
      have hLeft : ∀ᶠ y in nhds xhat,
          refFromDisp (displacementBackward xMapInv) (actualFromDisp xi y s) s = y :=
        Filter.Eventually.of_forall fun y ↦ by
          have hpos : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
          simp only [refFromDisp_displacementBackward]
          ext j
          fin_cases j
          · simp only [xMapInv, inducedActualToRef_apply, xRef, xActInv, actualFromDisp_apply,
              hxi_eq, PiLp.add_apply, Matrix.cons_val_zero]
            change (1 + s ^ 2) * (y 0 + -(s ^ 2 / (1 + s ^ 2)) * y 0) = y 0
            field_simp [hpos]
            ring
          · simp [xMapInv, inducedActualToRef_apply, xRef, xActInv, actualFromDisp_apply, hxi_eq]
          · simp [xMapInv, inducedActualToRef_apply, xRef, xActInv, actualFromDisp_apply, hxi_eq]
      have huHat_space : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ uHat y s i) xhat :=
        fun i ↦ differentiableAt_space_of_prod (φ := fun q1 q2 ↦ uHat q1 q2 i)
          ((huHat_smooth i xhat s).differentiableAt (by norm_num))
      have huPull_ev : ∀ i : Fin 3, ∀ᶠ y in nhds xhat,
          uPull y s i = uHat y s i + materialDeriv uHat (fun z r ↦ xi z r i) y s :=
        fun i ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [hDxi_eq y s i, huPull_zero y s]
          simp
      refine (semiLagrangianContinuity_iff_pseudoLagrangianContinuity
        (fun i ↦ hxi_smooth i xhat s) huHat_space heta_diff hLeft huPull_ev).mp ?_
      simp [partialX_def, huPull_zero]
    · intro hUnrep
      let x0 : Coord3 := EuclideanSpace.single 0 1
      have hmissing :=
        (unrepairedSemiLagrangianMomentum_iff_repaired_and_zero_grad (hRep x0 1)).mp hUnrep 0
      have hval :
          partialX 0 (fun y s ↦ ∑ k : Fin 3, uHat y s k *
            materialDeriv uHat (fun z r ↦ xi z r k) y s) x0 1 = -2 := by
        have hfn : (fun y s ↦ ∑ k : Fin 3, uHat y s k *
            materialDeriv uHat (fun z r ↦ xi z r k) y s) =
            fun y s ↦ -(2 * s / (1 + s ^ 2) * y 0) ^ 2 := by
          funext y s
          simp_rw [hDxi_eq y s]
          rw [Fin.sum_univ_three, huHat_eq y s]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        rw [hfn, partialX_def, Curvilinear.partialDeriv_eq_fderiv]
        have hfn1 : (fun y : Coord3 ↦ -((2 * (1 : ℝ) / (1 + (1 : ℝ) ^ 2) * y 0) ^ 2)) =
            fun y ↦ -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y) := by
          funext y
          change -((2 * (1 : ℝ) / (1 + (1 : ℝ) ^ 2) * y 0) ^ 2) = -(y 0 * y 0)
          ring
        have hfd := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x0)).fun_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x0))).fun_neg
        rw [hfn1, hfd.fderiv]
        simp [x0]
        norm_num
      linarith

end Papers.arxiv_2601_13237

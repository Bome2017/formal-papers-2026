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

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2602_19733.FixedPointIFT

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Descent and Heavy-Ball Update Maps

Formalization of gradient-based fixed-point update maps, contraction properties, and derivative
Lipschitz bounds for `arXiv:2602.19733v1` (*Understanding the Curse of Unrolling*), under
standard Lean axioms:

1. **Gradient descent and Heavy-ball update maps** (`rem:FixMap:Contraction` (ii),
   `itm:FixMap:GD:HB`, `main.tex:149-160`): `partialGradX`, `gdUpdateMap`, `hbUpdateMap`,
   `hbUpdateMapL2`, `contDiff_partialGradX`, `contDiff_gdUpdateMap`, `contDiff_hbUpdateMap`,
   `contDiff_hbUpdateMapL2`, `isC1Contraction_gdUpdateMap`,
   `isC1Contraction_gdUpdateMap_lt_two_div`, `not_isC1ContractionMap_hbUpdateMap`, and
   `not_isC1ContractionMap_hbUpdateMapL2`.
2. **Derivative Lipschitz continuity** (`rem:FixMap:Lipschitz:Derivative` (ii),
   `itm:Lipschitz:Derivative:GD:HB`, `main.tex:262`): `isLipschitzDeriv_gdUpdateMap`,
   `isLipschitzDeriv_hbUpdateMap`, `isLipschitzDeriv_hbUpdateMapL2`,
   `lipschitz_fderiv_gdUpdateMap`, and `lipschitz_fderiv_hbUpdateMap`.

## Source correspondence

- `rem:FixMap:Contraction` (ii) (`itm:FixMap:GD:HB`, `main.tex:149-160`): `partialGradX`,
  `gdUpdateMap`, `hbUpdateMap`, `hbUpdateMapL2`, `contDiff_partialGradX`, `contDiff_gdUpdateMap`,
  `contDiff_hbUpdateMap`, `contDiff_hbUpdateMapL2`, `isC1Contraction_gdUpdateMap`,
  `isC1Contraction_gdUpdateMap_lt_two_div`, `not_isC1ContractionMap_hbUpdateMap`,
  `not_isC1ContractionMap_hbUpdateMapL2`.
- `rem:FixMap:Lipschitz:Derivative` (ii) (`itm:Lipschitz:Derivative:GD:HB`, `main.tex:262`):
  `isLipschitzDeriv_gdUpdateMap`, `isLipschitzDeriv_hbUpdateMap`,
  `isLipschitzDeriv_hbUpdateMapL2`, `lipschitz_fderiv_gdUpdateMap`,
  `lipschitz_fderiv_hbUpdateMap`.
-/

public section

open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2602_19733

section GradientAndHeavyBallDefs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {U : Type*}

/-- Partial gradient of `f : X → U → ℝ` with respect to `x` at `(x, u)`. -/
noncomputable def partialGradX (f : X → U → ℝ) (x : X) (u : U) : X := gradient (fun x' ↦ f x' u) x

/-- Definitional unfolding of `partialGradX`. -/
theorem partialGradX_def (f : X → U → ℝ) (x : X) (u : U) :
    partialGradX f x u = gradient (fun x' ↦ f x' u) x := by rfl

/-- Parametric gradient-descent update map `A_α(x, u) := x - α • ∇_x f(x, u)`. -/
noncomputable def gdUpdateMap (f : X → U → ℝ) (α : ℝ) (x : X) (u : U) : X :=
  x - α • partialGradX f x u

/-- Function-level unfolding of `gdUpdateMap`. -/
theorem gdUpdateMap_def (f : X → U → ℝ) (α : ℝ) :
    gdUpdateMap f α = fun x u ↦ x - α • partialGradX f x u := by rfl

/-- Pointwise evaluation of `gdUpdateMap`. -/
@[simp] theorem gdUpdateMap_apply (f : X → U → ℝ) (α : ℝ) (x : X) (u : U) :
    gdUpdateMap f α x u = x - α • partialGradX f x u := by rfl

/-- Parametric Polyak Heavy-ball state-pair update map on `X × X`. -/
noncomputable def hbUpdateMap (f : X → U → ℝ) (α β : ℝ) (z : X × X) (u : U) : X × X :=
  Optimization.heavyBallStep (fun x ↦ partialGradX f x u) α β z

/-- Definitional unfolding of `hbUpdateMap` via `Optimization.heavyBallStep`. -/
theorem hbUpdateMap_def (f : X → U → ℝ) (α β : ℝ) (z : X × X) (u : U) :
    hbUpdateMap f α β z u = Optimization.heavyBallStep (fun x ↦ partialGradX f x u) α β z := by rfl

/-- First coordinate of `hbUpdateMap`. -/
@[simp] theorem hbUpdateMap_fst (f : X → U → ℝ) (α β : ℝ) (z : X × X) (u : U) :
    (hbUpdateMap f α β z u).1 = z.1 - α • partialGradX f z.1 u + β • (z.1 - z.2) := by rfl

/-- Second coordinate of `hbUpdateMap`. -/
@[simp] theorem hbUpdateMap_snd (f : X → U → ℝ) (α β : ℝ) (z : X × X) (u : U) :
    (hbUpdateMap f α β z u).2 = z.1 := by rfl

/-- Parametric Heavy-ball state-pair update map on `WithLp 2 (X × X)`. -/
noncomputable def hbUpdateMapL2 (f : X → U → ℝ) (α β : ℝ) (z : WithLp 2 (X × X)) (u : U) :
    WithLp 2 (X × X) :=
  WithLp.toLp 2 (hbUpdateMap f α β (WithLp.ofLp z) u)

/-- Definitional unfolding of `hbUpdateMapL2`. -/
theorem hbUpdateMapL2_def (f : X → U → ℝ) (α β : ℝ) (z : WithLp 2 (X × X)) (u : U) :
    hbUpdateMapL2 f α β z u = WithLp.toLp 2 (hbUpdateMap f α β (WithLp.ofLp z) u) := by rfl

/-- First coordinate of `hbUpdateMapL2`. -/
@[simp] theorem hbUpdateMapL2_fst (f : X → U → ℝ) (α β : ℝ) (z : WithLp 2 (X × X)) (u : U) :
    (hbUpdateMapL2 f α β z u).fst =
      z.fst - α • partialGradX f z.fst u + β • (z.fst - z.snd) := by rfl

/-- Second coordinate of `hbUpdateMapL2`. -/
@[simp] theorem hbUpdateMapL2_snd (f : X → U → ℝ) (α β : ℝ) (z : WithLp 2 (X × X)) (u : U) :
    (hbUpdateMapL2 f α β z u).snd = z.fst := by rfl

end GradientAndHeavyBallDefs

section SmoothnessAndContraction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- If `f` is jointly `C^2`, then `(x, u) ↦ ∇_x f(x, u)` is jointly `C^1`. -/
theorem contDiff_partialGradX {f : X → U → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (partialGradX f)) := by
  let inlCLM : (X × U →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ X (X × U) ℝ).flip (ContinuousLinearMap.inl ℝ X U)
  have hf' : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
    hf.fderiv_right (m := 1) (by norm_num)
  have hcomp : ContDiff ℝ 1 (fun p : X × U ↦
      (InnerProductSpace.toDual ℝ X).symm (inlCLM (fderiv ℝ (Function.uncurry f) p))) :=
    (InnerProductSpace.toDual ℝ X).symm.contDiff.comp (inlCLM.contDiff.comp hf')
  have heq : Function.uncurry (partialGradX f) = fun p : X × U ↦
      (InnerProductSpace.toDual ℝ X).symm (inlCLM (fderiv ℝ (Function.uncurry f) p)) := by
    ext ⟨x, u⟩
    have hdiff : DifferentiableAt ℝ (Function.uncurry f) (x, u) :=
      hf.contDiffAt.differentiableAt (by norm_num)
    have hslice : HasFDerivAt (Function.uncurry f ∘ fun x' : X ↦ (x', u))
        ((fderiv ℝ (Function.uncurry f) (x, u)).comp (ContinuousLinearMap.inl ℝ X U)) x :=
      hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x u)
    change partialGradX f x u = (InnerProductSpace.toDual ℝ X).symm
      ((fderiv ℝ (Function.uncurry f) (x, u)).comp (ContinuousLinearMap.inl ℝ X U))
    rw [partialGradX_def, ← hslice.fderiv, ← toDual_gradient]
    exact ((InnerProductSpace.toDual ℝ X).symm_apply_apply _).symm
  rwa [heq]

/-- Joint `C^1`-smoothness of `gdUpdateMap f α` for a jointly `C^2` objective `f`. -/
theorem contDiff_gdUpdateMap {f : X → U → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (α : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (gdUpdateMap f α)) :=
  contDiff_fst.sub (contDiff_const.smul (contDiff_partialGradX hf))

/-- Joint `C^1`-smoothness of `hbUpdateMap f α β` for a jointly `C^2` objective `f`. -/
theorem contDiff_hbUpdateMap {f : X → U → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) (α β : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (hbUpdateMap f α β)) := by
  have hx1 : ContDiff ℝ 1 (fun q : (X × X) × U ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have hx2 : ContDiff ℝ 1 (fun q : (X × X) × U ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  have hgrad : ContDiff ℝ 1 (fun q : (X × X) × U ↦ partialGradX f q.1.1 q.2) :=
    (contDiff_partialGradX hf).comp (hx1.prodMk contDiff_snd)
  exact ((hx1.sub (contDiff_const.smul hgrad)).add (contDiff_const.smul (hx1.sub hx2))).prodMk hx1

/-- Joint `C^1`-smoothness of `hbUpdateMapL2 f α β` for a jointly `C^2` objective `f`. -/
theorem contDiff_hbUpdateMapL2 {f : X → U → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (α β : ℝ) : ContDiff ℝ 1 (Function.uncurry (hbUpdateMapL2 f α β)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ X X
  exact e.symm.contDiff.comp ((contDiff_hbUpdateMap hf α β).comp
    ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd))

/-- Global `C^1`-contraction of gradient descent with modulus `1 - m(u) * α` for
`0 < α ≤ 2 / (m(u) + L(u))` on `m(u)`-strongly convex, `L(u)`-smooth `C^2` objectives. -/
theorem isC1Contraction_gdUpdateMap {f : X → U → ℝ} {m L : U → ℝ} {α : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hm : ∀ u : U, 0 < m u) (hmL : ∀ u : U, m u ≤ L u)
    (hstrong : ∀ u : U, StrongConvexOn Set.univ (m u) (fun x ↦ f x u))
    (hsmooth : ∀ u : U, TauCeti.HasLipschitzGrad (L u) (fun x ↦ f x u) (fun x ↦ partialGradX f x u))
    (hα0 : 0 < α) (hα : ∀ u : U, α ≤ 2 / (m u + L u)) :
    IsC1Contraction (gdUpdateMap f α) (fun u ↦ 1 - m u * α) := by
  rw [isC1Contraction_iff]
  refine ⟨contDiff_gdUpdateMap hf α, fun u ↦ ?_⟩
  have hLu : 0 < L u := (hm u).trans_le (hmL u)
  have hα_mul : α * (m u + L u) ≤ 2 := (le_div_iff₀ (add_pos (hm u) hLu)).mp (hα u)
  have hmα : m u * α ≤ 1 := by nlinarith [hmL u]
  refine ⟨sub_nonneg.mpr hmα, by linarith [mul_pos (hm u) hα0], fun x y ↦ ?_⟩
  simpa only [gdUpdateMap_apply] using
    TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      (hm u) hLu (hstrong u) (hsmooth u) hα0.le (hα u) hmα x y

/-- Global `C^1`-contraction of gradient descent across `0 < α < 2 / L(u)` with sharp worst-case
modulus `max |1 - α * m(u)| |1 - α * L(u)|`. -/
theorem isC1Contraction_gdUpdateMap_lt_two_div {f : X → U → ℝ} {m L : U → ℝ} {α : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hm : ∀ u : U, 0 < m u) (hmL : ∀ u : U, m u ≤ L u)
    (hstrong : ∀ u : U, StrongConvexOn Set.univ (m u) (fun x ↦ f x u))
    (hsmooth : ∀ u : U, TauCeti.HasLipschitzGrad (L u) (fun x ↦ f x u) (fun x ↦ partialGradX f x u))
    (hα0 : 0 < α) (hα : ∀ u : U, α < 2 / L u) :
    IsC1Contraction (gdUpdateMap f α) (fun u ↦ max |1 - α * m u| |1 - α * L u|) := by
  rw [isC1Contraction_iff]
  refine ⟨contDiff_gdUpdateMap hf α, fun u ↦ ?_⟩
  have hLu : 0 < L u := (hm u).trans_le (hmL u)
  have hαL : α * L u < 2 := (lt_div_iff₀ hLu).mp (hα u)
  have hαm_pos : 0 < α * m u := mul_pos hα0 (hm u)
  have hαL_pos : 0 < α * L u := mul_pos hα0 hLu
  have hαm : α * m u < 2 := (mul_le_mul_of_nonneg_left (hmL u) hα0.le).trans_lt hαL
  refine ⟨le_max_of_le_left (abs_nonneg _),
    max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩),
    fun x y ↦ ?_⟩
  have hsum : 0 < m u + L u := add_pos (hm u) hLu
  rcases le_or_gt α (2 / (m u + L u)) with hle | hgt
  · have hα_mul : α * (m u + L u) ≤ 2 := (le_div_iff₀ hsum).mp hle
    have hmα : m u * α ≤ 1 := by nlinarith [hmL u]
    have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      (hm u) hLu (hstrong u) (hsmooth u) hα0.le hle hmα x y
    have hmod : 1 - m u * α ≤ max |1 - α * m u| |1 - α * L u| :=
      (by linarith [le_abs_self (1 - α * m u)] : 1 - m u * α ≤ |1 - α * m u|).trans
        (le_max_left _ _)
    exact hstep.trans (mul_le_mul_of_nonneg_right hmod (norm_nonneg _))
  · set g : X → X := fun z ↦ partialGradX f z u
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      (hm u) hLu (hstrong u) (hsmooth u) x y
    have hnest_mul : m u * L u * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤
        (m u + L u) * ⟪g x - g y, x - y⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hnest hsum.le
      have hlhs : (m u + L u) * (m u * L u / (m u + L u) * ‖x - y‖ ^ 2 +
          1 / (m u + L u) * ‖g x - g y‖ ^ 2) = m u * L u * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 := by
        have hne : m u + L u ≠ 0 := hsum.ne'
        field_simp
      rwa [hlhs] at hmul
    have hinner_le : ⟪g x - g y, x - y⟫_ℝ ≤ L u * ‖x - y‖ ^ 2 :=
      (real_inner_le_norm (g x - g y) (x - y)).trans
        (by simpa only [mul_assoc, ← sq] using
          mul_le_mul_of_nonneg_right ((hsmooth u).lipschitz x y) (norm_nonneg (x - y)))
    have hcoeff_nn : 0 ≤ α * (α * (m u + L u) - 2) :=
      mul_nonneg hα0.le (sub_nonneg.mpr ((div_le_iff₀ hsum).mp hgt.le))
    have hexp : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * α * ⟪g x - g y, x - y⟫_ℝ + α ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [show (x - α • g x) - (y - α • g y) = (x - y) - α • (g x - g y) by rw [smul_sub]; abel,
        norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0.le, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    have hsq : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤ (|1 - α * L u| * ‖x - y‖) ^ 2 := by
      rw [hexp, mul_pow, sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hnest_mul (sq_nonneg α),
        mul_le_mul_of_nonneg_left hinner_le hcoeff_nn]
    exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- On any nontrivial state space `X`, `hbUpdateMap f α β` is never a global norm contraction in
its state variable. -/
theorem not_isC1ContractionMap_hbUpdateMap [Nontrivial X]
    (f : X → U → ℝ) (α β : ℝ) : ¬ IsC1ContractionMap (hbUpdateMap f α β) := by
  rw [isC1ContractionMap_iff]
  rintro ⟨ρ, hρ⟩
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X)
  let u : U := 0
  let z : X × X := (x₁, 0)
  let z' : X × X := (0, 0)
  have hz_norm : ‖z - z'‖ = ‖x₁‖ := by change max ‖x₁ - 0‖ ‖(0 : X) - 0‖ = ‖x₁‖; simp
  have hsnd : (hbUpdateMap f α β z u - hbUpdateMap f α β z' u).2 = x₁ := by simp [z, z']
  have hlower : ‖x₁‖ ≤ ‖hbUpdateMap f α β z u - hbUpdateMap f α β z' u‖ := by
    calc ‖x₁‖ = ‖(hbUpdateMap f α β z u - hbUpdateMap f α β z' u).2‖ := by rw [hsnd]
      _ ≤ ‖hbUpdateMap f α β z u - hbUpdateMap f α β z' u‖ := le_max_right _ _
  have hupper : ‖hbUpdateMap f α β z u - hbUpdateMap f α β z' u‖ ≤ ρ u * ‖x₁‖ := by
    simpa only [hz_norm] using hρ.lipschitz u z z'
  linarith [mul_lt_mul_of_pos_right (hρ.lt_one u) (norm_pos_iff.mpr hx₁)]

/-- On any nontrivial state space `X`, `hbUpdateMapL2 f α β` on `WithLp 2 (X × X)` is never a
global norm contraction in its state variable. -/
theorem not_isC1ContractionMap_hbUpdateMapL2 [Nontrivial X]
    (f : X → U → ℝ) (α β : ℝ) : ¬ IsC1ContractionMap (hbUpdateMapL2 f α β) := by
  rw [isC1ContractionMap_iff]
  rintro ⟨ρ, hρ⟩
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : X)
  let u : U := 0
  let z : WithLp 2 (X × X) := WithLp.toLp 2 (x₁, (0 : X))
  let z' : WithLp 2 (X × X) := WithLp.toLp 2 ((0 : X), (0 : X))
  have hz_norm : ‖z - z'‖ = ‖x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [z, z'])
  have hlow_sq : ‖x₁‖ ^ 2 ≤ ‖hbUpdateMapL2 f α β z u - hbUpdateMapL2 f α β z' u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hsnd : (hbUpdateMapL2 f α β z u - hbUpdateMapL2 f α β z' u).snd = x₁ := by simp [z, z']
    rw [hsnd]; linarith [sq_nonneg ‖(hbUpdateMapL2 f α β z u - hbUpdateMapL2 f α β z' u).fst‖]
  have hlower := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlow_sq
  have hupper : ‖hbUpdateMapL2 f α β z u - hbUpdateMapL2 f α β z' u‖ ≤ ρ u * ‖x₁‖ := by
    simpa only [hz_norm] using hρ.lipschitz u z z'
  linarith [mul_lt_mul_of_pos_right (hρ.lt_one u) (norm_pos_iff.mpr hx₁)]

end SmoothnessAndContraction

section DerivativeLipschitzGDHB

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

private lemma hasFDerivAt_partialGradX_fst {f : X → U → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (x : X) (u : U) :
    HasFDerivAt (fun x' ↦ partialGradX f x' u) (partialFDerivX (partialGradX f) x u) x := by
  rw [partialFDerivX_def]
  exact ((hg.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt
    (by norm_num)).hasFDerivAt

private lemma hasFDerivAt_partialGradX_snd {f : X → U → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (x : X) (u : U) :
    HasFDerivAt (fun u' ↦ partialGradX f x u') (partialFDerivU (partialGradX f) x u) u := by
  rw [partialFDerivU_def]
  exact ((hg.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt
    (by norm_num)).hasFDerivAt

private lemma partialFDerivX_gdUpdateMap {f : X → U → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (α : ℝ) (x : X) (u : U) :
    partialFDerivX (gdUpdateMap f α) x u =
      ContinuousLinearMap.id ℝ X - α • partialFDerivX (partialGradX f) x u := by
  rw [partialFDerivX_def]
  have hd : HasFDerivAt (fun x' ↦ gdUpdateMap f α x' u)
      (ContinuousLinearMap.id ℝ X - α • partialFDerivX (partialGradX f) x u) x :=
    (hasFDerivAt_id x).sub ((hasFDerivAt_partialGradX_fst hg x u).const_smul α)
  exact hd.fderiv

private lemma partialFDerivU_gdUpdateMap {f : X → U → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (α : ℝ) (x : X) (u : U) :
    partialFDerivU (gdUpdateMap f α) x u = -(α • partialFDerivU (partialGradX f) x u) := by
  rw [partialFDerivU_def]
  have hd : HasFDerivAt (fun u' ↦ gdUpdateMap f α x u')
      (0 - α • partialFDerivU (partialGradX f) x u) u :=
    (hasFDerivAt_const x u).sub ((hasFDerivAt_partialGradX_snd hg x u).const_smul α)
  simpa only [zero_sub] using hd.fderiv

/-- Derivative Lipschitz continuity of `gdUpdateMap f α` for a jointly `C^2` objective `f`. -/
theorem isLipschitzDeriv_gdUpdateMap {f : X → U → ℝ} {Lxx Lxu Ku : U → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hL : IsLipschitzDeriv (partialGradX f) Lxx Lxu Ku) (α : ℝ) :
    IsLipschitzDeriv (gdUpdateMap f α)
      (fun u ↦ |α| * Lxx u) (fun u ↦ |α| * Lxu u) (fun u ↦ |α| * Ku u) := by
  have hg := contDiff_partialGradX hf
  rw [isLipschitzDeriv_iff]; intro u
  refine ⟨mul_nonneg (abs_nonneg α) (hL.mx_nonneg u), mul_nonneg (abs_nonneg α) (hL.mu_nonneg u),
    mul_nonneg (abs_nonneg α) (hL.kappa_nonneg u), fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [partialFDerivX_gdUpdateMap hg α x u, partialFDerivX_gdUpdateMap hg α y u,
      show (ContinuousLinearMap.id ℝ X - α • partialFDerivX (partialGradX f) x u) -
          (ContinuousLinearMap.id ℝ X - α • partialFDerivX (partialGradX f) y u) =
        -(α • (partialFDerivX (partialGradX f) x u - partialFDerivX (partialGradX f) y u)) by
        rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.lip_x u x y) (abs_nonneg α)
  · rw [partialFDerivU_gdUpdateMap hg α x u, partialFDerivU_gdUpdateMap hg α y u,
      show -(α • partialFDerivU (partialGradX f) x u) -
          -(α • partialFDerivU (partialGradX f) y u) =
        -(α • (partialFDerivU (partialGradX f) x u - partialFDerivU (partialGradX f) y u)) by
        rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.lip_u u x y) (abs_nonneg α)
  · rw [partialFDerivU_gdUpdateMap hg α x u, norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hL.bound_u u x) (abs_nonneg α)

private lemma partialFDerivX_hbUpdateMap {f : X → U → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (α β : ℝ) (z : X × X) (u : U) :
    partialFDerivX (hbUpdateMap f α β) z u =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ X X -
          α • ((partialFDerivX (partialGradX f) z.1 u).comp (ContinuousLinearMap.fst ℝ X X)) +
          β • (ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X))
        (ContinuousLinearMap.fst ℝ X X) := by
  rw [partialFDerivX_def]
  let π₁ := ContinuousLinearMap.fst ℝ X X
  let π₂ := ContinuousLinearMap.snd ℝ X X
  have hg1 := (hasFDerivAt_partialGradX_fst hg z.1 u).comp z π₁.hasFDerivAt
  have hd : HasFDerivAt (fun z' : X × X ↦ hbUpdateMap f α β z' u)
      (ContinuousLinearMap.prod
        (π₁ - α • ((partialFDerivX (partialGradX f) z.1 u).comp π₁) + β • (π₁ - π₂)) π₁) z :=
    (((π₁.hasFDerivAt.sub (hg1.const_smul α)).add
      ((π₁.hasFDerivAt.sub π₂.hasFDerivAt).const_smul β))).prodMk π₁.hasFDerivAt
  exact hd.fderiv

private lemma partialFDerivU_hbUpdateMap {f : X → U → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry (partialGradX f))) (α β : ℝ) (z : X × X) (u : U) :
    partialFDerivU (hbUpdateMap f α β) z u =
      ContinuousLinearMap.prod (-(α • partialFDerivU (partialGradX f) z.1 u)) 0 := by
  rw [partialFDerivU_def]
  have hd : HasFDerivAt (fun u' ↦ hbUpdateMap f α β z u')
      (ContinuousLinearMap.prod (0 - α • partialFDerivU (partialGradX f) z.1 u + 0) 0) u :=
    (((hasFDerivAt_const z.1 u).sub
      ((hasFDerivAt_partialGradX_snd hg z.1 u).const_smul α)).add
      (hasFDerivAt_const (β • (z.1 - z.2)) u)).prodMk (hasFDerivAt_const z.1 u)
  rw [hd.fderiv]; ext du <;> simp

/-- Derivative Lipschitz continuity of `hbUpdateMap f α β` for a jointly `C^2` objective `f`. -/
theorem isLipschitzDeriv_hbUpdateMap {f : X → U → ℝ} {Lxx Lxu Ku : U → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hL : IsLipschitzDeriv (partialGradX f) Lxx Lxu Ku) (α β : ℝ) :
    IsLipschitzDeriv (hbUpdateMap f α β)
      (fun u ↦ |α| * Lxx u) (fun u ↦ |α| * Lxu u) (fun u ↦ |α| * Ku u) := by
  have hg := contDiff_partialGradX hf
  let π₁ := ContinuousLinearMap.fst ℝ X X
  let π₂ := ContinuousLinearMap.snd ℝ X X
  rw [isLipschitzDeriv_iff]; intro u
  refine ⟨mul_nonneg (abs_nonneg α) (hL.mx_nonneg u), mul_nonneg (abs_nonneg α) (hL.mu_nonneg u),
    mul_nonneg (abs_nonneg α) (hL.kappa_nonneg u), fun z z' ↦ ?_, fun z z' ↦ ?_, fun z ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (abs_nonneg α) (hL.mx_nonneg u)) (norm_nonneg _)) fun v ↦ ?_
    rw [sub_apply, partialFDerivX_hbUpdateMap hg α β z u, partialFDerivX_hbUpdateMap hg α β z' u]
    set D := partialFDerivX (partialGradX f) z.1 u - partialFDerivX (partialGradX f) z'.1 u
    have happly : ContinuousLinearMap.prod
          (π₁ - α • ((partialFDerivX (partialGradX f) z.1 u).comp π₁) + β • (π₁ - π₂)) π₁ v -
        ContinuousLinearMap.prod
          (π₁ - α • ((partialFDerivX (partialGradX f) z'.1 u).comp π₁) + β • (π₁ - π₂)) π₁ v =
        (-(α • D v.1), (0 : X)) := by
      ext
      · simp only [Prod.fst_sub, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', π₁, D]
        rw [smul_sub α, neg_sub]; abel
      · simp [π₁]
    rw [happly, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_neg, norm_smul,
      Real.norm_eq_abs]
    have hstep : ‖D v.1‖ ≤ Lxx u * ‖z - z'‖ * ‖v‖ := (D.le_opNorm v.1).trans
      ((mul_le_mul_of_nonneg_right (hL.lip_x u z.1 z'.1) (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (hL.mx_nonneg u))
          (le_max_left _ _) (norm_nonneg _) (mul_nonneg (hL.mx_nonneg u) (norm_nonneg _))))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (abs_nonneg α) (hL.mu_nonneg u)) (norm_nonneg _)) fun du ↦ ?_
    rw [sub_apply, partialFDerivU_hbUpdateMap hg α β z u, partialFDerivU_hbUpdateMap hg α β z' u]
    set D := partialFDerivU (partialGradX f) z.1 u - partialFDerivU (partialGradX f) z'.1 u
    have happly : ContinuousLinearMap.prod (-(α • partialFDerivU (partialGradX f) z.1 u))
          (0 : U →L[ℝ] X) du -
        ContinuousLinearMap.prod (-(α • partialFDerivU (partialGradX f) z'.1 u))
          (0 : U →L[ℝ] X) du = (-(α • D du), (0 : X)) := by
      ext
      · simp only [Prod.fst_sub, ContinuousLinearMap.prod_apply, neg_apply, smul_apply,
          sub_apply, D]
        rw [smul_sub, neg_sub]; abel
      · simp
    rw [happly, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_neg, norm_smul,
      Real.norm_eq_abs]
    have hstep : ‖D du‖ ≤ Lxu u * ‖z - z'‖ * ‖du‖ := (D.le_opNorm du).trans
      ((mul_le_mul_of_nonneg_right (hL.lip_u u z.1 z'.1) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (hL.mu_nonneg u)) (norm_nonneg _)))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (abs_nonneg α) (hL.kappa_nonneg u)) fun du ↦ ?_
    rw [partialFDerivU_hbUpdateMap hg α β z u]
    change ‖(-(α • partialFDerivU (partialGradX f) z.1 u du), (0 : X))‖ ≤ (|α| * Ku u) * ‖du‖
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_neg, norm_smul, Real.norm_eq_abs]
    have hstep := ((partialFDerivU (partialGradX f) z.1 u).le_opNorm du).trans
      (mul_le_mul_of_nonneg_right (hL.bound_u u z.1) (norm_nonneg _))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private lemma norm_lp2_fst_le (v : WithLp 2 (X × X)) : ‖v.fst‖ ≤ ‖v‖ := by
  have hsq : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖v.snd‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [CompleteSpace X] in
private lemma norm_lp2_symm_pair_zero (w : X) :
    ‖(WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm (w, (0 : X))‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- Derivative Lipschitz continuity of `hbUpdateMapL2 f α β` on `WithLp 2 (X × X)` for a jointly
`C^2` objective `f`. -/
theorem isLipschitzDeriv_hbUpdateMapL2 {f : X → U → ℝ} {Lxx Lxu Ku : U → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hL : IsLipschitzDeriv (partialGradX f) Lxx Lxu Ku) (α β : ℝ) :
    IsLipschitzDeriv (hbUpdateMapL2 f α β)
      (fun u ↦ |α| * Lxx u) (fun u ↦ |α| * Lxu u) (fun u ↦ |α| * Ku u) := by
  have hg := contDiff_partialGradX hf
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ X X
  let π₁ := ContinuousLinearMap.fst ℝ X X
  let π₂ := ContinuousLinearMap.snd ℝ X X
  have hfx : ∀ z u, partialFDerivX (hbUpdateMapL2 f α β) z u =
      e.symm.toContinuousLinearMap.comp
        ((partialFDerivX (hbUpdateMap f α β) (e z) u).comp e.toContinuousLinearMap) := by
    intro z u
    have hdiff : HasFDerivAt (fun p : X × X ↦ hbUpdateMap f α β p u)
        (partialFDerivX (hbUpdateMap f α β) (e z) u) (e z) := by
      rw [partialFDerivX_def]
      exact (((contDiff_hbUpdateMap hf α β).comp
        (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    rw [partialFDerivX_def]
    exact (e.symm.hasFDerivAt.comp z (hdiff.comp z e.hasFDerivAt)).fderiv
  have hfu : ∀ z u, partialFDerivU (hbUpdateMapL2 f α β) z u =
      e.symm.toContinuousLinearMap.comp (partialFDerivU (hbUpdateMap f α β) (e z) u) := by
    intro z u
    have hdiff : HasFDerivAt (fun u' ↦ hbUpdateMap f α β (e z) u')
        (partialFDerivU (hbUpdateMap f α β) (e z) u) u := by
      rw [partialFDerivU_def]
      exact (((contDiff_hbUpdateMap hf α β).comp
        (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    rw [partialFDerivU_def]
    exact (e.symm.hasFDerivAt.comp u hdiff).fderiv
  rw [isLipschitzDeriv_iff]; intro u
  refine ⟨mul_nonneg (abs_nonneg α) (hL.mx_nonneg u), mul_nonneg (abs_nonneg α) (hL.mu_nonneg u),
    mul_nonneg (abs_nonneg α) (hL.kappa_nonneg u), fun z z' ↦ ?_, fun z z' ↦ ?_, fun z ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (abs_nonneg α) (hL.mx_nonneg u)) (norm_nonneg _)) fun v ↦ ?_
    rw [sub_apply, hfx z u, hfx z' u, partialFDerivX_hbUpdateMap hg α β (e z) u,
      partialFDerivX_hbUpdateMap hg α β (e z') u]
    set D := partialFDerivX (partialGradX f) (e z).1 u - partialFDerivX (partialGradX f) (e z').1 u
    have happly : e.symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.prod
            (π₁ - α • ((partialFDerivX (partialGradX f) (e z).1 u).comp π₁) +
              β • (π₁ - π₂)) π₁).comp e.toContinuousLinearMap) v -
        e.symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.prod
            (π₁ - α • ((partialFDerivX (partialGradX f) (e z').1 u).comp π₁) +
              β • (π₁ - π₂)) π₁).comp e.toContinuousLinearMap) v =
        e.symm (-(α • D (e v).1), (0 : X)) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← map_sub]
      refine congr_arg e.symm (Prod.ext ?_ (by simp [π₁]))
      simp only [Prod.fst_sub, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe,
        π₁, D]
      rw [smul_sub α, neg_sub]; abel
    rw [happly, norm_lp2_symm_pair_zero, norm_neg, norm_smul, Real.norm_eq_abs]
    have hstep : ‖D (e v).1‖ ≤ Lxx u * ‖z - z'‖ * ‖v‖ := (D.le_opNorm (e v).1).trans
      ((mul_le_mul_of_nonneg_right (hL.lip_x u (e z).1 (e z').1) (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (norm_lp2_fst_le (z - z')) (hL.mx_nonneg u))
          (norm_lp2_fst_le v) (norm_nonneg _) (mul_nonneg (hL.mx_nonneg u) (norm_nonneg _))))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (abs_nonneg α) (hL.mu_nonneg u)) (norm_nonneg _)) fun du ↦ ?_
    rw [sub_apply, hfu z u, hfu z' u, partialFDerivU_hbUpdateMap hg α β (e z) u,
      partialFDerivU_hbUpdateMap hg α β (e z') u]
    set D := partialFDerivU (partialGradX f) (e z).1 u - partialFDerivU (partialGradX f) (e z').1 u
    have happly : e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.prod (-(α • partialFDerivU (partialGradX f) (e z).1 u))
            (0 : U →L[ℝ] X)) du -
        e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.prod (-(α • partialFDerivU (partialGradX f) (e z').1 u))
            (0 : U →L[ℝ] X)) du =
        e.symm (-(α • D du), (0 : X)) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← map_sub]
      refine congr_arg e.symm (Prod.ext ?_ (by simp))
      simp only [Prod.fst_sub, ContinuousLinearMap.prod_apply, neg_apply, smul_apply, sub_apply, D]
      rw [smul_sub, neg_sub]; abel
    rw [happly, norm_lp2_symm_pair_zero, norm_neg, norm_smul, Real.norm_eq_abs]
    have hstep : ‖D du‖ ≤ Lxu u * ‖z - z'‖ * ‖du‖ := (D.le_opNorm du).trans
      ((mul_le_mul_of_nonneg_right (hL.lip_u u (e z).1 (e z').1) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_lp2_fst_le (z - z')) (hL.mu_nonneg u)) (norm_nonneg _)))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (abs_nonneg α) (hL.kappa_nonneg u)) fun du ↦ ?_
    rw [hfu z u, partialFDerivU_hbUpdateMap hg α β (e z) u]
    change ‖e.symm (-(α • partialFDerivU (partialGradX f) (e z).1 u du), (0 : X))‖ ≤
      (|α| * Ku u) * ‖du‖
    rw [norm_lp2_symm_pair_zero, norm_neg, norm_smul, Real.norm_eq_abs]
    have hstep := ((partialFDerivU (partialGradX f) (e z).1 u).le_opNorm du).trans
      (mul_le_mul_of_nonneg_right (hL.bound_u u (e z).1) (norm_nonneg _))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)

/-- Global Lipschitz continuity of the total Fréchet derivative `D A_α` of `gdUpdateMap f α`
when `D(∇_x f)` is globally `M`-Lipschitz (`rem:FixMap:Lipschitz:Derivative` (ii)). -/
theorem lipschitz_fderiv_gdUpdateMap {f : X → U → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hM : 0 ≤ M)
    (hLip : ∀ p q : X × U,
      ‖fderiv ℝ (Function.uncurry (partialGradX f)) p -
        fderiv ℝ (Function.uncurry (partialGradX f)) q‖ ≤ M * ‖p - q‖)
    (α : ℝ) (p q : X × U) :
    ‖fderiv ℝ (Function.uncurry (gdUpdateMap f α)) p -
      fderiv ℝ (Function.uncurry (gdUpdateMap f α)) q‖ ≤ (|α| * M) * ‖p - q‖ := by
  have hg := contDiff_partialGradX hf
  have hfd : ∀ r : X × U, fderiv ℝ (Function.uncurry (gdUpdateMap f α)) r =
      ContinuousLinearMap.fst ℝ X U - α • fderiv ℝ (Function.uncurry (partialGradX f)) r := by
    intro r
    have hdiff : HasFDerivAt (Function.uncurry (partialGradX f))
        (fderiv ℝ (Function.uncurry (partialGradX f)) r) r :=
      (hg.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    exact ((ContinuousLinearMap.fst ℝ X U).hasFDerivAt.sub (hdiff.const_smul α)).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (abs_nonneg α) hM) (norm_nonneg _)) fun v ↦ ?_
  rw [hfd p, hfd q,
    show (ContinuousLinearMap.fst ℝ X U - α • fderiv ℝ (Function.uncurry (partialGradX f)) p) -
        (ContinuousLinearMap.fst ℝ X U - α • fderiv ℝ (Function.uncurry (partialGradX f)) q) =
      -(α • (fderiv ℝ (Function.uncurry (partialGradX f)) p -
        fderiv ℝ (Function.uncurry (partialGradX f)) q)) by rw [smul_sub]; abel,
    neg_apply, smul_apply, norm_neg, norm_smul, Real.norm_eq_abs]
  set D := fderiv ℝ (Function.uncurry (partialGradX f)) p -
    fderiv ℝ (Function.uncurry (partialGradX f)) q
  have hstep : ‖D v‖ ≤ M * ‖p - q‖ * ‖v‖ :=
    (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hLip p q) (norm_nonneg v))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)

/-- Global Lipschitz continuity of the total Fréchet derivative `D A_{α,β}` of `hbUpdateMap f α β`
when `D(∇_x f)` is globally `M`-Lipschitz (`rem:FixMap:Lipschitz:Derivative` (ii)). -/
theorem lipschitz_fderiv_hbUpdateMap {f : X → U → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hM : 0 ≤ M)
    (hLip : ∀ p q : X × U,
      ‖fderiv ℝ (Function.uncurry (partialGradX f)) p -
        fderiv ℝ (Function.uncurry (partialGradX f)) q‖ ≤ M * ‖p - q‖)
    (α β : ℝ) (p q : (X × X) × U) :
    ‖fderiv ℝ (Function.uncurry (hbUpdateMap f α β)) p -
      fderiv ℝ (Function.uncurry (hbUpdateMap f α β)) q‖ ≤ (|α| * M) * ‖p - q‖ := by
  have hg := contDiff_partialGradX hf
  let π₁ := ContinuousLinearMap.fst ℝ X X
  let π₂ := ContinuousLinearMap.snd ℝ X X
  let q₁ := ContinuousLinearMap.fst ℝ (X × X) U
  let q₂ := ContinuousLinearMap.snd ℝ (X × X) U
  let proj : (X × X) × U →L[ℝ] X × U := ContinuousLinearMap.prod (π₁.comp q₁) q₂
  have hproj_norm : ∀ v : (X × X) × U, ‖proj v‖ ≤ ‖v‖ := fun v ↦
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  have hfd : ∀ r : (X × X) × U, fderiv ℝ (Function.uncurry (hbUpdateMap f α β)) r =
      ContinuousLinearMap.prod
        (π₁.comp q₁ - α • ((fderiv ℝ (Function.uncurry (partialGradX f)) (proj r)).comp proj) +
          β • (π₁.comp q₁ - π₂.comp q₁))
        (π₁.comp q₁) := by
    intro r
    have hdiff : HasFDerivAt (Function.uncurry (partialGradX f))
        (fderiv ℝ (Function.uncurry (partialGradX f)) (proj r)) (proj r) :=
      (hg.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hdiff.comp r proj.hasFDerivAt
    have hd : HasFDerivAt (Function.uncurry (hbUpdateMap f α β))
        (ContinuousLinearMap.prod
          (π₁.comp q₁ - α • ((fderiv ℝ (Function.uncurry (partialGradX f)) (proj r)).comp proj) +
            β • (π₁.comp q₁ - π₂.comp q₁))
          (π₁.comp q₁)) r :=
      ((((π₁.comp q₁).hasFDerivAt.sub (hcomp.const_smul α)).add
        (((π₁.comp q₁).hasFDerivAt.sub (π₂.comp q₁).hasFDerivAt).const_smul β))).prodMk
        (π₁.comp q₁).hasFDerivAt
    exact hd.fderiv
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (abs_nonneg α) hM) (norm_nonneg _)) fun v ↦ ?_
  rw [sub_apply, hfd p, hfd q]
  set D := fderiv ℝ (Function.uncurry (partialGradX f)) (proj p) -
    fderiv ℝ (Function.uncurry (partialGradX f)) (proj q)
  have happly : ContinuousLinearMap.prod
        (π₁.comp q₁ - α • ((fderiv ℝ (Function.uncurry (partialGradX f)) (proj p)).comp proj) +
          β • (π₁.comp q₁ - π₂.comp q₁))
        (π₁.comp q₁) v -
      ContinuousLinearMap.prod
        (π₁.comp q₁ - α • ((fderiv ℝ (Function.uncurry (partialGradX f)) (proj q)).comp proj) +
          β • (π₁.comp q₁ - π₂.comp q₁))
        (π₁.comp q₁) v =
      (-(α • D (proj v)), (0 : X)) := by
    ext
    · simp only [Prod.fst_sub, ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, π₁, π₂, q₁, q₂, proj, D]
      rw [smul_sub α, neg_sub]; abel
    · simp [π₁, q₁]
  rw [happly, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_neg, norm_smul,
    Real.norm_eq_abs]
  have hproj_pq : ‖proj p - proj q‖ ≤ ‖p - q‖ := by
    rw [← map_sub]; exact hproj_norm (p - q)
  have hstep : ‖D (proj v)‖ ≤ M * ‖p - q‖ * ‖v‖ := (D.le_opNorm (proj v)).trans
    ((mul_le_mul_of_nonneg_right (hLip (proj p) (proj q)) (norm_nonneg _)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hproj_pq hM)
        (hproj_norm v) (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep (abs_nonneg α)

end DerivativeLipschitzGDHB

end Papers.arxiv_2602_19733

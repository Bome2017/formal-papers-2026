module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00298.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Genuine-Carrier Counterexamples (`arXiv:2605.00298v1`)

Genuine-carrier disproofs and counterexamples on `EuclideanSpace ℝ (Fin d)` under all standing and
local assumptions of Budhraja, Gangrade, Olshevsky, and Saligrama, *Data Deletion Can Help in
Adaptive RL* (`arXiv:2605.00298v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00298.not_smoothRegularizerLiteral_of_isStronglyConvexHessian`,
  `Papers.arxiv_2605_00298.not_smoothRegularizerLiteral_of_stronglyConvex`: incompatibility of
  the global regularizer gradient bound `‖∇R(w)‖ ≤ G_R` with `‖∇ℓ(w; z)‖ ≤ G` and `α`-strong
  convexity (`α > 0`) on `ℝ^d` for `d ≥ 1`.
* `Papers.arxiv_2605_00298.cornerLoss`, `Papers.arxiv_2605_00298.cornerReg`,
  `Papers.arxiv_2605_00298.smoothLoss_cornerLoss`,
  `Papers.arxiv_2605_00298.smoothRegularizer_cornerReg`,
  `Papers.arxiv_2605_00298.allSamplesStronglyConvex_corner`,
  `Papers.arxiv_2605_00298.not_differentiableAt_deriv_pathTestLoss_corner`: explicit `C²` loss
  and regularizer with Lipschitz Hessians and `2`-strong convexity on `EuclideanSpace ℝ (Fin 1)` for
  which `deriv (pathTestLoss ...)` is not differentiable at `t = 1 / 2`.
* `Papers.arxiv_2605_00298.ridgeExampleFeatures`,
  `Papers.arxiv_2605_00298.ridgeExampleTarget`,
  `Papers.arxiv_2605_00298.ridgeExampleTestDist`,
  `Papers.arxiv_2605_00298.isCleanIsotropicTestDist_ridgeExampleTestDist`,
  `Papers.arxiv_2605_00298.ridgeExample_parameter_conditions`,
  `Papers.arxiv_2605_00298.not_exists_grad_bound_ridgeLoss`,
  `Papers.arxiv_2605_00298.testRisk_lt_expectedDeletedTestLoss_ridgeExample`: concrete
  `d = 2, N = 2` ridge-regression instance satisfying every hypothesis of the ridge-regression
  corollary while having unbounded loss gradient in `w` and strictly increasing test risk upon
  uniform deletion at the zero-noise realization `η = 0`.

## Source correspondence

* Assumptions `as:smooth`, `as:reg`, `as:strong convexity` (`root.tex:677-706`):
  `not_smoothRegularizerLiteral_of_isStronglyConvexHessian` and
  `not_smoothRegularizerLiteral_of_stronglyConvex`.
* Uniform second-derivative bound proof (`lem:second der bound`, `root.tex:1147-1153, 1181`):
  `cornerLoss`, `cornerReg`, and `not_differentiableAt_deriv_pathTestLoss_corner`.
* Ridge-regression application and corollary (`root.tex:779-806`):
  `ridgeExample_parameter_conditions`, `not_exists_grad_bound_ridgeLoss`, and
  `testRisk_lt_expectedDeletedTestLoss_ridgeExample`.

## Formalization Notes

* Documents the three source discrepancies recorded in `README.md#formalization-notes`:
  (1) global `‖∇R(w)‖ ≤ G_R` in `as:reg` (`root.tex:692-697`) contradicts `as:smooth` and
  `as:strong convexity` (`α > 0, d ≥ 1`);
  (2) `C²` regularity with Lipschitz Hessians does not imply pointwise differentiability of `f_i'`
  on `[0, 1]` (`root.tex:1157, 1181`);
  (3) squared ridge loss violates the global gradient bound in `as:smooth`, and beneficial deletion
  in the ridge corollary holds in expectation over `η ~ N(0, σ² I_N)` rather than for every fixed
  sample realization (`η = 0`).
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

/-! ### Counterexample 1: Bounded Regularizer Gradient vs. Strong Convexity -/

/-- For `d ≥ 1` and `α > 0`, a loss with bounded gradient `SmoothLoss ℓ G H β` and a regularizer
with bounded gradient `SmoothRegularizerLiteral R G_R H_R β_R` cannot make `F_S` `α`-strongly
convex on `ℝ^d` for any sample `S : Fin N → Z`. -/
theorem not_smoothRegularizerLiteral_of_isStronglyConvexHessian {d N : ℕ} [NeZero d] {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β G_R H_R β_R lam α : ℝ} (S : Fin N → Z) (hα : 0 < α)
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizerLiteral R G_R H_R β_R)
    (hSC : IsStronglyConvexHessian (empiricalObjective ℓ R lam S) α) : False := by
  let B : ℝ := (N : ℝ) * max G 0 + |lam| * max G_R 0
  have hB_nonneg : 0 ≤ B := by positivity
  have hgrad_le : ∀ w, ‖gradient (empiricalObjective ℓ R lam S) w‖ ≤ B := fun w ↦ by
    rw [gradient_empiricalObjective hL hR.toSmoothRegularizer lam S w]
    calc ‖(∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w) + lam • gradient R w‖
        ≤ ‖∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w‖ + ‖lam • gradient R w‖ := norm_add_le _ _
      _ ≤ (∑ i : Fin N, ‖gradient (fun u ↦ ℓ u (S i)) w‖) + |lam| * ‖gradient R w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact norm_sum_le Finset.univ _
      _ ≤ (∑ _i : Fin N, max G 0) + |lam| * max G_R 0 := by
        gcongr with i
        · exact (hL.grad_norm_le w (S i)).trans (le_max_left G 0)
        · exact (hR.grad_norm_le w).trans (le_max_left G_R 0)
      _ = B := by simp [B]
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  let t : ℝ := (2 * B + 1) / α
  have ht_pos : 0 < t := by positivity
  have hC2 := contDiff_empiricalObjective hL hR.toSmoothRegularizer lam S
  have hlb := gradient_norm_lower_bound_of_stronglyConvex hC2 hSC 0 (t • e)
  have hnorm_te : ‖t • e - 0‖ = t := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he, mul_one]
  rw [hnorm_te] at hlb
  have hub : ‖gradient (empiricalObjective ℓ R lam S) (t • e) -
      gradient (empiricalObjective ℓ R lam S) 0‖ ≤ 2 * B := by
    calc ‖gradient (empiricalObjective ℓ R lam S) (t • e) -
            gradient (empiricalObjective ℓ R lam S) 0‖
        ≤ ‖gradient (empiricalObjective ℓ R lam S) (t • e)‖ +
            ‖gradient (empiricalObjective ℓ R lam S) 0‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hgrad_le (t • e)) (hgrad_le 0)
      _ = 2 * B := by ring
  have hmul : α * t = 2 * B + 1 := mul_div_cancel₀ (2 * B + 1) hα.ne'
  linarith

/-- For `d ≥ 1` and `α > 0`, `SmoothLoss ℓ G H β`, `SmoothRegularizerLiteral R G_R H_R β_R`, and
`AllSamplesStronglyConvex ℓ R lam α` are mutually inconsistent. -/
theorem not_smoothRegularizerLiteral_of_stronglyConvex {d : ℕ} [NeZero d] {Z : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {G H β G_R H_R β_R lam α : ℝ} (hα : 0 < α)
    (hL : SmoothLoss ℓ G H β) (hR : SmoothRegularizerLiteral R G_R H_R β_R)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) : False :=
  not_smoothRegularizerLiteral_of_isStronglyConvexHessian Fin.elim0 hα hL hR
    ((allSamplesStronglyConvex_iff ℓ R lam α).mp hSC 0 Fin.elim0)

/-! ### Counterexample 2: `C²` + Lipschitz-Hessian Non-Differentiability of `f_i'` -/

/-- One-dimensional smooth convex loss `ℓ(w; z) := 2 (w_0 + √(1 + w_0²))` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cornerLoss (w : EuclideanSpace ℝ (Fin 1)) (_ : Unit) : ℝ :=
  2 * (w 0 + √(1 + (w 0) ^ 2))

theorem cornerLoss_def :
    cornerLoss = fun w _ ↦ 2 * (w 0 + √(1 + (w 0) ^ 2)) := by rfl

@[simp]
theorem cornerLoss_apply (w : EuclideanSpace ℝ (Fin 1)) (z : Unit) :
    cornerLoss w z = 2 * (w 0 + √(1 + (w 0) ^ 2)) := by rfl

/-- One-dimensional `C²` strongly convex regularizer on `EuclideanSpace ℝ (Fin 1)` whose second
derivative `2 + min 1 |w_0|` is `1`-Lipschitz with a non-differentiable corner at `w_0 = 0`. -/
noncomputable def cornerReg (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(w 0) + (w 0) ^ 2 +
    if |w 0| ≤ 1 then |w 0| ^ 3 / 6 else (w 0) ^ 2 / 2 - |w 0| / 2 + 1 / 6

theorem cornerReg_def :
    cornerReg = fun w ↦ -(w 0) + (w 0) ^ 2 +
      if |w 0| ≤ 1 then |w 0| ^ 3 / 6 else (w 0) ^ 2 / 2 - |w 0| / 2 + 1 / 6 := by rfl

@[simp]
theorem cornerReg_apply (w : EuclideanSpace ℝ (Fin 1)) :
    cornerReg w = -(w 0) + (w 0) ^ 2 +
      if |w 0| ≤ 1 then |w 0| ^ 3 / 6 else (w 0) ^ 2 / 2 - |w 0| / 2 + 1 / 6 := by rfl

private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private theorem norm_fin1_eq (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
  have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq_eq_abs] at h1

private theorem eq_single_fin1 (w : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single 0 (w 0) = w := by
  ext j
  fin_cases j
  simp

private theorem gradient_comp_coord0 {g : ℝ → ℝ} {d : ℝ} (w : EuclideanSpace ℝ (Fin 1))
    (hg : HasDerivAt g d (w 0)) :
    gradient (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u 0)) w = EuclideanSpace.single 0 d := by
  change gradient (g ∘ coord0CLM) w = _
  have hcomp := hg.hasFDerivAt.comp w coord0CLM.hasFDerivAt
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hcomp using 1
  ext v
  simp [coord0CLM, EuclideanSpace.inner_single_left]
  ring

private theorem hessianOp_comp_coord0 {g g' : ℝ → ℝ} {d2 : ℝ} (w : EuclideanSpace ℝ (Fin 1))
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : HasDerivAt g' d2 (w 0)) :
    hessianOp (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u 0)) w =
      d2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let singleCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have hgrad_eq : gradient (fun u : EuclideanSpace ℝ (Fin 1) ↦ g (u 0)) =
      fun u ↦ singleCLM (g' (coord0CLM u)) := by
    ext u j
    fin_cases j
    rw [gradient_comp_coord0 u (hg (u 0))]
    simp [singleCLM, coord0CLM]
  rw [hessianOp_apply_eq_fderiv, hgrad_eq]
  have h1 := hg'.hasFDerivAt.comp w coord0CLM.hasFDerivAt
  have h2 := singleCLM.hasFDerivAt.comp w h1
  change fderiv ℝ (singleCLM ∘ (g' ∘ coord0CLM)) w = _
  rw [h2.fderiv]
  ext v j
  fin_cases j
  simp [singleCLM, coord0CLM]
  ring

private noncomputable def cornerLoss1D (x : ℝ) : ℝ := 2 * (x + √(1 + x ^ 2))
private noncomputable def cornerLossD1 (x : ℝ) : ℝ := 2 * (1 + x / √(1 + x ^ 2))
private noncomputable def cornerLossD2 (x : ℝ) : ℝ := 2 / ((1 + x ^ 2) * √(1 + x ^ 2))
private noncomputable def cornerLossD3 (x : ℝ) : ℝ :=
  -(6 * x) / ((1 + x ^ 2) ^ 2 * √(1 + x ^ 2))

private theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private theorem sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos x)

private theorem one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ √(1 + x ^ 2) := by
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

private theorem abs_le_sqrt_one_add_sq (x : ℝ) : |x| ≤ √(1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private theorem hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (x / √(1 + x ^ 2)) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by simp)
  convert hpoly.sqrt (one_add_sq_pos x).ne' using 1
  have hne : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  field_simp

private theorem hasDerivAt_cornerLoss1D (x : ℝ) :
    HasDerivAt cornerLoss1D (cornerLossD1 x) x :=
  ((hasDerivAt_id x).add (hasDerivAt_sqrt_one_add_sq x)).const_mul 2

private theorem hasDerivAt_cornerLossD1 (x : ℝ) :
    HasDerivAt cornerLossD1 (cornerLossD2 x) x := by
  have hne : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hquot := (hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq x) hne
  have hsum := (hasDerivAt_const x (1 : ℝ)).add hquot
  convert hsum.const_mul 2 using 1
  · rfl
  · simp only [cornerLossD2, id_eq, zero_add]
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    have hne2 : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'
    field_simp
    nlinarith [hsq]

private theorem hasDerivAt_cornerLossD2 (x : ℝ) :
    HasDerivAt cornerLossD2 (cornerLossD3 x) x := by
  have hne_s : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hne_p : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by simp)
  have hprod := hpoly.mul (hasDerivAt_sqrt_one_add_sq x)
  have hinv := (hasDerivAt_const x (2 : ℝ)).div hprod (mul_ne_zero hne_p hne_s)
  convert hinv using 1
  · rfl
  · simp only [cornerLossD3, Pi.mul_apply, zero_mul, zero_sub]
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    field_simp
    rw [hsq]
    ring

private theorem cornerLossD1_pos (x : ℝ) : 0 < cornerLossD1 x := by
  have hs : 0 < √(1 + x ^ 2) := sqrt_one_add_sq_pos x
  have hlt : -√(1 + x ^ 2) < x := by
    have hsq : x ^ 2 < 1 + x ^ 2 := by linarith
    have habs : |x| < √(1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) hsq
    linarith [(abs_lt.mp habs).1]
  have hdiv : -1 < x / √(1 + x ^ 2) := by
    rw [lt_div_iff₀ hs]
    linarith
  simp only [cornerLossD1]
  linarith

private theorem abs_cornerLossD1_le (x : ℝ) : |cornerLossD1 x| ≤ 4 := by
  have hs : 0 < √(1 + x ^ 2) := sqrt_one_add_sq_pos x
  have habs := abs_le_sqrt_one_add_sq x
  have hdiv : x / √(1 + x ^ 2) ≤ 1 := (div_le_one hs).mpr ((le_abs_self x).trans habs)
  rw [abs_of_pos (cornerLossD1_pos x)]
  simp only [cornerLossD1]
  linarith

private theorem cornerLossD2_pos (x : ℝ) : 0 < cornerLossD2 x := by
  simp only [cornerLossD2]
  have := one_add_sq_pos x
  have := sqrt_one_add_sq_pos x
  positivity

private theorem abs_cornerLossD2_le (x : ℝ) : |cornerLossD2 x| ≤ 2 := by
  rw [abs_of_pos (cornerLossD2_pos x)]
  simp only [cornerLossD2]
  have h1 : 1 ≤ 1 + x ^ 2 := by nlinarith
  have h2 : 1 ≤ √(1 + x ^ 2) := one_le_sqrt_one_add_sq x
  have hden : 1 ≤ (1 + x ^ 2) * √(1 + x ^ 2) := by nlinarith
  exact div_le_self (by norm_num) hden

private theorem abs_cornerLossD3_le (x : ℝ) : |cornerLossD3 x| ≤ 6 := by
  rw [cornerLossD3, abs_div, abs_neg, abs_mul, show |(6 : ℝ)| = 6 by norm_num]
  have hs : 0 < √(1 + x ^ 2) := sqrt_one_add_sq_pos x
  have hp : 1 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  have hden_pos : 0 < (1 + x ^ 2) ^ 2 * √(1 + x ^ 2) := by positivity
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have habs := abs_le_sqrt_one_add_sq x
  nlinarith

private theorem lipschitz_of_hasDerivAt_le {f f' : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ C) (u v : ℝ) :
    |f u - f v| ≤ C * |u - v| := by
  wlog huv : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this v u (le_of_not_ge huv)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := v) (b := u) (f := f) (f' := f') (C := C)
    (fun x _ ↦ (hf x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hb x)
    u ⟨huv, le_rfl⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using hseg

/-- `cornerLoss` satisfies `SmoothLoss cornerLoss 4 2 6` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem smoothLoss_cornerLoss : SmoothLoss cornerLoss 4 2 6 where
  contDiff _ := by
    have h1 : ContDiff ℝ 2 cornerLoss1D := by
      refine contDiff_const.mul (contDiff_id.add ?_)
      exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ (one_add_sq_pos x).ne'
    exact h1.comp coord0CLM.contDiff
  grad_norm_le w _ := by
    have heq : (fun u ↦ cornerLoss u ()) = fun u ↦ cornerLoss1D (u 0) := rfl
    rw [heq, gradient_comp_coord0 w (hasDerivAt_cornerLoss1D (w 0)), PiLp.norm_single,
      Real.norm_eq_abs]
    exact abs_cornerLossD1_le (w 0)
  hessian_norm_le w _ := by
    have heq : (fun u ↦ cornerLoss u ()) = fun u ↦ cornerLoss1D (u 0) := rfl
    rw [heq, hessianOp_comp_coord0 w hasDerivAt_cornerLoss1D (hasDerivAt_cornerLossD1 (w 0)),
      norm_smul, Real.norm_eq_abs]
    calc |cornerLossD2 (w 0)| * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
        ≤ |cornerLossD2 (w 0)| * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = |cornerLossD2 (w 0)| := mul_one _
      _ ≤ 2 := abs_cornerLossD2_le (w 0)
  hessian_lipschitz w v _ := by
    have heq : (fun u ↦ cornerLoss u ()) = fun u ↦ cornerLoss1D (u 0) := rfl
    rw [heq, hessianOp_comp_coord0 w hasDerivAt_cornerLoss1D (hasDerivAt_cornerLossD1 (w 0)),
      hessianOp_comp_coord0 v hasDerivAt_cornerLoss1D (hasDerivAt_cornerLossD1 (v 0)),
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hlip := lipschitz_of_hasDerivAt_le (by norm_num) hasDerivAt_cornerLossD2
      abs_cornerLossD3_le (w 0) (v 0)
    have hnorm : |w 0 - v 0| = ‖w - v‖ := (norm_fin1_eq (w - v)).symm
    calc |cornerLossD2 (w 0) - cornerLossD2 (v 0)| *
            ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
        ≤ |cornerLossD2 (w 0) - cornerLossD2 (v 0)| * 1 := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ 6 * |w 0 - v 0| := by linarith
      _ = 6 * ‖w - v‖ := by rw [hnorm]
  β_nonneg := by norm_num

private noncomputable def cornerAux (x : ℝ) : ℝ :=
  if |x| ≤ 1 then |x| ^ 3 / 6 else x ^ 2 / 2 - |x| / 2 + 1 / 6

private noncomputable def cornerAuxD1 (x : ℝ) : ℝ :=
  if x < -1 then x + 1 / 2 else if x ≤ 1 then x * |x| / 2 else x - 1 / 2

private noncomputable def cornerAuxD2 (x : ℝ) : ℝ := min 1 |x|

private noncomputable def cornerReg1D (x : ℝ) : ℝ := -x + x ^ 2 + cornerAux x
private noncomputable def cornerRegD1 (x : ℝ) : ℝ := -1 + 2 * x + cornerAuxD1 x
private noncomputable def cornerRegD2 (x : ℝ) : ℝ := 2 + min 1 |x|

private theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d a : ℝ}
    (hL : HasDerivWithinAt f d (Iic a) a) (hR : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  have hunion : Iic a ∪ Ici a = univ := Iic_union_Ici
  exact hasDerivWithinAt_univ.mp (hunion ▸ hL.union hR)

private theorem hasDerivAt_cornerAux (x : ℝ) : HasDerivAt cornerAux (cornerAuxD1 x) x := by
  have h_neg1 : ∀ y ≤ (-1 : ℝ), cornerAux y = y ^ 2 / 2 + y / 2 + 1 / 6 := fun y hy ↦ by
    by_cases heq : y = -1
    · subst heq; norm_num [cornerAux]
    · have hlt : y < -1 := lt_of_le_of_ne hy heq
      have habs : ¬ |y| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
      rw [cornerAux, ite_eq_right_iff.mpr (fun h ↦ absurd h habs),
        abs_of_neg (by linarith : y < 0)]; ring
  have h_neg_mid : ∀ y ∈ Icc (-1 : ℝ) 0, cornerAux y = -(y ^ 3) / 6 := fun y hy ↦ by
    have habs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [cornerAux, ite_eq_left_iff.mpr (fun h ↦ absurd habs h), abs_of_nonpos hy.2]; ring
  have h_pos_mid : ∀ y ∈ Icc (0 : ℝ) 1, cornerAux y = y ^ 3 / 6 := fun y hy ↦ by
    have habs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    rw [cornerAux, ite_eq_left_iff.mpr (fun h ↦ absurd habs h), abs_of_nonneg hy.1]
  have h_pos1 : ∀ y ≥ (1 : ℝ), cornerAux y = y ^ 2 / 2 - y / 2 + 1 / 6 := fun y hy ↦ by
    by_cases heq : y = 1
    · subst heq; norm_num [cornerAux]
    · have hgt : 1 < y := lt_of_le_of_ne hy (Ne.symm heq)
      have habs : ¬ |y| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
      rw [cornerAux, ite_eq_right_iff.mpr (fun h ↦ absurd h habs),
        abs_of_pos (by linarith : 0 < y)]
  have hd_p1 : ∀ z, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 + y / 2 + 1 / 6) (z + 1 / 2) z := fun z ↦ by
    convert (((hasDerivAt_pow 2 z).div_const 2).add ((hasDerivAt_id z).div_const 2)).add
      (hasDerivAt_const z (1 / 6 : ℝ)) using 1
    · rfl
    · ring
  have hd_p2 : ∀ z, HasDerivAt (fun y : ℝ ↦ -(y ^ 3) / 6) (-(z ^ 2) / 2) z := fun z ↦ by
    convert ((hasDerivAt_pow 3 z).neg).div_const 6 using 1; ring
  have hd_p3 : ∀ z, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (z ^ 2 / 2) z := fun z ↦ by
    convert (hasDerivAt_pow 3 z).div_const 6 using 1; ring
  have hd_p4 : ∀ z, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y / 2 + 1 / 6) (z - 1 / 2) z := fun z ↦ by
    convert (((hasDerivAt_pow 2 z).div_const 2).sub ((hasDerivAt_id z).div_const 2)).add
      (hasDerivAt_const z (1 / 6 : ℝ)) using 1
    · rfl
    · ring
  rcases lt_trichotomy x (-1) with hx_lt_neg1 | rfl | hx_gt_neg1
  · have hev : cornerAux =ᶠ[𝓝 x] fun y ↦ y ^ 2 / 2 + y / 2 + 1 / 6 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx_lt_neg1) fun y hy ↦ h_neg1 y (le_of_lt hy)
    have hd : cornerAuxD1 x = x + 1 / 2 := by simp [cornerAuxD1, hx_lt_neg1]
    rw [hd]; exact (hd_p1 x).congr_of_eventuallyEq hev
  · have hd : cornerAuxD1 (-1) = -1 / 2 := by norm_num [cornerAuxD1]
    rw [hd]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · refine ((hd_p1 (-1)).hasDerivWithinAt).congr (fun y hy ↦ h_neg1 y hy) (h_neg1 (-1) le_rfl)
        |>.congr_deriv (by ring)
    · have hsub : HasDerivWithinAt cornerAux (-1 / 2) (Icc (-1) 0) (-1) :=
        ((hd_p2 (-1)).hasDerivWithinAt).congr (fun y hy ↦ h_neg_mid y hy)
          (h_neg_mid (-1) ⟨le_rfl, by norm_num⟩) |>.congr_deriv (by ring)
      exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
  · rcases lt_trichotomy x 0 with hx_lt0 | rfl | hx_gt0
    · have hev : cornerAux =ᶠ[𝓝 x] fun y ↦ -(y ^ 3) / 6 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx_gt_neg1 hx_lt0) fun y hy ↦
          h_neg_mid y ⟨hy.1.le, hy.2.le⟩
      have hd : cornerAuxD1 x = -(x ^ 2) / 2 := by
        simp [cornerAuxD1, not_lt.mpr hx_gt_neg1.le, le_of_lt (by linarith : x < 1),
          abs_of_neg hx_lt0]; ring
      rw [hd]; exact (hd_p2 x).congr_of_eventuallyEq hev
    · have hd : cornerAuxD1 0 = 0 := by norm_num [cornerAuxD1]
      rw [hd]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hsub : HasDerivWithinAt cornerAux 0 (Icc (-1) 0) 0 :=
          ((hd_p2 0).hasDerivWithinAt).congr (fun y hy ↦ h_neg_mid y hy)
            (h_neg_mid 0 ⟨by norm_num, le_rfl⟩) |>.congr_deriv (by ring)
        exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
      · have hsub : HasDerivWithinAt cornerAux 0 (Icc 0 1) 0 :=
          ((hd_p3 0).hasDerivWithinAt).congr (fun y hy ↦ h_pos_mid y hy)
            (h_pos_mid 0 ⟨le_rfl, by norm_num⟩) |>.congr_deriv (by ring)
        exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
    · rcases lt_trichotomy x 1 with hx_lt1 | rfl | hx_gt1
      · have hev : cornerAux =ᶠ[𝓝 x] fun y ↦ y ^ 3 / 6 :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx_gt0 hx_lt1) fun y hy ↦
            h_pos_mid y ⟨hy.1.le, hy.2.le⟩
        have hd : cornerAuxD1 x = x ^ 2 / 2 := by
          simp [cornerAuxD1, not_lt.mpr (by linarith : -1 ≤ x), hx_lt1.le, abs_of_pos hx_gt0]
          ring
        rw [hd]; exact (hd_p3 x).congr_of_eventuallyEq hev
      · have hd : cornerAuxD1 1 = 1 / 2 := by norm_num [cornerAuxD1]
        rw [hd]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have hsub : HasDerivWithinAt cornerAux (1 / 2) (Icc 0 1) 1 :=
            ((hd_p3 1).hasDerivWithinAt).congr (fun y hy ↦ h_pos_mid y hy)
              (h_pos_mid 1 ⟨by norm_num, le_rfl⟩) |>.congr_deriv (by ring)
          exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
        · exact ((hd_p4 1).hasDerivWithinAt).congr (fun y hy ↦ h_pos1 y hy) (h_pos1 1 le_rfl)
            |>.congr_deriv (by ring)
      · have hev : cornerAux =ᶠ[𝓝 x] fun y ↦ y ^ 2 / 2 - y / 2 + 1 / 6 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx_gt1) fun y hy ↦ h_pos1 y (le_of_lt hy)
        have hd : cornerAuxD1 x = x - 1 / 2 := by
          simp [cornerAuxD1, not_lt.mpr (by linarith : -1 ≤ x), not_le.mpr hx_gt1]
        rw [hd]; exact (hd_p4 x).congr_of_eventuallyEq hev

private theorem hasDerivAt_cornerAuxD1 (x : ℝ) :
    HasDerivAt cornerAuxD1 (cornerAuxD2 x) x := by
  have h_neg1 : ∀ y ≤ (-1 : ℝ), cornerAuxD1 y = y + 1 / 2 := fun y hy ↦ by
    by_cases heq : y = -1
    · subst heq; norm_num [cornerAuxD1]
    · simp [cornerAuxD1, lt_of_le_of_ne hy heq]
  have h_neg_mid : ∀ y ∈ Icc (-1 : ℝ) 0, cornerAuxD1 y = -(y ^ 2) / 2 := fun y hy ↦ by
    simp [cornerAuxD1, not_lt.mpr hy.1, show y ≤ 1 by linarith [hy.2], abs_of_nonpos hy.2]; ring
  have h_pos_mid : ∀ y ∈ Icc (0 : ℝ) 1, cornerAuxD1 y = y ^ 2 / 2 := fun y hy ↦ by
    simp [cornerAuxD1, not_lt.mpr (show -1 ≤ y by linarith [hy.1]), hy.2, abs_of_nonneg hy.1]
    ring
  have h_pos1 : ∀ y ≥ (1 : ℝ), cornerAuxD1 y = y - 1 / 2 := fun y hy ↦ by
    by_cases heq : y = 1
    · subst heq; norm_num [cornerAuxD1]
    · have hgt : 1 < y := lt_of_le_of_ne hy (Ne.symm heq)
      simp [cornerAuxD1, not_lt.mpr (by linarith : -1 ≤ y), not_le.mpr hgt]
  have hd_p1 : ∀ z, HasDerivAt (fun y : ℝ ↦ y + 1 / 2) 1 z := fun z ↦ by
    convert (hasDerivAt_id z).add (hasDerivAt_const z (1 / 2 : ℝ)) using 1
    · rfl
    · ring
  have hd_p2 : ∀ z, HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-z) z := fun z ↦ by
    convert ((hasDerivAt_pow 2 z).neg).div_const 2 using 1; ring
  have hd_p3 : ∀ z, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) z z := fun z ↦ by
    convert (hasDerivAt_pow 2 z).div_const 2 using 1; ring
  have hd_p4 : ∀ z, HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 z := fun z ↦ by
    convert (hasDerivAt_id z).sub (hasDerivAt_const z (1 / 2 : ℝ)) using 1
    · rfl
    · ring
  rcases lt_trichotomy x (-1) with hx_lt_neg1 | rfl | hx_gt_neg1
  · have hev : cornerAuxD1 =ᶠ[𝓝 x] fun y ↦ y + 1 / 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx_lt_neg1) fun y hy ↦ h_neg1 y (le_of_lt hy)
    have hd : cornerAuxD2 x = 1 := min_eq_left (by rw [abs_of_neg (by linarith)]; linarith)
    rw [hd]; exact (hd_p1 x).congr_of_eventuallyEq hev
  · have hd : cornerAuxD2 (-1) = 1 := by norm_num [cornerAuxD2]
    rw [hd]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · exact ((hd_p1 (-1)).hasDerivWithinAt).congr (fun y hy ↦ h_neg1 y hy) (h_neg1 (-1) le_rfl)
    · have hsub : HasDerivWithinAt cornerAuxD1 1 (Icc (-1) 0) (-1) :=
        ((hd_p2 (-1)).hasDerivWithinAt).congr (fun y hy ↦ h_neg_mid y hy)
          (h_neg_mid (-1) ⟨le_rfl, by norm_num⟩) |>.congr_deriv (by ring)
      exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
  · rcases lt_trichotomy x 0 with hx_lt0 | rfl | hx_gt0
    · have hev : cornerAuxD1 =ᶠ[𝓝 x] fun y ↦ -(y ^ 2) / 2 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx_gt_neg1 hx_lt0) fun y hy ↦
          h_neg_mid y ⟨hy.1.le, hy.2.le⟩
      have hd : cornerAuxD2 x = -x := by
        simp [cornerAuxD2, abs_of_neg hx_lt0, min_eq_right (by linarith : -x ≤ 1)]
      rw [hd]; exact (hd_p2 x).congr_of_eventuallyEq hev
    · have hd : cornerAuxD2 0 = 0 := by norm_num [cornerAuxD2]
      rw [hd]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hsub : HasDerivWithinAt cornerAuxD1 0 (Icc (-1) 0) 0 :=
          ((hd_p2 0).hasDerivWithinAt).congr (fun y hy ↦ h_neg_mid y hy)
            (h_neg_mid 0 ⟨by norm_num, le_rfl⟩) |>.congr_deriv (by ring)
        exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
      · have hsub : HasDerivWithinAt cornerAuxD1 0 (Icc 0 1) 0 :=
          ((hd_p3 0).hasDerivWithinAt).congr (fun y hy ↦ h_pos_mid y hy)
            (h_pos_mid 0 ⟨le_rfl, by norm_num⟩)
        exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
    · rcases lt_trichotomy x 1 with hx_lt1 | rfl | hx_gt1
      · have hev : cornerAuxD1 =ᶠ[𝓝 x] fun y ↦ y ^ 2 / 2 :=
          Filter.eventually_of_mem (Ioo_mem_nhds hx_gt0 hx_lt1) fun y hy ↦
            h_pos_mid y ⟨hy.1.le, hy.2.le⟩
        have hd : cornerAuxD2 x = x := by
          simp [cornerAuxD2, abs_of_pos hx_gt0, min_eq_right hx_lt1.le]
        rw [hd]; exact (hd_p3 x).congr_of_eventuallyEq hev
      · have hd : cornerAuxD2 1 = 1 := by norm_num [cornerAuxD2]
        rw [hd]
        refine hasDerivAt_of_Iic_Ici ?_ ?_
        · have hsub : HasDerivWithinAt cornerAuxD1 1 (Icc 0 1) 1 :=
            ((hd_p3 1).hasDerivWithinAt).congr (fun y hy ↦ h_pos_mid y hy)
               (h_pos_mid 1 ⟨by norm_num, le_rfl⟩)
          exact hsub.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
        · exact ((hd_p4 1).hasDerivWithinAt).congr (fun y hy ↦ h_pos1 y hy) (h_pos1 1 le_rfl)
      · have hev : cornerAuxD1 =ᶠ[𝓝 x] fun y ↦ y - 1 / 2 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx_gt1) fun y hy ↦ h_pos1 y (le_of_lt hy)
        have hd : cornerAuxD2 x = 1 := min_eq_left (by rw [abs_of_pos (by linarith)]; linarith)
        rw [hd]; exact (hd_p4 x).congr_of_eventuallyEq hev

private theorem hasDerivAt_cornerReg1D (x : ℝ) : HasDerivAt cornerReg1D (cornerRegD1 x) x := by
  have hquad : HasDerivAt (fun y : ℝ ↦ -y + y ^ 2) (-1 + 2 * x) x := by
    convert (hasDerivAt_id x).neg.add (hasDerivAt_pow 2 x) using 1
    · rfl
    · ring
  exact hquad.add (hasDerivAt_cornerAux x)

private theorem hasDerivAt_cornerRegD1 (x : ℝ) : HasDerivAt cornerRegD1 (cornerRegD2 x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -1 + 2 * y) 2 x := by
    convert (hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_id x).const_mul 2) using 1
    · rfl
    · ring
  exact hlin.add (hasDerivAt_cornerAuxD1 x)

private theorem contDiff_cornerReg1D : ContDiff ℝ 2 cornerReg1D := by
  have hderiv1 : deriv cornerReg1D = cornerRegD1 := funext fun x ↦ (hasDerivAt_cornerReg1D x).deriv
  have hderiv2 : deriv cornerRegD1 = cornerRegD2 := funext fun x ↦ (hasDerivAt_cornerRegD1 x).deriv
  have hC1 : ContDiff ℝ 1 cornerRegD1 := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hasDerivAt_cornerRegD1 x).differentiableAt,
      hderiv2 ▸ continuous_const.add (continuous_const.min continuous_abs)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_cornerReg1D x).differentiableAt, by simp, hderiv1 ▸ hC1⟩

/-- `cornerReg` satisfies `SmoothRegularizer cornerReg 3 1` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem smoothRegularizer_cornerReg : SmoothRegularizer cornerReg 3 1 where
  contDiff := contDiff_cornerReg1D.comp coord0CLM.contDiff
  hessian_norm_le w := by
    have heq : cornerReg = fun u ↦ cornerReg1D (u 0) := rfl
    rw [heq, hessianOp_comp_coord0 w hasDerivAt_cornerReg1D (hasDerivAt_cornerRegD1 (w 0)),
      norm_smul, Real.norm_eq_abs]
    have hpos : 0 ≤ cornerRegD2 (w 0) := by
      simp only [cornerRegD2]; linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg (w 0))]
    have hle3 : cornerRegD2 (w 0) ≤ 3 := by
      simp only [cornerRegD2]; linarith [min_le_left 1 |w 0|]
    calc |cornerRegD2 (w 0)| * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
        ≤ cornerRegD2 (w 0) * 1 := by
          rw [abs_of_nonneg hpos]; gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ 3 := by linarith
  hessian_lipschitz w v := by
    have heq : cornerReg = fun u ↦ cornerReg1D (u 0) := rfl
    rw [heq, hessianOp_comp_coord0 w hasDerivAt_cornerReg1D (hasDerivAt_cornerRegD1 (w 0)),
      hessianOp_comp_coord0 v hasDerivAt_cornerReg1D (hasDerivAt_cornerRegD1 (v 0)),
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmin_lip : |cornerRegD2 (w 0) - cornerRegD2 (v 0)| ≤ |w 0 - v 0| := by
      simp only [cornerRegD2]
      have h1 : |(2 + min 1 |w 0|) - (2 + min 1 |v 0|)| =
          abs (min 1 |w 0| - min 1 |v 0|) := by
        congr 1; ring
      rw [h1]
      have hmin : ∀ a b : ℝ, min 1 a - min 1 b ≤ |a - b| := fun a b ↦ by
        have h : min 1 a - |a - b| ≤ min 1 b :=
          le_min (by linarith [min_le_left 1 a, abs_nonneg (a - b)])
            (by linarith [min_le_right 1 a, le_abs_self (a - b)])
        linarith
      have h2 : abs (min 1 |w 0| - min 1 |v 0|) ≤ abs (|w 0| - |v 0|) :=
        abs_le.mpr ⟨by linarith [hmin |v 0| |w 0|, abs_sub_comm |w 0| |v 0|],
          hmin |w 0| |v 0|⟩
      exact h2.trans (abs_abs_sub_abs_le_abs_sub (w 0) (v 0))
    have hnorm : |w 0 - v 0| = ‖w - v‖ := (norm_fin1_eq (w - v)).symm
    calc |cornerRegD2 (w 0) - cornerRegD2 (v 0)| *
            ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
        ≤ |cornerRegD2 (w 0) - cornerRegD2 (v 0)| * 1 := by
          gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ 1 * ‖w - v‖ := by rw [← hnorm]; linarith
  β_R_nonneg := by norm_num

/-- `cornerLoss` and `cornerReg` with `λ = 1` satisfy `AllSamplesStronglyConvex` with `α = 2`. -/
theorem allSamplesStronglyConvex_corner : AllSamplesStronglyConvex cornerLoss cornerReg 1 2 := by
  rw [allSamplesStronglyConvex_iff]
  intro m S
  rw [isStronglyConvexHessian_iff]
  intro w v
  rw [hessianOp_empiricalObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S w]
  have hL_eq : ∀ j : Fin m, hessianOp (fun u ↦ cornerLoss u (S j)) w =
      cornerLossD2 (w 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := fun _ ↦
    hessianOp_comp_coord0 w hasDerivAt_cornerLoss1D (hasDerivAt_cornerLossD1 (w 0))
  have hR_eq : hessianOp cornerReg w =
      cornerRegD2 (w 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    hessianOp_comp_coord0 w hasDerivAt_cornerReg1D (hasDerivAt_cornerRegD1 (w 0))
  have hop : ((∑ i : Fin m, hessianOp (fun u ↦ cornerLoss u (S i)) w) +
      (1 : ℝ) • hessianOp cornerReg w) v =
      ((m : ℝ) * cornerLossD2 (w 0) + cornerRegD2 (w 0)) • v := by
    rw [add_apply, sum_apply, one_smul, hR_eq]
    simp only [hL_eq, smul_apply, ContinuousLinearMap.id_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  rw [hop, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 : 0 ≤ (m : ℝ) * cornerLossD2 (w 0) :=
    mul_nonneg (Nat.cast_nonneg m) (cornerLossD2_pos (w 0)).le
  have h2 : 2 ≤ cornerRegD2 (w 0) := by
    simp only [cornerRegD2]; linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg (w 0))]
  nlinarith [sq_nonneg ‖v‖]

private noncomputable def cornerTau (y : ℝ) : ℝ := 1 + cornerRegD1 y / cornerLossD1 y

private noncomputable def cornerTauDeriv (y : ℝ) : ℝ :=
  (cornerRegD2 y * cornerLossD1 y - cornerRegD1 y * cornerLossD2 y) / (cornerLossD1 y) ^ 2

private theorem hasDerivAt_cornerTau (y : ℝ) :
    HasDerivAt cornerTau (cornerTauDeriv y) y := by
  have hquot := (hasDerivAt_cornerRegD1 y).div (hasDerivAt_cornerLossD1 y) (cornerLossD1_pos y).ne'
  convert (hasDerivAt_const y (1 : ℝ)).add hquot using 1
  · rfl
  · simp only [cornerTauDeriv]; ring

private theorem not_differentiableAt_abs_zero_real : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro h
  have hd_pos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr (fun x hx ↦ abs_of_nonneg hx) abs_zero
  have hd_neg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt).congr (fun x hx ↦ abs_of_nonpos hx) (by simp)
  have h1 : deriv (abs : ℝ → ℝ) 0 = 1 := by
    rw [← h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
      hd_pos.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have h2 : deriv (abs : ℝ → ℝ) 0 = -1 := by
    rw [← h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0),
      hd_neg.derivWithin (uniqueDiffWithinAt_Iic 0)]
  linarith

/-- Despite `SmoothLoss cornerLoss 4 2 6`, `SmoothRegularizer cornerReg 3 1`, and
`AllSamplesStronglyConvex cornerLoss cornerReg 1 2`, the derivative of `pathTestLoss` along the
deletion path is not differentiable at `t = 1 / 2`. -/
theorem not_differentiableAt_deriv_pathTestLoss_corner :
    ¬ DifferentiableAt ℝ
      (deriv (pathTestLoss cornerLoss cornerReg (Measure.dirac ()) 1 (fun _ : Fin 1 ↦ ()) 0))
      (1 / 2) := by
  intro hf'
  let S : Fin 1 → Unit := fun _ ↦ ()
  let f : ℝ → ℝ := pathTestLoss cornerLoss cornerReg (Measure.dirac ()) 1 S 0
  let xPath : ℝ → ℝ := fun t ↦ (pathMinimizer cornerLoss cornerReg 1 S 0 t) 0
  have hSC_lt1 : ∀ {t : ℝ}, t < 1 →
      IsStronglyConvexHessian (pathObjective cornerLoss cornerReg 1 S 0 t) 2 := by
    intro t ht
    rw [isStronglyConvexHessian_iff]
    intro w v
    rw [hessianOp_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 t w,
      hessianOp_empiricalObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S w]
    have hL_eq : hessianOp (fun u ↦ cornerLoss u ()) w =
        cornerLossD2 (w 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      hessianOp_comp_coord0 w hasDerivAt_cornerLoss1D (hasDerivAt_cornerLossD1 (w 0))
    have hR_eq : hessianOp cornerReg w =
        cornerRegD2 (w 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      hessianOp_comp_coord0 w hasDerivAt_cornerReg1D (hasDerivAt_cornerRegD1 (w 0))
    simp only [S, Fin.sum_univ_one, hL_eq, hR_eq, one_smul, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    have hv_eq : cornerLossD2 (w 0) • v + cornerRegD2 (w 0) • v - t • cornerLossD2 (w 0) • v =
        ((1 - t) * cornerLossD2 (w 0) + cornerRegD2 (w 0)) • v := by module
    rw [hv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hpos1 : 0 ≤ (1 - t) * cornerLossD2 (w 0) :=
      mul_nonneg (by linarith) (cornerLossD2_pos (w 0)).le
    have hpos2 : 2 ≤ cornerRegD2 (w 0) := by
      simp only [cornerRegD2]; linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg (w 0))]
    nlinarith [sq_nonneg ‖v‖]
  have hgrad_path : ∀ t w, gradient (pathObjective cornerLoss cornerReg 1 S 0 t) w =
      EuclideanSpace.single 0 ((1 - t) * cornerLossD1 (w 0) + cornerRegD1 (w 0)) := by
    intro t w
    rw [gradient_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 t w,
      gradient_empiricalObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S w]
    have hL_g : gradient (fun u ↦ cornerLoss u ()) w =
        EuclideanSpace.single 0 (cornerLossD1 (w 0)) :=
      gradient_comp_coord0 w (hasDerivAt_cornerLoss1D (w 0))
    have hR_g : gradient cornerReg w = EuclideanSpace.single 0 (cornerRegD1 (w 0)) :=
      gradient_comp_coord0 w (hasDerivAt_cornerReg1D (w 0))
    rw [Fin.sum_univ_one]
    dsimp only [S]
    rw [hL_g, hR_g]
    ext j; fin_cases j
    simp
    ring
  have hopt_iff : ∀ {t : ℝ} (ht : t < 1) (y : ℝ),
      EuclideanSpace.single 0 y = pathMinimizer cornerLoss cornerReg 1 S 0 t ↔
        cornerTau y = t := by
    intro t ht y
    rw [pathMinimizer_def, eq_globalMinimizer_iff_gradient_eq_zero
      (contDiff_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 t)
      (hSC_lt1 ht) (by norm_num)]
    have hy0 : (EuclideanSpace.single 0 y : EuclideanSpace ℝ (Fin 1)) 0 = y := by simp
    rw [hgrad_path t (EuclideanSpace.single 0 y), hy0]
    have hpos : cornerLossD1 y ≠ 0 := (cornerLossD1_pos y).ne'
    constructor
    · intro h0
      have hcoord : (1 - t) * cornerLossD1 y + cornerRegD1 y = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      rw [cornerTau]
      field_simp at hcoord ⊢
      linarith
    · intro htau
      rw [cornerTau] at htau
      have hcoord : (1 - t) * cornerLossD1 y + cornerRegD1 y = 0 := by
        rw [← htau]
        field_simp
        ring
      rw [hcoord]
      simp
  have htau_xPath : ∀ {t : ℝ}, t < 1 → cornerTau (xPath t) = t := fun ht ↦
    (hopt_iff ht (xPath _)).mp (eq_single_fin1 _)
  have hcont_xPath : ∀ {t : ℝ}, t < 1 → ContinuousAt xPath t := by
    intro t ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min ((1 - t) / 2) (ε / 3), by positivity, fun s hs ↦ ?_⟩
    have hs_lt1 : s < 1 := by
      have : |s - t| < (1 - t) / 2 := lt_of_lt_of_le hs (min_le_left _ _)
      linarith [(abs_lt.mp this).2]
    let wt := pathMinimizer cornerLoss cornerReg 1 S 0 t
    let ws := pathMinimizer cornerLoss cornerReg 1 S 0 s
    have hgt0 : gradient (pathObjective cornerLoss cornerReg 1 S 0 t) wt = 0 := by
      rw [show wt = pathMinimizer cornerLoss cornerReg 1 S 0 t from rfl, pathMinimizer_def]
      exact gradient_globalMinimizer
        (contDiff_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 t)
        (hSC_lt1 ht) (by norm_num)
    have hgs0 : gradient (pathObjective cornerLoss cornerReg 1 S 0 s) ws = 0 := by
      rw [show ws = pathMinimizer cornerLoss cornerReg 1 S 0 s from rfl, pathMinimizer_def]
      exact gradient_globalMinimizer
        (contDiff_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 s)
        (hSC_lt1 hs_lt1) (by norm_num)
    have hlb := gradient_norm_lower_bound_of_stronglyConvex
      (contDiff_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 t)
      (hSC_lt1 ht) wt ws
    have hgdiff : gradient (pathObjective cornerLoss cornerReg 1 S 0 t) ws -
        gradient (pathObjective cornerLoss cornerReg 1 S 0 t) wt =
        (s - t) • gradient (fun u ↦ cornerLoss u ()) ws := by
      rw [hgt0, sub_zero, ← sub_zero (gradient (pathObjective cornerLoss cornerReg 1 S 0 t) ws),
        ← hgs0,
        gradient_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 t ws,
        gradient_pathObjective smoothLoss_cornerLoss smoothRegularizer_cornerReg 1 S 0 s ws]
      simp only [S]; module
    rw [hgdiff, norm_smul, Real.norm_eq_abs] at hlb
    have hgl_le : ‖gradient (fun u ↦ cornerLoss u ()) ws‖ ≤ 4 :=
      smoothLoss_cornerLoss.grad_norm_le ws ()
    have hw_dist : |xPath s - xPath t| ≤ 2 * |s - t| := by
      have hn : ‖ws - wt‖ = |xPath s - xPath t| := norm_fin1_eq (ws - wt)
      rw [hn] at hlb
      nlinarith [abs_nonneg (s - t)]
    have hs_eps : |s - t| < ε / 3 := lt_of_lt_of_le hs (min_le_right _ _)
    rw [Real.dist_eq]
    linarith
  have hf_eq : ∀ t, f t = cornerLoss1D (xPath t) := fun t ↦ by
    simp [f, pathTestLoss_apply, testRisk_apply, cornerLoss_apply, cornerLoss1D, xPath]
  have hsmall : ∀ {y : ℝ}, y ∈ Ioo (-1 / 4 : ℝ) (1 / 4) →
      cornerRegD1 y < 0 ∧ cornerTau y < 1 ∧ 0 < cornerTauDeriv y := by
    intro y hy
    have habs_le1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have haux_le : cornerAuxD1 y ≤ 1 / 2 := by
      simp only [cornerAuxD1, not_lt.mpr (show -1 ≤ y by linarith [hy.1]),
        show y ≤ 1 by linarith [hy.2], ite_false, ite_true]
      have : y * |y| ≤ 1 := by
        calc y * |y| ≤ |y| * |y| := mul_le_mul_of_nonneg_right (le_abs_self y) (abs_nonneg y)
          _ ≤ 1 * 1 := mul_le_mul habs_le1 habs_le1 (abs_nonneg y) zero_le_one
          _ = 1 := mul_one 1
      linarith
    have hreg1_neg : cornerRegD1 y < 0 := by
      simp only [cornerRegD1]
      linarith [hy.2, haux_le]
    have htau_lt1 : cornerTau y < 1 := by
      simp only [cornerTau]
      linarith [div_neg_of_neg_of_pos hreg1_neg (cornerLossD1_pos y)]
    have hreg2_pos : 0 < cornerRegD2 y := by
      simp only [cornerRegD2]
      linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg y)]
    have htau'_pos : 0 < cornerTauDeriv y := by
      simp only [cornerTauDeriv]
      have hnum : 0 < cornerRegD2 y * cornerLossD1 y - cornerRegD1 y * cornerLossD2 y := by
        have h1 : 0 < cornerRegD2 y * cornerLossD1 y := mul_pos hreg2_pos (cornerLossD1_pos y)
        have h2 : 0 < -cornerRegD1 y * cornerLossD2 y :=
          mul_pos (neg_pos.mpr hreg1_neg) (cornerLossD2_pos y)
        linarith
      exact div_pos hnum (pow_pos (cornerLossD1_pos y) 2)
    exact ⟨hreg1_neg, htau_lt1, htau'_pos⟩
  have hderiv_comp : ∀ y ∈ Ioo (-1 / 4 : ℝ) (1 / 4),
      deriv f (cornerTau y) = cornerLossD1 y / cornerTauDeriv y := by
    intro y hy
    obtain ⟨_, htau_lt1, htau'_pos⟩ := hsmall hy
    have hx_inv : xPath (cornerTau y) = y := by
      have hsingle := (hopt_iff htau_lt1 y).mpr rfl
      simpa [xPath] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsingle.symm
    have hloc_inv : ∀ᶠ s in 𝓝 (cornerTau y), cornerTau (xPath s) = s :=
      Filter.eventually_of_mem (Iio_mem_nhds htau_lt1) fun s hs ↦ htau_xPath hs
    have htau_at : HasDerivAt cornerTau (cornerTauDeriv y) (xPath (cornerTau y)) := by
      rw [hx_inv]
      exact hasDerivAt_cornerTau y
    have hx_deriv : HasDerivAt xPath (cornerTauDeriv y)⁻¹ (cornerTau y) :=
      HasDerivAt.of_local_left_inverse (hcont_xPath htau_lt1) htau_at htau'_pos.ne' hloc_inv
    have hloss_at : HasDerivAt cornerLoss1D (cornerLossD1 y) (xPath (cornerTau y)) := by
      rw [hx_inv]
      exact hasDerivAt_cornerLoss1D y
    have hf_deriv : HasDerivAt f (cornerLossD1 y * (cornerTauDeriv y)⁻¹) (cornerTau y) :=
      (hloss_at.comp (cornerTau y) hx_deriv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hf_eq)
    rw [hf_deriv.deriv, div_eq_mul_inv]
  have htau0 : cornerTau 0 = 1 / 2 := by
    simp [cornerTau, cornerRegD1, cornerAuxD1, cornerLossD1]
    norm_num
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ deriv f (cornerTau y)) 0 := by
    have hf'0 : DifferentiableAt ℝ (deriv f) (cornerTau 0) := htau0.symm ▸ hf'
    exact hf'0.comp 0 (hasDerivAt_cornerTau 0).differentiableAt
  have hquot_diff : DifferentiableAt ℝ (fun y ↦ cornerLossD1 y / cornerTauDeriv y) 0 := by
    refine hcomp_diff.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4))
      fun y hy ↦ (hderiv_comp y hy).symm
  have hquot_ne0 : cornerLossD1 0 / cornerTauDeriv 0 ≠ 0 :=
    div_ne_zero (cornerLossD1_pos 0).ne' (hsmall ⟨by norm_num, by norm_num⟩).2.2.ne'
  have htau'_diff : DifferentiableAt ℝ cornerTauDeriv 0 := by
    have hdiv := (hasDerivAt_cornerLossD1 0).differentiableAt.div hquot_diff hquot_ne0
    refine hdiv.congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4))
      fun y hy ↦ ?_
    simp only [Pi.div_apply]
    have hne1 : cornerLossD1 y ≠ 0 := (cornerLossD1_pos y).ne'
    have hne2 : cornerTauDeriv y ≠ 0 := (hsmall hy).2.2.ne'
    field_simp
  have hreg2_diff : DifferentiableAt ℝ cornerRegD2 0 := by
    have hd_l1 : DifferentiableAt ℝ cornerLossD1 0 := (hasDerivAt_cornerLossD1 0).differentiableAt
    have hd_l2 : DifferentiableAt ℝ cornerLossD2 0 := (hasDerivAt_cornerLossD2 0).differentiableAt
    have hd_r1 : DifferentiableAt ℝ cornerRegD1 0 := (hasDerivAt_cornerRegD1 0).differentiableAt
    have hnum := (htau'_diff.mul (hd_l1.pow 2)).add (hd_r1.mul hd_l2)
    have hdiv := hnum.div hd_l1 (cornerLossD1_pos 0).ne'
    refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, cornerTauDeriv]
    have hne : cornerLossD1 y ≠ 0 := (cornerLossD1_pos y).ne'
    field_simp
    ring
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hsub := hreg2_diff.sub (differentiableAt_const (2 : ℝ))
    refine hsub.congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun y hy ↦ ?_
    have habs_le1 : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    simp [Pi.sub_apply, cornerRegD2, min_eq_right habs_le1]
  exact not_differentiableAt_abs_zero_real habs_diff

/-! ### Counterexample 3: Ridge Regression Unbounded Gradient and Fixed-Sample Loss Increase -/

/-- Two-point feature family `x_0 = x_1 = e_0` on `EuclideanSpace ℝ (Fin 2)` with unit norm. -/
noncomputable def ridgeExampleFeatures : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single 0 1

theorem ridgeExampleFeatures_def :
    ridgeExampleFeatures = fun _ : Fin 2 ↦ EuclideanSpace.single 0 1 := by rfl

@[simp]
theorem ridgeExampleFeatures_apply (i : Fin 2) :
    ridgeExampleFeatures i = EuclideanSpace.single 0 1 := by rfl

/-- Unit target parameter `w_⋆ := e_0` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ridgeExampleTarget : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

theorem ridgeExampleTarget_def :
    ridgeExampleTarget = EuclideanSpace.single 0 1 := by rfl

private noncomputable def ridgeTestAtom0 : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (√2 • EuclideanSpace.single 0 1, √2)

private noncomputable def ridgeTestAtom1 : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (√2 • EuclideanSpace.single 1 1, 0)

/-- Clean isotropic two-point test distribution `(1 / 2) δ_{(√2 e_0, √2)} + (1 / 2) δ_{(√2 e_1, 0)}`
on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def ridgeExampleTestDist : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom0 +
    (1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom1

theorem ridgeExampleTestDist_def :
    ridgeExampleTestDist =
      (1 / 2 : ENNReal) • Measure.dirac (√2 • EuclideanSpace.single 0 1, √2) +
        (1 / 2 : ENNReal) • Measure.dirac (√2 • EuclideanSpace.single 1 1, 0) := by
  rfl

/-- `ridgeExampleTestDist` is a genuine probability measure on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
instance instIsProbabilityMeasureRidgeExampleTestDist :
    IsProbabilityMeasure ridgeExampleTestDist where
  measure_univ := by
    simp only [ridgeExampleTestDist_def, FunLike.coe_add, Pi.add_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private theorem integrable_ridgeExampleTestDist (g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    Integrable g ridgeExampleTestDist := by
  rw [ridgeExampleTestDist_def]
  have h0 : Integrable g (Measure.dirac (√2 • EuclideanSpace.single 0 1, √2)) :=
    integrable_dirac (by simp)
  have h1 : Integrable g (Measure.dirac (√2 • EuclideanSpace.single 1 1, 0)) :=
    integrable_dirac (by simp)
  exact (h0.smul_measure (by norm_num)).add_measure (h1.smul_measure (by norm_num))

private theorem integral_ridgeExampleTestDist (g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    ∫ z, g z ∂ridgeExampleTestDist = (1 / 2 : ℝ) * g ridgeTestAtom0 +
      (1 / 2 : ℝ) * g ridgeTestAtom1 := by
  have h0 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom1) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  change ∫ z, g z ∂((1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom0 +
    (1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom1) = _
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

/-- `ridgeExampleTestDist` satisfies `IsCleanIsotropicTestDist` with target `ridgeExampleTarget`. -/
theorem isCleanIsotropicTestDist_ridgeExampleTestDist :
    IsCleanIsotropicTestDist ridgeExampleTestDist ridgeExampleTarget where
  integrable_norm_sq := integrable_ridgeExampleTestDist _
  label_ae_eq := by
    have h0 : ridgeTestAtom0.2 = ⟪ridgeExampleTarget, ridgeTestAtom0.1⟫ := by
      simp [ridgeTestAtom0, ridgeExampleTarget_def, real_inner_smul_right]
    have h1 : ridgeTestAtom1.2 = ⟪ridgeExampleTarget, ridgeTestAtom1.1⟫ := by
      simp [ridgeTestAtom1, ridgeExampleTarget_def, real_inner_smul_right,
        EuclideanSpace.inner_single_right]
    change ∀ᵐ z ∂((1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom0 +
      (1 / 2 : ENNReal) • Measure.dirac ridgeTestAtom1), _
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp only [ae_dirac_eq, eventually_pure]; exact h0) _,
      Measure.ae_smul_measure (by simp only [ae_dirac_eq, eventually_pure]; exact h1) _⟩
  cov_isotropic u v := by
    rw [integral_ridgeExampleTestDist]
    have hdot : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪x, ridgeTestAtom0.1⟫ = √2 * x 0 ∧ ⟪x, ridgeTestAtom1.1⟫ = √2 * x 1 := fun x ↦ by
      simp [ridgeTestAtom0, ridgeTestAtom1, real_inner_smul_right,
        EuclideanSpace.inner_single_right]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinner : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [mul_comm]
    rw [(hdot u).1, (hdot u).2, (hdot v).1, (hdot v).2, hinner]
    calc
      (1 / 2 : ℝ) * (√2 * u 0 * (√2 * v 0)) + (1 / 2 : ℝ) * (√2 * u 1 * (√2 * v 1))
          = (1 / 2 : ℝ) * (√2 * √2) * (u 0 * v 0 + u 1 * v 1) := by ring
      _ = u 0 * v 0 + u 1 * v 1 := by rw [hsq]; ring

/-- Every feature in `ridgeExampleFeatures` has unit Euclidean norm `R_feat = 1`. -/
theorem norm_ridgeExampleFeatures (i : Fin 2) : ‖ridgeExampleFeatures i‖ = 1 := by
  simp [ridgeExampleFeatures_apply]

/-- `ridgeExampleTarget` has unit norm and is nonzero. -/
@[simp]
theorem norm_ridgeExampleTarget : ‖ridgeExampleTarget‖ = 1 := by
  simp [ridgeExampleTarget_def]

/-- `ridgeExampleTarget` is nonzero (`w_⋆ ≠ 0`). -/
theorem ridgeExampleTarget_ne_zero : ridgeExampleTarget ≠ 0 := by
  intro h
  have := norm_ridgeExampleTarget
  simp [h] at this

/-- The Gram matrix of `ridgeExampleFeatures` has maximum eigenvalue `μ_max = 2`. -/
theorem ridgeMaxEigenvalue_ridgeExampleFeatures :
    ridgeMaxEigenvalue ridgeExampleFeatures = 2 := by
  let hM := ridgeGramMatrix_isHermitian ridgeExampleFeatures
  have hM00 : ridgeGramMatrix ridgeExampleFeatures 0 0 = 2 := by
    simp [ridgeGramMatrix_apply]
  have hM01 : ridgeGramMatrix ridgeExampleFeatures 0 1 = 0 := by
    simp [ridgeGramMatrix_apply]
  have hM10 : ridgeGramMatrix ridgeExampleFeatures 1 0 = 0 := by
    simp [ridgeGramMatrix_apply]
  have hM11 : ridgeGramMatrix ridgeExampleFeatures 1 1 = 0 := by
    simp [ridgeGramMatrix_apply]
  have heig_or : ∀ j : Fin 2, hM.eigenvalues j = 0 ∨ hM.eigenvalues j = 2 := by
    intro j
    let u := hM.eigenvectorBasis j
    have hmv := hM.mulVec_eigenvectorBasis j
    have hc0 : 2 * u 0 = hM.eigenvalues j * u 0 := by
      have h0 := congrFun hmv 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, hM01] using h0
    have hc1 : 0 = hM.eigenvalues j * u 1 := by
      have h1 := congrFun hmv 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10, hM11] using h1
    have hu_ne : u ≠ 0 := hM.eigenvectorBasis.orthonormal.ne_zero j
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro hu1
        apply hu_ne
        ext k; fin_cases k <;> assumption
      exact Or.inl ((mul_eq_zero.mp hc1.symm).resolve_right hu1)
    · refine Or.inr ?_
      have : (hM.eigenvalues j - 2) * u 0 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hu0]
  have htrace : hM.eigenvalues 0 + hM.eigenvalues 1 = 2 := by
    have ht := hM.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Fin.sum_univ_two, hM00, hM11] using ht.symm
  rw [ridgeMaxEigenvalue_def]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro j _
    rcases heig_or j with h0 | h2 <;> linarith
  · rcases heig_or 0 with h0 | h2
    · have h1 : hM.eigenvalues 1 = 2 := by linarith
      exact h1 ▸ Finset.le_sup' hM.eigenvalues (Finset.mem_univ 1)
    · exact h2 ▸ Finset.le_sup' hM.eigenvalues (Finset.mem_univ 0)

/-- All tuning, eigenvalue, regularization, and signal-to-noise ratio hypotheses of the
ridge-regression beneficial-deletion corollary hold on `ridgeExampleFeatures` and
`ridgeExampleTarget` with `R_feat = 1`, `k₁ = k₃ = 1 / 20`, `k₂ = 1 / 10`, `λ = 50`, `σ = 40`. -/
theorem ridgeExample_parameter_conditions :
    0 < ridgeThresholdGap (1 / 20) (1 / 10) (1 / 20) ∧
      max (ridgeMaxEigenvalue ridgeExampleFeatures / ((1 / 20 : ℝ) * 1 ^ 2))
          (max (19 / (4 * (1 / 10 : ℝ))) √(3 / (4 * (1 / 10 : ℝ)))) < (50 : ℝ) / 1 ^ 2 ∧
      (50 : ℝ) / 1 ^ 2 < (1 / 20 : ℝ) / ridgeSNR 1 ridgeExampleTarget 40 ∧
      ridgeSNR 1 ridgeExampleTarget 40 <
        (1 / 3 : ℝ) * ridgeThresholdGap (1 / 20) (1 / 10) (1 / 20) := by
  rw [ridgeMaxEigenvalue_ridgeExampleFeatures, ridgeSNR_apply, norm_ridgeExampleTarget,
    ridgeThresholdGap_apply]
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  simp only [max_lt_iff]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hsqrt : √(3 / (4 * (1 / 10 : ℝ))) < 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private theorem gradient_ridgeLoss_eq {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ ridgeLoss u z) w = (2 * (⟪w, z.1⟫ - z.2)) • z.1 := by
  have heq : (fun u ↦ ridgeLoss u z) = (fun s : ℝ ↦ s ^ 2) ∘ (fun u ↦ ⟪u, z.1⟫ - z.2) := by
    ext u; simp [ridgeLoss_apply]
  rw [heq]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ z.1
  have hlin : HasFDerivAt (fun u ↦ ⟪u, z.1⟫ - z.2) L w := by
    convert L.hasFDerivAt.sub (hasFDerivAt_const z.2 w) using 1
    · ext u; simp [L, real_inner_comm]
    · simp
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (⟪w, z.1⟫ - z.2)) (⟪w, z.1⟫ - z.2) := by
    convert hasDerivAt_pow 2 (⟪w, z.1⟫ - z.2) using 1
    ring
  have hcomp := hsq.hasFDerivAt.comp w hlin
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  convert hcomp using 1
  ext v
  simp [L, innerSL_apply_apply]
  ring

private theorem gradient_ridgeRegularizer_eq {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    gradient ridgeRegularizer w = (2 : ℝ) • w := by
  rw [ridgeRegularizer_def, gradient, fderiv_norm_sq_apply]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left]
  rw [nsmul_eq_mul]
  norm_num

private theorem contDiff_ridgeLoss_single {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    ContDiff ℝ 2 (fun u ↦ ridgeLoss u z) := by
  have hlin : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪z.1, u⟫ - z.2) :=
    ((innerSL ℝ z.1).contDiff).sub contDiff_const
  have heq : (fun u ↦ ridgeLoss u z) = fun u ↦ (⟪z.1, u⟫ - z.2) ^ 2 := by
    ext u; simp [ridgeLoss_apply, real_inner_comm]
  rw [heq]
  exact hlin.pow 2

private theorem contDiff_ridgeRegularizer {d : ℕ} :
    ContDiff ℝ 2 (ridgeRegularizer (d := d)) := by
  rw [ridgeRegularizer_def]
  exact contDiff_norm_sq ℝ

/-- Squared ridge loss has unbounded gradient on `EuclideanSpace ℝ (Fin 2)` and therefore does not
satisfy the global gradient norm bound `‖∇ℓ(w; z)‖ ≤ G` for any finite `G`. -/
theorem not_exists_grad_bound_ridgeLoss :
    ¬ ∃ G : ℝ, ∀ w,
      ‖gradient (fun u ↦ ridgeLoss u (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0 0)) w‖
        ≤ G := by
  rintro ⟨G, hG⟩
  let z₀ := ridgeSample ridgeExampleFeatures ridgeExampleTarget 0 0
  have hz₀ : z₀ = (ridgeExampleTarget, 1) := by
    simp [z₀, ridgeSample_apply, ridgeExampleFeatures_apply, ridgeExampleTarget_def]
  let w : EuclideanSpace ℝ (Fin 2) := (max G 0 + 2) • ridgeExampleTarget
  have hbound := hG w
  change ‖gradient (fun u ↦ ridgeLoss u z₀) w‖ ≤ G at hbound
  rw [gradient_ridgeLoss_eq z₀ w, hz₀] at hbound
  have hinner : ⟪w, ridgeExampleTarget⟫ = max G 0 + 2 := by
    simp [w, real_inner_smul_left]
  rw [hinner, norm_smul, norm_ridgeExampleTarget, mul_one, Real.norm_eq_abs] at hbound
  have hpos : 0 < 2 * (max G 0 + 2 - 1) := by linarith [le_max_right G 0]
  rw [abs_of_pos hpos] at hbound
  linarith [le_max_left G 0]

private noncomputable def scaledRidgeObj (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c * ridgeLoss w (ridgeExampleTarget, 1) + 50 * ridgeRegularizer w

private theorem globalMinimizer_scaledRidgeObj {c : ℝ} (hc : 0 ≤ c) :
    globalMinimizer (scaledRidgeObj c) = (c / (c + 50)) • ridgeExampleTarget := by
  have hL_C2 : ContDiff ℝ 2 (fun u ↦ ridgeLoss u (ridgeExampleTarget, 1)) :=
    contDiff_ridgeLoss_single _
  have hC2 : ContDiff ℝ 2 (scaledRidgeObj c) :=
    (contDiff_const.mul hL_C2).add (contDiff_const.mul contDiff_ridgeRegularizer)
  have hgrad : ∀ w, gradient (scaledRidgeObj c) w =
      (2 * c * (⟪w, ridgeExampleTarget⟫ - 1)) • ridgeExampleTarget + (100 : ℝ) • w := fun w ↦ by
    change gradient (fun u ↦ c * ridgeLoss u (ridgeExampleTarget, 1) + 50 * ridgeRegularizer u) w
      = _
    rw [gradient_add_of_contDiff_two (contDiff_const.mul hL_C2)
      (contDiff_const.mul contDiff_ridgeRegularizer) w,
      gradient_const_mul_of_contDiff_two c hL_C2 w,
      gradient_const_mul_of_contDiff_two 50 contDiff_ridgeRegularizer w,
      gradient_ridgeLoss_eq _ w, gradient_ridgeRegularizer_eq w]
    module
  have hSC : IsStronglyConvexHessian (scaledRidgeObj c) 100 := by
    rw [isStronglyConvexHessian_iff]
    intro w v
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.toSpanSingleton ℝ ridgeExampleTarget).comp
        (innerSL ℝ ridgeExampleTarget)
    have hfderiv : HasFDerivAt (gradient (scaledRidgeObj c))
        ((2 * c) • L0 + (100 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) w := by
      have h1 : HasFDerivAt (fun u ↦ (2 * c * (⟪u, ridgeExampleTarget⟫ - 1)) • ridgeExampleTarget)
          ((2 * c) • L0) w := by
        have hlin : HasFDerivAt (fun u ↦ ⟪u, ridgeExampleTarget⟫ - 1)
            (innerSL ℝ ridgeExampleTarget) w := by
          convert (innerSL ℝ ridgeExampleTarget).hasFDerivAt.sub
              (hasFDerivAt_const (1 : ℝ) w) using 1
          · ext u; simp [real_inner_comm]
          · simp
        have hsmul := ((ContinuousLinearMap.toSpanSingleton ℝ ridgeExampleTarget).hasFDerivAt.comp
          w (hlin.const_mul (2 * c)))
        convert hsmul using 1
        · ext u; simp [mul_assoc]
        · ext u; simp [L0, mul_assoc]
      have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (100 : ℝ) • u)
          ((100 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) w :=
        (hasFDerivAt_id w).const_smul (100 : ℝ)
      exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall hgrad)
    rw [hessianOp_apply_eq_fderiv, hfderiv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, L0,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hnonneg : 0 ≤ 2 * c * (⟪ridgeExampleTarget, v⟫ * ⟪ridgeExampleTarget, v⟫) :=
      mul_nonneg (by positivity) (mul_self_nonneg _)
    linarith
  symm
  rw [eq_globalMinimizer_iff_gradient_eq_zero hC2 hSC (by norm_num), hgrad]
  have hinner : ⟪(c / (c + 50)) • ridgeExampleTarget, ridgeExampleTarget⟫ = c / (c + 50) := by
    simp [real_inner_smul_left]
  rw [hinner, smul_smul, ← add_smul]
  have hcoef : 2 * c * (c / (c + 50) - 1) + 100 * (c / (c + 50)) = 0 := by
    have hden : c + 50 ≠ 0 := by linarith
    field_simp
    ring
  rw [hcoef, zero_smul]

/-- Closed-form full-sample ridge estimator `(1 / 26) w_⋆` at zero noise `η = 0`. -/
theorem fullMinimizer_ridgeExample_zero_noise :
    fullMinimizer ridgeLoss ridgeRegularizer 50
      (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0) =
      (1 / 26 : ℝ) • ridgeExampleTarget := by
  have hobj : empiricalObjective ridgeLoss ridgeRegularizer 50
      (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0) = scaledRidgeObj 2 := by
    ext w
    simp [empiricalObjective_apply, ridgeSample_apply,
      ridgeExampleFeatures_apply, ridgeExampleTarget_def, scaledRidgeObj]
  rw [fullMinimizer_def, hobj, globalMinimizer_scaledRidgeObj (by norm_num)]
  norm_num

/-- Closed-form leave-one-out ridge estimator `(1 / 51) w_⋆` at zero noise `η = 0`. -/
theorem deletedMinimizer_ridgeExample_zero_noise (i : Fin 2) :
    deletedMinimizer ridgeLoss ridgeRegularizer 50
      (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0) i =
      (1 / 51 : ℝ) • ridgeExampleTarget := by
  have hobj : deletedObjective ridgeLoss ridgeRegularizer 50
      (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0) i = scaledRidgeObj 1 := by
    ext w
    fin_cases i <;>
      · simp [deletedObjective_apply, empiricalObjective_apply,
          ridgeSample_apply, ridgeExampleFeatures_apply, ridgeExampleTarget_def, scaledRidgeObj]
        ring
  rw [deletedMinimizer_def, hobj, globalMinimizer_scaledRidgeObj (by norm_num)]
  norm_num

private theorem testRisk_ridgeExample_smul (a : ℝ) :
    testRisk ridgeLoss ridgeExampleTestDist (a • ridgeExampleTarget) = (a - 1) ^ 2 := by
  have h0 : ⟪a • ridgeExampleTarget, ridgeTestAtom0.1⟫ = a * √2 := by
    simp [ridgeTestAtom0, ridgeExampleTarget_def, real_inner_smul_left, real_inner_smul_right]
    ring
  have h1 : ⟪a • ridgeExampleTarget, ridgeTestAtom1.1⟫ = 0 := by
    simp [ridgeTestAtom1, ridgeExampleTarget_def, real_inner_smul_right,
      EuclideanSpace.inner_single_right]
  rw [testRisk_apply, integral_ridgeExampleTestDist, ridgeLoss_apply, ridgeLoss_apply, h0, h1]
  dsimp only [ridgeTestAtom0, ridgeTestAtom1]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : a * √2 - √2 = (a - 1) * √2 := by ring
  rw [hdiff, mul_pow, hsq]
  ring

/-- Under all parameter, eigenvalue, SNR, and isotropic test-distribution hypotheses of the
ridge-regression corollary (`d = 2, N = 2, R_feat = 1, k₁ = k₃ = 1 / 20, k₂ = 1 / 10, λ = 50,
σ = 40`), uniform leave-one-out deletion at the noiseless sample realization `η = 0` strictly
increases population test risk (`(25 / 26)² < (50 / 51)²`). -/
theorem testRisk_lt_expectedDeletedTestLoss_ridgeExample :
    testRisk ridgeLoss ridgeExampleTestDist
        (fullMinimizer ridgeLoss ridgeRegularizer 50
          (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0)) <
      expectedDeletedTestLoss ridgeLoss ridgeRegularizer ridgeExampleTestDist 50
        (ridgeSample ridgeExampleFeatures ridgeExampleTarget 0) := by
  rw [fullMinimizer_ridgeExample_zero_noise, expectedDeletedTestLoss_def, Fin.sum_univ_two,
    deletedMinimizer_ridgeExample_zero_noise 0, deletedMinimizer_ridgeExample_zero_noise 1,
    testRisk_ridgeExample_smul, testRisk_ridgeExample_smul]
  norm_num

end Papers.arxiv_2605_00298
